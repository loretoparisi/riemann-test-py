"""Step 5 / obstruction O6, candidate ``li_coeffs``: Li-Keiper coefficients of L(s, chi_{-4}).

    xi(s) = (4/pi)^((s+1)/2) Gamma((s+1)/2) L(s, chi_{-4}),     xi(s) = xi(1-s)   (root number +1),
    lambda_n = sum_rho [1 - (1 - 1/rho)^n] = n [z^n] log xi(1/(1-z)) = n [z^n] log xi(-z/(1-z)).

Bombieri-Lagarias split (expansion at s = 1, where the Euler product lives on the boundary):

    lambda_n = (n/2) log(4/pi)                                   (conductor)
             + n sum_{k=1}^n C(n-1, k-1) g_k,  g_1 = -gamma_E/2, g_k = (-1)^k zeta(k) / (k 2^k)   (Gamma)
             + lambda_n^fin,   lambda_n^fin = -sum_m Lambda(m) chi(m)/m * L^{(1)}_{n-1}(log m)   (prime powers)

(the prime series converges, conditionally, by the PNT for chi_{-4}; L^{(1)}_k = generalised Laguerre).

Numerics: the total is computed in Arb ball arithmetic (python-flint) from the Taylor series at s = 0
(Hurwitz zeta series), so every lambda_n below is an interval certified by Arb; the Gamma part is an exact Arb
binomial sum and lambda^fin = total - Gamma - conductor. The same routine handles the Davenport-Heilbronn
function f_DH (conductor 5, same Gamma factor, root number +1, no Euler product).

Planted model: a zero at rho = beta0 + i gamma forces (functional equation + real coefficients) the quadruple
{rho, conj rho, 1 - rho, 1 - conj rho}; its contribution 2 Re[T(rho) + T(1 - conj rho)], T(w) = 1 - (1 - 1/w)^n,
grows like |1 - 1/(1-rho)|^n ~ exp(n (2 beta0 - 1) / (2 (gamma^2 + beta0^2))) (approximately).
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np

EULER_GAMMA = 0.5772156649015329


def _dh_kappa() -> float:
    s5 = math.sqrt(5.0)
    return (math.sqrt(10 - 2 * s5) - 2) / (s5 - 1)


MODELS = {
    "chi4": (4, ((1, 1.0), (3, -1.0))),
    "dh": (5, ((1, 1.0), (2, "k"), (3, "-k"), (4, -1.0))),
}


def _coeffs(label):
    q, cs = MODELS[label]
    from flint import arb
    k = (arb(10) - 2 * arb(5).sqrt()).sqrt() - 2
    k = k / (arb(5).sqrt() - 1)
    out = []
    for a, c in cs:
        out.append((a, k if c == "k" else (-k if c == "-k" else arb(c))))
    return q, out


@lru_cache(maxsize=None)
def li_total(label: str = "chi4", N: int = 200, prec: int | None = None):
    """Arb balls lambda_1..lambda_N of xi(s) = (q/pi)^((s+1)/2) Gamma((s+1)/2) F(s), F = L(s, chi_{-4}) or f_DH."""
    from flint import arb, arb_series, ctx
    prec = prec or (2 * N + 400)
    old = ctx.prec, ctx.cap
    ctx.prec, ctx.cap = prec, N + 1
    try:
        q, cs = _coeffs(label)
        x = arb_series([0, 1], prec=N + 1)
        F = arb_series([0], prec=N + 1)
        for a, c in cs:
            F = F + arb_series.zeta(x, arb(a) / q) * c
        F = F * (-(x * arb(q).log())).exp()
        Lx = ((x + 1) / 2) * (arb(q) / arb.pi()).log() + ((x + 1) / 2).lgamma() + F.log()
        w = -x * (1 - x).inv()
        c = Lx(w).coeffs()
        return tuple(c[n] * n for n in range(1, N + 1))
    finally:
        ctx.prec, ctx.cap = old


def li_gamma(N: int, prec: int | None = None):
    """Gamma part n sum_k C(n-1,k-1) g_k (expansion of log Gamma((s+1)/2) at s = 1), Arb balls."""
    from flint import arb, ctx
    prec = prec or (2 * N + 400)
    old = ctx.prec
    ctx.prec = prec
    try:
        g = [arb(0)] * (N + 1)
        g[1] = -arb.const_euler() / 2
        for k in range(2, N + 1):
            g[k] = (-1) ** k * arb(k).zeta() / (k * arb(2) ** k)
        out = []
        for n in range(1, N + 1):
            s = arb(0)
            b = arb(1)                       # C(n-1, k-1)
            for k in range(1, n + 1):
                s += b * g[k]
                b = b * (n - k) / k
            out.append(n * s)
        return tuple(out)
    finally:
        ctx.prec = old


def split(N: int = 60, q: int = 4):
    """(total, gamma part, conductor part, prime-power part) as float arrays for chi_{-4}, n = 1..N."""
    tot = np.array([float(v.mid()) for v in li_total("chi4", N)])
    gam = np.array([float(v.mid()) for v in li_gamma(N)])
    n = np.arange(1, N + 1)
    cond = n / 2 * math.log(q / math.pi)
    return tot, gam, cond, tot - gam - cond


def asymptotic(n, q: int = 4):
    """GRH main term (n/2)(log n - 1 + gamma_E - log 2pi + log q) (Lagarias 2007, degree 1)."""
    n = np.asarray(n, dtype=float)
    return n / 2 * (np.log(n) - 1 + EULER_GAMMA - math.log(2 * math.pi) + math.log(q))


# ------------------------------------------------------------------ prime-power side (cross-check)
def chi4(m: int) -> int:
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)


def li_fin_prime_sum(n: int, X: int = 10 ** 6) -> float:
    """Truncated -sum_{m <= X} Lambda(m) chi(m)/m L^{(1)}_{n-1}(log m) (slow, conditional convergence)."""
    from scipy.special import eval_genlaguerre
    sieve = np.ones(X + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(X ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    tot = 0.0
    for p in np.nonzero(sieve)[0]:
        p = int(p)
        lp = math.log(p)
        pk = p
        while pk <= X:
            c = chi4(pk)
            if c:
                tot -= c * lp / pk * eval_genlaguerre(n - 1, 1, math.log(pk))
            pk *= p
    return tot


# ------------------------------------------------------------------ zero side (cross-check)
def chi4_zeros(T: float = 200.0, dps: int = 20):
    """Ordinates 0 < gamma < T of zeros of L(1/2+it, chi_{-4}) via sign changes of the real xi(1/2+it)."""
    def Z(t):
        s = mp.mpc(0.5, t)
        v = (mp.mpf(4) / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1])
        return v.real / abs(mp.gamma((s + 1) / 2))
    with mp.workdps(dps):
        ts = np.arange(0.5, T, 0.05)
        vals = [float(Z(t)) for t in ts]
        out = []
        for i in range(len(ts) - 1):
            if vals[i] * vals[i + 1] < 0:
                out.append(float(mp.findroot(Z, (ts[i], ts[i + 1]), solver="anderson")))
    return np.array(out)


def li_from_zeros(n: int, gammas, T: float, q: int = 4) -> float:
    """2 sum_{0<gamma<T} (1 - cos(n theta)) + smooth tail, theta = 2 arctan(1/(2 gamma)) (GRH zeros)."""
    from scipy.integrate import quad
    g = np.asarray(gammas)
    head = 2 * np.sum(1 - np.cos(n * 2 * np.arctan(1 / (2 * g))))
    f = lambda t: 2 * (1 - math.cos(n * 2 * math.atan(1 / (2 * t)))) * math.log(q * t / (2 * math.pi)) / (2 * math.pi)
    tail = quad(f, T, np.inf, limit=400)[0]
    return head + tail


# ------------------------------------------------------------------ planted zeros
def planted_term(n, beta0: float, gamma: float):
    """Contribution of the quadruple {rho, conj rho, 1-rho, 1-conj rho}, rho = beta0 + i gamma, to lambda_n."""
    n = np.asarray(n, dtype=float)
    out = 0.0
    with np.errstate(over="ignore", invalid="ignore"):
        for w in (complex(beta0, gamma), complex(1 - beta0, gamma)):
            out = out + 2 * np.real(1 - np.exp(n * np.log(1 - 1 / w)))
    return out


def growth_rate(beta0: float, gamma: float) -> float:
    """log |1 - 1/(1 - beta0 + i gamma)| (> 0 iff beta0 > 1/2)."""
    return math.log(abs(1 - 1 / complex(1 - beta0, gamma)))


def first_negative(beta0: float, gamma: float, lam_true) -> int | None:
    """First n (1-based) with lam_true[n-1] + planted_term(n) < 0, or None within the array."""
    lam = np.asarray(lam_true, dtype=float)
    n = np.arange(1, len(lam) + 1)
    bad = np.nonzero(lam + planted_term(n, beta0, gamma) < 0)[0]
    return int(bad[0] + 1) if bad.size else None


def first_negative_asym(beta0: float, gamma: float, nmin: int = 1000, nmax: int = 200000) -> int | None:
    """Same for n >= nmin with lam_true replaced by the GRH main term (valid up to O(sqrt(n) log n));
    use nmin <= len of a certified array on which the planted model was already checked."""
    n = np.arange(nmin, nmax + 1)
    bad = np.nonzero(asymptotic(n) + planted_term(n, beta0, gamma) < 0)[0]
    return int(n[bad[0]]) if bad.size else None
