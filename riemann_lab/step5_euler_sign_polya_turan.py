"""Step 5 / O6 candidate ``polya_turan``: Polya- and Turan-type sign conditions for L(s, chi_{-4}).

(i)  Twisted Polya.  f(n) = lambda(n) chi_{-4}(n) is completely multiplicative with f(p) = -chi(p), and
         sum f(n) n^{-s} = L(2s, chi_0) / L(s, chi_{-4}),     L(2s, chi_0) = (1 - 2^{-2s}) zeta(2s).
     The pole of zeta(2s) at s = 1/2 gives the main term  L_chi(x) = sum_{n<=x} f(n) ~ c sqrt(x),
     c = 1 / (2 L(1/2, chi_{-4})) > 0.  Landau: if L_chi(x) >= 0 for x >= x0 (or L_chi(x) >= -C x^{1/2}) then
     the real singularity 1/2 is the abscissa, so L(s, chi_{-4}) has no zero in Re s > 1/2 (GRH for chi_{-4}).
     We sieve L_chi(x) and the twisted Mertens M_chi(x) = sum mu(n) chi(n) up to X.
(ii) Turan.  S_N(s) = sum_{n<=N} chi(n) n^{-s}.  By Kronecker/Bohr the real parts of zeros of S_N are dense in the
     set of sigma for which the torus polynomial  P_sigma(z) = sum_{n<=N odd} n^{-sigma} prod z_p^{v_p(n)}  vanishes;
     at z_p = -1 this is T_N(sigma) = sum_{n<=N odd} lambda(n) n^{-sigma}.  A sign change of T_N in sigma > 1 thus
     exhibits zeros of S_N in Re s > 1 (Turan's hypothesis fails; Montgomery 1983 for zeta, same proof here).
     T_N does not depend on chi at all (only on the support n odd): the test is blind to L's zeros.
DH control: a(n) periodic mod 5 (converse.dh_f); not multiplicative, so no Liouville function; the analogues are the
Dirichlet inverse b = a^{*-1} (series 1/f) and c = (a o sqrt) * b (series f(2s)/f(s)).
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from .t3_pick import Model


# ------------------------------------------------------------------ sieve (segmented, < 200 MB at X = 1e8)
def _small_primes(m: int) -> np.ndarray:
    s = np.ones(m + 1, dtype=bool)
    s[:2] = False
    for p in range(2, int(m ** 0.5) + 1):
        if s[p]:
            s[p * p::p] = False
    return np.nonzero(s)[0]


def liouville_mobius_segment(lo: int, hi: int, primes: np.ndarray):
    """lambda(n), mu(n) for lo <= n < hi (int8), given all primes <= sqrt(hi)."""
    n = np.arange(lo, hi, dtype=np.int64)
    rem = n.copy()
    par = np.zeros(hi - lo, dtype=np.int8)
    sqf = np.ones(hi - lo, dtype=bool)
    for p in primes:
        p = int(p)
        if p * p >= hi and p >= hi:
            break
        pk, k = p, 1
        while pk < hi:
            start = (-lo) % pk
            rem[start::pk] //= p
            par[start::pk] ^= 1
            if k == 2:
                sqf[start::pk] = False
            pk *= p
            k += 1
    par ^= (rem > 1).astype(np.int8)
    lam = (1 - 2 * par).astype(np.int8)
    mu = np.where(sqf, lam, 0).astype(np.int8)
    return lam, mu


def chi4_arr(n: np.ndarray) -> np.ndarray:
    r = n % 4
    return np.where(r == 1, 1, np.where(r == 3, -1, 0)).astype(np.int8)


def polya_scan(X: int, seg: int = 5_000_000, planted_terms=()):
    """Scan L_chi(x) and M_chi(x) for 1 <= x <= X.

    planted_terms: list of (R, rho) adding 2 Re(R x^rho) to L_chi (explicit-formula 'hybrid' model).
    Returns dict with first negative x, sup/inf of L_chi/sqrt(x) and M_chi/sqrt(x) over x >= 10, count of negatives."""
    primes = _small_primes(int(math.isqrt(X)) + 2)
    offL = offM = 0
    out = dict(X=X, first_neg=None, n_neg=0, supL=-1e9, infL=1e9, supM=-1e9, infM=1e9, argsupL=None, arginfL=None)
    offT = 0.0
    out.update(T_first_neg=None, T_n_neg=0, T_min=1e9, T_argmin=None)
    hy = bool(planted_terms)
    if hy:
        out.update(first_neg_h=None, n_neg_h=0, infH=1e9, supH=-1e9)
    for lo in range(1, X + 1, seg):
        hi = min(lo + seg, X + 1)
        lam, mu = liouville_mobius_segment(lo, hi, primes)
        n = np.arange(lo, hi, dtype=np.int64)
        c = chi4_arr(n)
        L = np.cumsum((lam * c).astype(np.int64)) + offL
        M = np.cumsum((mu * c).astype(np.int64)) + offM
        offL, offM = int(L[-1]), int(M[-1])
        T = np.cumsum(np.where(n % 2 == 1, lam / n.astype(np.float64), 0.0)) + offT
        offT = float(T[-1])
        tneg = np.nonzero(T < 0)[0]
        if tneg.size:
            out["T_n_neg"] += int(tneg.size)
            if out["T_first_neg"] is None:
                out["T_first_neg"] = int(n[tneg[0]])
        it = int(np.argmin(T))
        if T[it] < out["T_min"]:
            out["T_min"], out["T_argmin"] = float(T[it]), int(n[it])
        neg = np.nonzero(L < 0)[0]
        if neg.size:
            out["n_neg"] += int(neg.size)
            if out["first_neg"] is None:
                out["first_neg"] = int(n[neg[0]])
        mask = n >= 10
        if mask.any():
            sq = np.sqrt(n[mask].astype(np.float64))
            rL, rM = L[mask] / sq, M[mask] / sq
            i, j = int(np.argmax(rL)), int(np.argmin(rL))
            if rL[i] > out["supL"]:
                out["supL"], out["argsupL"] = float(rL[i]), int(n[mask][i])
            if rL[j] < out["infL"]:
                out["infL"], out["arginfL"] = float(rL[j]), int(n[mask][j])
            out["supM"] = max(out["supM"], float(rM.max()))
            out["infM"] = min(out["infM"], float(rM.min()))
            if hy:
                xf = n[mask].astype(np.float64)
                H = L[mask].astype(np.float64)
                for R, rho in planted_terms:
                    H = H + 2 * np.real(R * np.exp(rho * np.log(xf)))
                negh = np.nonzero(H < 0)[0]
                if negh.size:
                    out["n_neg_h"] += int(negh.size)
                    if out["first_neg_h"] is None:
                        out["first_neg_h"] = int(xf[negh[0]])
                out["infH"] = min(out["infH"], float((H / sq).min()))
                out["supH"] = max(out["supH"], float((H / sq).max()))
    out["L_X"], out["M_X"], out["T_X"] = offL, offM, offT
    return out


def polya_constant(dps: int = 20) -> float:
    """c = 1/(2 L(1/2, chi_{-4})): residue of (1-2^{-2s}) zeta(2s) x^s / (s L(s)) at s = 1/2, divided by sqrt(x)."""
    with mp.workdps(dps):
        L12 = mp.dirichlet(mp.mpf(1) / 2, [0, 1, 0, -1])
        return float(1 / (2 * L12))


# ------------------------------------------------------------------ planted zero: explicit-formula amplitude
def planted_residue(beta0: float, gamma: float, dps: int = 20):
    """R = L(2 rho, chi_0) / (rho D'(rho)) for D = Model('chi4', planted).D: the term 2 Re(R x^rho) that the zero
    rho = beta0 + i gamma would add to L_chi(x) in the explicit formula."""
    with mp.workdps(dps):
        rho = mp.mpc(beta0, gamma)
        a = mp.mpc(3, gamma)
        Lr = mp.dirichlet(rho, [0, 1, 0, -1])
        # D(w) = L(w) (w-rho)(w-rhob)/((w-a)(w-ab));  D'(rho) = L(rho) (rho-rhob)/((rho-a)(rho-ab))
        Dp = Lr * (rho - mp.conj(rho)) / ((rho - a) * (rho - mp.conj(a))) if gamma else Lr / (rho - 3)
        num = (1 - mp.power(2, -2 * rho)) * mp.zeta(2 * rho)
        return complex(num / (rho * Dp)), complex(rho)


def detection_threshold(beta0: float, gamma: float, c: float, F: float) -> float:
    """log10 of x at which |2 R x^rho| exceeds (c + F) sqrt(x) (F = observed on-line fluctuation size)."""
    R, _ = planted_residue(beta0, gamma)
    A = 2 * abs(R)
    return math.log10((c + F) / A) / (beta0 - 0.5)


# ------------------------------------------------------------------ Turan: T_N(sigma) at the torus point z = -1
def turan_sigma_star(N: int, seg: int = 5_000_000):
    """Largest sigma in [1, 2] with T_N(sigma) = 0 (T_N(sigma) = sum_{n<=N odd} lambda(n) n^{-sigma}), or None if
    T_N(1) >= 0.  T_N(sigma) < 0 on (1, sigma*) gives zeros of S_N(s) = sum_{n<=N} chi(n) n^{-s} with real parts
    accumulating at every point of (1, sigma*) (Bohr/Kronecker), i.e. Turan's hypothesis fails at this N."""
    primes = _small_primes(int(math.isqrt(N)) + 2)
    chunks = []
    for lo in range(1, N + 1, seg):
        hi = min(lo + seg, N + 1)
        lam, _ = liouville_mobius_segment(lo, hi, primes)
        n = np.arange(lo, hi, dtype=np.int64)
        odd = n % 2 == 1
        chunks.append((lam[odd].astype(np.float64), np.log(n[odd].astype(np.float64))))

    def TN(sig):
        return sum(float(np.dot(l, np.exp(-sig * g))) for l, g in chunks)
    if TN(1.0) >= 0:
        return None, TN(1.0)
    lo_, hi_ = 1.0, 1.5
    for _ in range(40):
        mid = 0.5 * (lo_ + hi_)
        lo_, hi_ = (mid, hi_) if TN(mid) < 0 else (lo_, mid)
    return lo_, TN(1.0)


# ------------------------------------------------------------------ DH control
def dh_coeffs(N: int) -> np.ndarray:
    k = float((mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1))
    a = np.zeros(N + 1)
    r = np.arange(N + 1) % 5
    a[r == 1], a[r == 2], a[r == 3], a[r == 4] = 1.0, k, -k, -1.0
    return a


def dirichlet_inverse(a: np.ndarray) -> np.ndarray:
    N = len(a) - 1
    b = np.zeros(N + 1)
    b[1] = 1.0 / a[1]
    for d in range(1, N // 2 + 1):
        bd = b[d]
        if bd != 0.0:
            b[2 * d::d] -= bd * a[2:N // d + 1]
    return b


def chi4_coeffs(N: int) -> np.ndarray:
    return chi4_arr(np.arange(N + 1)).astype(np.float64)


def dh_scan(N: int, coeffs=None):
    """Summatory functions of the DH 'Mobius' b = a^{-1} and 'Liouville' c (series f(2s)/f(s)); growth exponents."""
    a = dh_coeffs(N) if coeffs is None else coeffs(N)
    b = dirichlet_inverse(a)
    c = b.copy()                        # c = sum_{m^2 d = n} a(m) b(d); the m = 1 term is b
    m = 2
    while m * m <= N:
        if a[m] != 0:
            c[m * m::m * m] += a[m] * b[1:N // (m * m) + 1]
        m += 1
    B, C = np.cumsum(b), np.cumsum(c)
    xs = np.arange(N + 1, dtype=np.float64)
    res = dict(N=N)
    Xs = [N // 4 ** k for k in (3, 2, 1, 0)]
    for name, S in (("B", B), ("C", C)):
        sups = [float(np.max(np.abs(S[X // 4:X + 1]) / np.sqrt(xs[X // 4:X + 1]))) for X in Xs]
        res["win_" + name] = sups              # sup |S(x)|/sqrt(x) on [X/4, X], X = N/64, N/16, N/4, N
        res["exp_" + name] = 0.5 + float(np.polyfit(np.log(Xs), np.log(sups), 1)[0])
    res["b_absmax"] = float(np.max(np.abs(b)))
    return res


# ------------------------------------------------------------------ explicit formula for L_chi on the critical line
def zero_residues(T: float = 100.0, dps: int = 20):
    """[(gamma, r_gamma)] with r = L(2 rho, chi_0)/(rho L'(rho)), rho = 1/2 + i gamma, 0 < gamma <= T (chi_{-4}).
    L_chi(x)/sqrt(x) = c + 2 Re sum_{gamma > 0} r_gamma x^{i gamma} + o(1) under GRH with simple zeros."""
    from .t3_pick import true_zeros
    out = []
    with mp.workdps(dps):
        for g in (g for g in true_zeros("chi4", max(T, 100.0)) if 0 < g <= T):
            rho = mp.mpc(0.5, g)
            Lp = mp.diff(lambda s: mp.dirichlet(s, [0, 1, 0, -1]), rho)
            out.append((g, complex((1 - mp.power(2, -2 * rho)) * mp.zeta(2 * rho) / (rho * Lp))))
    return out


def fejer_mass(res, T: float) -> float:
    """sum_{gamma < T} 2 |r_gamma| (1 - gamma/T).  If this exceeds c, then under GRH + LI(gamma < T) the Fejer-smoothed
    L_chi(x)/sqrt(x) has liminf < 0, so L_chi changes sign infinitely often (Ingham's method)."""
    return sum(2 * abs(r) * (1 - g / T) for g, r in res if g < T)


def explicit_prediction(res, u_max: float, du: float = 2e-3, u_min: float = 2.0):
    """Min over u = log x in [u_min, u_max] of c + 2 Re sum r_gamma e^{i gamma u} (truncated explicit formula)."""
    c = polya_constant()
    g = np.array([a for a, _ in res])
    r = np.array([b for _, b in res])
    best = (np.inf, None)
    for u0 in np.arange(u_min, u_max, 20.0):
        u = np.arange(u0, min(u0 + 20.0, u_max), du)
        v = c + 2 * np.real(np.exp(1j * np.outer(u, g)) @ r)
        i = int(np.argmin(v))
        if v[i] < best[0]:
            best = (float(v[i]), float(u[i]))
    return best


# ------------------------------------------------------------------ Turan: an explicit torus zero
def turan_torus_zero(N: int = 800, sigma: float = 1.01, trials: int = 8, seed: int = 0):
    """Minimise |P_sigma(z)| over the torus z_p = e^{i theta_p} (p odd prime <= N), P_sigma(z) = sum_{n<=N odd}
    n^{-sigma} prod z_p^{v_p(n)}; then Newton-polish on two coordinates to an exact zero.  A nondegenerate torus
    zero at sigma > 1 gives (Kronecker + Rouche) zeros of S_N(s) = sum_{n<=N} chi_{-4}(n) n^{-s} with real parts
    arbitrarily close to sigma.  Returns (|P| after polishing, |P| after minimisation)."""
    from scipy.optimize import minimize
    ns = np.arange(1, N + 1, 2)
    ps = [int(p) for p in _small_primes(N) if p > 2]
    E = np.zeros((len(ns), len(ps)))
    rem = ns.copy()
    for j, p in enumerate(ps):
        while True:
            m = rem % p == 0
            if not m.any():
                break
            E[m, j] += 1
            rem[m] //= p
    w = ns.astype(np.float64) ** (-sigma)

    def P(th):
        return np.sum(w * np.exp(1j * (E @ th)))

    def f(th):
        z = w * np.exp(1j * (E @ th))
        S = z.sum()
        return abs(S) ** 2, 2 * np.real(np.conj(S) * ((1j * z) @ E))
    rng = np.random.default_rng(seed)
    best = None
    for _ in range(trials):
        r = minimize(f, np.pi + 0.3 * rng.standard_normal(len(ps)), jac=True, method="L-BFGS-B")
        if best is None or r.fun < best.fun:
            best = r
    th = best.x.copy()
    a0 = math.sqrt(best.fun)
    for _ in range(30):                                  # Newton on theta_3, theta_5 (2 real eqs, 2 unknowns)
        z = w * np.exp(1j * (E @ th))
        S = z.sum()
        J = np.array([(1j * z * E[:, k]).sum() for k in (0, 1)])
        A = np.array([[J[0].real, J[1].real], [J[0].imag, J[1].imag]])
        th[:2] -= np.linalg.solve(A, [S.real, S.imag])
    return abs(P(th)), a0
