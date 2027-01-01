"""Step 5 (O6, Euler sign), candidate `landau_nonneg`: Landau's theorem on nonnegative Dirichlet series applied to
Euler-product series built from zeta_{Q(i)} = zeta(s) L(s, chi_{-4}).

Family searched (all exponents real):

    F(s) = zeta(s)^a L(s)^b zeta(2s)^e L(2s)^f (1 - 2^{-s})^{c2} (1 - 3^{1-s})^{d3},   L = L(., chi_{-4}).

F is multiplicative with local factor at p (x = p^{-s}, eps = chi_{-4}(p))
    (1-x)^{-a} (1-eps x)^{-b} (1-x^2)^{-e} (1-eps x^2)^{-f}  [* (1-x)^{c2} at p=2, * (1-3x)^{d3} at p=3],
so c(n) >= 0 for all n <= N  <=>  c(p^k) >= 0 for all prime powers p^k <= N; for p >= 5 the local series depends only
on eps, so it suffices to check p in {2, 3, 5, 7} (smallest prime in each class) and k <= log N / log p.

Obstruction (see docs/plans/step5-euler-sign/landau_nonneg.md): c(q) = a + b chi(q) for primes q >= 5, so
nonnegativity forces a >= |b|; (a, b) = (0, 0) gives no singularity at zeros of L(s); a > 0 forces sigma_c(F) >= 1
(coefficients dominate those of the q >= 5 part, whose sum over primes diverges), hence by Landau a real singularity
at sigma_c >= 1, and Landau only yields analyticity in Re s > sigma_c >= 1.

Davenport-Heilbronn control: f_DH = sum a(n) n^{-s}, a periodic mod 5 (1, k, -k, -1, 0), not multiplicative, so
Lambda_f (defined by a(n) log n = sum_{d|n} Lambda_f(d) a(n/d)) is not supported on prime powers.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

KAPPA = float((mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1))   # = converse.dh_kappa()


# ------------------------------------------------------------------ truncated power series with array coefficients
def _binom_series(t: np.ndarray, u: float, m: int, K: int) -> np.ndarray:
    """Coefficients of (1 - u x^m)^(-t) up to x^K; t has shape (M,); returns (M, K+1)."""
    t = np.asarray(t, dtype=float)
    out = np.zeros((t.size, K + 1))
    g = np.ones(t.size)                       # binom(t + j - 1, j) u^j
    j = 0
    while m * j <= K:
        out[:, m * j] = g
        g = g * (t + j) / (j + 1) * u
        j += 1
    return out


def _mul(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    K = A.shape[1] - 1
    C = np.zeros_like(A)
    for i in range(K + 1):
        C[:, i:] += A[:, i:i + 1] * B[:, :K + 1 - i]
    return C


def local_coeffs(p: int, K: int, a, b, e=0.0, f=0.0, c2=0.0, d3=0.0) -> np.ndarray:
    """c(p^k), k = 0..K, for each parameter row (arrays broadcast to common shape (M,))."""
    a, b, e, f, c2, d3 = (np.atleast_1d(np.asarray(v, dtype=float)) for v in (a, b, e, f, c2, d3))
    M = max(v.size for v in (a, b, e, f, c2, d3))
    a, b, e, f, c2, d3 = (np.broadcast_to(v, (M,)) for v in (a, b, e, f, c2, d3))
    eps = 0 if p == 2 else (1 if p % 4 == 1 else -1)
    S = _binom_series(a, 1.0, 1, K)
    if eps:
        S = _mul(S, _binom_series(b, float(eps), 1, K))
        S = _mul(S, _binom_series(f, float(eps), 2, K))
    S = _mul(S, _binom_series(e, 1.0, 2, K))
    if p == 2:
        S = _mul(S, _binom_series(-c2, 1.0, 1, K))
    if p == 3:
        S = _mul(S, _binom_series(-d3, 3.0, 1, K))
    return S


def nonneg_mask(N: int, a, b, e=0.0, f=0.0, c2=0.0, d3=0.0, tol: float = 1e-10) -> np.ndarray:
    """True where all Dirichlet coefficients c(n), n <= N, of F are >= 0 (exact reduction to p in {2,3,5,7})."""
    ok = None
    for p in (2, 3, 5, 7):
        K = int(math.floor(math.log(N) / math.log(p) + 1e-12))
        S = local_coeffs(p, K, a, b, e, f, c2, d3)
        scale = np.maximum(1.0, np.abs(S).max(axis=1, keepdims=True))
        m = (S >= -tol * scale).all(axis=1)
        ok = m if ok is None else ok & m
    return ok


def full_coeffs(N: int, a, b, e=0.0, f=0.0, c2=0.0, d3=0.0) -> np.ndarray:
    """c(n), 0 <= n <= N (c(0) = 0), for ONE parameter tuple, by multiplicativity (spf sieve)."""
    spf = np.zeros(N + 1, dtype=np.int64)
    for p in range(2, N + 1):
        if spf[p] == 0:
            spf[p::p][spf[p::p] == 0] = p
    cache = {}
    c = np.zeros(N + 1)
    c[1] = 1.0
    for n in range(2, N + 1):
        p = int(spf[n])
        m, k = n, 0
        while m % p == 0:
            m //= p
            k += 1
        key = (p if p < 5 else (5 if p % 4 == 1 else 7), k)
        if key not in cache:
            cache[key] = float(local_coeffs(p if p < 5 else key[0], k, a, b, e, f, c2, d3)[0, k])
        c[n] = cache[key] * c[m]
    return c


# ------------------------------------------------------------------ analytic classification of F on the real axis
def _is_nonpos_int(x: float) -> bool:
    return abs(x - round(x)) < 1e-12 and round(x) <= 0


def singular_at_one(a: float, d3: float) -> bool:
    """F ~ (s-1)^{-(a - d3)} * (nonzero analytic) near s = 1 (L(1) = pi/4 != 0, zeta(2), L(2) != 0)."""
    return not _is_nonpos_int(a - d3)


def detects_zero(b: float) -> bool:
    """F singular at every zero rho of L(s) with Re rho > 1/2 iff b is not a nonnegative integer
    (zeta(2rho), L(2rho), zeta(rho) != 0 there, the 2-/3-factors are nonzero off Re s = 0, 1)."""
    return not (abs(b - round(b)) < 1e-12 and round(b) >= 0)


def grid_search(N: int = 10**5, step: float = 0.25, R: float = 3.0,
                ef=(-2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0), c2s=(-1.0, 0.0, 1.0),
                d3s=(-1.0, 0.0, 0.5, 1.0, 2.0)) -> dict:
    """Search the 6-parameter family for (a) c(n) >= 0 for n <= N, (b) detects zeros of L, (c) analytic at 1."""
    ab = np.arange(-R, R + 1e-9, step)
    A, B, E, Fv, C2, D3 = (g.ravel() for g in np.meshgrid(ab, ab, ef, ef, c2s, d3s, indexing="ij"))
    ok = nonneg_mask(N, A, B, E, Fv, C2, D3)
    det = np.array([detects_zero(x) for x in B])
    sing1 = np.array([singular_at_one(x, y) for x, y in zip(A, D3)])
    good = ok & det & ~sing1
    nn = ok & ((A != 0) | (B != 0))
    return {
        "n_total": int(A.size),
        "n_nonneg": int(ok.sum()),
        "n_nonneg_and_detect": int((ok & det).sum()),
        "n_all_three": int(good.sum()),
        "min_a_minus_absb_nonneg": float((A - np.abs(B))[ok].min()),
        "all_nonneg_ab_nonzero_have_a_pos": bool((A[nn] > 0).all()),
        "max_d3_over_a_nonneg": float((D3[nn] / A[nn]).max()),
    }


# ------------------------------------------------------------------ real-axis behaviour: true, planted, DH
def L_real(s, planted=()):
    """L(s, chi_{-4}) times the planted factor of t3_pick.Model ((s-rho)(s-conj rho)/((s-a)(s-conj a)), a = 3+i gamma)."""
    s = mp.mpf(s) if not isinstance(s, mp.mpc) else s
    v = mp.pi / 4 if s == 1 else mp.mpf(4) ** (-s) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))
    for b0, g in planted:
        rho, al = mp.mpc(b0, g), mp.mpc(3, g)
        v *= (s - rho) * (s - mp.conj(rho)) / ((s - al) * (s - mp.conj(al)))
    return v


def dh_at_one() -> float:
    """f_DH(1) = -(1/5) sum_r a_r psi(r/5)."""
    w = [1, KAPPA, -KAPPA, -1]
    return float(-sum(wr * mp.digamma(mp.mpf(r) / 5) for r, wr in zip(range(1, 5), w)) / 5)


def residue_zeta_over_D(planted=(), dh: bool = False) -> float:
    """Res_{s=1} zeta(s)/D(s) = 1/D(1) for D = L (optionally planted) or D = f_DH: the pole at 1 is present in all
    three cases, with a positive residue; this is the only real singularity in (1/2, 1]."""
    if dh:
        return 1.0 / dh_at_one()
    return float(1 / mp.re(L_real(1, planted)))


def real_axis_min(planted=(), dh: bool = False, n: int = 41) -> float:
    """min over sigma in [0.52, 0.98] of D(sigma) (D real on the real axis; > 0 means no real zero of D there,
    so zeta/D has no real singularity in (1/2,1) other than s = 1)."""
    from .converse import dh_f
    vals = []
    for s in np.linspace(0.52, 0.98, n):
        vals.append(float(mp.re(dh_f(mp.mpf(s)))) if dh else float(mp.re(L_real(s, planted))))
    return min(vals)


# ------------------------------------------------------------------ Davenport-Heilbronn: no Euler product
def dh_coeffs(N: int) -> np.ndarray:
    a = np.zeros(N + 1)
    w = {1: 1.0, 2: KAPPA, 3: -KAPPA, 4: -1.0, 0: 0.0}
    for n in range(1, N + 1):
        a[n] = w[n % 5]
    return a


def _divisors_table(N: int):
    divs = [[] for _ in range(N + 1)]
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            divs[m].append(d)
    return divs


def log_derivative_coeffs(a: np.ndarray) -> np.ndarray:
    """Lambda_a with a(n) log n = sum_{d|n} Lambda_a(d) a(n/d), a(1) = 1 (-F'/F = sum Lambda_a(n) n^{-s})."""
    N = a.size - 1
    divs = _divisors_table(N)
    lam = np.zeros(N + 1)
    for n in range(2, N + 1):
        s = a[n] * math.log(n)
        for d in divs[n][1:-1]:
            s -= lam[d] * a[n // d]
        lam[n] = s
    return lam


def is_prime_power(n: int) -> bool:
    if n < 2:
        return False
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0:
        n //= p
    return n == 1


def dh_report(N: int = 3000) -> dict:
    a = dh_coeffs(N)
    lam = log_derivative_coeffs(a)
    npp = [n for n in range(2, N + 1) if not is_prime_power(n)]
    pp = [n for n in range(2, N + 1) if is_prime_power(n)]
    return {
        "multiplicativity_defect_6": float(a[6] - a[2] * a[3]),           # 1 + kappa^2
        "n_nonpp_nonzero_lambda": int(sum(abs(lam[n]) > 1e-9 for n in npp)),
        "n_nonpp": len(npp),
        "frac_neg_lambda_pp": float(np.mean([lam[n] < -1e-12 for n in pp])),
        "lambda_6": float(lam[6]),
    }


def dh_family_nonneg(N: int = 600, step: float = 0.25, R: float = 3.0) -> dict:
    """Which zeta^a f_DH^b have c(n) >= 0 for n <= N? c from Lambda_F = a Lambda + b Lambda_f by
    c(n) log n = sum_{d|n, d>1} Lambda_F(d) c(n/d)."""
    ab = np.arange(-R, R + 1e-9, step)
    A, B = (g.ravel() for g in np.meshgrid(ab, ab, indexing="ij"))
    lam_f = log_derivative_coeffs(dh_coeffs(N))
    vm = np.zeros(N + 1)
    for n in range(2, N + 1):
        if is_prime_power(n):
            p = next(d for d in range(2, n + 1) if n % d == 0)
            vm[n] = math.log(p)
    divs = _divisors_table(N)
    C = np.zeros((A.size, N + 1))
    C[:, 1] = 1.0
    for n in range(2, N + 1):
        s = np.zeros(A.size)
        for d in divs[n][1:]:
            s += (A * vm[d] + B * lam_f[d]) * C[:, n // d]
        C[:, n] = s / math.log(n)
    ok = (C[:, 1:] >= -1e-9).all(axis=1)
    nz = ok & ((A != 0) | (B != 0))
    return {"n_nonneg": int(ok.sum()), "n_total": int(A.size),
            "all_nonneg_nonzero_have_a_ge_absb": bool((A[nz] >= np.abs(B[nz]) - 1e-12).all()),
            "all_nonneg_nonzero_have_a_pos": bool((A[nz] > 0).all()),
            "n_nonneg_b_nonzero": int((ok & (B != 0)).sum()),
            "zeta_over_f_nonneg": bool(ok[(np.abs(A - 1) < 1e-12) & (np.abs(B + 1) < 1e-12)][0])}


def dh_zeta_power_over_f_min(a_values=(1.0, 1.5, 2.0), N: int = 3000) -> list:
    """min_{n <= N} c(n) for zeta^a / f_DH. zeta^2/f_DH is nonnegative up to N = 3000, is singular at the off-line DH
    zero 0.8085 + 85.699i, and is consistent with Landau only because of its double pole at s = 1 (sigma_c = 1)."""
    lam = log_derivative_coeffs(dh_coeffs(N))
    vm = np.zeros(N + 1)
    for n in range(2, N + 1):
        if is_prime_power(n):
            p = next(d for d in range(2, n + 1) if n % d == 0)
            vm[n] = math.log(p)
    divs = _divisors_table(N)
    A = np.asarray(a_values, dtype=float)
    C = np.zeros((A.size, N + 1))
    C[:, 1] = 1.0
    for n in range(2, N + 1):
        s = np.zeros(A.size)
        for d in divs[n][1:]:
            s += (A * vm[d] - lam[d]) * C[:, n // d]
        C[:, n] = s / math.log(n)
    return [float(r[1:].min()) for r in C]
