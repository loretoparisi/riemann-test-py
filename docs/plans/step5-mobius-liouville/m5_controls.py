"""Strand M5: control numerics for Moebius / Liouville summatory functions.

All numbers are uncertified floats (numpy int64 / float64, flint midpoints).

Objects
  chi4  : M(x) = sum_{n<=x} mu(n) chi_{-4}(n),  L(x) = sum lambda(n) chi_{-4}(n).
  ofe   : G(s) = L(s,chi_-4) (1 + p^{b-s}) (1 + p^{1-b-s}),  p = 5, b = 0.8.
          1/G = sum mu_G(n) n^{-s},  mu_G = (mu chi) * h,  h supported on p^k,
          h(p^k) = (-1)^k (A^{k+1} - B^{k+1}) / (A - B),  A = p^b, B = p^{1-b}
          (coefficients of 1/((1 + A u)(1 + B u)), u = p^{-s}); |h(p^k)| ~ p^{kb}.
          Hence M_G(x) = sum_k h(p^k) M(x / p^k).
  bnd   : G_a(s) = L(s,chi_-4) (1 - a p^{-s}),  |a| <= 1;  h(p^k) = a^k (bounded);
          zeros of the extra factor at p^s = a, i.e. Re s = log|a| / log p <= 0.
  dh    : f(s) = 1/2 (1 - i kappa) L(s,chi_5) + 1/2 (1 + i kappa) L(s, conj chi_5),
          chi_5(2) = i, kappa = (sqrt(10 - 2 sqrt 5) - 2)/(sqrt 5 - 1)
          (same convention as step5-value-distribution/v6_check.py).
          Coefficients a(n): a(1)=1, a(2)=kappa, a(3)=-kappa, a(4)=-1 (mod 5), a(0)=0.
          1/f = sum b(n) n^{-s} by Dirichlet inversion.
Run:  OMP_NUM_THREADS=1 python m5_controls.py [X] [NDH]
"""
from __future__ import annotations

import math
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np

P_OFE = 5
B_OFE = 0.8
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
DH_ZERO = complex(0.808517, 85.699348)


# ----------------------------------------------------------------- sieves
def primes_upto(n: int) -> np.ndarray:
    isp = np.ones(n + 1, dtype=bool)
    isp[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if isp[p]:
            isp[p * p :: p] = False
    return np.nonzero(isp)[0]


def sieve_mu_lambda(n: int):
    """mu(k), lambda(k) for 0 <= k <= n (index 0 set to 0), int8."""
    mu = np.ones(n + 1, dtype=np.int8)
    lam = np.ones(n + 1, dtype=np.int8)
    for p in primes_upto(n):
        p = int(p)
        mu[p::p] *= -1
        if p * p <= n:
            mu[p * p :: p * p] = 0
        q = p
        while q <= n:
            lam[q::q] *= -1
            q *= p
    mu[0] = 0
    lam[0] = 0
    return mu, lam


def chi4(n: int) -> np.ndarray:
    k = np.arange(n + 1) % 4
    return np.where(k == 1, 1, np.where(k == 3, -1, 0)).astype(np.int8)


def summatory(c: np.ndarray) -> np.ndarray:
    """S[x] = sum_{1<=k<=x} c[k] (c[0] ignored)."""
    c = np.array(c)
    c[0] = 0
    return np.cumsum(c.astype(np.int64) if c.dtype.kind in "iub" else c)


def mertens_chi4(n: int):
    mu, lam = sieve_mu_lambda(n)
    ch = chi4(n)
    return np.cumsum((mu * ch).astype(np.int64)), np.cumsum((lam * ch).astype(np.int64))


# ----------------------------------------------------------------- local factors
def ofe_h(kmax: int, p: int = P_OFE, b: float = B_OFE) -> np.ndarray:
    """h(p^k), k = 0..kmax, for 1/((1 + p^{b-s})(1 + p^{1-b-s}))."""
    A, B = float(p) ** b, float(p) ** (1 - b)
    k = np.arange(kmax + 1)
    if abs(A - B) < 1e-14:
        return (-1.0) ** k * (k + 1) * A ** k
    return (-1.0) ** k * (A ** (k + 1) - B ** (k + 1)) / (A - B)


def bounded_h(kmax: int, a: complex) -> np.ndarray:
    return np.array([a ** k for k in range(kmax + 1)], dtype=complex if np.iscomplexobj(a) or isinstance(a, complex) else float)


def twist_by_prime_power(Mcum: np.ndarray, p: int, h: np.ndarray) -> np.ndarray:
    """M_h(x) = sum_k h_k M(x/p^k) for all 0 <= x <= N, i.e. summatory of (mu chi) * h."""
    N = len(Mcum) - 1
    x = np.arange(N + 1)
    out = np.zeros(N + 1, dtype=np.result_type(h.dtype, np.float64))
    q, k = 1, 0
    while q <= N and k < len(h):
        out += h[k] * Mcum[x // q]
        q *= p
        k += 1
    return out


def coeffs_twisted(muchi: np.ndarray, p: int, h: np.ndarray) -> np.ndarray:
    """Dirichlet coefficients of (mu chi) * h (h on powers of p), direct convolution."""
    N = len(muchi) - 1
    out = np.zeros(N + 1, dtype=np.result_type(h.dtype, np.float64))
    q, k = 1, 0
    while q <= N and k < len(h):
        out[q::q] += h[k] * muchi[1 : N // q + 1]
        q *= p
        k += 1
    return out


def ofe_scaling_ratio(MG: np.ndarray, x0: int, x1: int, p: int = P_OFE, npts: int = 200) -> float:
    """median of M_G(p x)/M_G(x): the vertical line of zeros at Re s = b, spacing 2 pi/log p,
    makes M_G(p x) ~ -p^b M_G(x) + O(sqrt x)."""
    xs = np.unique(np.geomspace(x0, x1, npts).astype(np.int64))
    return float(np.median(MG[p * xs] / MG[xs]))


def local_zero_real_parts_ofe(p: int = P_OFE, b: float = B_OFE):
    """Zeros of (1 + p^{b-s})(1 + p^{1-b-s}): p^{-s} = -p^{-b} or -p^{b-1}."""
    return b, 1 - b


def local_zero_real_part_bounded(a: complex, p: int = P_OFE) -> float:
    """Zeros of 1 - a p^{-s}: p^s = a  =>  Re s = log|a| / log p."""
    return math.log(abs(a)) / math.log(p)


# ----------------------------------------------------------------- growth fits
def envelope(S: np.ndarray, xs: np.ndarray) -> np.ndarray:
    """max_{1 <= y <= x} |S(y)| at the sample points xs."""
    run = np.maximum.accumulate(np.abs(S[1:]))
    return run[np.asarray(xs, dtype=np.int64) - 1]


def loglog_slope(S: np.ndarray, x0: float, x1: float, npts: int = 40) -> float:
    xs = np.unique(np.geomspace(x0, x1, npts).astype(np.int64))
    env = envelope(S, xs)
    return float(np.polyfit(np.log(xs), np.log(env), 1)[0])


# ----------------------------------------------------------------- DH
def dh_coeffs(n: int) -> np.ndarray:
    r = np.arange(n + 1) % 5
    table = np.array([0.0, 1.0, KAPPA, -KAPPA, -1.0])
    a = table[r]
    a[0] = 0.0
    return a


def dirichlet_inverse(a: np.ndarray) -> np.ndarray:
    """b with a * b = delta (a[1] must be 1)."""
    N = len(a) - 1
    b = np.zeros(N + 1)
    b[1] = 1.0 / a[1]
    # b[1] contributions pushed first, then each finalized b[m] pushed forward
    for m in range(1, N // 2 + 1):
        # b[m] is final here: every pair (d, m') with d m' = m, m' < m was pushed
        bm = b[m]
        if bm != 0.0:
            L = N // m
            b[2 * m :: m][: L - 1] -= a[2 : L + 1] * bm
    return b


def dirichlet_convolve(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    N = len(a) - 1
    c = np.zeros(N + 1, dtype=np.result_type(a, b))
    for d in range(1, N + 1):
        if a[d] != 0:
            L = N // d
            c[d :: d][:L] += a[d] * b[1 : L + 1]
    return c


def multiplicativity_defects(b: np.ndarray, nmax: int = 200):
    """List of (m, n, b(mn), b(m) b(n)) with gcd(m,n)=1, m,n>1, mn <= len-1, mismatch."""
    N = len(b) - 1
    out = []
    for m in range(2, nmax):
        for n in range(m + 1, nmax):
            if m * n <= N and math.gcd(m, n) == 1:
                if abs(b[m * n] - b[m] * b[n]) > 1e-9:
                    out.append((m, n, b[m * n], b[m] * b[n]))
    return out


def dh_value(s: complex) -> complex:
    from flint import acb, dirichlet_char

    c1, c2 = dirichlet_char(5, 2), dirichlet_char(5, 3)
    z = acb(s.real, s.imag)
    return complex(0.5 * (1 - 1j * KAPPA) * complex(acb.dirichlet_l(z, c1)) + 0.5 * (1 + 1j * KAPPA) * complex(acb.dirichlet_l(z, c2)))


def dh_residue_amplitude(rho: complex = DH_ZERO, h: float = 1e-6) -> float:
    """2 / |rho f'(rho)|: amplitude of the x^{rho} term (with its conjugate) in B(x) = sum b(n)."""
    d = (dh_value(rho + h) - dh_value(rho - h)) / (2 * h)
    return 2.0 / abs(rho * d)


def dh_zero_projection(B: np.ndarray, x0: float, x1: float, rho: complex = DH_ZERO, npts: int = 4000):
    """Least-squares fit B(x) x^{-beta} ~ 2 Re(c x^{i gamma}) on log-spaced x in [x0, x1];
    returns (c_fit, c_pred = 1/(rho f'(rho)), relative residual)."""
    xs = np.unique(np.geomspace(x0, x1, npts).astype(np.int64))
    y = B[xs] / xs ** rho.real
    ph = rho.imag * np.log(xs)
    Amat = np.stack([2 * np.cos(ph), -2 * np.sin(ph)], axis=1)
    coef, *_ = np.linalg.lstsq(Amat, y, rcond=None)
    cfit = complex(coef[0], coef[1])
    d = (dh_value(rho + 1e-6) - dh_value(rho - 1e-6)) / 2e-6
    cpred = 1.0 / (rho * d)
    res = float(np.linalg.norm(y - Amat @ coef) / np.linalg.norm(y))
    return cfit, cpred, res


def dh_min_abs_on_line(sigma: float, t1: float, t2: float, h: float = 0.05):
    ts = np.arange(t1, t2, h)
    v = np.array([abs(dh_value(complex(sigma, t))) for t in ts])
    i = int(np.argmin(v))
    return float(ts[i]), float(v[i])


# ----------------------------------------------------------------- main
def main(X: int = 10 ** 7, NDH: int = 10 ** 6):
    t0 = time.time()
    pr = lambda *a: print(*a, flush=True)
    Mc, Lc = mertens_chi4(X)
    pr(f"[sieve] X={X}  {time.time()-t0:.1f}s")
    sq = np.sqrt(np.arange(X + 1, dtype=np.float64))
    sq[0] = 1.0
    for name, S in (("M(x,chi4)", Mc), ("L(x,chi4)", Lc)):
        r = np.abs(S[1:]) / sq[1:]
        pr(f"{name}: S(X)={S[X]}  max|S|/sqrt x over [1e3,X]={r[999:].max():.4f}  "
           f"max|S|={np.abs(S).max()}  slope(env,1e3..X)={loglog_slope(S, 1e3, X):.3f}")
    # sign pattern of L (Polya-type, uncertified): fraction of x with L > 0
    pr(f"L(x,chi4): fraction x<=X with L>0: {(Lc[1:]>0).mean():.4f}, L<0: {(Lc[1:]<0).mean():.4f}")
    del Lc

    kmax = int(math.log(X) / math.log(P_OFE)) + 1
    h = ofe_h(kmax)
    pr(f"[ofe] p={P_OFE} b={B_OFE} h(p^k) k=0..6: {np.round(h[:7], 3).tolist()}")
    pr(f"[ofe] |h(p^k)|/p^(k b) k=0..{kmax}: {np.round(np.abs(h)/P_OFE**(B_OFE*np.arange(kmax+1)),4).tolist()}")
    MG = twist_by_prime_power(Mc, P_OFE, h)
    rG = np.abs(MG[1:]) / np.arange(1, X + 1) ** B_OFE
    pr(f"[ofe] M_G(X)={MG[X]:.1f}  slope(env,1e3..X)={loglog_slope(MG, 1e3, X):.4f}  "
       f"max|M_G|/x^b over [1e3,X]={rG[999:].max():.4f}  max|M_G|/sqrt x={ (np.abs(MG[1:])/sq[1:])[999:].max():.2f}")
    for xx in (10 ** 4, 10 ** 5, 10 ** 6, X):
        e = envelope(MG, [xx])[0]
        pr(f"   x={xx:>9d}  env|M_G|={e:12.1f}  env/x^b={e/xx**B_OFE:.4f}  env/x={e/xx:.2e}  env/sqrt x={e/math.sqrt(xx):.1f}")
    # o(x) and x exp(-c sqrt log x) both hold for M_G numerically (b < 1)
    pr(f"[ofe] max_{{x in [X/10,X]}} |M_G|/x = {(np.abs(MG[X//10:])/np.arange(X//10, X+1)).max():.3e}")
    xs = np.unique(np.geomspace(10 ** 4, X // P_OFE, 200).astype(np.int64))
    rat = MG[P_OFE * xs] / MG[xs]
    pr(f"[ofe] M_G(5x)/M_G(x), x in [1e4, X/5]: median={np.median(rat):.4f}  (-A = -p^b = {-P_OFE**B_OFE:.4f})")
    del MG, rG

    for a in (1.0, -1.0, 0.9, 1j, complex(0.6, -0.8), 0.5):
        hb = bounded_h(kmax, a)
        Mb = twist_by_prime_power(Mc, P_OFE, hb)
        Mb = np.abs(Mb)
        r = Mb[1:] / sq[1:]
        pr(f"[bnd] a={a!s:>10}  Re(zeros)={local_zero_real_part_bounded(a):+.3f}  "
           f"max|M_a|/sqrt x [1e3,X]={r[999:].max():.3f}  slope={loglog_slope(Mb, 1e3, X):.3f}")
        del Mb, r
    del sq, Mc

    t1 = time.time()
    a = dh_coeffs(NDH)
    b = dirichlet_inverse(a)
    pr(f"[dh] inverse N={NDH} in {time.time()-t1:.1f}s; b(1..12)={np.round(b[1:13],4).tolist()}")
    c = dirichlet_convolve(a[:20001], b[:20001])
    pr(f"[dh] check a*b=delta up to 2e4: max|c[2:]|={np.abs(c[2:]).max():.2e}, c[1]={c[1]}")
    d = multiplicativity_defects(b, 60)
    pr(f"[dh] multiplicativity defects (m,n<60 coprime): {len(d)}; first 4: {[(m,n,round(x,4),round(y,4)) for m,n,x,y in d[:4]]}")
    s2 = sum(b[k] * k ** -2.0 for k in range(1, NDH + 1))
    pr(f"[dh] sum b(n) n^-2 = {s2:.10f}  vs 1/DH(2) = {1/dh_value(2.0)}")
    B = np.cumsum(b)
    B[0] = 0
    pr(f"[dh] max|b(n)| n<=N = {np.abs(b).max():.3e} at n={int(np.argmax(np.abs(b)))}")
    for lo, hi in ((1e2, 1e4), (1e3, 1e5), (1e4, NDH), (1e3, NDH)):
        pr(f"[dh] slope(env |B|, {lo:.0e}..{hi:.0e}) = {loglog_slope(B, lo, hi):.4f};  "
           f"slope(env |b|) = {loglog_slope(b, lo, hi):.4f}")
    # abs-convergence proxy: sum |b(n)| n^{-sigma} partial sums
    nn = np.arange(1, NDH + 1, dtype=np.float64)
    for sg in (1.0, 1.2, 1.5):
        w = np.abs(b[1:]) * nn ** -sg
        pr(f"[dh] sum_{{n<=N}} |b(n)| n^-{sg} = {w.sum():.3f} (half-N: {w[:NDH//2].sum():.3f})")
    A = dh_residue_amplitude()
    for xx in (10 ** 4, 10 ** 5, NDH):
        e = envelope(B, [xx])[0]
        pr(f"[dh] x={xx:>8d} env|B|/x^beta0={e/xx**DH_ZERO.real:.4f}  (explicit-formula amplitude 2/|rho f'(rho)| = {A:.4f})")
    for lo, hi in ((1e4, 1e5), (1e5, NDH)):
        cf, cp, res = dh_zero_projection(B, lo, hi)
        pr(f"[dh] projection on x^rho0, x in [{lo:.0e},{hi:.0e}]: c_fit={cf:.5f}  c_pred=1/(rho f'(rho))={cp:.5f}  rel.resid={res:.3f}")
    pr(f"[dh] |DH(rho0)| at {DH_ZERO} = {abs(dh_value(DH_ZERO)):.2e}")
    for sg in (1.02, 1.05, 1.1):
        tt, vv = dh_min_abs_on_line(sg, 0.0, 400.0, 0.05)
        pr(f"[dh] min |DH(sigma+it)| sigma={sg}, t in [0,400]: {vv:.4f} at t={tt:.2f}")
    pr(f"[total] {time.time()-t0:.1f}s")


if __name__ == "__main__":
    X = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
    NDH = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 6
    main(X, NDH)
