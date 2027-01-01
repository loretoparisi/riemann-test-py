"""Step 5 / O6 candidate `weil_support`: Weil's explicit-formula quadratic form on test functions of
bounded support (Yoshida / Bombieri type), for L(s, chi_{-4}), planted models and Davenport-Heilbronn.

Normalisation (odd primitive real character, Lambda(s) = (q/pi)^{s/2} Gamma((s+1)/2) L(s) = Lambda(1-s)).
For real f in L^2[-a/2, a/2] put g = f * f~ (g(u) = int f(x) f(x-u) dx, supp g in [-a, a], g even) and
h(z) = int g(u) e^{izu} du = fhat(z) fhat(-z), so h(r) = |fhat(r)|^2 >= 0 on R.  The explicit formula reads

    W(f) := sum_rho h(gamma_rho)                     (rho = 1/2 + i gamma_rho, with multiplicity)
          = A(f) + P(f),
    A(f) = g(0) (log(q/pi) + psi(3/4)) + 2 int_0^inf e^{-3u/2} (g(0) - g(u)) / (1 - e^{-2u}) du   (archimedean),
    P(f) = -2 sum_{n >= 2} b(n) n^{-1/2} g(log n),   b(n) = Lambda(n) chi(n)   (finite sum: n < e^a).

For L(s, chi_{-4}): q = 4, chi(2) = 0, so P = 0 for a < log 3; the n = 3 term is +2 log3/sqrt3 g(log 3)
(chi(3) = -1), which has NO fixed sign because g(log 3) is indefinite in f.

The same identity holds for the Davenport-Heilbronn function f_DH (odd, q = 5, root number 1, real coefficients
a(n)) with b(n) the Dirichlet coefficients of -f_DH'/f_DH (computed by the recursion a(n) log n = sum_{d|n} b(d)
a(n/d)); nothing in the finite-support formula uses the Euler product.

W restricted to support a is discretised on an orthonormal Legendre basis of L^2[-a/2, a/2] (optionally
modulated by cos / sin(Omega x) to resolve a high zero); lambda_min(a) = smallest eigenvalue of the (symmetric)
matrix, i.e. inf W(f)/||f||^2 on the span.  Planted off-line zero beta0 + i gamma0 (delta = beta0 - 1/2):
the quadruple gamma = +-gamma0 +- i delta adds 4 Re h(gamma0 + i delta) = 4 Re fhat(z) fhat(-z).

Numerical evidence only.
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander

CHI4 = (0, 1, 0, -1)


# ------------------------------------------------------------------ coefficients b(n) of -F'/F
def von_mangoldt(N: int) -> np.ndarray:
    lam = np.zeros(N + 1)
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, N + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            pk = p
            while pk <= N:
                lam[pk] = math.log(p)
                pk *= p
    return lam


def b_chi4(N: int) -> np.ndarray:
    n = np.arange(N + 1)
    return von_mangoldt(N) * np.array(CHI4)[n % 4]


def dh_kappa() -> float:
    s5 = math.sqrt(5)
    return (math.sqrt(10 - 2 * s5) - 2) / (s5 - 1)


def b_dh(N: int) -> np.ndarray:
    """Dirichlet coefficients of -f'/f for f_DH = sum a(n) n^-s, a = (0, 1, k, -k, -1) mod 5."""
    k = dh_kappa()
    per = (0.0, 1.0, k, -k, -1.0)
    a = np.array([per[m % 5] for m in range(N + 1)])
    b = np.zeros(N + 1)
    for n in range(2, N + 1):
        s = a[n] * math.log(n)
        # a(n) log n = b(n) + sum_{d|n, d<n} b(d) a(n/d)
        d = 2
        while d * d <= n:
            if n % d == 0:
                s -= b[d] * a[n // d]
                e = n // d
                if e != d:
                    s -= b[e] * a[d]
            d += 1
        b[n] = s
    return b


# ------------------------------------------------------------------ basis on [-a/2, a/2]
def basis_values(x: np.ndarray, a: float, N: int, omega: float = 0.0) -> np.ndarray:
    """(len(x), m) values of the basis; outside [-a/2, a/2] callers must not evaluate.
    omega = 0: orthonormal Legendre P_0..P_{N-1}; omega > 0: P_k cos(omega x), P_k sin(omega x), k < N."""
    t = 2 * np.asarray(x) / a
    V = legvander(t, N - 1) * np.sqrt((2 * np.arange(N) + 1) / a)
    if omega == 0.0:
        return V
    return np.hstack([V * np.cos(omega * x)[:, None], V * np.sin(omega * x)[:, None]])


def _gram(a, N, omega, M):
    xg, wg = leggauss(M)
    x = xg * a / 2
    B = basis_values(x, a, N, omega)
    return B.T @ (B * (wg * a / 2)[:, None])


def g_matrix(u: float, a: float, N: int, omega: float, M: int) -> np.ndarray:
    """G_kl(u) = int phi_k(x) phi_l(x - u) dx, 0 <= u <= a."""
    lo, hi = u - a / 2, a / 2
    xg, wg = leggauss(M)
    x = (hi + lo) / 2 + xg * (hi - lo) / 2
    w = wg * (hi - lo) / 2
    B1 = basis_values(x, a, N, omega)
    B2 = basis_values(x - u, a, N, omega)
    return B1.T @ (B2 * w[:, None])


@lru_cache(maxsize=None)
def _tail_const(a: float, s0: float) -> float:
    return float(mp.quad(lambda u: mp.exp(-s0 * u) / (1 - mp.exp(-2 * u)), [a, mp.inf]))


def weil_matrices(a: float, N: int, family: str = "chi4", omega: float = 0.0, nu: int | None = None,
                  M: int | None = None):
    """(S, Amat, Pmat): Gram matrix S and the archimedean / prime parts of W on the basis."""
    q = 4.0 if family == "chi4" else 5.0
    s0 = 1.5  # odd characters: 2 z0 = 1/2 + 1
    m_eff = N + int(omega * a / 2) + 10
    M = M or m_eff + 10
    nu = nu or 2 * m_eff + 40
    S = _gram(a, N, omega, M)
    c0 = math.log(q / math.pi) + float(mp.digamma(0.75)) + 2 * _tail_const(round(a, 12), s0)
    A = c0 * S
    ug, wu = leggauss(nu)
    us = (ug + 1) * a / 2
    wus = wu * a / 2
    for u, w in zip(us, wus):
        G = g_matrix(u, a, N, omega, M)
        A += 2 * w * math.exp(-s0 * u) / (-math.expm1(-2 * u)) * (S - G)
    nmax = int(math.exp(a))
    b = b_chi4(nmax) if family == "chi4" else b_dh(nmax)
    P = np.zeros_like(S)
    for n in range(2, nmax + 1):
        if b[n] != 0.0 and math.log(n) < a:
            P -= 2 * b[n] / math.sqrt(n) * g_matrix(math.log(n), a, N, omega, M)
    A = (A + A.T) / 2
    P = (P + P.T) / 2
    return S, A, P


def fhat_vec(z: complex, a: float, N: int, omega: float = 0.0, M: int | None = None) -> np.ndarray:
    M = M or N + int(omega * a / 2 + abs(z) * a / 2) + 30
    xg, wg = leggauss(M)
    x = xg * a / 2
    B = basis_values(x, a, N, omega)
    return (B * (wg * a / 2 * np.exp(1j * z * x))[:, None]).sum(axis=0)


def planted_matrix(beta0: float, gamma0: float, a: float, N: int, omega: float = 0.0) -> np.ndarray:
    z = complex(gamma0, beta0 - 0.5)
    u = fhat_vec(z, a, N, omega)
    v = fhat_vec(-z, a, N, omega)
    return 2 * np.real(np.outer(u, v) + np.outer(v, u))


def zero_matrix(a: float, N: int, zeros, omega: float = 0.0) -> np.ndarray:
    """sum over real ordinates gamma (signed list) of Re fhat_k(gamma) conj fhat_l(gamma)."""
    Z = 0
    for g in zeros:
        u = fhat_vec(g, a, N, omega)
        Z = Z + np.real(np.outer(u, np.conj(u)))
    return Z


def lam_min(S, Q) -> float:
    """Smallest generalised eigenvalue Q c = lam S c (S ~ identity for the Legendre basis).
    If S is numerically singular (modulated basis with omega * a small: P_k sin(omega x) nearly
    polynomial), restrict to the range of S (eigenvalues > 1e-10 * max)."""
    try:
        L = np.linalg.cholesky(S)
    except np.linalg.LinAlgError:
        w, V = np.linalg.eigh(S)
        keep = w > 1e-10 * w.max()
        T = V[:, keep] / np.sqrt(w[keep])
        return float(np.linalg.eigvalsh(T.T @ Q @ T)[0])
    Li = np.linalg.inv(L)
    return float(np.linalg.eigvalsh(Li @ Q @ Li.T)[0])


# ------------------------------------------------------------------ drivers
def lam_curve(a: float, N: int, family="chi4", planted=(), omega=0.0, arch_only=False) -> float:
    S, A, P = weil_matrices(a, N, family, omega)
    Q = A if arch_only else A + P
    for (b0, g0) in planted:
        Q = Q + planted_matrix(b0, g0, a, N, omega)
    return lam_min(S, Q)


def first_negative(fun, a_lo: float, a_hi: float, step: float, tol: float = 0.02):
    """Smallest a on the grid where fun(a) < 0, refined by bisection; None if none."""
    a = a_lo
    prev = a_lo
    while a <= a_hi + 1e-12:
        if fun(a) < 0:
            lo, hi = prev, a
            while hi - lo > tol:
                mid = (lo + hi) / 2
                if fun(mid) < 0:
                    hi = mid
                else:
                    lo = mid
            return hi
        prev = a
        a += step
    return None


def consistency_check(a: float = 3.0, T: float = 120.0) -> dict:
    """W(f) for f = cos^2(pi x / a) (smooth, fhat ~ r^-3): arithmetic side vs sum over zeros |gamma| <= T."""
    from . import t3_pick as T3
    N = 24
    xg, wg = leggauss(200)
    x = xg * a / 2
    B = basis_values(x, a, N)
    c = B.T @ (np.cos(np.pi * x / a) ** 2 * wg * a / 2)
    S, A, P = weil_matrices(a, N)
    arith = float(c @ (A + P) @ c)
    zs = T3.true_zeros("chi4", T)
    zero = float(c @ zero_matrix(a, N, zs) @ c)
    return {"arith": arith, "zero": zero, "arch": float(c @ A @ c), "prime": float(c @ P @ c)}
