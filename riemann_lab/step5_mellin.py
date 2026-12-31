"""Step 5 numerics: one-sided partial-sum (Mellin) form of Landau's theorem.

Companion of ``lean/RiemannLab/MellinKernels.lean``, ``LandauMellin.lean``,
``LandauMellinPrimes.lean`` and ``ZetaRealNeg.lean``. Objects:

* Abel kernel ``w_n(s) = n^{-s} - (n+1)^{-s}``, second-order kernel
  ``g_n(s) = n^{-(s+1)} - w_n(s)/s``; bounds ``|w_n| <= |s| n^{-sigma-1}``,
  ``|g_n| <= |s+1| n^{-sigma-2}`` for ``sigma = Re s > 0``.
* Abel identity ``sum b_n n^{-s} = sum S(n) w_n(s)`` and the split
  ``sum S(n) n^{-(s+1)} = L(b, s)/s + sum S(n) g_n(s)``.
* Defect ``T(n) = n + C n^beta - S(n)`` and ``D(s) = sum T(n) n^{-1-s}``.
* ``zeta(sigma) < 0`` on ``(0, 1)`` via ``eta(s) = (1 - 2^{1-s}) zeta(s) > 0``.

The sup of ``(psi(n) - n)/n^beta`` over ``n <= 10^6`` is numerical evidence only: the one-sided
bounds are the open inputs of the conditional bridges, not something these numerics prove.
"""

from __future__ import annotations

import mpmath
import numpy as np

CHI4 = np.array([0, 1, 0, -1], dtype=np.int64)


def w_kernel(n, s):
    """Abel kernel w_n(s) = n^{-s} - (n+1)^{-s} (via expm1, no cancellation)."""
    n = np.asarray(n, dtype=np.float64)
    s = np.asarray(s, dtype=np.complex128)
    return -np.exp(-s * np.log(n)) * np.expm1(-s * np.log1p(1.0 / n))


def g_kernel(n, s):
    """Second-order kernel g_n(s) = n^{-(s+1)} - w_n(s)/s."""
    n = np.asarray(n, dtype=np.float64)
    s = np.asarray(s, dtype=np.complex128)
    return np.exp(-(s + 1) * np.log(n)) - w_kernel(n, s) / s


def von_mangoldt_sieve(N: int) -> np.ndarray:
    """lam[k] = Lambda(k) for 0 <= k <= N (lam[0] = lam[1] = 0)."""
    is_p = np.ones(N + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, int(N**0.5) + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    lam = np.zeros(N + 1, dtype=np.float64)
    primes = np.nonzero(is_p)[0]
    lam[primes] = np.log(primes)
    for p in primes[primes * primes <= N]:
        q = int(p) * int(p)
        while q <= N:
            lam[q] = np.log(p)
            q *= p
    return lam


def chi4(n):
    """chi_{-4}(n) for an int or an integer array."""
    return CHI4[np.asarray(n, dtype=np.int64) % 4]


def psi_sums(N: int) -> tuple[np.ndarray, np.ndarray]:
    """(psi[n], psi_chi[n]) for 0 <= n <= N: partial sums of Lambda and Lambda * chi_{-4}."""
    lam = von_mangoldt_sieve(N)
    return np.cumsum(lam), np.cumsum(lam * chi4(np.arange(N + 1)))


def sup_normalised_excess(N: int, beta: float, twisted: bool = False, sums=None) -> float:
    """max_{1 <= n <= N} (S(n) - n) / n^beta with S = psi, or psi + psi_chi4 if twisted.

    Numerical evidence only (finite range); not a proof of any one-sided bound.
    """
    psi, psi_chi = psi_sums(N) if sums is None else sums
    S = psi + psi_chi if twisted else psi
    n = np.arange(1, N + 1, dtype=np.float64)
    return float(np.max((S[1 : N + 1] - n) / n**beta))


def eta_real(sigma):
    """eta(sigma) = (1 - 2^{1-sigma}) zeta(sigma) (mpmath)."""
    sigma = mpmath.mpf(sigma)
    return (1 - mpmath.power(2, 1 - sigma)) * mpmath.zeta(sigma)


def zeta_real_negative_grid(num: int = 40, lo: float = 0.001, hi: float = 0.999, dps: int = 25):
    """(sigmas, zeta(sigma), eta(sigma)) on a grid of (0, 1) including lo and hi, as mpf lists."""
    with mpmath.workdps(dps):
        sig = [mpmath.mpf(lo) + (mpmath.mpf(hi) - mpmath.mpf(lo)) * k / (num - 1) for k in range(num)]
        return sig, [mpmath.zeta(x) for x in sig], [eta_real(x) for x in sig]


def detection_scale(C: float, rho: complex, beta: float) -> float:
    """Heuristic x at which a planted zero rho = beta0 + i gamma (beta0 > beta) first violates
    psi(x) <= x + C x^beta: the term |x^rho / rho| ~ 2 x^beta0/|rho| (rho and its conjugate)
    exceeds C x^beta when x ~ (C |rho| / 2)^{1/(beta0 - beta)}."""
    beta0 = complex(rho).real
    if not beta0 > beta:
        raise ValueError("need Re rho > beta")
    return float((C * abs(rho) / 2) ** (1.0 / (beta0 - beta)))
