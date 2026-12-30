"""Step 5 numerics: Landau's theorem for nonnegative Dirichlet series.

Illustrates the Taylor step of ``LSeries.summable_of_taylor_nonneg``
(``lean/RiemannLab/LandauNonneg.lean``) on the example

    a_n = r(n) := sum_{d | n} chi_{-4}(d) >= 0,
    F(s) = sum_n a_n n^{-s} = zeta(s) L(s, chi_{-4}),

whose only singularity is the simple pole at s = 1 with residue
L(1, chi_{-4}) = pi/4.

* ``taylor_coeff_diff``: n-th Taylor coefficient of F at c via ``mpmath.diff``.
* ``taylor_coeff_series``: (-1)^n/n! * sum_k a_k (log k)^n k^{-c} by direct
  summation up to N plus a mean-value tail (pi/4) * int_N^oo (log x)^n x^{-c} dx.
* ``taylor_coeffs_contour``: many Taylor coefficients at once: the pole part
  (pi/4)/(s-1) is subtracted analytically and the entire remainder is
  expanded by a trapezoidal Cauchy integral on a circle around c.
"""

from __future__ import annotations

import math

import mpmath
import numpy as np

CHI4 = [0, 1, 0, -1]  # chi_{-4} as a periodic list mod 4 (mpmath.dirichlet)
RESIDUE = mpmath.pi / 4  # L(1, chi_{-4})


def r_coeffs(N: int) -> np.ndarray:
    """a[k] = sum_{d | k} chi_{-4}(d) for 0 <= k <= N (a[0] = 0)."""
    a = np.zeros(N + 1, dtype=np.int64)
    for d in range(1, N + 1, 2):
        a[d::d] += 1 if d % 4 == 1 else -1
    return a


def F(s):
    """zeta(s) L(s, chi_{-4})."""
    return mpmath.zeta(s) * mpmath.dirichlet(s, CHI4)


def taylor_coeff_diff(n: int, c=3):
    """F^(n)(c)/n! via mpmath numerical differentiation."""
    return mpmath.diff(F, c, n) / mpmath.factorial(n)


def _tail(n: int, c, N: int):
    return RESIDUE * mpmath.quad(lambda x: mpmath.log(x) ** n * x ** (-c), [N, mpmath.inf])


def dirichlet_sum(a: np.ndarray, sigma: float, logpow: int = 0, with_tail: bool = True):
    """sum_{k>=1} a_k (log k)^logpow k^{-sigma}: float64 partial sum up to
    N = len(a)-1 plus the mean-value tail (pi/4) int_N^oo (log x)^logpow x^{-sigma}."""
    N = len(a) - 1
    k = np.arange(1, N + 1, dtype=np.float64)
    terms = a[1:] * np.log(k) ** logpow * k ** (-sigma)
    s = mpmath.mpf(math.fsum(terms))
    if with_tail:
        s += _tail(logpow, sigma, N)
    return s


def taylor_coeff_series(n: int, a: np.ndarray, c=3):
    """(-1)^n/n! * sum_k a_k (log k)^n k^{-c} (the LSeries_iteratedDeriv identity)."""
    return (-1) ** n * dirichlet_sum(a, c, n) / mpmath.factorial(n)


def taylor_coeffs_contour(nmax: int, c=3, rho=1.5, M=128):
    """Taylor coefficients t_0..t_nmax of F at c.

    t_n = pole part (pi/4) (-1)^n / (c-1)^{n+1}  +  Cauchy/trapezoid
    coefficient of the entire G = F - (pi/4)/(s-1) on |s-c| = rho.
    """
    c = mpmath.mpf(c)
    rho = mpmath.mpf(rho)
    # G(conj s) = conj G(s): evaluate on the upper half circle only.
    vals = []
    for j in range(M // 2 + 1):
        s = c + rho * mpmath.expjpi(mpmath.mpf(2 * j) / M)
        vals.append(F(s) - RESIDUE / (s - 1))
    full = vals + [mpmath.conj(vals[M - j]) for j in range(M // 2 + 1, M)]
    out = []
    for n in range(nmax + 1):
        acc = mpmath.fsum(full[j] * mpmath.expjpi(-mpmath.mpf(2 * j * n) / M) for j in range(M))
        g_n = mpmath.re(acc) / M / rho**n
        pole_n = RESIDUE * (-1) ** n / (c - 1) ** (n + 1)
        out.append(g_n + pole_n)
    return out


def taylor_partial_sums(coeffs, c, y):
    """Partial sums of sum_n t_n (y-c)^n."""
    h = mpmath.mpf(y) - c
    acc = mpmath.mpf(0)
    sums = []
    for n, t in enumerate(coeffs):
        acc += t * h**n
        sums.append(acc)
    return sums
