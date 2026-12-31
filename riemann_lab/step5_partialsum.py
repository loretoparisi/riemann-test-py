"""Step 5 numerics: partial-sum and one-sided forms of Landau's theorem.

Companion of ``lean/RiemannLab/LandauPartialSum.lean``. Examples:

* ``a_n = r(n) = sum_{d | n} chi_{-4}(d) >= 0`` with
  ``sum_n a_n n^{-s} = zeta(s) L(s, chi_{-4})`` (abscissa 1, pole at 1, residue pi/4).
  The partial sums ``A(n) = sum_{k <= n} a_k`` satisfy the Rankin bound
  ``A(n) <= n^sigma * F(sigma)`` for every real ``sigma > 1`` (``sum_norm_le_of_LSeriesSummable``),
  and ``A(n) ~ (pi/4) n`` (Gauss circle problem), so the exponent ``log A(n) / log n -> 1``
  matches the abscissa (``abscissaOfAbsConv_le_iff_sum_norm``).
* One-sided Landau (``abscissaOfAbsConv_le_of_le_of_real_ray``): ``b_n = chi_{-4}(n)`` and the
  majorant ``h_n = 1`` (zeta, abscissa 1). ``h - b >= 0`` coefficientwise, and its partial sums are
  ``O(n)``. The hypothesis cannot be dropped: ``b_n = (-1)^{n+1}`` has ``eta(s)`` entire, but any majorant ``h >= b`` has
  ``h_n >= 1`` at odd ``n``, hence ``sigma_a(h) >= 1``; the one-sided theorem then gives only
  ``sigma_a(b) <= 1``, which is the true value. The one-sided bound cannot be dropped.
"""

from __future__ import annotations

import mpmath
import numpy as np

from riemann_lab.step5_landau import F, r_coeffs

CHI4 = [0, 1, 0, -1]


def partial_sums(a: np.ndarray) -> np.ndarray:
    """A[n] = sum_{1 <= k <= n} |a_k| (A[0] = 0)."""
    out = np.cumsum(np.abs(a).astype(np.float64))
    out[0] = 0.0
    return out


def rankin_ratio(a: np.ndarray, sigma: float, Fsigma: float) -> np.ndarray:
    """A(n) / (n^sigma * F(sigma)) for n >= 1; Rankin says this is <= 1."""
    A = partial_sums(a)
    n = np.arange(len(a), dtype=np.float64)
    return A[1:] / (n[1:] ** sigma * Fsigma)


def growth_exponent(a: np.ndarray, n1: int, n2: int) -> float:
    """Empirical exponent log(A(n2)/A(n1)) / log(n2/n1)."""
    A = partial_sums(a)
    return float(np.log(A[n2] / A[n1]) / np.log(n2 / n1))


def chi4_coeffs(N: int) -> np.ndarray:
    """b[k] = chi_{-4}(k) for 0 <= k <= N."""
    k = np.arange(N + 1)
    return np.array([CHI4[int(j) % 4] for j in k], dtype=np.int64)


def F_value(sigma: float) -> float:
    """zeta(sigma) L(sigma, chi_{-4}) as a float."""
    return float(F(mpmath.mpf(sigma)))
