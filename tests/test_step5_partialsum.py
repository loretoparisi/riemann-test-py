"""Numerical companion of lean/RiemannLab/LandauPartialSum.lean (Step 5, target (2')).

Illustrations only; they do not validate the conditional L-function criterion.
"""

import mpmath
import numpy as np
import pytest

from riemann_lab.step5_partialsum import (
    F_value,
    chi4_coeffs,
    growth_exponent,
    partial_sums,
    rankin_ratio,
)
from riemann_lab.step5_landau import r_coeffs

N = 10**6


@pytest.fixture(scope="module")
def a():
    return r_coeffs(N)


@pytest.mark.parametrize("sigma", [1.05, 1.25, 1.5, 2.0, 3.0])
def test_rankin_bound(a, sigma):
    ratio = rankin_ratio(a, sigma, F_value(sigma))
    assert np.all(ratio <= 1.0 + 1e-12)
    assert ratio.max() > 0


def test_gauss_circle_asymptotic(a):
    A = partial_sums(a)
    for n in (10**4, 10**5, 10**6):
        assert abs(A[n] / n - np.pi / 4) < 2.0 / np.sqrt(n) + 1e-9


def test_growth_exponent_matches_abscissa(a):
    e = growth_exponent(a, 10**4, 10**6)
    assert abs(e - 1.0) < 1e-3


def test_one_sided_majorant():
    b = chi4_coeffs(10**5)
    h = np.ones_like(b)
    h[0] = 0
    d = h - b
    assert np.all(d >= 0)
    D = partial_sums(d)
    n = np.arange(len(d))
    assert np.all(D[1:] <= n[1:])
    # L(s, chi_-4) is entire and the abscissa of b is 1 <= sigma_a(h) = 1: consistent.
    assert abs(growth_exponent(b, 10**3, 10**5) - 1.0) < 1e-9


def test_one_sided_bound_is_sharp_for_eta():
    # b_n = (-1)^{n+1}: eta(s) is entire, but sum_{k<=n} |b_k| = n, so sigma_a(b) = 1.
    # Any majorant h >= b has h_n >= 1 at odd n, so sum over odd n of h_n n^{-1} diverges.
    n = 10**5
    b = np.array([0] + [(-1) ** (k + 1) for k in range(1, n + 1)])
    assert partial_sums(b)[n] == n
    odd_harmonic = sum(1.0 / k for k in range(1, n + 1, 2))
    assert odd_harmonic > 0.5 * np.log(n)
    # eta is finite at 1/4, below the abscissa of absolute convergence
    assert mpmath.isfinite(mpmath.altzeta(0.25))
