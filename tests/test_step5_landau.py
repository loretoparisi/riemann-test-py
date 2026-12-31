"""Numerical illustration of the Taylor step in Landau's theorem (Step 5).

F(s) = zeta(s) L(s, chi_{-4}) = sum r(n) n^{-s}, r(n) = sum_{d|n} chi_{-4}(d) >= 0.
See riemann_lab/step5_landau.py and lean/RiemannLab/LandauNonneg.lean.
These tests illustrate the Taylor step on one example; they do not validate the L-function criterion.
"""

import mpmath
import pytest

from riemann_lab.step5_landau import (
    F,
    RESIDUE,
    dirichlet_sum,
    r_coeffs,
    taylor_coeff_diff,
    taylor_coeff_series,
    taylor_coeffs_contour,
    taylor_partial_sums,
)

C = 3
Y = 1.5
NMAX = 80
N_SUM = 10**6


@pytest.fixture(scope="module", autouse=True)
def _prec():
    old = mpmath.mp.dps
    mpmath.mp.dps = 30
    yield
    mpmath.mp.dps = old


@pytest.fixture(scope="module")
def a():
    return r_coeffs(N_SUM)


@pytest.fixture(scope="module")
def coeffs():
    return taylor_coeffs_contour(NMAX, c=C)


def test_r_is_nonnegative_and_matches_r2(a):
    # r(n) = r_2(n)/4 >= 0; first values 1,1,0,1,2,0,0,1,1,2
    assert list(a[1:11]) == [1, 1, 0, 1, 2, 0, 0, 1, 1, 2]
    assert (a >= 0).all()
    for n in (5, 25, 65, 325):  # r_2 via brute force lattice count
        cnt = sum(1 for x in range(-30, 31) for y in range(-30, 31) if x * x + y * y == n)
        assert 4 * a[n] == cnt


@pytest.mark.parametrize("n", range(5))
def test_taylor_coefficient_identity(a, n):
    """F^(n)(c)/n! = (-1)^n/n! sum_k a_k (log k)^n k^{-c} at c = 3."""
    d = taylor_coeff_diff(n, C)
    s = taylor_coeff_series(n, a, C)
    assert abs(d - s) <= 1e-8 * abs(d)
    assert mpmath.sign(d) == (-1) ** n


def test_contour_coefficients_match_diff(coeffs):
    for n in range(5):
        d = taylor_coeff_diff(n, C)
        assert abs(coeffs[n] - d) <= 1e-20 * abs(d)


def test_resummation_at_y(a, coeffs):
    """Taylor series at c=3 evaluated at y=1.5 reproduces sum a_k k^{-1.5} = F(1.5)."""
    ps = taylor_partial_sums(coeffs, C, Y)
    F_y = F(Y)
    D_y = dirichlet_sum(a, Y)
    assert abs(ps[-1] - F_y) <= 1e-8 * F_y
    assert abs(D_y - F_y) <= 1e-7 * F_y
    # positivity: partial sums increase monotonically to the limit
    assert all(ps[n + 1] > ps[n] for n in range(len(ps) - 1))
    assert ps[-1] < F_y


def test_radius_is_two_from_pole_at_one(coeffs):
    """|t_n|^{-1/n} -> 2 = c - 1 and t_n ~ (pi/4)(-1)^n / 2^{n+1}."""
    roots = [abs(coeffs[n]) ** (-mpmath.mpf(1) / n) for n in (20, 40, 80)]
    assert roots[0] > roots[1] > roots[2] > 2
    assert roots[2] < 2.03
    for n in (40, 60, 80):
        ratio = coeffs[n] * (-1) ** n * 2 ** (n + 1) / RESIDUE
        assert abs(ratio - 1) < 1e-10
    # beyond the radius (y = 0.9, |y-c| = 2.1) the terms blow up
    terms = [abs(coeffs[n]) * mpmath.mpf(2.1) ** n for n in (20, 40, 60, 80)]
    assert all(terms[i + 1] > terms[i] for i in range(3))
    assert terms[-1] > 10


@pytest.mark.parametrize("s", [2.9, 2.5, 2.0, 1.5, 1.2])
def test_taylor_terms_nonnegative_for_real_s_below_c(coeffs, s):
    h = mpmath.mpf(s) - C
    for n, t in enumerate(coeffs):
        assert t * h**n > 0
