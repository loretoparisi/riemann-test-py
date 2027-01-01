"""Numerical companion of ``lean/RiemannLab/CosPolyCoeff.lean`` (evidence, not proof)."""

import math

import numpy as np
import pytest

from riemann_lab.lean_bridge import PROVED
from riemann_lab.step5_cos_poly_coeff import (
    cos_poly,
    fejer_coeffs,
    fes_bound,
    fourier_coeffs,
    lp_max_ratio,
    width_num,
    width_num_lean_bound,
)

NAMES = [
    "RiemannLab.cosPoly_integral_cos_mul_cos",
    "RiemannLab.cosPoly_integral",
    "RiemannLab.cosPoly_integral_mul_cos",
    "RiemannLab.cosPoly_coeff_zero_nonneg",
    "RiemannLab.cosPoly_abs_coeff_le",
    "RiemannLab.cosPoly_width_num_le",
]

COEFFS_341 = (3.0, 4.0, 1.0)
COEFFS_P2 = (5.0 / 4.0, 2.0, 1.0, 1.0 / 4.0)


def test_registered():
    for n in NAMES:
        assert n in PROVED


def test_fourier_coefficients_recovered():
    rng = np.random.default_rng(0)
    a = rng.normal(size=7)
    b = fourier_coeffs(lambda t: cos_poly(a, t), 6)
    assert np.allclose(a, b, atol=1e-12)


@pytest.mark.parametrize("coeffs", [COEFFS_341, COEFFS_P2] + [tuple(fejer_coeffs(n)) for n in (1, 3, 8, 20)])
def test_coefficient_bound_on_nonnegative_polys(coeffs):
    t = np.linspace(0, 2 * math.pi, 20001)
    assert cos_poly(coeffs, t).min() >= -1e-12
    a0 = coeffs[0]
    assert a0 >= 0
    for aj in coeffs[1:]:
        assert abs(aj) <= 2 * a0 + 1e-12
    if a0 <= coeffs[1]:
        assert width_num(a0, coeffs[1]) <= width_num_lean_bound(a0) + 1e-12


def test_constant_two_sharp_as_degree_grows():
    ratios = [fejer_coeffs(n)[1] for n in (1, 10, 100, 1000)]
    assert ratios == sorted(ratios)
    assert 2 - ratios[-1] < 3e-3


@pytest.mark.parametrize("n", [1, 2, 3, 4, 6])
def test_lp_matches_fejer_egervary_szasz(n):
    r = lp_max_ratio(n)
    assert r <= 2.0
    assert abs(r - fes_bound(n)) < 1e-3
    assert fejer_coeffs(n)[1] <= fes_bound(n) + 1e-12
