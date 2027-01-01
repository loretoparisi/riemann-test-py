"""Numerical companion of ``lean/RiemannLab/ZeroSumHadamard.lean`` (evidence, not proof)."""

import mpmath as mp
import numpy as np
import pytest

from riemann_lab.lean_bridge import PROVED
from riemann_lab.step5_zero_sum_hadamard import (
    hadamard_partial,
    hadamard_sum_exact,
    lean_hadamard_constant,
    lean_re_constant,
    positive_partial,
    positive_sum_exact,
    tail_estimate,
    zero_terms,
)

NAMES = [
    "RiemannLab.re_inv_sub_le",
    "RiemannLab.norm_inv_sub_add_inv_le",
    "RiemannLab.summable_order_re_inv_sub_of",
    "RiemannLab.order_re_inv_sub_le_tsum_of",
    "RiemannLab.summable_norm_order_inv_sub_add_inv_of",
    "RiemannLab.LFunction_summable_order_re_inv_sub",
    "RiemannLab.LFunction_order_re_inv_sub_le_tsum",
    "RiemannLab.LFunction_summable_norm_order_inv_sub_add_inv",
    "RiemannLab.LFunction_summable_order_inv_sub_add_inv",
    "RiemannLab.riemannZeta_summable_order_re_inv_sub",
    "RiemannLab.riemannZeta_order_re_inv_sub_le_tsum",
    "RiemannLab.riemannZeta_summable_norm_order_inv_sub_add_inv",
    "RiemannLab.riemannZeta_summable_order_inv_sub_add_inv",
]

S = 2.0


def test_registered():
    for n in NAMES:
        assert n in PROVED


@pytest.fixture(scope="module")
def gammas():
    return [float(mp.zetazero(j).imag) for j in range(1, 201)]


def test_terms_nonnegative_and_below_lean_bounds(gammas):
    re_inv, had, rho = zero_terms(gammas, S)
    assert np.all(re_inv > 0)
    r2 = np.abs(rho) ** 2
    assert np.all(re_inv <= lean_re_constant(complex(S)) / r2)
    # delta = Re s - 1 = 1 for s = 2
    assert np.all(np.abs(had) <= lean_hadamard_constant(complex(S), 1.0) / r2)


def test_positive_sum_matches_hadamard_product(gammas):
    exact = positive_sum_exact(S)
    assert abs(exact - 0.0690662) < 1e-6
    p = positive_partial(gammas, S)
    assert 0 < p < exact
    # pair terms ~ 3/gamma^2 for s = 2
    assert abs(p + tail_estimate(gammas[-1], 3.0) - exact) < 0.05 * exact


def test_hadamard_partial_sums_stabilise(gammas):
    exact = hadamard_sum_exact(S)
    h100 = hadamard_partial(gammas[:100], S)
    h200 = hadamard_partial(gammas, S)
    assert abs(h200.imag) < 1e-12
    assert 0 < h100.real < h200.real < exact
    assert h200.real - h100.real < 0.1 * exact
    # pair terms ~ 4/gamma^2 for s = 2
    assert abs(h200.real + tail_estimate(gammas[-1], 4.0) - exact) < 0.05 * exact
