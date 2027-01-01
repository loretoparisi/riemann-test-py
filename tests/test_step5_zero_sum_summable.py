"""Numerical companion of ``lean/RiemannLab/ZeroSumSummable.lean`` (evidence, not proof)."""

import mpmath as mp
import pytest

from riemann_lab.lean_bridge import PROVED
from riemann_lab.step5_zero_sum_summable import (
    HADAMARD_SUM,
    hadamard_partial,
    hadamard_tail_estimate,
    lean_constant_sq,
)

NAMES = [
    "RiemannLab.summable_subtype_of_finset_bdd",
    "RiemannLab.LFunction_summable_order_rpow",
    "RiemannLab.LFunction_summable_order_norm_rpow",
    "RiemannLab.LFunction_summable_order_div_norm_sq",
    "RiemannLab.LFunction_summable_zeros_norm_rpow",
    "RiemannLab.LFunction_summable_zeros_div_norm_sq",
    "RiemannLab.riemannZeta_summable_order_rpow",
    "RiemannLab.riemannZeta_summable_order_norm_rpow",
    "RiemannLab.riemannZeta_summable_order_div_norm_sq",
]


def test_registered():
    for n in NAMES:
        assert n in PROVED


@pytest.fixture(scope="module")
def gammas():
    return [float(mp.zetazero(j).imag) for j in range(1, 201)]


def test_hadamard_constant():
    val = 2 + mp.euler - mp.log(4 * mp.pi)
    assert abs(float(val) - HADAMARD_SUM) < 1e-15
    assert abs(HADAMARD_SUM - 0.0461914179322) < 1e-12


def test_partial_sums_approach_hadamard_constant(gammas):
    s = hadamard_partial(gammas)
    assert s < HADAMARD_SUM
    tail = hadamard_tail_estimate(gammas[-1])
    # partial sum plus the Riemann-von Mangoldt tail estimate matches 0.04619 to within 5%
    assert abs(s + tail - HADAMARD_SUM) < 0.05 * HADAMARD_SUM


def test_partial_sums_below_lean_constant(gammas):
    assert hadamard_partial(gammas) <= lean_constant_sq()
