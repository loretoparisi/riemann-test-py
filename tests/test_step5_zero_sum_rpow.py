"""Numerical companion of ``lean/RiemannLab/ZeroSumRpow.lean`` (evidence, not proof)."""

import mpmath as mp
import pytest

from riemann_lab.lean_bridge import PROVED
from riemann_lab.step5_zero_sum_rpow import rpow_constant, zero_sum

NAMES = [
    "RiemannLab.sum_order_mul_weight_le_tsum",
    "RiemannLab.LFunction_sum_order_rpow_bdd",
    "RiemannLab.LFunction_sum_order_norm_rpow_bdd",
    "RiemannLab.riemannZeta_sum_order_rpow_bdd",
    "RiemannLab.riemannZeta_sum_order_norm_rpow_bdd",
]


def test_registered():
    for n in NAMES:
        assert n in PROVED


@pytest.fixture(scope="module")
def gammas():
    return [float(mp.zetazero(j).imag) for j in range(1, 201)]


@pytest.mark.parametrize("eps", [0.5, 1.0])
def test_partial_zero_sums_below_lean_constant(gammas, eps):
    c = rpow_constant(eps)
    assert zero_sum(gammas, eps) <= c
    assert zero_sum(gammas, eps, norm=True) <= 5 ** (1 + eps) * c


def test_eps_one_half_sum_is_slowly_convergent(gammas):
    # partial sums increase but the increments decay (N(T) ~ T log T / 2 pi)
    s100 = zero_sum(gammas[:100], 0.5)
    s200 = zero_sum(gammas, 0.5)
    assert 0 < s200 - s100 < s100


def test_rejects_nonpositive_eps():
    with pytest.raises(ValueError):
        rpow_constant(0.0)
