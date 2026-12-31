"""Numerical companion of ``lean/RiemannLab/EdgeBoxCount.lean`` (evidence, not proof)."""

import math

import mpmath as mp
import pytest

from riemann_lab.step5_edge_box import edge_box_bound, natural_r, zeta_logderiv_centre
from riemann_lab.step5_zero_count_rect import rect_bound_zeta


def test_bound_is_O1_at_natural_r():
    vals = [edge_box_bound(1, T, natural_r(T)) for T in (1e2, 1e6, 1e12, 1e100)]
    assert all(50 < v < 130 for v in vals)
    # the unit-window bound grows like 77 log T
    assert rect_bound_zeta(1e100) > 100 * vals[-1]


def test_bound_rejects_bad_parameters():
    with pytest.raises(ValueError):
        edge_box_bound(1, 10.0, 0.1)
    with pytest.raises(ValueError):
        edge_box_bound(1, 0.1, 0.01)


@pytest.mark.parametrize("T", [14.0, 21.0, 50.0, 100.0])
@pytest.mark.parametrize("r", [1 / 18, 0.02])
def test_centre_logderiv_below_lean_bound(T, r):
    assert zeta_logderiv_centre(T, r) <= 1 / r + 1


def test_known_zeros_not_in_edge_boxes():
    # the first 50 zeros are on Re = 1/2 < 1 - 1/18; the boxes are empty, consistent with the bound
    for j in range(1, 51):
        rho = mp.zetazero(j)
        assert float(rho.real) < 1 - 1 / 18
        assert edge_box_bound(1, float(rho.imag), 1 / 18) >= 0
