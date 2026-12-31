"""Numerical companion of ``lean/RiemannLab/ZeroCountRect.lean`` (evidence, not proof)."""

import math

import numpy as np
import pytest

from riemann_lab.step5_zero_count_rect import (
    Z32,
    rect_bound_L,
    rect_bound_zeta,
    weight_constant,
    window_counts,
    zeta_gammas,
)


@pytest.fixture(scope="module")
def zgam():
    return zeta_gammas(120)  # heights up to ~ 260


def test_z32_is_zeta4():
    assert math.isclose(Z32, sum(n ** -4.0 for n in range(1, 200000)), rel_tol=1e-12)


def test_zeta_window_counts_below_bound(zgam):
    top = int(zgam[-1]) - 1
    counts = window_counts(zgam, 8, top)
    for k, c in counts.items():
        assert c <= rect_bound_zeta(k)
    # the true local count is O(log T) with a small constant: at most 3 zeros per unit window here
    assert max(counts.values()) <= 3
    # the Lean bound is loose (about 77.5 log(12 (T + 8)), i.e. 410-630 here) but of order log T
    assert 400 < rect_bound_zeta(8) < rect_bound_zeta(top) < 700


def test_zeta_bound_rejects_low_windows():
    with pytest.raises(ValueError):
        rect_bound_zeta(0.0)


def test_chi4_window_counts_below_bound():
    from riemann_lab import s34_decay as Z

    g = np.asarray(Z.zeros("chi4", 90.0)[0], dtype=float)
    g = g[g > 0]
    assert len(g) > 30
    counts = window_counts(np.concatenate([g, -g]), -90, 89)
    for k, c in counts.items():
        assert c <= rect_bound_L(4, k)
    assert max(counts.values()) <= 3


def test_weight_sums_below_constant(zgam):
    g = np.asarray(zgam)
    s_zeta = float(np.sum(2 / (1 + g[g >= 9] ** 2)))  # both rho and conj(rho)
    C_zeta = weight_constant(11 * Z32)
    C_chi4 = weight_constant(40 * Z32)
    assert 0 < s_zeta < 0.05 < C_zeta
    assert C_zeta < C_chi4
    # truncation K -> 2K changes the constant only slightly (convergent series)
    assert abs(weight_constant(11 * Z32, 400000) - C_zeta) < 1e-2 * C_zeta
