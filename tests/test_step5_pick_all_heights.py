"""Numerical companion of ``lean/RiemannLab/Chi4PickTruncAllHeights.lean`` (evidence, not proof)."""

import math

import numpy as np
import pytest

from riemann_lab.step5_pick_all_heights import (
    edge_inv_max,
    node_window,
    pick_check,
    zfr_threshold,
)


def test_threshold_above_quarter():
    # explicit_threshold_gt_quarter: 1/4 < 1 - 1/(40000 log(T+3)) for T >= 0
    for T in [0.0, 0.5, 1.0, 10.0, 1e3, 1e8]:
        assert zfr_threshold(T) > 0.25
        assert zfr_threshold(T) < 1.0


def test_node_window_matches_threshold():
    # 2a - 1 > zfr_threshold(2Y)  <=>  a > 1 - node_window(Y)
    for Y in [0.25, 1.0, 10.0, 76.5, 1e4]:
        w = node_window(Y)
        assert math.isclose(1 - 2 * w, zfr_threshold(2 * Y), rel_tol=0, abs_tol=1e-15)
        assert 0 < w < 1e-5


def test_window_shrinks():
    ws = [node_window(Y) for Y in [1, 10, 100, 1000, 1e6]]
    assert all(x > y for x, y in zip(ws, ws[1:]))


@pytest.mark.parametrize("tau", [10.0, 50.0, 200.0])
def test_edge_conjugate_symmetry(tau):
    up, lo = edge_inv_max(tau)
    assert math.isfinite(up) and up > 0
    assert math.isclose(up, lo, rel_tol=1e-9)


@pytest.mark.parametrize("Y", [4.0, 8.0])
def test_pick_inside_window(Y):
    r = pick_check(Y)
    # all nodes in the Lean window and in (3/4, 1)
    for a in r["nodes"]:
        assert 1 - r["w"] < a < 1 and a > 0.75
        assert 2 * a - 1 > 1 - 1 / (40000 * math.log(2 * Y + 3))
    assert all(d > 0 for d in r["diag"])
    # the Lean inequality, eigenvalue form: lambda_min >= - edge bound (with sampled M)
    assert r["lambda_min"] >= -r["edge_bound"] - 1e-12
