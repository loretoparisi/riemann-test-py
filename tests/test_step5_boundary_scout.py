"""Step 5 boundary scout: qualitative facts observed in boundary_scout_results.json (uncertified floats), plus one live
recomputation. See docs/plans/step5-multinode-pick/boundary_scout.py."""
from __future__ import annotations

import importlib.util
import json
import math
from pathlib import Path

import numpy as np
import pytest

DIR = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-multinode-pick"
RES = json.loads((DIR / "boundary_scout_results.json").read_text())
M = RES["models"]
ALL = ("T", "P", "D")


@pytest.mark.parametrize("name", ALL)
def test_left_end_blows_up_like_S_over_delta(name):
    left, ext = M[name]["left"], M[name]["left_extended"]
    S = left["predicted_limit_sum_residues"]
    assert S > 0
    C = left["C"] + ext["C"]
    assert all(c > 0 for c in C)
    # C(3/4 + delta) increases as delta decreases, and C - S/delta converges (finite regular part at 3/4)
    dl = ext["delta"]
    assert all(np.diff([ext["C"][i] for i in range(len(dl))]) > 0)
    reg = ext["C_minus_S_over_delta"]
    assert abs(reg[-1] - reg[-2]) < 1e-3 * abs(reg[-1])
    assert abs(ext["richardson_S_from_last_two"] / S - 1) < 0.02
    # at the requested coarse deltas delta*C has NOT yet stabilised: it is dominated by delta * C_reg(3/4)
    dc = left["delta_C"]
    assert dc[0] > dc[-1] > S


@pytest.mark.parametrize("name", ALL)
def test_right_end_finite_and_continuous(name):
    r = M[name]["right"]
    assert 0 < r["C1"] < math.inf and r["err1"] < 1e-8 * r["C1"]
    diffs = r["C_minus_C1"] + r["C_minus_C1_ext"]
    assert all(d > 0 for d in diffs)                     # C decreases to C(1) from the left
    assert all(np.diff(diffs) < 0)
    assert abs(r["C_minus_C1_ext"][-1]) < 1e-3 * r["C1"]
    # approximately linear approach: (C(1-delta) - C(1))/delta roughly constant
    q = [d / dl for d, dl in zip(r["C_minus_C1"], r["delta"])]
    assert max(q) / min(q) < 1.2


def test_planted_pole_amplitude():
    p = M["P"]["pole"]
    A = p["A_residue_amplitude"]
    assert A > 0
    for side in ("left", "right"):
        rows = p["sides"][side]
        ratios = [x["dist_C_over_A"] for x in rows]
        assert all(np.diff(ratios) < 0) and ratios[-1] > 1      # dist*C = A + dist*C_reg: decreasing to A
        ext = p["sides_extended"][side]
        assert abs(ext[-1]["dist_C_over_A"] - 1) < 1e-3
        reg = [x["C_minus_A_over_dist"] for x in ext]
        assert abs(reg[-1] - reg[-2]) < 1e-2 * abs(reg[-1])


def test_dh_pole_invisible_in_total_visible_in_mp_window():
    p = M["D"]["pole"]
    A = p["A_residue_amplitude"]
    assert 1e-61 < A < 1e-59
    for side in ("left", "right"):
        rows = p["sides"][side]
        for x in rows:
            assert x["dist_C_over_A"] > 1e50                     # total C is all regular part at these scales
        # the mpmath window integral around y0 = -g/2 sees the A/dist pole: dist * pole_part / A -> 1 (O(dist) error)
        err = [abs(x["dist_pole_part_over_A"] - 1) for x in rows]
        assert all(np.diff(err) < 0) and err[-1] < 0.15


@pytest.mark.parametrize("name", ALL)
def test_one_sided_log_convexity(name):
    for key, v in M[name]["convexity"].items():
        assert v["n_negative_beyond_err"] == 0, key
        assert v["min_second_diff_logC"] > -v["err_at_min"], key


def test_planted_straddle_violation_and_dh_double_blind():
    st = M["P"]["straddle"]
    assert st["a"] < 0.9 < st["b"] and st["violation"] and st["C_m"] ** 2 > st["C_a"] * st["C_b"]
    assert not M["D"]["straddle"]["violation"]
    assert not M["D"]["straddle_double_at_alpha0"]["violation"]


def test_live_C1_true_low_precision():
    spec = importlib.util.spec_from_file_location("boundary_scout", DIR / "boundary_scout.py")
    B = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(B)
    T = B.Model("T", B.L4, 4 / math.pi, [], 20.0, [])
    c = B.C(T, 1.0, n_gl=16, width=0.5)
    assert abs(c / M["T"]["right"]["C1"] - 1) < 1e-8
