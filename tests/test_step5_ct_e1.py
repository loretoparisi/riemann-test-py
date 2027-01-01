"""Fast checks for E1 (Davenport-Heilbronn analytic-data barrier) of the Step 5 counterterm study.

Numerical evidence / obstruction only (not progress on GRH); see docs/plans/step5-counterterm/e1_davenport_heilbronn.md.
Re-derives the key numbers at lower precision and compares them with e1_results.json.
"""
import importlib.util
import json
from pathlib import Path

import mpmath as mp
import pytest

D = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"
spec = importlib.util.spec_from_file_location("e1_davenport_heilbronn", D / "e1_davenport_heilbronn.py")
E1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E1)
RES = json.loads((D / "e1_results.json").read_text())


def test_functional_equation_is_odd_type():
    with mp.workdps(30):
        s = mp.mpc("0.3", "5")
        lam = lambda z: (5 / mp.pi) ** ((z + 1) / 2) * mp.gamma((z + 1) / 2) * E1.f_mp(z)
        assert abs(lam(s) / lam(1 - s) - 1) < 1e-25
        assert E1.f_mp(1) > 0.9                              # normalisation 1/f(1) is fine


def test_lowest_offline_zero():
    with mp.workdps(40):
        rho = mp.findroot(E1.f_mp, mp.mpc(*E1.GUESS))
        assert abs(E1.f_mp(rho)) < 1e-35
        assert abs(mp.re(rho) - mp.mpf(RES["zero1"]["beta"])) < 1e-35
        assert abs(mp.im(rho) - mp.mpf(RES["zero1"]["gamma"])) < 1e-35
        assert 0.5 < mp.re(rho) < 1
        # pole amplitude A = |Gamma(s0)|^2 / (4 |f'(rho)|^2)
        A = abs(mp.gamma((1 - rho) / 2)) ** 2 / (4 * abs(mp.diff(E1.f_mp, rho)) ** 2)
        assert float(A) == pytest.approx(float(RES["A_pole_amplitude"]), rel=1e-10)


def test_argument_principle_counts():
    counts = {b["t0"]: b["count"] for b in RES["argument_principle_0.501<Re<1.05"]}
    assert all(counts[t] == 0 for t in range(0, 80, 10))
    assert counts[80] == 1 and counts[110] == 1
    n, _, jump = E1.winding(0.505, 1.05, 80, 90, 1e-3)    # quick recomputation
    assert n == 1 and jump < 1.0


def test_wide_pick_violation():
    w = RES["pick_tests_f"]["wide"]
    A = float(RES["A_pole_amplitude"])
    inv1 = complex(1 / E1.f_mp(1))
    Ca, Cb = E1.Q(float(w["a"]), E1.f_d, inv1), E1.Q(float(w["b"]), E1.f_d, inv1)
    Cm = E1.Q(float(w["m"]), E1.f_d, inv1) + A / float(w["m_minus_astar"])   # Lorentzian pole part
    assert Ca == pytest.approx(float(w["C_a"]), rel=1e-9)
    assert Cm == pytest.approx(float(w["C_m"]), rel=1e-6)
    assert Cm ** 2 > 3.5 * Ca * Cb and w["violation"]
    assert RES["pick_tests_f"]["tight"]["violation"]


def test_controls_pass():
    assert not RES["pick_tests_f"]["one_sided_control"]["violation"]
    assert not RES["pick_tests_f"]["straddle_but_midpoint_far_control"]["violation"]
    assert RES["control_true_L_chi5_wide"]["pair_defect"] > 0
    for v in RES["spike_validation"]:
        assert abs(v["W_over_lorentzian_minus_1"]) < 1e-4
