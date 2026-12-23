"""Fast checks of the T3a explicit constant towerConst against the wave 5 data (numerical evidence, not proof)."""
import math

import mpmath as mp
import pytest

from riemann_lab import s34_constants as K
from riemann_lab import s34_explicit as E

Z2 = math.pi ** 2 / 6


@pytest.fixture(scope="module")
def out():
    return E.run()


def test_Cp_S_formula_chi4():
    inv = 1 / float(mp.dirichlet(1, [0, 1, 0, -1]))      # L(1, chi_4) = pi/4
    assert inv == pytest.approx(4 / math.pi, rel=1e-12)
    assert E.Cp_of(inv) == pytest.approx(1.5 * (2 + 4 * (2 * Z2) + 2 * (3 * Z2 + inv)))
    assert E.Cp_of(inv) == pytest.approx(3 + 21 * Z2 + 12 / math.pi)
    assert E.S_of(inv) == pytest.approx(Z2 + 4 / math.pi)
    assert E.load("chi4")["inv_L1_abs"] == pytest.approx(4 / math.pi, rel=1e-9)


def test_tower_const_matches_lean_constant():
    for a, ap, inv, I in [(0.9, 0.8, 4 / math.pi, 0.1), (1.0, 0.95, 2.3, 3.0), (0.8, 0.76, 0.7, 0.02)]:
        assert E.tower_const(a, I, inv) == pytest.approx(K.lean_constant(a, ap, inv, I)["C_lean"], rel=1e-12)


def test_bound_holds_on_data(out):
    assert "zeta" not in out["labels"]
    assert len(out["labels"]) == 11
    for lab, r in out["labels"].items():
        assert len(r["cells"]) == 25, lab                 # 5 alpha x 5 alpha'
        for c in r["cells"]:
            assert 0.75 < c["alpha_p"] < c["alpha"] <= 1.0
            assert c["I"] > 0
            assert c["towerConst"] >= c["C_emp_raw"], (lab, c)


def test_log10_ratio_band(out):
    # recorded 2026-12-23: per label 5.71 (chi5_2) .. 7.90 (chi7_3); lean_targets.md says 5.7-7.9
    assert out["log10_ratio_min"] > 0
    assert out["log10_ratio_min"] == pytest.approx(5.71, abs=0.05)
    assert out["log10_ratio_max"] == pytest.approx(7.90, abs=0.05)
    for r in out["labels"].values():
        assert 5.5 < r["log10_ratio_min"] <= r["log10_ratio_max"] < 8.1


def test_I_uses_grid_T0_when_available():
    rec = E.load("chi4")
    I_of = E.I_lookup(rec)
    assert I_of(0.80) == (rec["cells"]["0.80"]["T_0"], "T_0")
    v, src = I_of(0.775)
    assert src == "fit" and v == pytest.approx(K.counterterm_at(rec["counterterm_fit"], 0.775))
