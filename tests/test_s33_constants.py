"""Fast tests for S3.3 sub-problem 4 (riemann_lab.s33_constants): the model of the explicit zeta constant chain accepts
the original Lean constants (c = 1e-10, before S3.3 step 4) and the present ones (c = 5e-5), and the optimised constants are feasible and at least the reported values."""

import math
from dataclasses import replace
from fractions import Fraction

import pytest

from riemann_lab import s33_constants as S


def test_lean_constants_feasible():
    # zzfrx_main: T = 4000, kappa = 1/2 (hW: ... <= T^2 ell / 2), c = 1e-10 <= 1/(8 T^2)
    assert S.levelA_feasible(4000.0, 0.5, S.C_LEAN)
    assert S.levelA_feasible(4000.0, 0.5, S.C_LEAN, crude=True)
    assert S.levelA_feasible(4000.0, 0.5, 1 / (8 * 4000.0 ** 2), crude=True)
    assert not S.levelA_feasible(4000.0, 0.5, 1e-8)                # beyond (1-k)/((3+k)T^2) = 8.9e-9
    assert S.landau_K_center(0.25, 0.125) == pytest.approx(48.0)   # Lean's radii give K = 48


def test_current_lean_constants_feasible():
    # cZetaZFR = 5e-5 with D = 2700, kappa = 12/25 and the centre-only Landau constant 32/7
    lean = replace(S.LEAN, K=32 / 7)
    assert S.levelB_feasible(2700, 0.48, 3, 5e-5, lean)
    assert not S.levelB_feasible(2700, 0.48, 3, 5e-4, lean)


def test_lean_downstream_reproduced():
    L = S.inv_chain(S.C_LEAN)                                       # nu = 1/4, eps = 1/16, beta0 = 1
    assert L["B"] == pytest.approx(2129.0)                          # zinv: 16 ell + 1 + E <= 2129 ell
    assert L["KL"] == pytest.approx((4 + 1 / (4 * S.C_LEAN)) * 2129, rel=1e-12)   # zinvK
    assert L["logCZ"] <= 1700 / S.C_LEAN                            # CZetaInv = exp(1700/c)
    assert L["logKH"] <= 2000 / S.C_LEAN                            # KHzeta = exp(2000/c)
    assert L["cM"] >= S.C_LEAN / 100                                # cMzeta = c/100


def test_levelA_optimum():
    a = S.optimize_levelA()
    assert S.levelA_feasible(a["T"] * (1 + 1e-9), a["kappa"], a["c"] * (1 - 1e-8))
    assert a["c"] >= 1.09e-8
    assert not S.levelA_feasible(a["T"] * 0.999, a["kappa"], a["c"] * 0.5)      # T is minimal
    assert S.levelA_feasible(3300.0, 0.6, 1e-8, crude=True)                     # Lean-ready numerals


def test_levelB_optimum_and_lean_ready():
    b = S.optimize_levelB()
    assert S.levelB_feasible(b["D"] * (1 + 1e-9), b["kappa"], b["eta"], b["c"] * (1 - 1e-9))
    assert b["c"] >= 4.84e-6
    assert abs(b["history"][-1] - b["history"][-2]) <= 1e-9 * b["history"][-1]  # converged
    assert not S.levelB_feasible(b["D"] * 0.999, b["kappa"], b["eta"], 1e-12)   # D is minimal
    for dk in (-0.02, 0.02):                                                     # local optimum in kappa
        assert S._cB(b["kappa"] + dk, b["eta"], S.LEAN) < b["c"]
    bx = S.optimize_levelB(exact=True)
    assert bx["c"] >= b["c"] * (1 - 1e-9)                                        # linearisation costs nothing
    r = S.lean_ready_B(b)
    assert r["ok"] and r["c"] >= 4.8e-6 and r["D"] == 30864 and r["kappa"] == Fraction(12, 25)
    q = S.lean_crude_B(Fraction(12, 25))
    assert q["ok"] and q["c"] >= 4e-6 and q["D"] <= 34100


def test_sharpened_landau_and_weights():
    k = replace(S.LEAN, K=32 / 7)
    assert S.landau_K_center(0.0, 1 / 16) == pytest.approx(32 / 7)
    r = S.lean_ready_B(S.optimize_levelB(k, tol=1e-6), k)
    assert r["ok"] and r["c"] >= 6e-5
    assert S.min_a0_lp(4.0, 1.0) == pytest.approx(3.0, abs=1e-6)                # 3 + 4 cos + cos 2 >= 0 sharp
    assert S.min_a0_lp(4.0, 1.3) == pytest.approx(1.3 + 2 / 1.3, abs=1e-5)


def test_downstream_optimised():
    o = S.optimize_inv(4.8e-6, 0.25)
    assert o["ok"] and o["logCZ"] < 17 and o["logCM"] < 30
    q = S.inv_chain(4.8e-6, 0.25, 6e-5, 1e-6, lean_form=False)
    assert q["logCZ"] < 16.0 and q["cM"] == pytest.approx(4.8e-6 / 48)
