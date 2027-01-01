"""Step 5 (O6) candidate landau_nonneg: Landau's theorem on nonnegative Euler-product series from zeta_{Q(i)}.
See docs/plans/step5-euler-sign/landau_nonneg.md. Verdict: BLIND (every nonnegative member has sigma_c >= 1)."""
import math

import numpy as np
import pytest

from riemann_lab import step5_euler_sign_landau_nonneg as M


def test_grid_search_no_escape():
    r = M.grid_search(N=10**5)
    assert r["n_total"] == 459375
    assert r["n_nonneg"] == 33377
    assert r["n_nonneg_and_detect"] == 27513
    assert r["n_all_three"] == 0                     # no member: nonneg + detects zeros + analytic at s = 1
    assert r["min_a_minus_absb_nonneg"] == 0.0       # a >= |b| on every nonnegative member
    assert r["all_nonneg_ab_nonzero_have_a_pos"]
    assert r["max_d3_over_a_nonneg"] == 0.0          # no (1 - 3^{1-s})^{d}, d > 0, survives: pole at 1 cannot be cancelled


@pytest.mark.parametrize("pars,mn", [((1, -1), 0.0), ((1, 1), 0.0), ((2, -1), 1.0), ((0.5, -0.5), 0.0), ((1, 0, -1, 0), 0.0)])
def test_full_coefficients_nonneg_1e5(pars, mn):
    c = M.full_coeffs(10**5, *pars)
    assert c[1:].min() == pytest.approx(mn, abs=1e-12)


def test_zeta_over_L_mean_is_residue_and_min_zero():
    c = M.full_coeffs(10**5, 1, -1)
    assert c[1:].sum() / 1e5 == pytest.approx(4 / math.pi, abs=2e-3)   # 1.27343 vs 1.27324
    assert c[5] == 0.0 and c[13] == 0.0                                  # => zeta/L - eps*zeta has c(5) < 0


def test_modifier_at_3_kills_nonnegativity():
    assert not M.nonneg_mask(10**5, [1, 1, 1], [-1, -1, -1], 0, 0, 0, [0.5, 2 / 3, 0.7]).any()


def test_real_axis_true_planted_dh_identical_picture():
    res = [M.residue_zeta_over_D(p) for p in [(), ((0.8, 8),), ((0.75, 20),)]]
    assert res == pytest.approx([4 / math.pi, 1.35197203376, 1.28577103846], rel=1e-9)
    assert M.residue_zeta_over_D(dh=True) == pytest.approx(1.0836562304, rel=1e-8)
    mins = [M.real_axis_min(p, n=11) for p in [(), ((0.8, 8),), ((0.75, 20),)]] + [M.real_axis_min(dh=True, n=11)]
    assert all(m > 0.6 for m in mins)                # no real zero of D in [0.52, 0.98]: only real singularity is s = 1


def test_dh_not_multiplicative():
    r = M.dh_report(3000)
    assert r["multiplicativity_defect_6"] == pytest.approx(1 + M.KAPPA ** 2)
    assert r["n_nonpp_nonzero_lambda"] == 906 and r["n_nonpp"] == 2533
    assert 0.45 < r["frac_neg_lambda_pp"] < 0.55


def test_dh_family_same_obstruction():
    r = M.dh_family_nonneg(N=600)
    assert r["n_nonneg"] == 100 and r["n_nonneg_b_nonzero"] == 87
    assert r["all_nonneg_nonzero_have_a_ge_absb"] and r["all_nonneg_nonzero_have_a_pos"]
    assert not r["zeta_over_f_nonneg"]
    m = M.dh_zeta_power_over_f_min((1.0, 1.5, 2.0), N=3000)
    assert m[0] < -20 and m[1] < -11 and m[2] == pytest.approx(1.0)   # zeta^2/f_DH >= 0 up to 3000 despite off-line zero
