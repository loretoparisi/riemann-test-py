"""Numerical sanity checks for the unconditional FinAE proof (docs/track3/finae_proof_plan.md,
lean/RiemannLab/FinAE/Interface.lean): HBound, local Jensen count (J2 / Lemma A(a)), the shape of Lemma B, and the
summability shape of SumLemma.  Implementation: riemann_lab/t3_finae.py.
"""
import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import t3_finae as F


# ------------------------------------------------------------------------------------------------- HBound
@pytest.mark.parametrize("label", list(F.CHARS))
def test_hbound(label):
    r = F.hbound_check(label)
    # the Gamma bound I8 gives |H| <= RHS / sqrt 2; check the Lean statement (ratio <= 1) and the sharper form
    assert r["max_ratio"] <= 1 / math.sqrt(2)
    assert 0 < r["min_ratio"]


def test_hbound_definitions():
    assert abs(F.L(1) - mp.pi / 4) < 1e-14                                   # L(1, chi_-4) = pi/4
    # imprimitive chi_-4 mod 8 has the same L-function (the Euler factor at 2 is 1)
    w = mp.mpc(0.3, 7.1)
    assert abs(F.L(w, "chi_-4") - F.L(w, "chi_-4_mod8")) < 1e-12
    lhs, rhs = F.hbound_pair(0.8, 1.5, "chi_-4")
    s = mp.mpc(0.2, 1.5)
    assert abs(lhs - abs(F.H(s, "chi_-4"))) < 1e-14 * (1 + lhs) and rhs > lhs


# ----------------------------------------------------------------------------------------- zeros / Jensen
def test_hardy_Z_and_first_zero():
    # Lambda(1/2+it) is real: the phase-corrected L is real up to rounding
    t = mp.mpf(13.7)
    theta = t / 2 * mp.log(4 / mp.pi) + mp.im(mp.loggamma(mp.mpc(0.75, t / 2)))
    v = mp.expj(theta) * F.L(mp.mpc(0.5, t))
    assert abs(mp.im(v)) < 1e-12 * (1 + abs(v))
    # first zero of L(s, chi_-4) (PARI lfunzeros: 6.0209489046975966549...)
    assert F.zeros_near(6.0)[0] == pytest.approx(6.0209489046975966549, abs=1e-10)


@pytest.mark.parametrize("t0", F.T0S)
def test_jensen_window(t0):
    r = F.jensen_window(t0)
    # all zeros in the disc |z - c| <= 37/10 are on the critical line (argument principle agrees with the line count)
    assert r["m_line"] == r["m_argument_principle"]
    # Jensen: |L(c)| <= M (37/38)^m with the sampled M (a lower bound for the true max)
    assert r["jensen_lhs_over_rhs"] <= 1
    assert r["m_line"] <= r["jensen_bound_m"] <= r["plan_bound_m"]
    # inputs I1 and I2 of Lemma B
    assert r["M_sampled"] <= r["M_I1"]
    assert r["abs_L_c"] >= r["inv_zeta4"]
    assert r["plan_bound_m"] <= F.B_PLAN * math.log(6 * 4 * (abs(t0) + 8))


# ------------------------------------------------------------------------------------------------ Lemma B
@pytest.fixture(scope="module")
def lemma_b():
    return [F.window_check(t) for t in F.lemma_b_windows()]


def test_lemma_b_constant_modest(lemma_b):
    assert len(lemma_b) == len(F.T0S) + 4
    A = max(r["A_emp"] for r in lemma_b)
    assert A < 1.0
    # windows centred at zeros: probes at distance 1e-4 push log(1/|L|) up, but m log(1/delta) absorbs it
    zero_windows = [r for r in lemma_b if r["n_probes"] > 0]
    assert len(zero_windows) >= 4
    assert all(r["max_log_inv_L"] > 7 for r in zero_windows)


def test_lemma_b_counts(lemma_b):
    for r in lemma_b:
        assert r["m"] <= F.B_PLAN * math.log(abs(r["t0"]) + 8)


# --------------------------------------------------------------------------------------------- summability
@pytest.fixture(scope="module")
def summ():
    return F.summability()


def test_summability_threshold(summ):
    n_star = summ["n_star"]
    assert 4.0e4 < n_star < 4.5e4
    n = np.arange(n_star, n_star + 10 ** 5, dtype=float)
    assert np.all(F.log_b(n) < -n / 8)
    assert F.log_b(n_star - 1) >= -(n_star - 1) / 8
    assert summ["decreasing_beyond_n_peak"]


def test_summability_slope(summ):
    # eventually linear decay at rate pi/4 (the log^2 term only perturbs the slope by O(log n / n))
    assert abs(summ["slope_at_n_max"] + math.pi / 4) < 1e-3
    assert summ["log_tail_sum_bound"] < -5000
    assert 0 < summ["measure_series_sum"] < 20
