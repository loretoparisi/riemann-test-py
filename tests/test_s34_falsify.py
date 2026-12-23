"""Fast checks for riemann_lab.s34_falsify (S3.4 wave 3; numerical evidence, not proof)."""
import math

import numpy as np
import pytest

from riemann_lab import majorana_reg as R, s33_tower as S, s34_decay as D, s34_falsify as F

NMAX, K = 2 ** 12, 2 ** 15


def test_planted_hp_tower_matches_converse_at_small_K():
    """At K = 2^15 the 40-digit tails of `converse` are still adequate: the high-precision version agrees."""
    rho, r = R.circle(K)
    H = F.PlantedHoloHP(F.V.chi4(), 0.8)
    p = (1 + r) / (1 - r)
    G_ = (1 - r) ** (-1.8) * (R.laplace_M(H, p) - F.V.C0(F.V.chi4(), 0.8) / (p + 1))
    c = R.coeffs_from_values(G_, rho, NMAX, 0.9)
    c0 = S.planted_tower(0.8, 0.9, NMAX, K)
    assert np.max(np.abs(c - c0)) / np.max(np.abs(c0)) < 1e-9


def test_model_terms_k_reduces_to_majorana_reg_for_k1():
    a = F.model_terms_k("chi4", 0.7, 1)
    b = R.model_terms(0.7, D.zeros("chi4")[0][0], chi=D.character("chi4"))
    assert max(abs(x[1] - y[1]) for x, y in zip(a, b)) < 1e-12 * max(abs(y[1]) for y in b)


def test_amplitude_of_high_zero_is_exponentially_small():
    """|d_rho| ~ e^(-pi gamma/4): the 10th zero of chi4 carries ~1e-8 of the first one's residue."""
    d1 = abs(F.model_terms_k("chi4", 0.7, 1)[0][1])
    d10 = abs(F.model_terms_k("chi4", 0.7, 10)[0][1])
    g1, g10 = F.gamma_k("chi4", 1), F.gamma_k("chi4", 10)
    ratio = math.log(d10 / d1) / (-(math.pi / 4) * (g10 - g1))
    assert 0.8 < ratio < 1.2


def test_lead_closed_form_matches_planted_tower():
    """Leading-order W_n of the cleaned planted tower (beta0 = 0.7) agrees with the FFT tower at n ~ 2^7."""
    b, a = 0.7, 0.9
    c = S.planted_tower(b, a, NMAX, K)
    cc = F.planted_cleaned(b, a, c)
    ns = np.array([96, 128])
    W = S.smoothed(np.abs(cc) ** 2, ns)
    lw = F.lead_logW(list(F.planted_terms(b)), a, np.log(ns))
    assert np.max(np.abs(np.log(W) - lw)) < 0.03


def test_lead_theta_tends_to_beta_and_grh_to_half():
    a = 0.9
    l2 = np.array([40.0, 400.0])
    th = F.lead_stats(list(F.planted_terms(0.6)), a, l2)["theta"]
    assert abs(th[-1] - 0.6) < 1e-3
    on = D.residue_terms("chi4")[0]
    th0 = F.lead_stats(on, a, np.arange(10, 60, 0.125))["theta"]
    assert np.max(np.abs(th0 - 0.5)) < 0.1 and abs(np.mean(th0) - 0.5) < 0.01


def test_detection_helper_and_far_tail():
    assert F.first_sustained(np.arange(5), np.array([True, False, True, True, True])) == 2
    assert F.first_sustained(np.arange(3), np.array([True, True, False])) is None
    terms = list(F.planted_terms(0.8))
    assert math.isinf(F.far_tail(terms, 0.9, 1000))           # alpha = alpha*: T_n infinite
    assert math.isfinite(F.far_tail(terms, 0.95, 1000))


def test_certificate_scan_log_convex_and_violated():
    grid = F.CT_GRID
    x = np.array(grid)
    conv = np.exp(1 / (x - 0.7))                                # log-convex
    assert F.certificate_scan(conv, grid)["n_violations"] == 0
    pole = 1 / np.abs(x - 0.8501)                                # pole inside the grid
    r = F.certificate_scan(pole, grid, 0.8501)
    assert r["straddling_violations"] > 0 and r["same_side_violations"] == 0
    assert F.pick_stats(conv, grid)["window2_min_eig"] >= -1e-12


def test_fast_counterterm_true_vs_moved_certificate():
    """Vectorised counterterm: 3 nodes straddling alpha* = 0.85 violate the 2-node inequality for the moved model,
    the same nodes do not for true chi4."""
    a, b = 0.835, 0.855
    for name, expect in (("chi4", False), ("moved0.7", True)):
        m = F.fast_model(name)
        Ca, Cb, Cm = (F.counterterm_fast(m, x) for x in (a, b, (a + b) / 2))
        assert (Ca * Cb < Cm ** 2) == expect
