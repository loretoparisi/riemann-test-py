"""Fast tests for S3.3 sub-problem 1, Majorana tower tails (riemann_lab.s33_tower). Numerical evidence, not proof.

Facts asserted (converged in results/s33_tower_report.txt at larger nmax, K):
  * the tower coefficients of f_chi are reproduced by the singular expansion of the generating function
    (alternating residue part at r = -1 + non-alternating small-x part at r = 1) to ~1e-10 relative;
  * GRH data: tail T_n ~ n^-(2alpha - 3/2) with amplitude 2^(3/2-2alpha) sum|d_rho|^2/(2alpha - 3/2);
  * planted off-line zero beta0: dyadic blocks grow like n^(1 + beta0 - 2alpha), Theta_hat -> beta0 at every alpha.
"""
import math

import numpy as np
import pytest

from riemann_lab import s33_tower as S


@pytest.fixture(scope="module")
def chi4_tower():
    a = 0.9
    return a, S.tower("chi4", a, 4096, 2 ** 15)


def test_singular_expansion_reproduces_tower(chi4_tower):
    a, c = chi4_tower
    d = S.decomposition("chi4", a, c)
    sel = d["m"] >= 512
    assert np.max(np.abs(d["res"][sel])) / np.max(np.abs(c[512:])) < 1e-8
    # the nontrivial zeros carry the tower at large m, the small-x part is ~1e-3 of it
    assert np.max(np.abs(d["nonalt"][sel])) < 1e-2 * np.max(np.abs(d["zero"][sel]))


def test_nonalternating_part_vanishes_at_alpha_one():
    m = np.arange(16, 200)
    assert np.max(np.abs(S.pred_nonalt(S.small_x_coeffs("chi4"), 1.0, m))) == 0.0


def test_sampling_rule_leading_term(chi4_tower):
    # c_m ~ (-1)^m 2^(1-alpha) m^(1/2-alpha) f_oo(2m), f_oo = sum d x^-s over all residue terms
    a, c = chi4_tower
    terms = S.full_alt_terms("chi4")
    m = np.arange(3000, 4096)
    f = sum(d * np.exp(-s * np.log(2.0 * m)) for s, d in terms)
    pred = (-1.0) ** m * 2 ** (1 - a) * m ** (0.5 - a) * f
    rel = np.sqrt(np.sum(np.abs(c[3000:4096] - pred) ** 2) / np.sum(np.abs(c[3000:4096]) ** 2))
    assert rel < 2e-2


@pytest.mark.parametrize("a", [0.85, 1.0])
def test_grh_tail_exponent_and_amplitude(a):
    nt, _ = S.residue_terms("chi4")
    ns = sorted({int(round(2 ** t)) for t in np.linspace(9, 16, 60)})
    T = S.alt_tails(nt, a, ns, Mbig=2 ** 17)
    g, rms = S.gamma_fit(T, ns, S.ripple_freqs("chi4"))
    assert abs(g - (2 * a - 1.5)) < 2e-3
    amp = T * np.array(ns, float) ** (2 * a - 1.5) / S.diag_amplitude(nt, a)
    assert 0.85 < amp.min() and amp.max() < 1.15


@pytest.mark.parametrize("b0,a", [(0.7, 0.9), (0.8, 0.8)])
def test_planted_growth_and_theta(b0, a):
    nmax = 4096
    c = S.planted_tower(b0, a, nmax, 2 ** 15)
    ns = [256, 512, 1024, 2048]
    B = S.blocks(np.abs(c) ** 2, ns)
    delta = float(np.polyfit(np.log(ns), np.log(B), 1)[0])
    assert abs(delta - (1 + b0 - 2 * a)) < 3e-3
    W = S.smoothed(np.abs(c) ** 2, [64, 128])
    assert abs(S.theta_smooth(W, [64, 128], a)[0] - b0) < 0.025      # O(1/n) bias: 0.008 at n = 128 -> 0.002 at 512


def test_criterion_separates_grh_from_planted(chi4_tower):
    a, c = chi4_tower
    cc = S.cleaned("chi4", a, c)
    th_grh = S.theta_smooth(S.smoothed(np.abs(cc) ** 2, [64, 128]), [64, 128], a)[0]
    th_pl = S.theta_smooth(S.smoothed(np.abs(S.planted_tower(0.8, a, 4096, 2 ** 15)) ** 2, [64, 128]), [64, 128], a)[0]
    assert 0.4 < th_grh < 0.6
    assert abs(th_pl - 0.8) < 0.025
