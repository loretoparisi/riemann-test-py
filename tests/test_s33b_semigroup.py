"""Fast tests for S3.3b Stream B steps 1-2 (riemann_lab.s33b_semigroup). Numerical evidence, not proof.

Facts asserted (converged at larger nmax, K in results/s33b_semigroup_report.txt):
  * L_alpha psi_n = n psi_n and the Hille-Hardy kernel identity;
  * Abel summation identity, monotonicity and the sharp-cutoff bounds of Theorem 1.2 on a real tower;
  * Abelian asymptotics A(t) = C Gamma(delta)(2t)^-delta + K_0 + o(1) on an exact power-law sequence;
  * the plan's '5.2x CV' is reproduced only on a log-spaced t grid (grid artifact);
  * detection horizon: off-line/background power ratio follows (2n)^(beta - 1/2) |d_beta|^2 / sum'|d_rho|^2.
"""
import math

import numpy as np
import pytest
from scipy.special import gamma as G, zeta

from riemann_lab import majorana_reg as R, s33_tower as S, s33b_semigroup as B


@pytest.mark.parametrize("a,n,x", [("0.76", 0, "0.5"), ("0.8", 3, "1.7"), ("0.9", 10, "6.0"), ("1.0", 5, "0.3")])
def test_generator_eigenfunctions(a, n, x):
    assert B.generator_residual(a, n, x, dps=30) < 1e-20
    assert B.sturm_liouville_residual(a, n, x, dps=30) < 1e-20


def test_hille_hardy_kernel():
    s, k = B.hille_hardy("0.8", "0.5", "0.7", "1.3", nterms=200)
    assert abs(s / k - 1) < 1e-12


@pytest.fixture(scope="module")
def tower08():
    return np.abs(S.tower("chi4", 0.8, 2048, 2 ** 14)) ** 2


def test_abel_identity_monotone_and_bounds(tower08):
    c2 = tower08
    ts = np.geomspace(5e-3, 1.0, 15)
    A = B.abel_norm(c2, ts)
    assert np.all(np.diff(A) < 0)
    Sn = np.cumsum(c2)
    T = Sn[-1] - np.concatenate([[0.0], Sn[:-1]])
    for t, a in zip(ts, A):
        assert abs(B.abel_by_parts(c2, t) / a - 1) < 1e-12
        for N in (1, 3, 10, 100, 1000):
            assert math.exp(-2 * (N - 1) * t) * Sn[N - 1] <= a * (1 + 1e-13)
            assert a <= (Sn[N - 1] + math.exp(-2 * N * t) * T[N]) * (1 + 1e-13)
        assert a <= Sn[-1]


def test_rayleigh_is_log_derivative(tower08):
    c2, t, h = tower08, 0.02, 1e-6
    dlog = (math.log(B.abel_norm(c2, [t + h])[0]) - math.log(B.abel_norm(c2, [t - h])[0])) / (2 * h)
    assert abs(B.rayleigh_abel(c2, t) + dlog / 2) < 1e-6 * B.rayleigh_abel(c2, t)


@pytest.mark.parametrize("delta", [0.2, 0.5])
def test_abelian_power_law(delta):
    n = np.arange(2 ** 20, dtype=float)
    c2 = np.zeros_like(n)
    c2[1:] = n[1:] ** (delta - 1)
    for t in (1e-3, 1e-4):
        A = B.abel_norm(c2, [t])[0]
        # A(t) = Gamma(delta)(2t)^-delta + zeta(1 - delta) + O(t)
        assert abs(A - G(delta) * (2 * t) ** (-delta) - zeta(1 - delta)) < 50 * t
    # D_k(t) ~ Gamma(k + delta)(2t)^-(k + delta): Theta estimator exact up to O(t)
    th = B.theta_abel(c2, [256, 512], 0.75, 3)          # |c|^2 ~ n^(Theta - 2alpha): Theta = 2alpha - 1 + delta
    assert abs(th[0] - (0.5 + delta)) < 1e-3


def test_cv_claim_is_grid_artifact():
    r = B.section_cv([])
    assert abs(r[512]["cv_s"] / r[512]["cv_log"] - 5.2) < 0.05       # the plan's 5.2x
    assert r[512]["cv_lin"] > r[512]["cv_s"]                         # same data, linear grid: 'worse'
    assert r[16384]["rip_S"] > 5 * r[16384]["rip_A"]                 # but Abel is genuinely smoother


def test_planted_theta_abel_k3():
    c2 = np.abs(S.planted_tower(0.8, 0.8, 4096, 2 ** 15)) ** 2
    th = B.theta_abel(c2, [64, 128], 0.8, 3)[0]
    assert abs(th - 0.8) < 0.015


def test_horizon_first_zero_and_ratio_law():
    h = B.horizon("chi4", 1, 0.8)
    assert 100 < h["n_star"] < 300 and abs(h["d_beta"] - 3.3e-3) < 2e-4
    h2 = B.horizon("chi4", 2, 0.8)
    assert h2["n_star"] > 1e8
    # cleaned ratio law on the expansion at alpha 0.9, n = 2048 (window mass ratio)
    nt, _ = S.residue_terms("chi4")
    rem, off, _ = B.offline_terms("chi4", 2, 0.8)
    bgt = [t for t in nt if abs(abs(t[0].imag) - abs(rem[0][0].imag)) > 1e-6]
    M = 2 ** 16
    o2, b2 = np.zeros(M), np.zeros(M)
    o2[16:] = S.alt_c2(list(off), 0.9, M)
    b2[16:] = S.alt_c2(bgt, 0.9, M)
    meas = S.smoothed(o2, [2048])[0] / S.smoothed(b2, [2048])[0]
    pred = (2 * 2048) ** 0.3 * h2["d_beta"] ** 2 / h2["on"] ** 2
    assert 0.5 < meas / pred < 2.0
