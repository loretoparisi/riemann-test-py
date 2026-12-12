"""Fast tests for the Step 1 converse on a planted off-line zero (riemann_lab.converse).

D(w) = L(w, chi_-4)(1 - 2^beta0 2^-w), beta0 = 0.8: M_D = sum_k r^k M_chi(x/4^k) ~ c x^(-(1-beta0)/2).
"""

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import converse as V, majorana_reg as R
from riemann_lab.hlr_checks import zero_table


@pytest.fixture(scope="module")
def setup():
    chi, zp, zn = zero_table(40.0, (4,))["chi4"]
    return chi, V.MD(chi, zp, zn)


def test_planted_weights_are_the_dirichlet_coefficients_of_1_over_D():
    # sum a_m m^-3 over m <= N against 1/D(3), the tail being O(N^-2)
    w = V.planted_weights(20000)
    m = np.arange(len(w), dtype=float)
    s = float(np.sum(w[1:] / m[1:] ** 2))
    chi = V.chi4()
    assert abs(s - float(mp.re(V.inv_D(chi, mp.mpf(0.8), mp.mpf(3))))) < 1e-8
    # a_2n/(2n) = r a_n/n
    assert abs(w[6] - V.ratio() * w[3]) < 1e-15 and abs(w[12] - V.ratio() ** 2 * w[3]) < 1e-15


def test_composition_matches_direct_dirichlet_sum(setup):
    chi, F = setup
    ds = V.DirichletSum(30000, K=5000)
    for x in (0.5, 5.0, 29.9, 30.1, 50.0, 500.0):
        assert abs(F(x)[0] - ds(x)) < 1e-11, x
    assert abs(F(np.array([1e-12]))[0] - V.C0(chi)) < 1e-10


def test_leading_coefficient_sign_and_value(setup):
    chi, F = setup
    c = V.lead_coeff(chi)
    assert c > 0
    assert abs(c - 9.22872) < 5e-5
    assert abs(V.lead_coeff_residue(chi) - c) / c < 1e-9
    x = 1e7
    assert abs(F(x)[0] - 1.841207) < 2e-6
    assert abs(F(x)[0] / (c * x ** -0.1) - 1) < 1e-3


def test_slope_above_threshold(setup):
    _, F = setup
    for a in (0.9, 0.95):
        assert abs(V.log_slope(F, a, 1e6, 1e8) - (1 + 0.8 - 2 * a)) < 1e-3


def test_tower_tracks_x_side_norm(setup):
    chi, F = setup
    a = 0.8
    c = V.tower_coeffs(chi, a, 800, 2 ** 13)
    S = R.partial_norms(c, [100, 200, 400])
    Nx = V.norm_grid(F, a, [200.0, 400.0, 800.0], C=V.C0(chi))
    assert abs(S[2] / Nx[2] - 1) < 5e-4
    assert abs((S[2] - S[1]) / (S[1] - S[0]) - 2 ** 0.2) < 3e-3
