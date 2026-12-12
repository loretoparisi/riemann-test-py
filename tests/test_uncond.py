"""Fast tests for the Step 2 U1 numerics (riemann_lab.uncond): M -> 0, the alpha > 1 tail, the divergence at 0 for
alpha >= 1, and the planted-zero rate."""

import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import converse as V, hlr, uncond as U
from riemann_lab.hlr_checks import zero_table


@pytest.fixture(scope="module")
def chi4():
    chi, zp, zn = zero_table(40.0, (4,))["chi4"]
    return chi, zp, zn, hlr.ZeroExpansion(chi, zp, zn)


def test_moebius_sum_matches_zero_expansion_and_decays(chi4):
    chi, _, _, ze = chi4
    mob = hlr.MobiusSum(2 * 10 ** 5, chi)
    for x in (1e2, 1e4, 1e6):
        v, b = mob(x)
        assert (abs(v - ze(x)[0]) + b) * x ** 0.25 < 1e-8, x
    st = U.decade_stats(ze, 2, 8)
    assert np.all(np.diff(st["env"]) < 0)                       # M -> 0
    assert st["sup14"].max() <= ze.amplitude * (1 + 1e-6)       # x^1/4 |M - trivial| <= A
    assert abs(U.loglog_slope(st["k"], st["env_nt"]) + 0.25) < 0.03
    assert U.sqrtlog_coeff(st["k"], st["env"]) > 0


def test_landau_partial_sums_are_o_of_t(chi4):
    chi = chi4[0]
    r = U.landau_ratio(U.mobius_chi(10 ** 5, chi), [10 ** 3, 10 ** 4, 10 ** 5])
    assert r[0] > r[1] > r[2] and r[2] < 1e-2


def test_tail_closed_form_and_cut_independence(chi4):
    chi, _, _, ze = chi4
    head = U.HeadIntegral(chi, (20.0, 30.0))
    a = 1.1
    vals = []
    for X0 in (20.0, 30.0):
        s, c, _ = U.expansion_terms(ze, X0, tol=1e-24)
        vals.append(head(a, X0) + U.closed_tail(s, c, a, X0))
    assert abs(vals[0] / vals[1] - 1) < 1e-10
    s, c, _ = U.expansion_terms(ze, 30.0, tol=1e-24)
    seg = U.expansion_integral(s, c, a, 1e3, [1e5])[0]
    assert abs(seg / (U.closed_tail(s, c, a, 1e3) - U.closed_tail(s, c, a, 1e5)) - 1) < 1e-8
    r = [U.closed_tail(s, c, a, X) * X ** (2 * a - 2) for X in (1e3, 1e5, 1e7)]
    assert r[0] > r[1] > r[2]                                    # o(X^(2 - 2 alpha))


def test_eps_cut_divergence_at_zero(chi4):
    chi = chi4[0]
    a = U.series_coeffs(chi)
    with mp.workdps(40):
        a0sq = abs(a[0]) ** 2
        assert abs(a[0] - 4 / mp.pi) < 1e-30                    # 1/L(1, chi_-4) = 4/pi
        epss = (1e-4, 1e-8)
        quad = U.eps_quad(chi, 1.5, epss)
        I = [U.eps_closed(a, 1.5, e) for e in epss]
        assert all(abs(q / float(v) - 1) < 1e-10 for q, v in zip(quad, I))
        assert abs(I[1] * mp.mpf(1e-8) / a0sq - 1) < 1e-6         # ~ |1/L(1)|^2 eps^-1 at alpha = 1.5
        R = [U.eps_closed(a, 1.0, e) - a0sq * mp.log(1 / mp.mpf(e)) for e in (1e-6, 1e-8, 1e-10)]
        assert abs(R[2] - R[1]) < abs(R[1] - R[0]) / 50           # log(1/eps) divergence at alpha = 1
    # zeta: 1/zeta(1) = 0, no divergence
    az = U.series_coeffs(None)
    assert abs(U.eps_closed(az, 1.5, 1e-10) - U.eps_closed(az, 1.5, 1e-12)) < 1e-9


def test_planted_zero_decays_at_rate_x_minus_0p1(chi4):
    chi, _, _, _ = chi4
    zp, zn = chi4[1], chi4[2]
    F = V.MD(chi, zp, zn)
    ds = U.PlantedSum(10 ** 5, K=5000)
    for x in (1e3, 1e5):
        assert abs(F(x)[0] - ds(x)) < 1e-10, x
    X = np.exp(np.linspace(math.log(1e6), math.log(1e11), 201))
    assert abs(np.polyfit(np.log(X), np.log(np.abs(F(X))), 1)[0] + 0.1) < 1e-3
    env = U.envelope(F, 3, 11)
    assert np.all(np.diff(env) < 0)                              # M_D -> 0 as well
