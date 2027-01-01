"""Fast checks for riemann_lab.step5_euler_sign_hb_local (numbers quoted in docs/plans/step5-euler-sign/hb_local.md)."""
import mpmath as mp
import pytest

from riemann_lab import step5_euler_sign_hb_local as H
from riemann_lab.converse import dh_kappa, dh_zero


@pytest.fixture(autouse=True)
def _dps():
    with mp.workdps(15):
        yield


def test_sigma1_euler_only_region_is_right_of_one():
    vals = {t: float(H.sigma1(t)) for t in (0, 10, 100, 1e8)}
    assert vals[0] == pytest.approx(2.2823, abs=1e-3)
    assert vals[10] == pytest.approx(1.5649, abs=1e-3)
    assert vals[100] == pytest.approx(1.3271, abs=1e-3)
    assert vals[1e8] == pytest.approx(1.0985, abs=1e-3)
    assert all(v > 1 for v in vals.values())


def test_true_chi4_positive_right_of_half():
    sig = [0.52, 0.6, 0.8, 1.2]
    ts = [0.25 + 1.5 * j for j in range(20)]
    v, _ = H.min_re_grid(H.G_chi4, sig, ts)
    assert 0 < v < 0.01
    assert abs(H.G_chi4(0.5)) < 1e-12                      # functional equation: Lam'/Lam(1/2) = 0
    assert mp.re(H.G_chi4(mp.mpc(0.7, 85.699))) > 0.6


def test_planted_zero_breaks_positivity():
    G = lambda s: H.G_chi4(s, ((0.8, 8.0),))
    assert mp.re(G(mp.mpc(0.7, 8))) == pytest.approx(-7.880, abs=1e-2)
    assert mp.re(G(mp.mpc(0.9, 8))) > 11
    lo, hi = H.neg_extent_along(G, 8.0, n=70)
    assert lo < 0.51 and 0.78 < hi < 0.8
    G2 = lambda s: H.G_chi4(s, ((0.6, 20.0),))
    lo2, hi2 = H.neg_extent_along(G2, 20.0, n=70)
    assert lo2 < 0.51 and 0.58 < hi2 < 0.6
    assert mp.re(G(0.75)) > 0                                 # real axis does not see the off-line zero


def test_dh_control():
    rho = dh_zero(15)
    assert float(mp.re(rho)) == pytest.approx(0.8085, abs=1e-3)
    assert mp.re(H.G_dh(rho - 0.1)) == pytest.approx(-7.889, abs=1e-2)
    assert mp.re(H.G_dh(rho + 0.1)) > 0
    assert mp.re(H.G_dh(mp.mpc(0.55, 0))) == pytest.approx(0.0098, abs=1e-3)


def test_real_axis_blind_statements():
    for x in (0.1, 0.5, 0.75, 1.001, 2, 5):
        L, dL, G = H.real_axis_chi4([x])[0][1:]
        assert L > 0 and dL > 0                             # -L'/L(sigma, chi_{-4}) < 0 for all sigma > 0
        f, df, Gd = H.dh_real_axis([x])[0][1:]
        assert f > 0
        if x > 0.5:
            assert G > 0 and Gd > 0                         # both completed functions increase on (1/2, inf)
    assert H.dh_real_axis([5])[0][2] < 0                    # DH: f'(5) < 0 (a(2) = kappa > 0), chi_{-4}: L'(5) > 0
    with mp.workdps(30):
        y = mp.mpf("0.37")
        th = mp.fsum([0, 1, 0, -1][n % 4] * n * mp.exp(-mp.pi * n * n * y / 4) for n in range(1, 200))
        assert abs(th - H.eta3_product(y)) < mp.mpf(10) ** -25
        assert H.theta_min([0, 1, 0, -1], 4, [0.5, 1, 2], nmax=200) > 0.5
        k = dh_kappa()
        assert H.theta_min([0, 1, k, -k, -1], 5, [0.5, 1, 2], nmax=200) > 0.9
