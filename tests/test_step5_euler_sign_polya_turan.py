"""Fast checks for riemann_lab.step5_euler_sign_polya_turan (numbers quoted in docs/plans/step5-euler-sign/polya_turan.md)."""
import math

import pytest

from riemann_lab import step5_euler_sign_polya_turan as P


def test_sieve_matches_definition():
    lam, mu = P.liouville_mobius_segment(1, 3000, P._small_primes(60))
    from sympy import factorint
    for n in range(1, 3000):
        f = factorint(n)
        assert lam[n - 1] == (-1) ** sum(f.values())
        assert mu[n - 1] == (0 if any(e > 1 for e in f.values()) else (-1) ** len(f))


@pytest.fixture(scope="module")
def scan7():
    return P.polya_scan(10 ** 7)


def test_twisted_polya_no_sign_change_to_1e7(scan7):
    c = P.polya_constant()
    assert c == pytest.approx(0.748849, abs=1e-6)
    assert scan7["first_neg"] is None and scan7["n_neg"] == 0
    assert scan7["arginfL"] == 637054 and scan7["infL"] == pytest.approx(0.016288, abs=1e-6)
    assert scan7["argsupL"] == 127479 and scan7["supL"] == pytest.approx(1.490021, abs=1e-6)
    assert -0.66 < scan7["infM"] < scan7["supM"] < 0.91          # twisted Mertens / sqrt(x)
    assert scan7["T_first_neg"] is None and 0 < scan7["T_min"] < 1e-3   # Turan sum at z = -1, sigma = 1


def test_fejer_mass_exceeds_bias():
    res = P.zero_residues(100.0)
    assert len(res) == 50
    c = P.polya_constant()
    assert P.fejer_mass(res, 60.0) < c < P.fejer_mass(res, 80.0)
    assert P.fejer_mass(res, 80.0) == pytest.approx(0.75027, abs=1e-4)
    v, u = P.explicit_prediction(res, 20.8)                       # truncated explicit formula sees x ~ 6.4e5 dip
    assert v == pytest.approx(0.0922, abs=1e-3) and abs(u - math.log(637054)) < 0.05


def test_planted_zero_visible_in_hybrid():
    c = P.polya_constant()
    for (b, g), first, thr in (((0.8, 8.0), 53, 2.08), ((0.6, 20.0), 415, 10.84)):
        R, rho = P.planted_residue(b, g)
        h = P.polya_scan(10 ** 6, planted_terms=[(R, rho)])
        assert h["first_neg_h"] == first
        assert P.detection_threshold(b, g, c, 0.75) == pytest.approx(thr, abs=0.01)
    assert P.detection_threshold(0.51, 8.0, c, 0.75) > 58.0


def test_turan_torus_zero_sigma_gt_1():
    polished, raw = P.turan_torus_zero(800, 1.01)
    assert raw < 1e-5 and polished < 1e-12
    assert P.turan_torus_zero(400, 1.01)[1] > 0.02                 # no zero found at N = 400


def test_dh_mertens_growth_vs_chi():
    d = P.dh_scan(10 ** 6)
    ch = P.dh_scan(10 ** 6, P.chi4_coeffs)
    assert d["exp_B"] > 0.74 and d["win_B"][-1] > 3.0
    assert ch["exp_B"] < 0.6 and ch["win_B"][-1] < 0.7
