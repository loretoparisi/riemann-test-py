"""Fast checks for riemann_lab.s33_zerol2 (S3.3, ZeroL2Log numerics). Few zeros, < 30 s."""
import math
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")

import pytest

from riemann_lab import s33_zerol2 as S


@pytest.fixture(scope="module")
def zeta():
    return S.zeta_data(60.0)


@pytest.fixture(scope="module")
def chi4():
    return S.chi4_data(30.3)


def test_counts_simple_on_line(zeta, chi4):
    assert zeta.count_check == (13, 13)
    assert chi4.count_check[0] == chi4.count_check[1] == 10
    assert abs(zeta.gammas[0] - 14.134725141734693) < 1e-9
    assert abs(chi4.gammas[0] - 6.020948904697) < 1e-8


def test_B_converged(zeta, chi4):
    # values from the full run (results/s33_zerol2_report.txt), zeros up to 600 / 120.3
    ref = {"zeta": [1.325435826733427e-09, 1.271402951707721e-08, 1.219573141640855e-07, 1.169856619381461e-06],
           "chi4": [2.182892707970086e-04, 1.522212568546866e-03, 1.061523110688199e-02, 7.402820509083897e-02]}
    for zd in (zeta, chi4):
        for K in range(4):
            assert S.B_partial(zd, K) == pytest.approx(ref[zd.name][K], rel=1e-12)
            assert S.tail_after(zd, K, 30) < 1e-11 * S.B_partial(zd, K)


def test_gamma_bound_and_theta(zeta, chi4):
    for zd in (zeta, chi4):
        assert S.gamma_bound_ratio(zd) <= 1.0     # GammaBounds.norm_Gamma_le_exp at sigma = 1/4
        A, th = S.empirical_A_theta(zd)
        assert th < 0.05 < S.PI4
        a, b = S.count_constants(zd)
        for K in range(4):
            assert S.B_partial(zd, K) <= S.implication_bound(K, A, 0.0, a, b, n0=int(zd.gammas[0]))
    assert math.isinf(S.implication_bound(1, 1.0, S.PI4, 0.2, 1.0))


def test_split_zero_blowup():
    a, b = S.split_zero(1e-2), S.split_zero(1e-4)
    assert b["l2"] / a["l2"] == pytest.approx(1e4, rel=1e-2)       # |c|^2 ~ delta^-2
    assert b["sum"] == pytest.approx(a["sum"], rel=1e-2)          # the cluster sum stays bounded
    assert S.split_zero(0.0)["l2"] < 1e-9
