"""Fast checks for Step 5 Speiser scout, strand S4 (planted controls).

Numbers are uncertified floats (mpmath / flint midpoints)."""
import math
import os
import sys

import pytest

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-speiser"))

import s4_check as S  # noqa: E402


@pytest.fixture(scope="module")
def zeros_mp():
    return [S.chi4_zero_near(6.02), S.chi4_zero_near(10.24)]


@pytest.fixture(scope="module")
def zeros(zeros_mp):
    return [float(g) for g in zeros_mp]


def test_first_zeros(zeros):
    assert abs(zeros[0] - 6.0209489) < 1e-6
    assert abs(zeros[1] - 10.2437703) < 1e-6


@pytest.mark.parametrize("kind", ["chi4", "o8c", "ofe"])
def test_fe_exact(kind, zeros_mp):
    r = S.fe_residual_mp(kind, complex(0.8, 5.3), beta0=0.75, dps=30, zeros=zeros_mp)
    assert r < 1e-20


def test_float_model_matches_mpmath():
    import mpmath as mp

    s = complex(0.3, 7.1)
    L, dL = S.L_jet(s)
    with mp.workdps(20):
        ref = complex(mp.dirichlet(mp.mpc(s), [0, 1, 0, -1]))
        dref = complex(mp.diff(lambda w: mp.dirichlet(w, [0, 1, 0, -1]), mp.mpc(s)))
    assert abs(L - ref) < 1e-12 and abs(dL - dref) < 1e-10


def test_speiser_chi4_zero(zeros):
    m = S.Model("chi4")
    assert S.winding(m.df, 0.02, 0.4999, 4.5, 7.5)[0] == 0


def test_speiser_o8c_one_near_line(zeros):
    m = S.Model("o8c", beta0=0.75, zeros=zeros)
    n, err = S.winding(m.df, 0.02, 0.4999, 4.5, 7.5)
    assert n == 1 and err < 1e-8
    # the zero of L_P' sits near sigma = 0.479 (closer to 1/2 than 1-beta0 = 0.25)
    assert S.winding(m.df, 0.47, 0.49, 5.9, 6.1)[0] == 1
    # and for beta0 = 0.55 it is missed by the box [0.02, 0.49]
    m2 = S.Model("o8c", beta0=0.55, zeros=zeros)
    assert S.winding(m2.df, 0.02, 0.49, 4.5, 7.5)[0] == 0
    assert S.winding(m2.df, 0.02, 0.4999, 4.5, 7.5)[0] == 1


def test_lagarias_sign(zeros):
    sig = S.sigma_grid()
    ts = [zeros[0] + 0.01 * k for k in range(-3, 4)]
    v0, _ = S.lagarias_min(S.Model("chi4"), sig, ts)
    v1, _ = S.lagarias_min(S.Model("o8c", beta0=0.6, zeros=zeros), sig, ts)
    assert v0 > 0 and v1 < 0


def test_S_blind(zeros):
    m0, m1 = S.Model("chi4"), S.Model("o8c", beta0=0.9, zeros=zeros)
    for T in (12.0, 20.0):
        S0, N0 = S.S_and_N(m0, T)
        S1, N1 = S.S_and_N(m1, T)
        assert abs(N0 - round(N0)) < 1e-8 and round(N0) == round(N1)
        assert abs(S1 - S0) < 1e-10  # P(1/2+iT) > 0 for T > gamma_b: exact blindness
