"""Fast checks of the Step 4 Track 3 kernel module (numerical evidence, not proof)."""
import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import s4_track3_kernels as K


@pytest.fixture(scope="module")
def chi4():
    return K.Model("chi4", T=60.0)


@pytest.fixture(scope="module")
def pair():
    return K.Model("chi4", K.PLANTS["pair_b0.7_t3"], T=60.0)


def test_expansion_matches_series(chi4, pair):
    for m in (chi4, pair):
        for x in (30.0, 60.0):
            assert abs(m.f_series(x) - m.f_exp(np.array([x]))[0]) < 1e-12


def test_amplitude_chi4(chi4):
    assert chi4.amplitude == pytest.approx(1.318e-2, rel=2e-3)       # hlr report: A = 1.318e-02


def test_mobius_planted(pair):
    ms = K.MobiusD(pair, 10 ** 5)
    for x in (100.0, 1e4):
        assert abs(ms(x) - pair.f_exp(np.array([x]))[0]) * x ** 0.25 < 1e-12
    assert abs(ms(3.0) - pair.f_series(3.0)) < 1e-13


def test_dirichlet_coeffs_planted():
    m = K.Model("chi4", K.PLANTS["real_b0.7"], T=20.0)
    a = K.dirichlet_coeffs(m.chi, m.factors, 10 ** 5)
    n = np.arange(len(a), dtype=float)
    assert abs(np.sum(a[1:] / n[1:] ** 5) - complex(1 / m.D(5))) < 1e-14
    assert a[2] == pytest.approx(2 ** 0.7) and a[3] == pytest.approx(1.0)     # mu(3) chi(3) = 1


def test_k1_true_bounded_and_planted_grows(chi4, pair):
    u = np.linspace(math.log(1e3), math.log(1e11), 20001)
    v = (chi4.f_osc(np.exp(u)) * np.exp(u / 4)).real
    assert v.min() < 0 < v.max() and np.abs(v).max() <= chi4.amplitude * 1.001  # triangle inequality: consistency only
    w = (pair.f_exp(np.exp(u)) * np.exp(u / 4)).real
    assert w.min() < -50 * chi4.amplitude                  # planted pair: x^(1/4) f unbounded below (grows ~ x^0.1)


def test_psi_mellin(chi4):
    r = K.k1p_mellin_check(chi4, 0.2)
    assert r["rel"] < 1e-12


def test_k1p_real_plant_kills_only_across_pole():
    real = K.Model("chi4", K.PLANTS["real_b0.7"], T=30.0)
    r = K.k1p_pick(real, 0.0138, 0.01, -0.9, 0.24, 6, 40)
    assert r["n_neg"] >= 1                                  # pole of H at sigma0 = 0.15 inside the node range
    r = K.k1p_pick(real, 0.0138, 0.01, -0.9, 0.12, 8, 40)
    assert r["n_neg"] == 0                                  # nodes left of the real pole: one-sided, PSD


def test_H_removable_zero(chi4):
    with mp.workdps(40):
        assert abs(chi4.H(0) - chi4.H(mp.mpf("1e-15"))) < 1e-12


def test_xside_equals_mellin_true():
    xs = K.XSide(())
    for a in (0.8, 0.95):
        assert xs.head(a) + xs.tail(a, math.inf) == pytest.approx(K.C_num((), a), rel=1e-12)


def test_k3_small():
    nodes = np.linspace(0.76, 0.99, 4)
    P = K.pick_C((0.8 + 0j,), nodes)
    c, ev = K.neg_count(P, 1e-9)
    assert c >= 1
    P = K.pick_C((0.8 + 0j,), np.linspace(0.91, 0.99, 4))
    assert K.neg_count(P, 1e-9)[0] == 0                     # one band: PSD
