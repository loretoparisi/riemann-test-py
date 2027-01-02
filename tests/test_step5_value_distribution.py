"""Fast checks for Step 5 value-distribution scout, strand V6 (controls numerics).

Numbers are uncertified floats (mpmath / flint midpoints); all comparisons are
tolerance-based."""
import math
import os
import sys

import numpy as np
import pytest

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-value-distribution"))

import v6_check as V  # noqa: E402


@pytest.mark.parametrize("kind", ["chi4", "ofe", "dh"])
@pytest.mark.parametrize("s", [complex(0.8, 5.3), complex(0.3, 40.1)])
def test_fe_exact(kind, s):
    assert V.fe_residual(kind, s, dps=30) < 1e-20


def test_dh_fe_fails_for_other_kappa_sign():
    # sanity: the FE singles out the given kappa (flip the combination -> FE breaks)
    s = complex(0.8, 5.3)
    lam = lambda w, f: (5 / math.pi) ** (w / 2) * complex(__import__("mpmath").gamma((w + 1) / 2)) * f(w)
    bad = lambda w: 0.5 * (1 + 1j * V.KAPPA) * V.L5(w) + 0.5 * (1 - 1j * V.KAPPA) * V.L5b(w)
    a, b = lam(s, bad), lam(1 - s, bad)
    assert abs(a - b) / abs(a) > 1e-3


def test_chi5_convention():
    assert abs(complex(V.CHI5(2)) - 1j) < 1e-12


def test_dh_offline_zero():
    rho = V.refine_dh_zero(dps=20)
    assert abs(rho - complex(0.808517, 85.699348)) < 1e-5
    assert abs(V.dh(rho)) < 1e-10
    # not a zero of either constituent L-function
    assert abs(V.L5(rho)) > 0.1 and abs(V.L5b(rho)) > 0.1


def test_ofe_planted_zero():
    z = V.ofe_zero(25)
    assert abs(z.imag - 99.55104) < 1e-4
    assert abs(V.G(z)) < 1e-10
    assert abs(V.L4(z)) > 0.1
    # FE partner 1 - conj(z) is also a zero
    assert abs(V.G(1 - z.conjugate())) < 1e-10


def test_o8c_planted_zero_and_removed_zero():
    ga, gb = V.chi4_zeros_in(250.0, 252.5)[:2]
    assert abs(ga - 251.0866) < 1e-3
    assert abs(V.L4(complex(0.5, ga))) < 1e-8
    fa = lambda s: V.L4(s) * V.o8c_factor(s, ga, gb)
    assert abs(fa(complex(0.75, ga))) < 1e-10
    assert abs(fa(complex(0.25, ga))) < 1e-10
    assert abs(fa(complex(0.5, ga + 1e-6))) > 1e-3  # removed (simple) zero: removable, nonzero
    assert abs(V.o8c_factor(complex(0.75, 150.0), ga, gb) - 1) < 0.01


def test_ks_sanity():
    rng = np.random.default_rng(0)
    a, b = rng.normal(size=4000), rng.normal(size=4000)
    assert V.ks(a, a) < 1e-12
    assert V.ks(a, b) < 0.05
    assert abs(V.ks(a, b + 1.0) - 0.383) < 0.05  # 2 Phi(1/2) - 1


def test_bj_model_moments():
    sigma = 0.75
    M = V.bj_sample("chi4", sigma, n=3000, P=20000, seed=5, tail=False)
    la = np.log(np.abs(M))
    # E log L_X = 0, Var Re log L_X = 1/2 sum Li2(p^{-2 sigma})
    assert abs(la.mean()) < 0.06
    assert abs(la.var() / V.bj_var_exact(sigma, P=20000) - 1) < 0.12
    # E[L_X] = 1, arg concentrated near 0: mean resultant ~ exp(-Var Im log / 2)
    vi = float(np.angle(M).var())
    assert abs(V.summary(M)["R_arg"] - math.exp(-vi / 2)) < 0.05


def test_bj_ofe_model_small_values_at_b():
    # at sigma = b the local factor 1 + X_5 vanishes on |X_5| = 1: small values are frequent
    Mb = V.bj_sample("ofe", V.B_OFE, n=3000, P=2000, seed=7, tail=False)
    M4 = V.bj_sample("chi4", V.B_OFE, n=3000, P=2000, seed=7, tail=False)
    assert V.summary(Mb)["f05"] > 0.005
    assert V.summary(M4)["f05"] < 0.002


def test_recurrence_rouche_small():
    # at tau = 0 the profile is 0; at a DH zero the Rouche margin is positive
    rho = V.refine_dh_zero(dps=20)
    d = V.recurrence_profile(V.dh, rho, 0.05, np.array([0.0, 1.0]), nb=8)
    assert d[0] < 1e-14 and d[1] > 1e-3
    assert V.rouche_margin(V.dh, rho, 0.05, nb=16) > 1e-3
