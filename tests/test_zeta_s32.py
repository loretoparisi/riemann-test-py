"""Fast tests for the Step 3 S3.2 numerics (riemann_lab.zeta_s32): the vectorised zeta and Z1, |1/Z1| on
1 <= Re w <= 3, the endpoint Plancherel identity and Mellin inversion on Re s = 0 for M_zeta, Parseval in the zeta tower at
alpha = 1 and bounded tower sums for alpha in (3/4, 1), the zero-free region scan, and the decay contour."""

import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import combined as Cb, hlr, lean_bridge as LB, majorana_counterterm as K, zfr as F
from riemann_lab import zeta_s32 as S, zeta_u4 as Z

C1_ZETA = 0.787881792022046           # (1/2pi) int |H_zeta(iy)|^2 dy (tanh-sinh, mp.zeta; see results/)


@pytest.fixture(scope="module")
def zeta():
    return Z.expansion(80.0), hlr.Series(None, 0, xmax=50.0)


def test_zeta_vec_and_zeta1():
    w = np.array([1 + 0.5j, 1 - 63j, 1.05 + 150j, 3 + 5j, 0.98 + 20j])
    with mp.workdps(25):
        ref = np.array([complex(mp.zeta(mp.mpc(v))) for v in w])
        near = np.array([1 + 0.2j, 1.1 + 0j, 1 - 0.15j])
        ref1 = np.array([complex(Z.Z1_stieltjes(mp.mpc(v))) for v in near])
    assert np.max(np.abs(S.zeta_vec(w) / ref - 1)) < 1e-12
    assert np.max(np.abs(S.zeta1_vec(near) / ref1 - 1)) < 1e-12
    assert S.zeta1_vec(np.array([1 + 0j]))[0] == 1                             # Z1(1) = 1
    assert abs(S.H_vec(np.array([0j]))[0] + 2) < 1e-15                         # H_zeta(0) = -2


def test_inv_zeta1_bounded_on_strip():
    sc = S.inv_zeta1_scan((1.0, 2.0, 3.0), 100.0, 0.05)
    for re in (1.0, 2.0, 3.0):
        v = sc[re]
        assert v.max() <= 1 + 1e-12                                            # |1/Z1| <= 1, attained at w = 1
        assert S.poly_exponent(sc["t"], v) < 0                                 # no polynomial growth (decays)


def test_endpoint_plancherel_and_inversion(zeta):
    ze, ser = zeta
    gl = S.C1_vec()
    assert abs(gl / C1_ZETA - 1) < 1e-12 and abs(S.C1_vec(40.0, 0.5) / gl - 1) < 1e-12
    line = S.LineH()
    for x in (0.5, 10.0):
        m = complex(ser(x)).real
        assert abs(line.inverse(x) - m) < 1e-13                                # Mzeta_eq_mellinInv_zero
        assert abs(LB.Mt_direct(None, x, 50000).real - m) < 1e-9               # the Lean Mzeta form
    A = S.x_side(ze, h=0.2)
    assert abs(A["total"] / C1_ZETA - 1) < 1e-12                               # normMzeta_eq_countertermZeta_one


def test_tower_parseval_and_bounded(zeta):
    ze, ser = zeta
    c = K.tower_coeffs_f(None, 1.0, 1024, 2 ** 14, 2000)
    Sn = np.cumsum(np.abs(c) ** 2)
    assert np.all(np.diff(Sn) >= 0) and np.all(Sn < C1_ZETA)
    assert C1_ZETA - Sn[999] < 2e-8                                            # Parseval: S_n -> C(1)
    ser30 = hlr.Series(None, 0, xmax=30.0)
    Na = Cb.line_norm_x(0.1, ser30, ze, 30.0)                                  # alpha = 0.9
    Sa = np.cumsum(np.abs(K.tower_coeffs_f(None, 0.9, 1024, 2 ** 14, 2000)) ** 2)
    assert np.all(Sa < Na) and Na - Sa[999] < 1e-6                             # bounded by the finite norm


def test_region_scan():
    for name, mn, win in S.region_scan(0.05, 100.0, 0.05):
        assert mn > 0.3 and max(win) < 1.2, name
    n0, marg = S.zero_margins(0.05, 100.0)
    assert n0 == 29 and marg > 0.48


def test_decay_contour(zeta):
    ze, ser = zeta
    xs = (2.0, 1e3, 1e9)
    line = S.LineH([F.T_of(x) for x in xs])
    Kc = S.lean_K(0.05, step=0.05)
    for x in xs:
        d = S.contour(line, x, 0.05)
        m = S.M_reference(ze, ser, x)
        assert abs(d["signed"] - m) < 1e-13 and abs(m) <= d["B"]
        assert d["B"] <= Kc * x ** (-d["sigma"]) + 5 * Kc * math.exp(-d["T"] / 2)
