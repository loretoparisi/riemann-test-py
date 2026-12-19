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


def test_effective_constants_parse():
    c, _ = S.lean_constant("cZetaZFR")
    Ci, _ = S.lean_constant("CZetaInv")
    assert 0 < c <= 0.125 and Ci > 0                                           # read from the Lean files


def test_effective_inputs():
    sig = 1 + np.logspace(-6, math.log10(2), 12)
    gap = S.vm_gap(sig)
    assert gap.max() <= 1 and np.all(np.diff(gap) > 0)                         # vonMangoldt_sum_le_explicit
    assert abs(gap[0] + float(mp.euler)) < 1e-5 and abs(gap[-1] + 0.3351773178) < 1e-9
    assert abs(S.vm_sum_direct(3.0, 10 ** 5) - (S.vm_gap([3.0])[0] + 0.5)) < 1e-8  # sieve sum = -zeta'/zeta(3)
    rmax, re, t = S.strip_ratio(50.0, 0.1, (0.25, 0.5, 1.0, 2.0, 4.0))
    assert rmax <= 11 and 1.2 < rmax < 1.3                                     # norm_riemannZeta_strip_le_explicit
    zmin, w = S.low_strip_min(43, 21)
    assert 0.9 < zmin < 1 and abs(w - 0.9) < 1e-12                             # riemannZeta1_ne_zero_low


def test_effective_zeros_compatible():
    c, _ = S.lean_constant("cZetaZFR")
    rep, g = S.zeros_upto(200.0)
    assert rep.all_on_line and len(g) == 79
    assert S.explicit_margin(float(c), g) > 0                                  # riemannZeta_zeroFree_explicit


def test_effective2_constants_parse():
    c, _ = S.lean_constant("cZetaZFR")
    KH, _ = S.lean_constant("KHzeta")
    CM, _ = S.lean_constant("CMzeta")
    cM, _ = S.lean_constant("cMzeta")
    assert KH > 1 and CM >= KH and 0 < cM <= c                                 # read from the Lean files


def test_effective2_gamma_zeta1():
    gr, z = S.gamma_ratio_max(21, 20.0, 0.05)
    assert gr <= S.GAMMA_A and abs(gr - 4.9016668) < 1e-6 and abs(z + 0.25) < 1e-12  # norm_Gamma_upper_strip_explicit
    ld = S.zeta1_logderiv(np.concatenate([[1.0], 1 + np.logspace(-6, math.log10(2), 10)]))
    assert ld.min() >= -2 / 3 and abs(ld[0] - float(mp.euler)) < 1e-15 and abs(ld[-1] - 0.3351773178) < 1e-9
    zmin, w = S.low_strip_min(43, 41, 3.0, 1.0)
    assert 0.1 <= zmin and 0.9 < zmin < 1                                      # norm_riemannZeta1_ge_box
    smin, _ = S.strip_zeta_min(1e-10, 41, 41)
    assert smin > 0.5                                                          # riemannZeta_ne_zero_strip_explicit


def test_effective2_H_thin():
    c, _ = S.lean_constant("cZetaZFR")
    KH, _ = S.lean_constant("KHzeta")
    hm, s = S.H_thin_max(float(c), 50.0, 0.02)
    assert 2.4 < hm < 2.5 and math.log(hm) <= float(mp.log(KH))               # Hzeta_bound_explicit
    assert abs(abs(complex(S.H_mp(s))) * math.exp(abs(s.imag)) / hm - 1) < 1e-10
