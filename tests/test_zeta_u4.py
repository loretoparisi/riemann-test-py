"""Fast tests for the Step 2 U4 numerics (riemann_lab.zeta_u4): H_zeta analytic at 0 with value -2, the Mellin identity
(including int M dx/x = -2), x^(1/4)|M_zeta| bounded, the norm and its blow-up at alpha = 3/4, the planted-zero threshold."""

import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import combined as Cb, converse as V, hlr, zeta_u4 as Z


@pytest.fixture(scope="module")
def zeta():
    return Z.expansion(80.0), hlr.Series(None, 0, xmax=30.0)


def test_H_analytic_at_zero_with_value_minus_two():
    with mp.workdps(40):
        assert Z.H_clean(0) == -2 and Z.Z1_stieltjes(1) == 1
        for r in (1e-3, 1e-5):
            for k in range(8):
                s = mp.mpf(r) * mp.expjpi(mp.mpf(k) / 4)
                h = Z.H(s)
                assert abs(h + 2) <= 1.5 * r                                   # O(|s|)
                assert abs((h + 2) / s + 2 * mp.euler) <= 5 * r                # H = -2 - 2 gamma s + O(s^2)
                assert abs(Z.H_clean(s) / h - 1) < 1e-25                       # -2 Gamma(s+1)/Z1(1-2s)


def test_mellin_strip_and_rh_side(zeta):
    ze, ser = zeta
    for s in (-0.3, complex(-0.5, 3.0)):
        assert abs(Z.mellin_x(s, ser, ze, 30.0) / Z.H_value(s) - 1) < 1e-14
    assert abs(Z.mellin_x(0.0, ser, ze, 30.0) + 2) < 1e-12                     # int_0^oo M dx/x = H(0) = -2
    assert abs(Z.mellin_x(0.2, ser, ze, 30.0) / Z.H_value(0.2) - 1) < 1e-12


def test_moebius_and_bounded_x14(zeta):
    ze, ser = zeta
    mob = hlr.MobiusSum(2 * 10 ** 5, None)
    for x in (1e2, 1e4, 1e6):
        v, b = mob(x)
        assert (abs(v - ze(x)[0]) + b) * x ** 0.25 < 1e-8, x
    P = Z.decade_p14(ze, 0, 9, du=0.005)
    A = ze.amplitude
    assert P.max() < 1 and abs(P[0] - 0.757) < 1e-2                            # x^1/4 |M| bounded
    assert 0.99 * A <= P[7] <= 1.001 * A and 0.99 * A <= P[8] <= 1.001 * A    # settles at A = sum |c_rho|


def test_norm_plancherel_and_blowup(zeta):
    ze, ser = zeta
    x = Cb.line_norm_x(0.1, ser, ze, 30.0)
    assert abs(Cb.line_norm_mellin(None, 0.1) / x - 1) < 1e-9                  # alpha = 0.9
    pi = Z.partial_integrals(0.9, ser, ze, [1e3, 1e5, 1e7])
    assert np.max(np.abs((pi["IX"] + pi["tails"]) / pi["Iinf"] - 1)) < 1e-12
    B = Z.B_const(ze)
    assert abs(B / 2.139767e-10 - 1) < 1e-6
    hN = [h * Z.norm_near_quarter(h, ser, ze) for h in (1e-10, 1e-11, 1e-12)]
    assert abs(hN[-1] / B - 1) < 1e-2
    assert 9 < (hN[0] / B - 1) / (hN[1] / B - 1) < 11                          # hN = B + O(h)


def test_planted_threshold():
    F = Z.planted_md()
    ds = Z.PlantedSum(2 * 10 ** 5)
    for x in (1e3, 1e5):
        v, b = ds(x)
        assert abs(F(x)[0] - v) + b < 1e-9, x
    c = Z.planted_coeff()
    assert abs(Z.planted_residue() / c - 1) < 1e-9 and c < 0
    assert abs(V.log_slope(F, 0.85, 1e6, 1e9) - 0.1) < 2e-3                   # N ~ X^0.1 below alpha* = 0.9
    assert abs(V.period_mean(F, 0.9, 1e8) / c ** 2 - 1) < 1e-4                 # dN/dlog X -> c^2 at alpha*
