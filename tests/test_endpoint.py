"""Fast tests for the alpha = 1 endpoint numerics (riemann_lab.endpoint): C(1) on the Mellin side, the x-side integral,
and the Majorana tower partial sums at alpha = 1."""

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import hecke, hlr, endpoint as E
from riemann_lab.hlr_checks import zero_table

C1_CHI4 = 0.0747785278072093          # (1/2pi) int |H(it)|^2 dt for chi_-4 (tanh-sinh, mp.dirichlet; see results/)


@pytest.fixture(scope="module")
def chi4():
    chi, zp, zn = zero_table(40.0, (4,))["chi4"]
    return chi, hlr.ZeroExpansion(chi, zp, zn)


def test_L_vec_matches_mpmath_for_complex_character():
    chi = hecke.primitive_characters(5)[0]                 # chi5_1: complex, exact roots of unity
    t = np.array([0.5, -7.0, 63.0, -300.0])
    with mp.workdps(25):
        ref = np.array([complex(hlr.L_of(chi)(mp.mpc(1, x))) for x in t])
    assert np.max(np.abs(E.L_vec(chi, 1 + 1j * t) / ref - 1)) < 1e-12


def test_H_regular_at_zero(chi4):
    chi = chi4[0]
    h0 = E.H0(chi)
    with mp.workdps(30):                                   # H(0) = 2L'(1)/L(1)^2, L(1, chi_-4) = pi/4
        assert abs(h0 - complex(2 * hlr.Ld_of(chi)(1) * 16 / mp.pi ** 2)) < 1e-14
    assert abs(E.H0_limit(chi) / h0 - 1) < 1e-8
    assert abs(E.H_it(chi, 1e-9) - h0) < 1e-14


def test_C1_two_quadratures(chi4):
    chi = chi4[0]
    gl = E.C1_vec(chi)
    assert abs(gl / C1_CHI4 - 1) < 1e-11
    assert abs(E.C1_vec(chi, 36.0, 0.5) / gl - 1) < 1e-12
    assert abs(E.C1_mp(chi, y_max=16.0, step=4.0, dps=15) / C1_CHI4 - 1) < 1e-10


def test_x_side_equals_C1(chi4):
    chi, ze = chi4
    A = E.x_side_series(chi, ze, X0=30.0, x0=1e-6, h=0.25)
    assert abs(A["total"] / C1_CHI4 - 1) < 1e-11
    B = E.x_side_mobius(chi, ze, N=20000, X=1e3, h=0.25)
    assert abs(B["total"] / C1_CHI4 - 1) < 1e-11


def test_tower_parseval_at_alpha_1(chi4):
    chi, ze = chi4
    S = E.partial_sums(E.tower_coeffs(chi, 512, 2 ** 13, 1000))
    S2 = E.partial_sums(E.tower_coeffs(chi, 512, 2 ** 14, 1000))
    assert np.max(np.abs(S - S2)) < 1e-12
    assert np.all(np.diff(S) >= 0) and np.all(S < C1_CHI4)           # Bessel: S_n <= C(1)
    ns = [50, 200, 500]
    gap = np.array([C1_CHI4 - S[n - 1] for n in ns])
    assert np.all(np.diff(gap) < 0)                                    # S_n -> C(1)
    assert np.all(np.abs(gap / E.gap_law(ze, ns) - 1) < 3e-2)          # gap ~ x-side tail beyond 2n
