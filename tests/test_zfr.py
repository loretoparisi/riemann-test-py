"""Fast tests for the Step 2 U3 numerics (riemann_lab.zfr): the zero-free region on a short range, the shifted Mellin
contour and its bound |f(x)| <= B(x), the decay profile and N_alpha for alpha < 1."""

import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab import hecke, hlr, zfr as Z
from riemann_lab.hlr_checks import zero_table


@pytest.fixture(scope="module")
def chi4():
    chi, zp, zn = zero_table(40.0, (4,))["chi4"]
    return chi, hlr.ZeroExpansion(chi, zp, zn)


def test_L_off_the_line_matches_mpmath():
    chi = hecke.primitive_characters(5)[0]                 # chi5_1: complex
    t = np.array([1.0, -7.0, 63.0, -150.0])
    re = Z.re_curve(t, 0.1)
    with mp.workdps(25):
        vals = hlr.exact_values(chi)
        ref = np.array([complex(mp.dirichlet(mp.mpc(r, x), vals)) for r, x in zip(re, t)])
    assert np.max(np.abs(Z.L_on(chi, re, t) / ref - 1)) < 1e-12


def test_region_on_a_short_range(chi4):
    chi = chi4[0]
    t = Z.t_grid(60.0, 0.05)
    lg = np.log(np.abs(t) + 3)
    for c in (0.05, 0.1):
        L = Z.L_on(chi, Z.re_curve(t, c), t)
        assert np.abs(L).min() > 0.3                                  # L != 0 on the boundary of R(c)
        win = Z.window_max(t, 1 / np.abs(L) / lg, (1.0, 10.0, 60.0))
        assert max(win) < 1.5 and win[-1] <= win[0]                   # |1/L| <= C log(|t| + 3), no growth
    assert Z.box_min(chi, 0.2, 0.05) > 0.5
    re_fn = lambda tt: Z.re_curve(tt, 0.1)
    L = Z.L_on(chi, re_fn(t), t)
    for _, g, r in Z.refine_extrema(chi, t, np.abs(L), re_fn, k=3, largest=False):
        assert abs(r / g - 1) < 1e-2 and r > 0.3


def test_contour_identity_and_bound(chi4):
    chi, ze = chi4
    ser = hlr.Series(chi, 0, xmax=20.0)
    xs = [2.0, 10.0, 1e3, 1e6, 1e9]
    line = Z.LineH(chi, [Z.T_of(x) for x in xs], 0.1, 40.0)
    for x in xs:
        f = Z.f_reference(chi, ze, ser, x)
        d = Z.contour(chi, line, x, 0.025)
        assert abs(d["line"] - f) < 1e-12, x                          # Mellin inversion on Re s = 0
        assert abs(d["signed"] - f) < 1e-12, x                        # shifted contour, no residue
        assert abs(f) <= d["B"], x                                    # the inequality Lean proves
        assert Z.c_needed(d["T"], 0.025) <= 0.1                       # right edge inside R(0.1)
    assert d["B"] / abs(f) > 100                                      # far from sharp at x = 1e9


def test_lean_majorant_dominates_B(chi4):
    chi, _ = chi4
    K = Z.lean_K(chi, 0.025, ymax=20.0, step=0.02)
    assert 0.5 < K < 1.0
    x = 1e6
    line = Z.LineH(chi, [Z.T_of(x)], 0.1, 40.0)
    d = Z.contour(chi, line, x, 0.025)
    assert d["B"] <= K * x ** (-d["sigma"]) + 5 * K * math.exp(-d["T"] / 2)


def test_decay_profile_both_shapes(chi4):
    _, ze = chi4
    prof = Z.decade_profile(ze, 1, 7, du=0.005)
    E = np.array([m.max() for _, m in prof])
    assert np.all(np.diff(E) < 0)
    cp, _ = Z.fit_sqrtlog(prof)
    p, _ = Z.fit_power(prof)
    assert cp > 0 and p < 0
    D = Z.weighted_max(prof, lambda u: np.exp(cp * np.sqrt(u)))
    assert D.max() <= 3 * D[0]


def test_n_alpha_converges_below_bound_shape(chi4):
    chi, ze = chi4
    na = Z.NAlpha(chi, ze)
    a = 0.9
    z = na.zero_part(a)
    assert abs(Z.zero_to_one_quad(chi, a, 1e-8) / z - 1) < 1e-9
    Xs = [1.0, 10.0, 1e3, 1e5, 1e7]
    N = na(a, Xs)
    lim = na.limit(a)
    assert np.all(np.diff(N) >= 0) and N[-1] <= lim
    for n, X in zip(N[2:], Xs[2:]):
        assert abs((n + na.tail(a, X)) / lim - 1) < 1e-10
    for cp in (0.5, 1.0, 2.0):
        assert np.all(N / Z.bound_shape(Xs, a, cp) <= lim * (1 + 1e-12))


# ------------------------------------------------------------------ the Lean proof of the region (zeroFreeRegion_holds)
def _chars():
    chis = [hecke.primitive_characters(3)[0], hecke.primitive_characters(4)[0], hecke.primitive_characters(5)[0]]
    return chis + [Z.induced(chis[1], 12)]


def test_logderiv_matches_mpmath():
    for chi in _chars():
        for psi in (chi, Z.principal(chi.q), Z.char_sq(chi)):
            for s, r in ((1.01 + 0j, 0.005), (1.2 + 5j, 0.05), (0.97 + 11.5j, 0.05)):
                _, d = Z.L_logderiv(psi, np.array([s]), r, 48)
                assert abs(d[0] / Z.mp_logderiv(psi, s) - 1) < 1e-9


def test_logderiv_341_nonnegative():
    t = np.arange(-30.0, 30.0 + 1e-9, 0.5)
    lam = Z.vonmangoldt(50000)
    for chi in _chars():
        c = Z.combo_341(chi, (1.01, 1.1, 1.5, 3.0), t)
        assert c.min() > 0
        a = Z.combo_341(chi, [3.0], t[::10])[0]
        b, tb = Z.combo_341_series(chi, 3.0, t[::10], lam)
        assert np.all(b >= 0) and np.max(np.abs(a - b)) <= tb


def test_vonmangoldt_sum_minus_pole_bounded():
    g = [Z.minus_zeta_logderiv(s) - 1 / (s - 1) for s in (1 + 1e-6, 1.01, 1.5, 2.0, 3.0)]
    assert max(g) <= 0 and min(g) >= -1 and abs(g[0] + float(mp.euler)) < 1e-5
    lam = Z.vonmangoldt(50000)
    n = np.arange(1, len(lam))
    assert abs(np.sum(lam[1:] * n ** -3.0) - Z.minus_zeta_logderiv(3.0)) < 1e-8


def test_inv_L_and_logderiv_bounds_right_of_one():
    t = np.arange(-20.0, 20.0 + 1e-9, 0.5)
    for chi in _chars():
        for psi in (chi, Z.principal(chi.q), Z.char_sq(chi)):
            for sg in (1.01, 1.3, 2.0):
                r = np.where(np.abs(t) < 0.1, (sg - 1) / 2, 0.05)
                L, d = Z.L_logderiv(psi, sg + 1j * t, r, 48)
                assert np.all(1 / np.abs(L) <= 1 + 1 / (sg - 1))
                assert np.all(np.abs(d) <= Z.minus_zeta_logderiv(sg))


def test_region_c005_short_range():
    for chi in _chars():
        for name, m, rw, dw in Z.region_scan(chi, 0.05, 20.0, 0.05, thetas=(1.0, 0.0), extra=(2.0,)):
            assert m > 0.3 and max(rw) < 1.5 and max(dw) < 1.0, name
