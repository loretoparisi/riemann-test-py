"""Fast checks for riemann_lab.step5_spectral_epstein (candidate S3, lattice moduli). Numerical evidence only."""
import math

import mpmath as mp
import pytest

from riemann_lab import step5_spectral_epstein as E

I = mp.mpc(0, 1)
SQ5 = math.sqrt(5)


@pytest.fixture(autouse=True)
def _dps():
    old = mp.mp.dps
    mp.mp.dps = 15
    yield
    mp.mp.dps = old


def test_normalisation_tau_i_is_4_zeta_L():
    for s in (mp.mpc(0.7, 3.0), mp.mpc(2.0, 0), mp.mpc(0.5, 10.0)):
        a, b = E.lam(s, I), E.lam_i_euler(s)
        assert abs(a - b) <= 1e-12 * abs(b)


def test_on_line_zeros_at_i_are_zeta_and_L_zeros():
    z = E.sign_changes(I, 5.0, 15.0, 0.1)
    # L(chi_-4): 6.0209, 10.2438, 12.9880; zeta: 14.1347
    assert len(z) == 4
    for a, b in zip(z, (6.0209, 10.2438, 12.9880, 14.1347)):
        assert abs(a - b) < 0.06


def test_x2_plus_5y2_decomposition_and_offline_zero():
    s = mp.mpc(0.8, 3.0)
    lhs = E.lam(s, mp.mpc(0, SQ5))
    rhs = mp.power(5, s / 2) * mp.power(mp.pi, -s) * mp.gamma(s) * E.x2_5y2_euler(s)[0]
    assert abs(lhs - rhs) < 1e-12 * abs(rhs)
    r = E.find_zero(mp.mpc(0, SQ5), mp.mpc(0.93, 15.67))
    assert abs(r.real - 0.9329697) < 1e-6 and abs(r.imag - 15.6682495) < 1e-6
    tot, a, b = E.x2_5y2_euler(r)
    assert abs(tot) < 1e-12 and abs(abs(a) - 0.9334069) < 1e-6  # two non-vanishing Euler products cancel


def test_collision_of_zeta_and_L_zero_near_i():
    # y = 1.0515: the L zero 12.988 and the zeta zero 14.135 have drifted to ~13.46, 13.57 (still on the line)
    assert len(E.sign_changes(mp.mpc(0, 1.0515), 13.2, 13.8, 0.02)) == 2
    # y = 1.0525: they have collided (y_c in [1.05176, 1.05195]) and left the line
    r = E.find_zero(mp.mpc(0, 1.0525), mp.mpc(0.52, 13.6))
    assert abs(r.real - 0.5964977) < 1e-6 and abs(r.imag - 13.5075813) < 1e-6
    # y = 1.1: the same zero is at beta = 1.7566 > 1, inside the half-plane of absolute convergence
    r = E.find_zero(mp.mpc(0, 1.1), mp.mpc(1.75, 13.02))
    assert abs(r.real - 1.7565585) < 1e-6 and abs(r.imag - 13.0237782) < 1e-6


def test_offline_zeros_y_1p6():
    y = mp.mpc(0, 1.6)
    for g, want in ((mp.mpc(0.65, 16.75), (0.6522024, 16.7473012)), (mp.mpc(0.94, 11.72), (0.9407194, 11.7157043))):
        r = E.find_zero(y, g)
        assert abs(r.real - want[0]) < 1e-6 and abs(r.imag - want[1]) < 1e-6


def test_bateman_grosswald_real_zeros():
    ys = E.bateman_grosswald_ystar()
    assert abs(ys - 7.0555080) < 1e-6
    b = E.real_zero(8.0)
    assert abs(b - 0.7055040) < 1e-6


def test_theta_extremality_rectangular():
    ts_mid = [0.2 + 0.05 * k for k in range(97)]
    ts_all = [math.exp(u / 20) for u in range(-80, 81)]
    for y in (1.0518, 1.1, SQ5, 8.0):
        assert E.theta_gap_min(y, ts_mid) > 0
        assert E.theta_gap_min(y, ts_all) > -1e-12


def test_mellin_positivity_is_vacuous_above_gamma_6():
    for beta in (0.55, 0.7, 0.9):
        F = mp.re(E.mellin_gap(beta, 2.0))
        assert F > 0.33
        ratio = max(E.mellin_bound_ratio(beta, g, 2.0) for g in (6.0, 8.0, 13.5, 20.0))
        assert ratio < 2e-3   # the constraint |F(rho)| <= F(beta) excludes no point with gamma >= 6


def test_tau_identities_and_hessian_at_i():
    f0, fx, fy, fxx, fyy = E.tau_derivatives(2.0)
    assert abs(fx) < 1e-12 and abs(fy) < 1e-5              # critical point (fy is O(h^2) FD error)
    assert mp.re(fxx) < 0 < mp.re(fyy)                    # saddle: down toward hexagonal, up toward rectangular
    assert E.laplace_residual(2.0) < 1e-4 and E.laplace_residual(0.75) < 1e-4
    rho = mp.mpc(0.5, 6.020948904697597)                  # first zero of L(s, chi_-4)
    f0, fx, fy, fxx, fyy = E.tau_derivatives(rho)
    assert abs(f0) < 1e-15
    assert abs(fxx + fyy) < 1e-7 and abs(mp.re(fyy) - 0.016034) < 2e-5


def test_planted_family_passes_every_tau_test():
    rho0 = mp.mpc(0.7, 8.0)
    for tau in (I, mp.mpc(0, 1.1), mp.mpc(0.2, 1.3)):
        assert abs(E.planted_lam(rho0, tau)) == 0      # planted off-line zero for every tau
    for s in (2.0, 0.75):
        assert abs(E.planted_laplace_residual(s) - E.laplace_residual(s)) < 1e-8
    g = lambda s: E.planted_lam(s, mp.mpc(0, 2.0)) - E.planted_lam(s, I)
    F = mp.re(g(0.7))
    assert F > 0
    assert max(float(abs(g(mp.mpc(0.7, t))) / F) for t in (0.5, 1, 2, 3, 4, 6, 8, 10)) < 0.97


def test_offline_count_not_monotone_along_geodesic():
    # N(30; iy) - #(sign changes on [0.5, 30]) = number of off-line zeros with 0 < gamma < 30 (both sides of 1/2)
    counts = {}
    for y in (1.6, SQ5):        # y = 1: (13, 13), the zeta and L zeros (checked in the exploration log)
        tau = mp.mpc(0, y)
        N = E.zero_count(tau, 30.0, n1=150, n2=40)
        S = len(E.sign_changes(tau, 0.5, 30.0, 0.1))
        assert abs(N - round(N)) < 1e-6
        counts[y] = (round(N), S)
    assert counts[1.6] == (18, 10)    # 8 off-line
    assert counts[SQ5] == (22, 18)    # 4 off-line: the window count went down (C4 indicated false; zeros not tracked across t = 30)
