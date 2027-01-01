"""Fast checks for riemann_lab.step5_euler_sign_theta_kernel (numbers in docs/plans/step5-euler-sign/theta_kernel.md)."""
import mpmath as mp
import numpy as np
import pytest

from riemann_lab import step5_euler_sign_theta_kernel as T


@pytest.fixture(scope="module")
def grid():
    return T.Grid(n=6001)


def test_kernel_reproduces_L_values():
    with mp.workdps(20):
        for label, ts in (("chi4", (0, 3, 12)), ("dh", (3,))):
            for t in ts:
                assert abs(T.xi_fourier_mp(t, label) - mp.re(T.xi_L(t, label))) < 1e-15
        assert abs(T.xi_L(0)) == pytest.approx(0.9807136140577135, abs=1e-14)
        for label in ("chi4", "dh"):                       # evenness = functional equation, root number +1
            assert abs(T.phi_mp(-0.7, label, signed_side=True) - T.phi_mp(0.7, label)) < 1e-15
    assert T.theta(1.3)[0] == pytest.approx(T.eta_cubed(1.3), rel=1e-13)   # theta_chi = eta^3 (Jacobi)
    assert T.chi4_zero(6.02) == pytest.approx(T.GAMMA1, abs=1e-12)
    assert T.chi4_zero(10.24) == pytest.approx(T.GAMMA2, abs=1e-10)


def test_positive_logconcave_not_pf3(grid):
    assert T.phi(0)[0] == pytest.approx(0.906767655167731, abs=1e-12)
    assert np.all(grid.phi[grid.u < 2.5] > 0) and np.all(T.Grid("dh", n=6001).phi[grid.u < 2.5] > 0)
    for label, bound in (("chi4", -3.8), ("dh", -2.5)):
        lc, lcv = T.log_concavity(label, n=13, dps=20)
        assert lc < bound and lcv < -2.4                   # log-concave in u and in v = u^2 (PF_2)
    assert T.pf_det([-0.165, -0.022, 0.240], [-0.186, -0.012, 0.163], "chi4") < -7e-5   # not PF_3
    assert T.pf_det([0.264, 0.55, 0.894], [0.288, 0.573, 0.871], "dh") < -3e-3


def test_planted_kernel_stays_positive(grid):
    k = T.planted_kernel(grid, 8.0, 0.3)
    for t in (0.0, 3.0, 8.0, 14.0):
        assert grid.transform(t, k)[0] == pytest.approx(float(mp.re(T.xi_L(t))) * T.R_factor(t, 8.0, 0.3), abs=1e-10)
    assert abs(grid.transform(np.array([8 - 0.3j]), k)[0]) < 1e-10           # the planted zero is there
    m = grid.u < 2.5
    for d in (0.3, 0.49, 2.0):                                             # even outside the strip
        r = (T.planted_kernel(grid, 8.0, d) / grid.phi)[m]
        assert 0.93 < r.min() < 0.95
    assert T.turan(k, grid, 20).min() > 0.02                               # Turan inequalities m < 20 hold too
    assert T.turan(grid.phi, grid, 20).min() > 0.02
    neg = T.planted_kernel(grid, 3.0, 0.0)                                 # real double zero at 3: kernel < 0
    assert neg[m].min() == pytest.approx(-0.0485, abs=1e-3)


def test_heat_flow(grid):
    k = T.planted_kernel(grid, 8.0, 0.3)
    traj = T.track_offline_zero(grid, k, 8 - 0.3j, [0.0, 0.02])
    assert traj[1][1].imag ** 2 == pytest.approx(0.0492, abs=5e-4)        # ~ delta^2 - 2 lam
    lam_star = T.collision_lambda(grid, k, 5, 9.5, 0, 0.0, 0.2, nt=451, iters=14)
    assert lam_star == pytest.approx(0.0444, abs=3e-4)                    # Lambda_F >= 0.0444 > 0
    lam_c = T.collision_lambda(grid, None, 14.5, 20, 2, -1.0, -0.3, nt=551, iters=14, grow=False)
    assert lam_c == pytest.approx(-0.6563, abs=1e-3)                      # Lambda_chi >= -0.656 (Lehmer pair)
