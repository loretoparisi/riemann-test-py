"""Fast checks for riemann_lab.step5_euler_sign_bochner_pd (Toeplitz / Bochner PD of Euler-product functions)."""
import numpy as np
import pytest

from riemann_lab import step5_euler_sign_bochner_pd as B

P1 = [(0.8, 8.0)]
P2 = [(0.7, 20.0)]


@pytest.mark.parametrize("q", ["log", "dlog"])
@pytest.mark.parametrize("sig", [2.0, 1.2, 1.05])
def test_zetaK_pd_for_sigma_gt_1(q, sig):
    # Lambda_K >= 0: every Toeplitz matrix is PSD (lambda_min/lambda_max >= 0 up to rounding)
    assert B.lam_min_ratio("zetaK", q, sig) > -1e-10


@pytest.mark.parametrize("kind,p", [("chi4", ()), ("chi4p", P1), ("zetaK1", ())])
def test_not_pd_even_at_sigma_2(kind, p):
    # L(chi_{-4}) alone (coefficient -3^-sigma), and the pole-removed (s-1) zeta_K, are not PD already at sigma = 2
    assert B.lam_min_ratio(kind, "log", 2.0, planted=p) < -0.2


def test_dh_not_pd_at_sigma_2():
    assert B.lam_min_ratio("dh", "log", 2.0, n=41) < -0.5
    # log|f_DH(sigma)| < 0 at t = 0: phi(0) < 0 already refutes PD
    assert B.f_values("dh", "log", 1.2, np.array([0.0]))[0] < 0


@pytest.mark.parametrize("sig", [0.85, 0.75, 0.6])
def test_true_zetaK_fails_in_strip(sig):
    # no planted zero: PD already fails for the true zeta_K inside the strip (window t <= 100)
    assert B.lam_min_ratio("zetaK", "log", sig) < -0.03


def test_true_zetaK_sup_exceeds_phi0():
    # |phi(t)| <= phi(0) is necessary for PD; violated at sigma = 0.75 by the true zeta_K
    assert B.sup_ratio("zetaK", "log", 0.75, T=60.0, h=0.05) > 1.8


@pytest.mark.parametrize("x", [0.55, 0.75, 0.95])
def test_kernel_diagonal_negative(x):
    # K(s,s) = -zeta_K'/zeta_K(2 Re s) < 0 for 2 Re s in (1/2, 1): the kernel -zeta_K'/zeta_K(s + conj w) is not PSD
    assert B.f_values("zetaK", "dlog", x, np.array([0.0]))[0] < -3.0
    assert B.f_values("chi4", "dlog", x, np.array([0.0]))[0] < -0.2


def test_planted_zero_artifact_at_sigma_2():
    # the rational planting factor is not a Dirichlet series: PD "breaks" even at sigma = 2 (modelling artifact)
    assert B.lam_min_ratio("zetaKp", "log", 2.0, planted=P1) < -0.05
    assert B.lam_min_ratio("zetaKp", "log", 2.0, planted=P2) < -0.05
