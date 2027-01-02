"""Fast checks for the Step 5 theta / Poisson scout (strands P1-P6).

Research evidence only: not progress on PickHypF, ZeroFreeRe or GRH. Numbers are
uncertified floats; every comparison is tolerance-based."""
import math
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-theta-poisson"))

import mpmath as mp  # noqa: E402
import pytest  # noqa: E402

import p1_check  # noqa: E402
import p2_check  # noqa: E402
import p3_check  # noqa: E402
import p4_check  # noqa: E402
import p5_check  # noqa: E402
import p6_check  # noqa: E402


def test_p1_kernel_normalisation_positivity_planted_zero():
    o = p1_check.checks()
    for z in ("0.000", "3.000"):
        a, b = o[f"Xi_chi({z}) integral vs mpmath"]
        assert abs(a - b) <= 1e-9 * abs(b)
    a, b = o["Xi_chi(6.021) integral vs mpmath"]  # first zero of L(s, chi_-4) on the line
    assert abs(a) < 1e-12 and abs(b) < 1e-12
    phi_min, phig_min = o["min Phi, min Phi_G on |u|<3"]
    assert phi_min > 0 and phig_min > 0
    assert o["|H_0^G(planted)| / |H_0^G(real part)|"] < 1e-10


@pytest.fixture(scope="module")
def p3():
    return p3_check.main()


def test_p3_eta_cubed_positivity_and_dh(p3):
    assert p3["max rel err theta vs eta^3 on t in [e^-3,e^3]"] < 1e-10
    assert p3["min theta(t) t in [e^-3,e^3] (>0)"] > 0
    # log theta is nearly linear for large t, so its second difference is 0 up to rounding
    assert p3["max d2/dt2 log theta (t in [.05,20]; <0 = log-concave)"] < 1e-12
    assert p3["Mellin rel err (no factor 1/2)"] < 1e-8
    assert p3["DH min theta(t) t in [e^-3,e^3]"] > 0
    assert p3["DH max (log Phi) |u|<=4"] < 0  # DH kernel is log-concave despite off-line zeros


def test_p6_transformation_jacobi_mellin_ofe():
    assert p6_check.check_transformation() < 1e-10
    assert p6_check.check_jacobi() < 1e-10
    for s in (0.2, 0.5, 2.0):
        integral, rhs = p6_check.check_mellin(s)
        assert abs(integral - rhs) <= 1e-10 * abs(rhs)
        assert p6_check.L(s) > 0
    assert p6_check.check_ofe() < 1e-10
    assert min(p6_check.ofe_kernel(mp.mpf(k) / 20) for k in range(1, 60)) > 0


# Strand test functions, re-exported so pytest collects them from tests/.
test_p2_theta_identities = p2_check.test_theta_identities
test_p2_normalisation = p2_check.test_normalisation
test_p2_kernels_positive = p2_check.test_kernels_positive
test_p2_turan_holds_chi_dh_ofe5 = p2_check.test_turan_holds_chi_dh_ofe5
test_p2_turan_fails_ofe_low_zero = p2_check.test_turan_fails_ofe_low_zero
test_p2_jensen = p2_check.test_jensen
test_p2_laguerre_fails_near_ofe_zero = p2_check.test_laguerre_fails_near_ofe_zero
test_p4_theta_transformation_and_eta3 = p4_check.test_theta_transformation_and_eta3
test_p4_mellin_normalisation = p4_check.test_mellin_normalisation
test_p4_ofe_pick_fails_only_straddling = p4_check.test_ofe_pick_fails_only_straddling
test_p4_residue_asymptotics = p4_check.test_residue_asymptotics
test_p5_transformation_laws = p5_check.test_transformation_laws
test_p5_eta_cubed = p5_check.test_eta_cubed
test_p5_mellin = p5_check.test_mellin
test_p5_positivity_and_shape = p5_check.test_positivity_and_shape
test_p5_turan_low_order = p5_check.test_turan_low_order
