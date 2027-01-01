"""Fast checks for A4 (alpha-direction / moment view of the counterterm), numerical evidence only."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"))
import a4_alpha_moment as A  # noqa: E402


@pytest.fixture(scope="module")
def m7():
    return A.Shift(0.7)


def test_right_measure_is_arithmetic():
    # mu_R = |f|^2 e^{2t}: the inverse Mellin on the rightmost strip is the Dirichlet-series function fM
    x = np.array([0.5, 2.0])
    fa = A.f_arith(x, nmax=50000)
    fl = A.f_line(A.Shift(None), 0.1, x).real
    assert np.max(np.abs(fa - fl)) < 1e-9


def test_residue(m7):
    r, _ = A.laurent(m7)
    assert abs(r - A.residue_formula(m7)) < 1e-10 * abs(r)


def test_left_minus_right_is_residue_sum(m7):
    res = A.moment_sides(m7, xs=(1e-2, 1.0, 1e2, 1e4))
    assert res["max_err_fL_minus_fR_minus_Rz"] < 1e-9
    # left strip sees small x (t -> -inf), right strip sees large x (t -> +inf)
    fL, fR, env = map(np.array, (res["fL"], res["fR"], res["Rz_env"]))
    assert fR[-1] > 0.3 * env[-1] and fL[-1] < 0.1 * env[-1]


def test_signed_continuation_relation(m7):
    # C_L(alpha) = C_R^cont(alpha) + 4 Re[r H(2 - 2 alpha - s0)]: both sides give one analytic function
    a0 = m7.astar
    r, h0 = A.laurent(m7)
    K = abs(r) ** 2
    ds = (0.002, 0.004)
    BR = [A.C(m7, a0 + d) - K / d for d in ds]
    BL = [A.C(m7, a0 - d) - A.D_jump(m7, a0 - d) + K / d for d in ds]
    # linear extrapolation of each side to alpha*
    br0, bl0 = 2 * BR[0] - BR[1], 2 * BL[0] - BL[1]
    assert abs(br0 - bl0) < 1e-5
    # naive jump of the regular parts = 4 Re(conj(r) h0)
    jump = (2 * (A.C(m7, a0 - ds[0]) - K / ds[0]) - (A.C(m7, a0 - ds[1]) - K / ds[1])) - br0
    assert abs(jump - 4 * (np.conj(r) * h0).real) < 0.05 * abs(4 * (np.conj(r) * h0).real) + 1e-6


def test_pick_straddling_vs_one_sided(m7):
    a0, h = m7.astar, 0.01
    Cm, Ca, Cb = (A.C(m7, a) for a in (a0 + 1e-4, a0 + 1e-4 - h, a0 + 1e-4 + h))
    assert Cm ** 2 > Ca * Cb                      # detects the planted zero
    a, b = a0 + 0.01, a0 + 0.05                   # all on the right: zero-blind, holds
    assert A.C(m7, (a + b) / 2) ** 2 <= A.C(m7, a) * A.C(m7, b)


def test_weak_log_convexity_fails(m7):
    w, s = A.weak_logconv(m7, 0.005, n=12)
    assert s < 0 and w < 0
