"""Fast checks for riemann_lab.step5_euler_sign_weil_support (numbers quoted in
docs/plans/step5-euler-sign/weil_support.md)."""
import math

import pytest

from riemann_lab import step5_euler_sign_weil_support as W


def test_explicit_formula_consistency():
    # arithmetic side (archimedean + primes < e^a) vs sum over zeros |gamma| <= 120, f = cos^2(pi x/a)
    for a in (1.0, 3.0):
        r = W.consistency_check(a)
        assert r["arith"] == pytest.approx(r["zero"], rel=1e-6)
    r = W.consistency_check(3.0)
    assert r["arch"] < -0.4 and r["prime"] > 0.4  # archimedean part alone is negative here


def test_archimedean_only_range():
    # prime side vanishes for a < log 3 (chi(2) = 0); archimedean form positive there, margin 0.0696
    lam = W.lam_curve(math.log(3), 16, arch_only=True)
    assert lam == pytest.approx(0.0696, abs=5e-4)
    assert W.lam_curve(1.19, 16, arch_only=True) > 0
    assert W.lam_curve(1.23, 16, arch_only=True) < 0  # a_arch ~ 1.209 < log 5: chi(3) term is needed


def test_true_lambda_min_collapses():
    assert W.lam_curve(1.5, 28) == pytest.approx(2.02e-3, rel=0.02)
    assert 5e-7 < W.lam_curve(2.0, 28) < 8e-7


def test_planted_detection():
    pl = (0.8, 8.0)
    assert W.lam_curve(2.0, 28, planted=[pl]) > 0
    assert W.lam_curve(2.1, 38, planted=[pl]) < -1e-5
    assert W.lam_curve(2.5, 38, planted=[pl]) < -8e-3
    pl40 = (0.8, 40.0)
    assert W.lam_curve(2.8, 84, planted=[pl40]) > -1e-10
    assert W.lam_curve(3.5, 98, planted=[pl40]) < -3e-2


def test_dh_detected_on_modulated_subspace():
    # Davenport-Heilbronn: off-line zero 0.8085 + 85.699 i; same finite-support formula with b = coeffs of -f'/f
    assert W.lam_curve(3.6, 20, family="dh", omega=85.7) > 0.2
    assert W.lam_curve(4.0, 20, family="dh", omega=85.7) < -0.6
    assert W.lam_curve(4.0, 20, family="chi4", omega=85.7) > 0.9
    b = W.b_dh(60)
    assert abs(b[6]) > 1.9  # not supported on prime powers
