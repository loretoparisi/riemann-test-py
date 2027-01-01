"""Numerical companion of the sharp width lemma of the de la Vallee Poussin method
(lean/RiemannLab/PositivityWidth.lean): max_{t>0} (B/(t+1) - A/t) = (sqrt B - sqrt A)^2, the width constants
kappa for the 3-4-1 and P2 positivity polynomials, and their sharpness. Evidence, not proof."""
import numpy as np

from riemann_lab import step5_positivity_width as pw

THETA = np.linspace(-4 * np.pi, 4 * np.pi, 20001)


def test_341_identity_and_nonneg():
    v = pw.cos_poly(pw.COEFFS_341, THETA)
    assert np.allclose(v, pw.p341_factored(THETA), atol=1e-12)
    assert v.min() >= -1e-12


def test_p2_expansion_and_nonneg():
    v = pw.cos_poly(pw.COEFFS_P2, THETA)
    assert np.allclose(v, pw.p2_factored(THETA), atol=1e-12)
    assert v.min() >= -1e-12
    assert all(c >= 0 for c in pw.COEFFS_P2)
    assert pw.COEFFS_P2[1] > pw.COEFFS_P2[0]


def test_max_identity():
    t = np.logspace(-4, 4, 200001)
    for A, B in [(3.0, 4.0), (1.25, 2.0), (0.3, 7.0)]:
        g = pw.width_gain(A, B, t)
        assert g.max() <= pw.width_sq(A, B) + 1e-12
        assert abs(pw.width_gain(A, B, pw.argmax_t(A, B)) - pw.width_sq(A, B)) < 1e-12
        assert abs(g.max() - pw.width_sq(A, B)) < 1e-6


def test_kappa_values_and_sharpness():
    s = pw.summary()
    assert abs(s["kappa_341"] - (2 - np.sqrt(3)) ** 2) < 1e-15
    assert abs(s["kappa_P2"] - (np.sqrt(2) - np.sqrt(5) / 2) ** 2) < 1e-15
    # Sharpness: with eta = kappa (C = 1), the hypothesis B/(d+eta) <= A/d + C holds for all d > 0.
    d = np.logspace(-6, 6, 100001)
    for A, B in [(3.0, 4.0), (1.25, 2.0)]:
        eta = pw.kappa(A, B)
        assert np.all(B / (d + eta) <= A / d + 1.0 + 1e-12)
        # and fails for eta slightly smaller at the optimal delta
        eta2 = 0.99 * eta
        dstar = pw.argmax_t(A, B) * eta2
        assert B / (dstar + eta2) > A / dstar + 1.0
