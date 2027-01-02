"""Numerical companion of the finite-spectrum Landau lemma (lean/RiemannLab/FiniteSpectrumLandau.lean):
the generating-function closed form, boundedness of the one-sided ratio when the spectral radius is at most R,
its growth when one eigenvalue lies outside, and the counterexample showing that the lower one-sided
version is false. Evidence, not proof."""
import numpy as np

from riemann_lab.step5_finite_spectrum_landau import genfun_closed_form, genfun_series, one_sided_ratio


def test_generating_function_identity():
    alpha = [0.5 + 0.3j, -0.4j, 0.7]
    z = 0.6 * np.exp(0.4j)
    assert abs(genfun_closed_form(alpha, 0.9, 2.0, z) - genfun_series(alpha, 0.9, 2.0, z)) < 1e-10


def test_bounded_when_inside():
    # spectral radius exactly R: the one-sided ratio stays bounded by the number of terms
    rng = np.random.default_rng(0)
    alpha = np.exp(2j * np.pi * rng.random(6))
    for M in (100, 1000, 5000):
        assert one_sided_ratio(alpha, 1.0, M) <= 6 + 1e-9


def test_grows_when_outside_even_with_cancelling_angles():
    # one eigenvalue slightly outside R, plus many on the circle: the one-sided ratio blows up
    rng = np.random.default_rng(1)
    alpha = np.concatenate([np.exp(2j * np.pi * rng.random(8)), [1.02 * np.exp(2.3j)]])
    r = [one_sided_ratio(alpha, 1.0, M) for M in (100, 400, 1600)]
    assert r[0] < r[1] < r[2] and r[2] > 1e6


def test_lower_one_sided_version_is_false():
    # alpha = 2, R = 1, C = 0: Re S_m = 2^m >= -C R^m for all m, yet |alpha| > R
    m = np.arange(1, 50)
    assert np.all(2.0 ** m >= 0)
