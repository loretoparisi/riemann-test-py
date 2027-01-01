"""Step 5 candidate S2 (family positivity): numerical evidence only, not a proof.

See docs/plans/step5-spectral/family.md and riemann_lab/step5_spectral_family.py.
"""

import math

import pytest

from riemann_lab.step5_spectral_family import (
    detection_ratio,
    hecke_family_prime_sums,
    montgomery_density_floor,
    nu_thresholds,
    one_level_shift,
    planted_amplitude,
    twist_family_prime_sums,
)

GAMMA1 = 6.0209489046975966  # first zero of L(s, chi_{-4})


@pytest.mark.parametrize("q,X", [(13, 2000), (101, 20000), (1009, 20000)])
def test_twist_orthogonality_and_large_sieve(q, X):
    d = twist_family_prime_sums(q, X)
    # family average = diagonal n = 1 mod q exactly (linear combination of individual explicit formulas)
    assert d["orth_err"] < 1e-12
    assert abs(d["avg"].real - d["diag"]) < 1e-9 and abs(d["avg"].imag) < 1e-9
    # Plancherel / large sieve
    assert d["sum_sq"] <= d["ls_bound"]
    # single-member large-sieve bound is never below sqrt(X) times the coefficient l2 mass
    assert d["single_bound"] >= math.sqrt(X) * 0.5
    # a planted zero at beta0 <= 0.99 is invisible against the single-member bound, and against the true spread
    for b in (0.6, 0.75, 0.9, 0.99):
        amp = planted_amplitude(X, b, GAMMA1)
        assert amp < 1e-2 * d["single_bound"]
        assert amp < math.sqrt(d["sum_sq"])


def test_twist_numbers():
    d = twist_family_prime_sums(101, 20000)
    assert d["avg"].real == pytest.approx(0.0426, abs=5e-4)
    assert d["sum_sq"] == pytest.approx(506.84, abs=0.05)
    assert d["single_bound"] == pytest.approx(378.18, abs=0.05)
    assert d["P"][0].real == pytest.approx(-0.628, abs=1e-3)


@pytest.mark.parametrize("K", [10, 40, 160])
def test_hecke_family(K):
    X = 20000
    d = hecke_family_prime_sums(K, X)
    assert d["P0"] == pytest.approx(53.68, abs=0.01)  # zeta_{Q(i)} member: pole-driven, ~ 2 sqrt(X) * weight
    assert d["sum_sq"] <= d["ls_bound"]
    assert d["single_bound"] == pytest.approx(879.3, abs=1.5)
    for b in (0.6, 0.75, 0.9, 0.99):
        assert planted_amplitude(X, b, GAMMA1) < 1e-3 * d["single_bound"]


def test_planted_amplitudes():
    assert planted_amplitude(2e4, 0.99, GAMMA1) == pytest.approx(0.35442, abs=1e-5)
    assert planted_amplitude(1e12, 0.75, GAMMA1) == pytest.approx(0.99661, abs=1e-5)
    # relative to the trivial sqrt(X) scale the planted term always decays like X^{beta0 - 1}
    for b in (0.75, 0.9, 0.99):
        r = [planted_amplitude(X, b, GAMMA1) / math.sqrt(X) for X in (1e4, 1e8, 1e16)]
        assert r[0] > r[1] > r[2]


@pytest.mark.parametrize("kappa", [0.5, 1.0])
def test_support_thresholds(kappa):
    for b in (0.6, 0.75, 0.9, 0.99, 0.999):
        nu_det, nu_unc = nu_thresholds(b, kappa)
        assert nu_det > nu_unc
        assert nu_det == pytest.approx(2 * kappa / (2 * b - 1))
    # boundary only at beta0 = 1 (the trivial half-plane)
    nu_det, nu_unc = nu_thresholds(1.0, kappa)
    assert nu_det == pytest.approx(nu_unc)


@pytest.mark.parametrize("c,F", [(1600, 40), (4 * 1009, 1008), (4 * 10007, 10006)])
def test_one_level_detection_ratio_below_one(c, F):
    for nu in (0.5, 1.0, 1.9):
        for b in (0.6, 0.75, 0.9, 0.99):
            for g in (0.0, 0.5, GAMMA1):
                assert detection_ratio(b, g, c, F, nu) < 1.0
    assert detection_ratio(0.99, GAMMA1, 1600, 40, 0.5) == pytest.approx(0.0049, abs=2e-4)


def test_one_level_shift_sign_indefinite():
    # the off-line quartet shift has no fixed sign: positivity of phi on R says nothing about phi at complex points
    vals = [one_level_shift(0.8, g, math.log(4036), 1.0) for g in (0.0, 0.3, 0.6, 0.9, 1.2, 1.5)]
    assert min(vals) < 0 < max(vals)


def test_density_bound_floor():
    for s in (0.6, 0.75, 0.9, 0.99, 0.9999):
        assert montgomery_density_floor(s, 4 * 100.0) >= 1.0
