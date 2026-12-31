"""Numerical companion of ``lean/RiemannLab/OmegaPsiZero.lean`` (evidence, not proof).

The Lean theorem ``frequently_psi_rpow_of_zero`` gives Omega_pm(n^{Re rho}) with every constant
C < 1/|rho|. With a planted off-line pair beta0 +- i gamma0 in the truncated explicit formula
(first 30 zeta zeros on the line), (psi_model(x) - x)/x^{beta0} oscillates with amplitude tending
to 2/|rho0|, i.e. twice the Lean level, on both sides.

Measured 2026-12-31 (max/level, min/level of the ratio on x in [10^lo, 10^hi], 200000 points):
    beta0 = 0.75, gamma0 = 25 : [10,14] +2.0183 -2.0183 ; [18,22] +2.0002 -2.0002
    beta0 = 0.6,  gamma0 = 40 : [10,14] +3.1598 -2.8461 ; [18,22] +2.2368 -2.1855
    beta0 = 0.9,  gamma0 = 100: [10,14] +2.0030 -2.0024 ; [18,22] +2.0000 -2.0000
"""

import numpy as np
import pytest

from riemann_lab.step5_omega_zero import lean_level, planted_ratio, psi_model, zeta_zeros

CASES = [(0.75, 25.0), (0.6, 40.0), (0.9, 100.0)]


@pytest.fixture(scope="module")
def gammas():
    return zeta_zeros(30)


def test_first_zeros(gammas):
    assert abs(gammas[0] - 14.134725141734693) < 1e-9
    assert np.all(np.diff(gammas) > 0)


@pytest.mark.parametrize("beta0,gamma0", CASES)
def test_planted_exceeds_lean_level_both_sides(gammas, beta0, gamma0):
    r = planted_ratio(beta0, gamma0, gammas=gammas, lo=10, hi=14, npts=50_000)
    lvl = lean_level(beta0, gamma0)
    assert r.max() > lvl and r.min() < -lvl
    # many separated excursions on each side, consistent with "infinitely often"
    up = r > lvl
    down = r < -lvl
    assert np.count_nonzero(np.diff(up.astype(int)) == 1) >= 10
    assert np.count_nonzero(np.diff(down.astype(int)) == 1) >= 10


@pytest.mark.parametrize("beta0,gamma0", [(0.75, 25.0), (0.9, 100.0)])
def test_amplitude_tends_to_twice_lean_level(gammas, beta0, gamma0):
    r = planted_ratio(beta0, gamma0, gammas=gammas, lo=18, hi=22, npts=100_000)
    lvl = lean_level(beta0, gamma0)
    assert abs(r.max() / lvl - 2.0) < 5e-3
    assert abs(r.min() / lvl + 2.0) < 5e-3


def test_slow_case_still_above_level(gammas):
    r = planted_ratio(0.6, 40.0, gammas=gammas, lo=18, hi=22, npts=100_000)
    lvl = lean_level(0.6, 40.0)
    assert 2.0 < r.max() / lvl < 2.5 and -2.5 < r.min() / lvl < -2.0


def test_online_model_has_no_excess_at_three_quarters(gammas):
    # without a planted zero, (psi_model(x) - x)/x^{3/4} -> 0 (all zeros on the line)
    x = np.logspace(12, 20, 20_000)
    r = (psi_model(x, gammas, None) - x) / x ** 0.75
    assert np.abs(r).max() < 1e-2


def test_lean_level_value():
    assert abs(lean_level(0.75, 25.0) - 1 / abs(complex(0.75, 25.0))) < 1e-15
