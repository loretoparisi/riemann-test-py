"""Numerical companion of ``lean/RiemannLab/OmegaPsiOrder.lean`` (evidence, not proof).

Lean: a zero rho of order m forces Omega_pm(n^{Re rho}) with every constant C < m/|rho|.
A planted pair of order m in the truncated explicit formula (first 30 zeta zeros on the line)
gives (psi_model(x) - x)/x^{beta0} an amplitude tending to 2m/|rho0|, twice the Lean level.

Measured 2026-12-31 (x in [10^18, 10^22], 100000 log-spaced points), max/level and min/level:
    beta0 = 0.75, gamma0 = 25 : m = 1, 2, 3 -> +-2.0002, +-2.0001, +-2.0001
    beta0 = 0.9,  gamma0 = 100: m = 1, 2, 3 -> +-2.0000 each
First 20 zeta zeros: min |zeta'(rho_k)| = 0.793160 (all simple).
"""

import numpy as np
import pytest

from riemann_lab.step5_omega_order import first_zeros_simple, lean_level_order, planted_ratio_order
from riemann_lab.step5_omega_zero import zeta_zeros


@pytest.fixture(scope="module")
def gammas():
    return zeta_zeros(30)


@pytest.mark.parametrize("beta0,gamma0", [(0.75, 25.0), (0.9, 100.0)])
@pytest.mark.parametrize("m", [1, 2, 3])
def test_order_m_exceeds_lean_level(gammas, beta0, gamma0, m):
    r = planted_ratio_order(beta0, gamma0, m, 18, 22, 50_000, gammas)
    lvl = lean_level_order(beta0, gamma0, m)
    assert r.max() > lvl and r.min() < -lvl
    assert abs(r.max() / lvl - 2.0) < 5e-3 and abs(r.min() / lvl + 2.0) < 5e-3


def test_multiplicity_beats_simple_level(gammas):
    # an order-2 zero exceeds the order-1 level by about 4 (the order-free theorem only sees 1/|rho|)
    r = planted_ratio_order(0.75, 25.0, 2, 18, 22, 50_000, gammas)
    lvl1 = lean_level_order(0.75, 25.0, 1)
    assert r.max() / lvl1 > 3.99 and r.min() / lvl1 < -3.99


def test_order_level_linear_in_m():
    for m in range(1, 6):
        assert abs(lean_level_order(0.6, 40.0, m) - m / abs(complex(0.6, 40.0))) < 1e-15


def test_first_zeros_simple():
    d = first_zeros_simple(K=20)
    assert np.all(d > 0.5)
    assert abs(d.min() - 0.793160) < 1e-4
