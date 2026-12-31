"""Tests for the effective de la Vallee Poussin region (Step 5, target (5)).

Honesty label: numerical evidence for the explicit inputs of the Lean proof, NOT a proof.
"""

import math

import pytest

from riemann_lab.lean_bridge import PROVED
from riemann_lab.step5_zfr_explicit import (
    CHI4,
    L_value,
    characters_mod_prime,
    chi4_region_sigma,
    dvp_c,
    dvp_D,
    omega,
    principal_mod,
    region_slack,
    strip_ratio,
)

LEAN_NAMES = [
    "RiemannLab.two_pow_card_primeFactors_le",
    "RiemannLab.norm_LFunction_strip_le_explicit",
    "RiemannLab.LFunction_zeroFree_explicit",
    "RiemannLab.dvpD_four_le",
    "RiemannLab.LFunction_chi4_zeroFree_explicit",
    "RiemannLab.LFunction_chi4_ne_zero_of_explicit_region",
]


def test_lean_names_registered():
    for n in LEAN_NAMES:
        assert n in PROVED


def test_dvp_constants_chi4():
    # D_4 = 400 (log 45 + 10) = 5522.665..., <= 5600 (Lean: dvpD_four_le)
    assert dvp_D(4) == pytest.approx(5522.6650, abs=1e-3)
    assert dvp_D(4) <= 5600
    # 13 / (87 * 5600) = 2.668e-5 >= 1/40000
    assert dvp_c(4) >= 1 / 40000
    assert dvp_c(4) == pytest.approx(2.70566e-5, rel=1e-4)


def test_two_pow_omega_le_N():
    for N in range(1, 20001):
        assert 2 ** omega(N) <= N


@pytest.mark.parametrize("N", [1, 2, 4, 30, 10**3, 10**6, 10**12])
def test_arithmetic_step_has_slack(N):
    # the inequality hW of the Lean proof, on ell = log(|gamma| + 3) in [1, 10^4]
    for ell in [1.0, 1.0001, 1.5, 2, 3, 5, 10, 30, 100, 1e3, 1e4]:
        assert region_slack(N, ell) > 0


def test_arithmetic_step_minimal_slack_ratio():
    # slack / RHS is about 0.477 at ell = 1 for N = 4 (the proof is far from tight)
    D = dvp_D(4)
    assert region_slack(4, 1.0) / (D * 12 / 25) == pytest.approx(0.47750, abs=1e-4)


SAMPLE_S = [complex(sig, t) for sig in (0.25, 0.5, 0.75, 1.0, 1.5, 4.0)
            for t in (0.25, -0.25, 1.0, 6.02, -14.13, 50.0, 200.0)]


@pytest.mark.parametrize("p", [3, 5, 7])
def test_strip_bound_mod_prime(p):
    worst = 0.0
    for chi in characters_mod_prime(p):
        for s in SAMPLE_S:
            worst = max(worst, strip_ratio(chi, p, s))
    assert worst < 1.0
    assert worst < 0.1  # the bound (11N+1)(|t|+3) is very generous


def test_strip_bound_mod4():
    worst = max(strip_ratio(chi, 4, s) for chi in (CHI4, principal_mod(4)) for s in SAMPLE_S)
    assert worst < 0.05


def test_chi4_nonzero_on_region_boundary():
    # L(s, chi_{-4}) at the region boundary (and slightly inside) is far from 0
    for t in (0.0, 0.3, 6.02, 91.0, 92.0, 153.0, 500.0):
        s = complex(chi4_region_sigma(t) + 1e-9, t)
        assert abs(L_value(CHI4, s)) > 1e-3


def test_chi4_first_zero_on_critical_line_is_outside_region():
    # gamma_1 = 6.0209489... (PARI/GP lfunzeros); Re = 1/2 < 1 - 1/(40000 log(gamma_1 + 3))
    g1 = 6.020948904697597
    assert abs(L_value(CHI4, complex(0.5, g1), dps=30)) < 1e-12
    assert 0.5 < chi4_region_sigma(g1)


def test_region_width_values():
    # width 1/(40000 log(t + 3)) at t = 1, 10^3, 10^10
    assert 1 / (40000 * math.log(4)) == pytest.approx(1.8034e-5, rel=1e-3)
    assert 1 - chi4_region_sigma(1e3) == pytest.approx(3.6178e-6, rel=1e-3)
    assert 1 - chi4_region_sigma(1e10) == pytest.approx(1.0857e-6, rel=1e-3)
