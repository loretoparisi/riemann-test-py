"""Fast tests for the Majorana counterterm at a fixed cutoff (riemann_lab.majorana_counterterm).

Delta_T = int_0^T |f_chi|^2 x^(1-2alpha) dx - C(alpha); Lean: GRH(chi) <=> Delta_T <= 0 for all alpha in (3/4, 1), T >= 0.
"""
import math

import numpy as np
import pytest

from riemann_lab import hecke, majorana_counterterm as K, majorana_reg as R

GAMMA1_CHI4 = 6.020948904697597


@pytest.fixture(scope="module")
def chi4():
    return hecke.primitive_characters(4)[0]


@pytest.fixture(scope="module")
def counterterms(chi4):
    a = 0.85
    terms = R.model_terms(0.8, GAMMA1_CHI4, chi=chi4)
    return a, terms, K.counterterm(chi4, a, y_max=30.0), K.counterterm(chi4, a, terms, y_max=30.0)


def test_true_L_stays_below_counterterm(chi4, counterterms):
    a, _, C0, _ = counterterms
    Ts = [1.0, 1e2, 1e4, 1e5]
    D = [n - C0 for n in K.truncated_norms(K.FSide(chi4, N=20000), a, Ts)]
    assert all(d < 0 for d in D)
    assert all(D[i + 1] >= D[i] for i in range(len(D) - 1))
    assert abs(D[-1]) < 1e-3 * C0


def test_offline_model_crosses_at_finite_cutoff(chi4, counterterms):
    a, terms, _, Cm = counterterms
    Ts = [1e2, 1e5]
    D = [n - Cm for n in K.truncated_norms(K.FSide(chi4, N=20000, terms=terms), a, Ts)]
    assert D[0] < 0 < D[1]


def test_counterterm_matches_tower_limit_for_zeta():
    # zeta: 1/zeta(1) = 0, f = M; the tower sum converges fast and Bessel holds with near equality
    a = 0.9
    c = K.tower_coeffs_f(None, a, 1024, 2 ** 13, N=1500)
    C0 = K.counterterm(None, a, y_max=30.0)
    tot = float(np.sum(np.abs(c) ** 2))
    assert tot <= C0 * (1 + 1e-9)
    assert abs(tot - C0) / C0 < 1e-6


def test_first_crossing():
    assert K.first_crossing([1, 10, 100], [-1.0, 0.5, 2.0]) == 10
    assert K.first_crossing([1, 10], [-1.0, -0.1]) is None
    assert math.isfinite(K.counterterm(None, 0.8, y_max=20.0, dps=15))
