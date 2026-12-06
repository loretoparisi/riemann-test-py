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


def _psi(alpha, n, x):
    """Lean's `levelFun`: K_n x^(2alpha-1) e^-x lambda_n(2x), lambda_n(y) = sum (-1)^j C(n,j) y^j / Gamma(2alpha+j)."""
    a = 2 * alpha - 1
    lam = sum((-1) ** j * math.comb(n, j) * (2 * x) ** j / math.gamma(a + j + 1) for j in range(n + 1))
    Kn = math.sqrt(2 ** (2 * alpha) * math.gamma(n + 2 * alpha) / math.factorial(n))
    return Kn * x ** a * math.exp(-x) * lam


def test_lean_level_functions_orthonormal_and_match_fft_coefficients(chi4):
    from scipy import integrate
    a = 0.85
    G = [[integrate.quad(lambda x: _psi(a, m, x) * _psi(a, n, x) * x ** (1 - 2 * a), 0, 80, limit=200)[0]
          for n in range(4)] for m in range(4)]
    assert np.allclose(G, np.eye(4), atol=1e-10)
    F = K.FSide(chi4, N=20000)
    c = K.tower_coeffs_f(chi4, a, 8, 2 ** 13)
    for n in range(4):
        v = integrate.quad(lambda x: _psi(a, n, x) * F(np.array([x]))[0].real * x ** (1 - 2 * a), 0, 60,
                           limit=400, epsabs=1e-14)[0]
        assert abs(v - c[n].real) < 1e-12
