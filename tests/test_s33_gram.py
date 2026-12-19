"""Fast tests for S3.3 sub-problem 2 (riemann_lab.s33_gram): Gram / Hankel positivity.

Exponential convexity of the counterterm C(alpha) separates chi_-4 from the planted off-line zero (beta0 = 0.8,
alpha* = 0.9); Gram matrices of the tower are PSD for both models (not a criterion).
"""
import mpmath as mp
import numpy as np
import pytest

from riemann_lab import converse as cv, hecke, hlr, s33_gram as S


@pytest.fixture(scope="module")
def models():
    g = hecke.line_zeros(cv.chi4(), 30.0)
    T, P = S.Model(False, gammas=g), S.Model(True, gammas=g)
    cache = {}

    def C(m, a):
        key = (m.planted, round(a, 9))
        if key not in cache:
            cache[key] = S.counterterm(m, a)
        return cache[key]
    return (lambda a: C(T, a)), (lambda a: C(P, a))


def test_numpy_L_matches_mpmath():
    w = np.array([0.6 + 3j, 0.8 - 40j, 0.55 + 80j])
    ref = np.array([complex(hlr.L_of(cv.chi4())(mp.mpc(x))) for x in w])
    assert np.max(np.abs(S.L4(w) / ref - 1)) < 1e-13


def test_counterterm_values(models):
    CT, CP = models
    assert abs(CT(0.8) / 0.110460611273 - 1) < 1e-11          # majorana_counterterm (Plancherel, mp.quad)
    assert abs(CP(0.95) / 829.96364 - 1) < 1e-6              # x side: converse.MD norm of M_D - C0 e^-x + tail


def test_planted_pole_both_sides(models):
    _, CP = models
    half_c2 = cv.lead_coeff(cv.chi4()) ** 2 / 2
    for e in (-1e-3, 1e-3):
        assert abs(abs(e) * CP(S.ALPHA_STAR + e) / half_c2 - 1) < 3e-3


def test_two_node_log_convexity(models):
    CT, CP = models
    grid = [0.77, 0.81, 0.85, 0.87, 0.93, 0.95, 0.99]
    pairs = [(a, b) for i, a in enumerate(grid) for b in grid[i + 1:] if abs((a + b) / 2 - S.ALPHA_STAR) > 1e-9]
    assert all(S.pair_defect(CT, a, b) > 0 for a, b in pairs)
    same = [(a, b) for a, b in pairs if not a < S.ALPHA_STAR < b]
    assert all(S.pair_defect(CP, a, b) > 0 for a, b in same)
    assert S.pair_defect(CP, 0.85, 0.93) < -1 and S.pair_defect(CP, 0.87, 0.95) < -1


def test_pick_matrix_sign(models):
    CT, CP = models
    nodes = np.linspace(0.77, 0.98, 4)
    assert S.scaled_eigs(S.pick(CT, nodes))[0] > 1e-6
    assert S.scaled_eigs(S.pick(CP, nodes))[0] < -1
    one_side = np.linspace(0.91, 0.99, 4)
    assert S.scaled_eigs(S.pick(CP, one_side))[0] > 1e-5


def test_lp_fallback(models):
    CT, CP = models
    nodes = np.linspace(0.77, 0.98, 8)
    assert S.lp_fit(CT, nodes)[0] < 1e-8
    assert S.lp_fit(CP, nodes)[0] > 1


def test_tower_gram_psd_both_growth_planted():
    ct, cp = S.tower(False, 0.8, 4160), S.tower(True, 0.8, 4160)
    lm = {}
    for name, c in (("t", ct), ("p", cp)):
        ev = [np.linalg.eigvalsh(S.shift_gram(c, 8, N)) for N in (256, 1024, 4096)]
        assert all(e[0] > 0 for e in ev)                     # Gram: PSD for both, not a criterion
        lm[name] = [e[-1] for e in ev]
    r = np.log((lm["p"][2] - lm["p"][1]) / (lm["p"][1] - lm["p"][0])) / np.log(4)
    assert abs(r - (1 + S.BETA0 - 2 * 0.8)) < 0.03            # planted: lambda_max grows like N^(1+beta0-2alpha)
    assert lm["t"][2] / lm["t"][1] - 1 < 2e-3                 # true: bounded
