"""Fast checks for riemann_lab.step5_gram_cutoff (numerical evidence; see docs/plans/step5-gram-cutoff/numerics.md)."""
import math

import numpy as np
import pytest
import sympy

from riemann_lab import step5_gram_cutoff as S


@pytest.mark.parametrize("c,c2,x", [(0.1, 0.2, 0.5), (0.05, 0.15, 3.0), (0.02, 0.2, 10.0), (0.2, 0.24, 1.0)])
def test_mellin_parseval_closed_form(c, c2, x):
    q = S.parseval_quad(c, c2, x)
    assert abs(q.imag) < 1e-12
    assert q.real == pytest.approx(S.parseval_closed(c, c2, x), rel=1e-12)


def test_functional_equation_s_to_half_minus_s():
    for w in (0.3 + 5j, 0.8 - 2j):
        assert S.fe_defect(w) < 1e-20


def test_mobius_chi4():
    b = S.mobius_chi4(300)
    for n in range(1, 301):
        chi = 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
        assert int(b[n]) == int(sympy.mobius(n)) * chi


def test_truncated_gram_closed_form_equals_quadrature():
    """G_N from the Hankel closed form equals direct quadrature of H_N(c_j) conj H_N(c_k) (cross lines too)."""
    m, N = S.GModel(), 60
    cs = [0.06, 0.13, 0.21]
    Gq = S.gram_matrix(m, cs, Hf=lambda s: m.H_trunc(s, N))
    Gc = S.hankel(lambda ks: S.g_trunc(ks, [N])[0], cs)
    assert np.max(np.abs(Gq - Gc)) < 1e-10 * np.max(np.abs(Gc))
    assert S.min_scaled_eig(Gc) > 0


def test_incremental_N_matches_single_N():
    g = S.g_trunc([0.2, 0.35], [50, 400])
    assert np.allclose(g[0], S.g_trunc([0.2, 0.35], [50])[0], rtol=1e-13)
    assert np.allclose(g[1], S.g_trunc([0.2, 0.35], [400])[0], rtol=1e-13)


def test_abel_cutoff_converges_to_counterterm():
    m = S.GModel()
    C = S.C_line(m, 0.1)
    e_sharp = abs(S.g_trunc([0.2], [3000])[0, 0] - C)
    e_abel = abs(S.g_trunc([0.2], [12000], t=3e-3)[0, 0] - C)
    assert e_abel < 0.06 * C and e_sharp < 0.2 * C   # Abel t=3e-3: 4.2% (slow, GRH-dependent convergence)


def test_true_model_gram_equals_pick():
    m = S.GModel()
    cs = 1 - np.array([0.82, 0.9, 0.96])
    P, G = S.pick_matrix(m, cs), S.gram_matrix(m, cs)
    assert np.max(np.abs(P - G)) < 1e-11 * np.max(P)


def test_planted_pick_minus_gram_is_residue_term_and_only_pick_fails():
    m = S.GModel(0.8)                                 # alpha* = 0.9
    a = np.array([0.88, 0.896, 0.905, 0.93])
    cs = 1 - a
    P, G = S.pick_matrix(m, cs), S.gram_matrix(m, cs)
    D = np.array([[S.residue_prediction(m, cj, ck) for ck in cs] for cj in cs])
    assert np.max(np.abs((G - P) - D)) < 1e-8 * np.max(np.abs(D))
    assert D[0, 1] == 0 and D[2, 3] == 0 and abs(D[0, 2]) > 0   # supported on straddling pairs
    assert S.min_scaled_eig(P) < -0.01                  # -0.033 on these nodes
    assert S.min_scaled_eig(G) > 0
