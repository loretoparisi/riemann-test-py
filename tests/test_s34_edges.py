"""Fast checks for riemann_lab.s34_edges (S3.4 wave 4, numerical evidence, not proof)."""
import math

import numpy as np
import pytest

from riemann_lab import s33_tower as S, s34_decay as D, s34_edges as E

TOY = [(0.25 + 3j, 0.01 + 0.002j), (0.25 - 3j, 0.01 - 0.002j), (0.25 + 5.5j, 0.003j), (0.25 - 5.5j, -0.003j)]


def test_diag_is_A0_power():
    for a in (0.76, 0.9, 1.0):
        d, off = E.offdiag_split(TOY, a, 2.0 ** 15)
        A0 = S.diag_amplitude(TOY, a)
        assert d == pytest.approx(A0 * 2.0 ** (-15 * (2 * a - 1.5)), rel=1e-12)
        assert d + off == pytest.approx(S.alt_far(TOY, a, 2 ** 15) - 0.5 * 2 ** (2 - 2 * a) * 2 ** (15 * (1 - 2 * a))
                                        * abs(sum(dd * 2.0 ** (-16 * s) for s, dd in TOY)) ** 2, rel=1e-12)


def test_ripple_shrinks_with_rate():
    r = [E.ripple_scale(TOY, a)["bound"] for a in (0.76, 0.78, 0.85, 1.0)]
    assert r[0] < r[1] < r[2] < r[3]
    # scale gamma/|E| ~ 2 gamma/|delta gamma| for small gamma
    p = E.ripple_scale(TOY, 0.76)["top_pairs"][0]
    assert p["gp_over_absE"] == pytest.approx(0.02 / (abs(p["gamma_i"] - p["gamma_j"]) / 2), rel=1e-3)


def test_far_tails_match_explicit():
    a = 0.77
    n = [2 ** 12, 2 ** 14]
    ex = S.alt_tails(TOY, a, n, 2 ** 16)
    fa = E.far_tails(TOY, a, n)
    assert np.max(np.abs(fa / ex - 1)) < 1e-3


def test_fit_convergence_synthetic():
    gp = 0.04
    ns = np.array(D.log_grid(10, 30))
    T = 5.0 * ns ** -gp * (1 + 0.01 * np.cos(3.0 * np.log(2 * ns)))
    c = E.fit_convergence(ns, T, gp, [3.0], [20, 30])
    assert abs(c["30"]["ripple_relerr"]) < 1e-3
    assert abs(c["30"]["plain_relerr"]) < abs(c["20"]["plain_relerr"]) + 0.2


def test_local_slopes_pure_power():
    ns = [2 ** k for k in range(10, 16)]
    T = np.array(ns, float) ** -0.03
    assert all(abs(v - 0.03) < 1e-12 for v in E.local_slopes(ns, T, range(10, 15)).values())


def test_parseval_alpha1_small():
    """sum |c_m(1)|^2 + expansion beyond nmax = C(1) for chi4, small tower (no disk cache)."""
    nmax = 2 ** 11
    c = S.tower("chi4", 1.0, nmax, 2 ** 14)
    beyond = S.alt_tail_beyond(D.full_alt_terms("chi4"), 1.0, nmax, 2 ** 16)
    r = E.parseval("chi4", c, beyond, dps=(15,))
    assert abs(r["rel_diff_dps15"]) < 1e-6
