"""Track 3 core module: counterterm values, Pick separation of true chi4 from a planted off-line zero."""
import numpy as np

from riemann_lab import s33_gram as G, t3_pick as T


def test_counterterm_matches_s33_and_mpmath():
    m = T.Model("chi4")
    c = T.counterterm(m, 0.9)
    assert abs(c / G.counterterm(G.Model(False), 0.9) - 1) < 1e-12
    assert abs(c / float(T.counterterm_mp(m, 0.9, dps=20)) - 1) < 1e-12


def test_u_nodes_dense_near_three_quarters():
    a = T.u_nodes(0.751, 0.99, 5)
    assert abs(a[0] - 0.751) < 1e-12 and abs(a[-1] - 0.99) < 1e-12
    assert np.all(np.diff(np.log(a - 0.75)) > 0)


def test_planted_factor_zeros():
    m = T.Model("chi4", [(0.7, 6.0), (0.8, 0.0)])
    f = m.factor(np.array([0.7 + 6j, 0.7 - 6j, 0.8 + 0j, 2.0 + 1j]))
    assert np.all(np.abs(f[:3]) < 1e-14) and abs(f[3]) > 0.01


def test_two_node_pick_separates_planted_zero():
    """beta0 = 0.8 real zero: alpha* = 0.9; a straddling pair is not log-convex, a one-sided pair is."""
    true, pl = T.Model("chi4"), T.Model("chi4", [(0.8, 0.0)])
    C = lambda m: (lambda a: T.counterterm(m, a))
    assert T.pair_defect(C(true), 0.86, 0.93) > 0
    assert T.pair_defect(C(pl), 0.86, 0.93) < 0          # straddles alpha* = 0.9, midpoint 0.895 near the pole
    assert T.pair_defect(C(pl), 0.92, 0.98) > 0          # one-sided: blind


def test_cm_signs_true_chi4():
    s = T.cm_signs(lambda a: T.counterterm(T.Model("chi4"), a), 0.85, h=5e-3, kmax=3)
    assert all(v > 0 for v in s)
