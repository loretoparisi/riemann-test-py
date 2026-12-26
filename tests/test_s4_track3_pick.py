"""Fast tests for Step 4 Track 3 (riemann_lab.s4_track3_pick): Pick / Gram matrices of the counterterm and
complete-monotonicity signs, true chi_-4 against the planted off-line zero model."""
import mpmath as mp
import numpy as np
import pytest

from riemann_lab import hlr, s4_track3_pick as T

TRUE = ("chi4", "true", None)


def _fill(specs):
    for s in specs:
        if s not in T._VALUES:
            T._VALUES[s] = T._task(s)[1]


def _pick(mk, nodes):
    _fill(T.pick_specs(mk, nodes))
    return T.pick_result(mk, nodes, T._astar(mk))


def test_L_matches_mpmath():
    w = np.array([0.502 + 3j, 0.6 - 37j, 0.98 + 20j])
    for lab in ("zeta", "chi4", "chi13_1"):
        m = T.get_model(lab)
        ref = np.array([complex(hlr.L_of(m.chi)(mp.mpc(z))) for z in w])
        assert np.max(np.abs(m.L(w) / ref - 1)) < 1e-13
        assert np.max(np.abs(m.L(w, 80) / ref - 1)) < 1e-13


def test_counterterm_references():
    m = T.get_model(*TRUE)
    assert abs(T.counterterm(m, 0.8) / 0.110460611273 - 1) < 1e-11          # majorana_counterterm / s33_gram
    assert abs(T.counterterm(m, 0.8) / T.counterterm(m, 0.8, "b") - 1) < 1e-13
    p = T.get_model("chi4", "planted", 0.8)
    assert abs(T.counterterm(p, 0.95) / 829.963484 - 1) < 1e-8               # s33_gram report [0]


def test_counterterm_mp_agrees():
    m = T.get_model(*TRUE)
    v = T.counterterm_mp(m, 0.95, dps=16)
    assert abs(float(v) / T.counterterm(m, 0.95) - 1) < 1e-13


def test_ugrid_and_safe_nodes():
    x = T.ugrid(0.751, 0.99, 8)
    u = -np.log(x - 0.75)
    assert abs(x[0] - 0.751) < 1e-14 and abs(x[-1] - 0.99) < 1e-14
    assert np.allclose(np.diff(u), np.diff(u)[0])
    a = 0.9
    y, lo, hi = T.safe_nodes(0.755, 8, a, 0.985, kind="lin")
    mids = (y[:, None] + y[None, :]) / 2
    assert np.min(np.abs(mids - a)) >= T.DELTA_EX
    assert T.side(y, a) == "straddles" and T.side(T.ugrid(0.91, 0.99, 4), a) == "right"


def test_hexley_pick_numbers():
    x = np.linspace(0.755, 0.985, 8)
    r = _pick(TRUE, x)
    # Hexley: +6.2e-11, from s33_gram.pick, which rounds the midpoints to 12 digits; exact midpoints give +6.45e-11
    assert r["sign"] == "+" and abs(r["lam_min"] / 6.452e-11 - 1) < 0.01
    for b, ref in ((0.8, -32.22), (0.55, -3.880)):
        r = _pick(("chi4", "planted", b), x)
        assert r["sign"] == "-" and abs(r["lam_min"] / ref - 1) < 1e-3


def test_one_sided_node_sets_are_blind():
    mk = ("chi4", "planted", 0.8)
    assert _pick(mk, T.ugrid(0.905, 0.99, 4))["sign"] == "+"
    assert _pick(mk, T.ugrid(0.751, 0.895, 4))["sign"] == "+"
    assert _pick(mk, T.ugrid(0.751, 0.99, 4))["sign"] == "-"


def test_noise_floor_classification():
    assert T.classify(1e-10, 1e-12) == "+"
    assert T.classify(-1e-10, 1e-12) == "-"
    assert T.classify(-1e-13, 1e-12) == "~0 (noise)"
    r = _pick(TRUE, T.ugrid(0.8, 0.99, 12))      # lambda_min far below double precision
    assert r["sign"] in ("+", "~0 (noise)")


def test_cm_signs_planted_vs_true():
    for mk, a in ((TRUE, 0.76), (("chi4", "planted", 0.8), 0.8018), (("chi4", "planted", 0.8), 0.9273)):
        _fill(T.cm_specs(mk, a, 0.35)[0] + T.cm_specs(mk, a, 0.2)[0])
    e = T.cm_entry(TRUE, 0.76)
    assert e["cm3_ok"] and e["logconvex_ok"]
    assert max(er / abs(v) for er, v in zip(e["err"], e["s"])) < 1e-6
    # first derivative against a centred difference of C
    m = T.get_model(*TRUE)
    h = 1e-5
    fd = -(T.counterterm(m, 0.76 + h) - T.counterterm(m, 0.76 - h)) / (2 * h)
    assert abs(e["s"][0] / fd - 1) < 1e-5
    left = T.cm_entry(("chi4", "planted", 0.8), 0.8018, 0.9)
    right = T.cm_entry(("chi4", "planted", 0.8), 0.9273, 0.9)
    assert not left["cm3_ok"] and left["s"][0] < 0
    assert right["cm3_ok"]


def test_gram_minus_pick_is_the_residue_sum():
    a, b = 0.85, 0.97                    # straddle alpha* = 0.9, midpoint 0.91 off the pole line
    m = T.get_model("chi4", "planted", 0.8)
    G = T.gram_entry(m, a, b)
    P = T.counterterm(m, (a + b) / 2)
    pred = T.residue_prediction(m, a, b)
    assert abs(P - G) / P > 1e-3
    assert abs(P - G - pred) / P < 1e-9
    mt = T.get_model(*TRUE)
    assert abs(T.counterterm(mt, (a + b) / 2) - T.gram_entry(mt, a, b)) / T.counterterm(mt, (a + b) / 2) < 1e-12
