"""Fast checks for the Arb certificates of truncated Pick matrices (finite evidence only, not a proof of anything)."""
import json
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("flint")
from flint import acb, arb, ctx

from riemann_lab import t3_arb as A
from riemann_lab import t3_pick as P

JP = Path(__file__).resolve().parent.parent / "results" / "track3" / "arb_evidence.json"


def test_conrey_indices_match_labels():
    for lab in P.LABELS:
        chi = P.D34.character(lab)
        ql = A.conrey_index(lab)
        if chi is None:
            assert ql is None
            continue
        qlb = A.conrey_index(lab, conj=True)
        real = all(abs(complex(v).imag) < 1e-12 for v in chi.values)
        assert (ql == qlb) == real, lab


@pytest.mark.parametrize("lab", ["chi4", "chi5_1", "zeta"])
def test_integrand_is_abs_square_on_axis(lab):
    """G(y) = H_chi(c+iy) H_chibar(c-iy) is real, >= 0 and equals |H(c+iy)|^2 (double code) for real y."""
    old = ctx.prec
    ctx.prec = 64
    try:
        alpha = 0.82
        G = A.integrand(lab, arb(alpha))
        for y in (-7.3, -0.4, 0.0, 2.5, 11.0):
            g = G(acb(y), False)
            ref = abs(complex(P.Model(lab).H(np.array([(1 - alpha) + 1j * y]))[0])) ** 2
            assert g.imag.contains(0) or abs(float(g.imag.mid())) < 1e-15 * ref
            assert abs(float(g.real.mid()) - ref) <= 1e-11 * ref
    finally:
        ctx.prec = old


def test_enclosure_contains_double_and_mpmath():
    Y = 8.0
    v = A.C_Y_arb("chi4", 0.9, Y=Y, prec=53)
    d = P.counterterm(P.Model("chi4"), 0.9, Y=Y)
    assert float(v.rad()) < 1e-10 * float(v.mid())
    assert abs(float(v.mid()) - d) <= float(v.rad()) + 2e-13 * d
    # full C(0.9) from the independent mpmath cross-check; the tail beyond Y = 8 is ~ 1e-11 relative (not a bound)
    assert 0 < 0.089046392708292560583 - float(v.mid()) < 1e-9


def test_ldlt_certificate_logic():
    ctx.prec = 53
    M = [[arb(1), arb(2)], [arb(2), arb(1)]]                  # indefinite
    assert not all(p > 0 for p in A.ldlt_pivots(M)) or len(A.ldlt_pivots(M)) < 2
    H = [[arb(1) / (i + j + 1) for j in range(4)] for i in range(4)]   # Hilbert: PD, lambda_min ~ 9.67e-5 (unscaled)
    c = A.certify(H, float(np.linalg.eigvalsh(np.array([[float(x.mid()) for x in r] for r in A.scaled(H)]))[0]))
    assert c["pd"] and c["sigma"] is not None and c["sigma"] > 0
    Z = [[arb(1), arb(1)], [arb(1), arb(1)]]                  # singular: not certified PD
    assert not A.certify(Z, 0.0)["pd"]


def test_dyadic_midpoints_exact():
    nodes = A.dyadic(np.linspace(0.755, 0.985, 6))
    for a in nodes:
        for b in nodes:
            m = (a + b) / 2
            assert (arb(float(a)) + arb(float(b))) / 2 == arb(m)   # exact in Arb and in double
    g = A.dyadic_grid(0.755, 0.985, 6)
    assert len(A.midpoints(g)) == 11 and abs(g[0] - 0.755) < 1e-6 and abs(g[-1] - 0.985) < 1e-5


def test_three_node_chi4_low_precision():
    """3 straddling nodes, prec 40, Y = 8: Arb LDL^T pivots > 0 and a certified lambda_min lower bound."""
    r = A.run_set("chi4", A.dyadic_grid(0.85, 0.95, 3), Y=8.0, prec=40, procs=5, Ytail=30.0)
    assert r["pd_certified"]
    assert r["sigma_certified"] is not None and 0 < r["sigma_certified"] <= r["lambda_min_double"]
    assert r["max_rel_dev_double"] < 1e-8
    assert r["margin_after_tail"] > 0


def test_cached_campaign():
    if not JP.exists():
        pytest.skip("arb_evidence.json not generated")
    rows = json.loads(JP.read_text())["rows"]
    assert {"chi4", "zeta"} <= {r["label"] for r in rows}
    cert = [r for r in rows if r["pd_certified"]]
    for r in rows:   # a set not certified at some precision (pivot ball containing 0) must be certified at a higher one
        if not r["pd_certified"]:
            assert any(c["label"] == r["label"] and c["nodes"] == r["nodes"] and c["prec"] > r["prec"]
                       for c in cert), r["label"]
    for r in cert:
        assert r["sigma_certified"] and r["sigma_certified"] > 0
        assert r["sigma_certified"] <= r["lambda_min_double"] * (1 + 1e-6)
        assert r["max_rel_dev_double"] < 1e-12
        assert r["tail_rel_max"] < 1e-20
        assert r["margin_after_tail"] > 0
        assert min(r["nodes"]) < 0.76 and max(r["nodes"]) > 0.98     # straddles every alpha* in between


def test_table_bounds_are_rounded_outward():
    from riemann_lab.t3_arb import _sci
    for x in (2.84e-15, 1.0889e-7, 9.996e-3, 1.0, 4.9715e-4):
        assert float(_sci(x, 1, True)) >= x >= float(_sci(x, 1, False))
    assert _sci(1.0889e-7, 3, False) == "1.088e-07" and _sci(-1.3751e-9, 3, False) == "-1.376e-09"
    assert _sci(0.0, 1, True) == "0.0e+00"
