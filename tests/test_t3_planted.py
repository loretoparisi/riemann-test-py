"""Track 3 task `planted`: batched counterterm, Pick error bounds, and the cached planted-zero results (fast checks)."""
import json
import math

import numpy as np
import pytest

from riemann_lab import t3_pick as T, t3_planted as P

RES = P.OUT / "planted_chi4.json"


def test_batch_matches_counterterm():
    ms = [T.Model("chi4"), T.Model("chi4", [(0.8, 0.0)]), T.Model("chi4", [(0.6, 6.0)]), T.Model("chi4", [(0.9, 15.0)])]
    for a in (0.79, 0.9013):
        v = P.batch_C("chi4", ms, a)
        for m, c in zip(ms, v):
            assert abs(c / T.counterterm(m, a) - 1) < 1e-13


def test_pick_err_classification_and_singular():
    # A two-atom Laplace transform gives a rank-2 Pick matrix: on 3 nodes lambda_min = 0 up to rounding, so the
    # honest verdict is "inconclusive" (never "PSD within error" from a value at the noise floor).
    C2 = lambda a: math.exp(-3 * a) + 0.5 * math.exp(-a)
    lam, err, st = P.pick_err(C2, lambda a: 1e-15 * C2(a), [0.8, 0.85, 0.9])
    assert abs(lam) <= err and st == "inconclusive"
    # 1/(a - 3/4) = int_0^inf e^{-(a-3/4) t} dt has a continuous positive density: Pick is positive definite,
    # lambda_min ~ 2.8e-3 >> err ~ 1e-14.
    C = lambda a: 1 / (a - 0.75)
    E = lambda a: 1e-15 * C(a)
    lam, err, st = P.pick_err(C, E, [0.8, 0.85, 0.9])
    assert lam > 1e6 * err and st == "PSD within error"
    assert P.pick_err(C, E, [0.8, 0.9], poles=[0.85])[2] == "singular"
    Cs = lambda a: C2(a) + 1e-3 / abs(a - 0.851)                # planted-type singularity: negative
    lam, err, st = P.pick_err(Cs, lambda a: 1e-15 * Cs(a), [0.8, 0.9])
    assert st == "negative beyond error"


@pytest.fixture(scope="module")
def res():
    if not RES.exists():
        pytest.skip("run python -m riemann_lab.t3_planted first")
    return json.loads(RES.read_text())


def test_table_row_reproduces(res):
    """lambda_min of one cached table entry recomputed from scratch with t3_pick.counterterm (4 nodes, 10 values)."""
    row = next(r for r in res["table"] if r["beta0"] == 0.7 and r["gamma"] == 6.0 and r["lo"] == 0.751)
    lam = row["per_n"]["4"][0]
    lam2 = T.lambda_min(T.Model("chi4", [(0.7, 6.0)]), T.u_nodes(0.751, P.HI, 4))
    assert abs(lam2 - lam) < 1e-9 * max(1, abs(lam))


def test_base_psd_and_controls(res):
    # unperturbed chi4: never negative; PSD within error on every set with lo <= 0.8 (the narrow 6-8 node sets on
    # [0.85, 0.99] and [0.9, 0.99] sit at the noise floor and are honestly "inconclusive")
    assert all(v["status"] != "negative beyond error" for v in res["base"].values())
    assert all(v["status"] == "PSD within error" for k, v in res["base"].items() if float(k.split("/")[0]) <= 0.8)
    assert res["controls_summary"]["negative beyond error"] == 0
    assert res["controls_summary"]["PSD within error"] > 0


def test_detection_needs_straddling(res):
    """Never negative unless alpha* is inside (lo, 0.99); grid minimum never below 2 (lo - 3/4)."""
    for r in res["table"]:
        if r["status"] == "negative beyond error":
            assert r["straddles"]
    for t in res["threshold"]:
        if t["coarse_min"] is not None:
            assert t["coarse_min"] > t["expected"]
        assert not t.get("below_lo_detected", False)


def test_dmax_gamma_trend(res):
    """The 2-node detection distance shrinks with gamma (fit slope of log d_max vs gamma is negative)."""
    fits = res["dmax_fit"]
    assert fits and all(f["slope"] < 0 for f in fits.values())


def test_cm_err_synthetic():
    C = lambda a: 1 / (a - 0.75)                                 # completely monotone
    r = P.cm_err(C, lambda a: 1e-15 * C(a), 0.8)
    assert [x[3] for x in r] == ["PSD within error"] * P.CM_K
    Cs = lambda a: C(a) + 1e-2 / abs(a - 0.8051)                # increasing just left of the pole: k = 1 fails
    r = P.cm_err(Cs, lambda a: 1e-15 * Cs(a), 0.8)
    assert r[0][3] == "negative beyond error"
    assert P.cm_err(C, lambda a: 0.0, 0.8, poles=[0.804]) is None


SUPP_FILES = {lab: P.OUT / f"planted_supp_{lab}.json" for lab in P.SUPP["labels"]}


@pytest.mark.parametrize("lab", P.SUPP["labels"])
def test_supp_cached(lab):
    if not SUPP_FILES[lab].exists():
        pytest.skip("run python -m riemann_lab.t3_planted supp first")
    r = json.loads(SUPP_FILES[lab].read_text())
    assert all(v["status"] != "negative beyond error" for v in r["base"].values())
    assert all(v["status"] == "PSD within error" for k, v in r["base"].items() if k.endswith("/4"))  # n = 8: noise floor
    assert r["controls_summary"]["negative beyond error"] == 0
    assert r["cm"][lab]["n_fail"] == 0                           # unperturbed label: no CM sign failure
    for t in r["table"]:
        if t["status"] == "negative beyond error":
            assert t["straddles"]
    for t in r["threshold"]:
        if t["min_detected"] is not None:
            assert t["min_detected"] > t["expected"]
    # a real planted zero beta0 = 0.6 is detected by the u-node set on [0.751, 0.99]
    assert any(t["status"] == "negative beyond error" for t in r["table"]
               if t["beta0"] == 0.6 and t["gamma"] == 0.0 and t["lo"] == 0.751)
    # every planted (beta0, gamma), beta0 - 1/2 >= 0.01 and gamma <= 20, is detected by some grid or local node set
    pairs = {(t["beta0"], t["gamma"]) for t in r["table"]}
    seen = {(t["beta0"], t["gamma"]) for t in r["table"] + r["local"] if t["status"] == "negative beyond error"}
    assert len(pairs) == 49 and seen == pairs


def test_supp_value_reproduces():
    """One cached supplementary C value recomputed with t3_pick.counterterm."""
    if not SUPP_FILES["zeta"].exists():
        pytest.skip("run python -m riemann_lab.t3_planted supp first")
    st = P.supp_store("zeta")
    m = T.Model("zeta", [(0.7, 13.0)])
    a = sorted(st.v[m.name])[3]
    assert abs(st.v[m.name][a][0] / T.counterterm(m, a) - 1) < 1e-12
