"""Fast checks of the PR #74 / PR #76 comparison driver (`riemann_lab.t3_compare`)."""
import json

import numpy as np
import pytest

from riemann_lab import t3_compare as T


@pytest.fixture(scope="module")
def V():
    return T.Values(None)


def test_tower_model_same_in_both_codes(V):
    """PR #76 code on PR #74's tower model gives the PR #74 value of C (and Hexley's Arb C(0.87) for true chi4)."""
    s = T.tower("chi4", 0.8)
    b, r = V.C("box", s, 0.87), V.C("remote", s, 0.87)
    assert abs(b / r - 1) < 1e-12
    assert abs(V.C("remote", ("true", "chi4"), 0.87) / T.HEXLEY_C087_CHI4 - 1) < 1e-13


def test_rational_model_same_in_both_codes(V):
    """PR #74 code on PR #76's rational plant gives the PR #76 value of C."""
    s = T.rat("chi4", (0.55, 10.0))
    assert abs(V.C("box", s, 0.87) / V.C("remote", s, 0.87) - 1) < 1e-12


def test_planted_sign_and_one_sided_blindness_remote(V):
    s = T.rat("chi4", (0.6, 0.0))                   # alpha* = 0.8
    straddle = T.pick_remote(V, s, (0.78, 0.81, 0.84))
    right = T.pick_remote(V, s, (0.82, 0.86, 0.90))
    assert straddle["verdict"] == "-" and straddle["lam"] < -1
    assert right["verdict"] == "+"


def test_plan_and_table_render():
    ids = [p[0] for p in T.plan()]
    assert len(ids) == len(set(ids)) and len(ids) >= 30
    fake = {"a": {"quantity": "q", "inputs": "i", "kind": "pick", "hexley": -1.0,
                  "remote": {"lam": -1.0, "err": 1e-12, "verdict": "-"}, "box": {"lam": -1.0001, "err": 1e-11, "verdict": "-"}},
            "b": {"quantity": "q", "inputs": "i", "kind": "pick",
                  "remote": {"lam": 1e-15, "err": 1e-12, "verdict": "0"}, "box": {"lam": -1e-3, "err": 1e-11, "verdict": "-"}},
            "c": {"quantity": "q", "inputs": "i", "kind": "pick",
                  "remote": {"lam": 1e-3, "err": 1e-12, "verdict": "+"}, "box": {"lam": -1e-3, "err": 1e-11, "verdict": "-"}}}
    md = T.table_md(fake)
    assert md.count("\n") == 4
    assert T.agree_pick(fake["a"]) == "yes"
    assert T.agree_pick(fake["b"]).startswith("yes (one side")
    assert T.agree_pick(fake["c"]) == "**no**"


def test_committed_results_consistent():
    """The committed compare.json has every planned row, and no sign disagreement between the two codes on Pick rows."""
    if not T.OUT.exists():
        pytest.skip("compare.json not generated")
    rows = json.loads(T.OUT.read_text())["rows"]
    assert set(p[0] for p in T.plan()) <= set(rows)
    for rid, r in rows.items():
        if r["kind"] == "pick":
            assert T.agree_pick(r) != "**no**", rid
    pub = T.published_table()
    assert len(pub) >= 30
    assert all(sa == sb or "0" in (sa, sb) for *_, sa, sb in pub)
    assert "| # |" in T.md()


def test_published_hexley_rows_match_arb():
    pc = json.loads((T.ROOT / "results" / "s4_track3" / "pick_campaign.json").read_text())
    hx = {p["model"]: p["lam_min"] for p in pc["pick"] if p["tag"] == "hexley"}
    assert abs(hx["chi4 planted beta0=0.8"] / T.HEXLEY_ARB[("tower", "chi4", 0.8, "hex")] - 1) < 1e-4
    assert np.sign(hx["chi4 true"]) == 1
