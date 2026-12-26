"""Fast checks for the independent Track 3 counterterm cross-check (cached JSON + one cheap recompute)."""
import json
from pathlib import Path

import mpmath as mp
import pytest

from riemann_lab import t3_crosscheck as X

JP = Path(__file__).resolve().parent.parent / "results" / "track3" / "crosscheck.json"


@pytest.fixture(scope="module")
def res():
    if not JP.exists():
        pytest.skip("crosscheck.json not generated")
    return json.loads(JP.read_text())


def test_cached_agreement(res):
    for lab, e in res["labels"].items():
        assert len(e["rows"]) >= 6
        assert e["max_rel_diff"] < 1e-11, lab
        assert e["max_tail_rel"] < 1e-20, lab
        for r in e["rows"]:
            if r["rel_Y16_vs_Y20"] is not None:
                assert r["rel_Y16_vs_Y20"] < 1e-15


def test_sanity_chi4(res):
    row = next(r for r in res["labels"]["chi4"]["rows"] if abs(r["alpha"] - 0.9) < 1e-12)
    assert abs(float(row["C_mp"]) - 0.08904639270829) < 1e-13


def test_pick_chi4(res):
    p = res["labels"]["chi4"]["pick"]
    assert len(p["nodes"]) == 6
    assert float(p["lmin_mp_dps25"]) > 0
    assert p["lmin_rel_diff"] < 1e-7


def test_arb_and_L1(res):
    assert all(r["rel_diff"] < 1e-25 for r in res["arb_check"])
    with mp.workdps(30):
        assert abs(X.L1("chi4") - mp.pi / 4) < mp.mpf(10) ** -25
    assert X.arb_vs_mpmath([("chi4", 0.8 - 7j)])[0]["rel_diff"] < 1e-25


def test_cheap_recompute(res):
    """zeta at alpha = 0.99 with Y = 10 (tail ~ e^{-10 pi}) against the cached dps-22 value and t3_pick."""
    from riemann_lab import t3_pick as T
    C = X.Counterterm("zeta", dps=16, Y=10.0)
    v = float(C(0.99))
    row = next(r for r in res["labels"]["zeta"]["rows"] if abs(r["alpha"] - 0.99) < 1e-12)
    assert abs(v - float(row["C_mp"])) / v < 1e-11
    assert abs(v - T.counterterm(T.Model("zeta"), 0.99)) / v < 1e-11
