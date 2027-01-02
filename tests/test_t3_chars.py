"""Fast checks of the Track 3 chars driver (one label, few nodes) and of the saved batch results."""
import numpy as np
import json
import math
from pathlib import Path

import pytest

from riemann_lab import t3_chars as TC
from riemann_lab import t3_pick as T

RES = Path(__file__).resolve().parents[1] / "results" / "track3"


@pytest.fixture(scope="module")
def chi4_small():
    return TC.run_label("chi4", spans=[(0.76, 0.99)], ns=[4], cm_alphas=[0.8, 0.95], n_pairs=2,
                        cm_configs=((2e-3, 3),), mp_nodes=(), eps_Y_alphas=(0.9,), Y=15.0,
                        log=lambda *a: None)


def test_pick_psd_within_error(chi4_small):
    r = chi4_small["pick"][0]
    assert r["n"] == 4 and len(r["nodes"]) == 4
    assert r["err_bound"] < 1e-10
    assert r["lambda_min_scaled"] > r["err_bound"]
    assert r["verdict"] == "PSD within error"


def test_cm_signs_two_alphas(chi4_small):
    assert len(chi4_small["cm"]) == 2
    for row in chi4_small["cm"]:
        assert all(x > 0 for x in row["signs"])
    assert all(p["defect"] > 0 for p in chi4_small["pairs"])


def test_sanity_value():
    assert abs(T.counterterm(T.Model("chi4"), 0.9) - 0.08904639270829) < 1e-12


def test_parse_label():
    assert TC.parse_label("chi4+p(0.8,0)+p(0.6,14.1)") == ("chi4", [(0.8, 0.0), (0.6, 14.1)])
    assert TC.parse_label("zeta") == ("zeta", [])


@pytest.mark.parametrize("label", TC.BATCH_LABELS)
def test_saved_results(label):
    f = RES / f"chars_{label}.json"
    if not f.exists():
        pytest.skip(f"chars_{label}.json not generated")
    res = json.loads(f.read_text())
    s = res["summary"]
    assert res.get("midpoints") == "exact (dyadic nodes, pick_exact)"
    assert all(TC.dyadic(x) == x for r in res["pick"] for x in r["nodes"])
    assert s["max_rel_C_err_mp"] < 5e-12   # double vs mpmath (dps 25), alpha = 0.751, 0.78, 0.9, 0.99 (1.4e-12 max)
    assert s.get("finalized") and len(res["mp_check"]) >= 4
    assert all(r["covered"] for r in res["mp_check"])   # the error model covers every measured mpmath deviation
    assert s["pairs_all_positive_beyond_err"]
    assert s["cm_all_nonneg_within_err"]
    assert s["min_pair_defect"] > 0
    los = {r["span"][0] for r in res["pick"]}
    assert min(los) <= 0.751 and all(r["span"][1] >= 0.99 for r in res["pick"])   # straddle down toward 3/4
    redo = TC.reclassify(res)                           # verdicts recomputed from the stored C values
    for r, q in zip(res["pick"], redo):
        lam, e = r["lambda_min_scaled"], r["err_bound"]
        # eigenvalues come from the platform BLAS/LAPACK, so the last bits differ between CPUs;
        # agreement to 1e-10 relative is far below the error bars, and the verdict must match exactly
        assert math.isclose(q["lambda_min_scaled"], lam, rel_tol=1e-10, abs_tol=1e-14), (q["lambda_min_scaled"], lam)
        assert abs(q["err_bound"] - e) <= 1e-12 * e
        assert r["verdict"] == q["verdict"] == TC.verdict_of(lam, e)
        assert e >= r["err_frobenius"]                  # n max B >= ||B||_F >= ||B||_2
        assert r["verdict"] != "negative beyond error"  # true characters: no detected zero


def test_zeta_mp_resolution():
    f = RES / "chars_zeta_mp.json"
    if not f.exists():
        pytest.skip("chars_zeta_mp.json not generated")
    for r in json.loads(f.read_text())["rows"]:
        assert r["lambda_rounded_midpoints"] < -5e-14     # the old artefact
        assert abs(r["lambda_exact_midpoints"]) < r["err_bound"] and r["verdict_double"] == "inconclusive"
        assert r["lambda_min_scaled_mp"] > -r["err_bound"]
        assert r["max_rel_C_dev_double_vs_mp"] < 1e-14
        assert r["dyadic"]["verdict_double"] != "negative beyond error"


def test_rounded_midpoints_artefact():
    """zeta, n = 8 on [0.82, 0.99] (Y = 15): rounding midpoints to 13 decimals (t3_pick.pick) drives lambda_min to
    -1.35e-13 (old behaviour, fixed: a systematic error ~1e-12 per entry that no per-value error model sees; with the current 5e-15 floor
    it is "inconclusive", err 2.1e-13), exact midpoints give +1.1e-16."""
    model = T.Model("zeta")
    C24, C32 = TC.CCache(model, Y=15.0), TC.CCache(model, Y=15.0, n_gl=32)
    nodes = T.u_nodes(0.82, 0.99, 8)
    r = TC.pick_analysis(C24, C32, nodes, 2 * TC.EPS0)
    assert r["verdict"] != "negative beyond error"
    # the old t3_pick.pick keyed midpoints by round(m, 13); reproduce that artefact explicitly
    M = (np.asarray(nodes)[:, None] + np.asarray(nodes)[None, :]) / 2
    P_round = np.vectorize(lambda m: C24(round(float(m), 13)))(M)
    lam_round = T.scaled_eigs(P_round)[0]
    assert lam_round < -1e-13 and abs(r["lambda_min_scaled"]) < 1e-14   # -1.35e-13 vs +1.1e-16
    # t3_pick.pick now uses exact keys (fixed), so it no longer shows the artefact
    assert T.scaled_eigs(T.pick(C24, nodes))[0] > -1e-14
