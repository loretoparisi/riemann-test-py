"""Fast checks for Track 3 chars batch C (cached JSON + small recomputations); numerical evidence only."""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest

from riemann_lab import t3_chars_c as CC
from riemann_lab import t3_pick as T

RES = Path(__file__).resolve().parents[1] / "results" / "track3"


def _load(label):
    p = RES / f"chars_{label}.json"
    assert p.exists(), f"{p.name} missing: run python -m riemann_lab.t3_chars_c"
    return json.loads(p.read_text())


def test_base_rule_Y15_matches_Y45():
    m = T.Model("chi13_1")
    for a in (0.76, 0.99):
        c15, c45 = T.counterterm(m, a, Y=15.0), T.counterterm(m, a, Y=45.0)
        assert abs(c15 - c45) <= 1e-14 * abs(c45)


def test_error_model_synthetic_laplace():
    """C(a) = int_0^1 e^{-a t} dt-type CM function: analyse() must report PSD within error / CM ok, and a planted
    relative perturbation larger than the floor must be covered by the error bar (Weyl)."""
    f = lambda a: (1 - np.exp(-3 * (a - 0.7))) / (a - 0.7)     # Laplace transform of 1_{[0,3]} shifted: CM
    al, spans, cfg = CC.required_alphas(quick=True)
    al = sorted(set(al) | {0.9})
    res = {"label": "synthetic", "complex_character": False, "spans": [[list(s), n] for s, n in spans],
           "cm_configs": [list(c) for c in cfg], "cm_alphas": CC.cm_alphas(2), "pairs_ab": CC.pair_list(2),
           "C24": [(a, f(a)) for a in al], "C32": [(a, f(a) * (1 + 1e-13)) for a in al],
           "C55": [(0.9, f(0.9))], "mp": []}
    r = CC.analyse(copy.deepcopy(res))
    p = r["pick"][0]
    assert p["verdict"] == "PSD within error" and p["err_bound"] >= 4 * 1e-13
    assert not r["summary"]["cm_verdict_counts"].get("negative beyond error")
    assert p["gl32_within_err"]


def _assert_reproduced(new, old, path="summary"):
    """Compare a recomputed analysis with the stored one.

    Eigenvalues are computed by the platform's BLAS/LAPACK, so the last bits differ between CPUs even
    with the same Python, numpy and scipy versions. Floating-point values agree to 1e-10 relative or
    1e-14 absolute (below the scaled error bars used by the analysis); every verdict, flag, count and
    key must still match exactly.
    """
    if isinstance(old, dict):
        assert isinstance(new, dict) and new.keys() == old.keys(), path
        for k in old:
            _assert_reproduced(new[k], old[k], f"{path}.{k}")
    elif isinstance(old, (list, tuple)):
        assert isinstance(new, (list, tuple)) and len(new) == len(old), path
        for i, (a, b) in enumerate(zip(new, old)):
            _assert_reproduced(a, b, f"{path}[{i}]")
    elif isinstance(old, float):
        assert isinstance(new, (float, int)) and not isinstance(new, bool), path
        assert math.isclose(new, old, rel_tol=1e-10, abs_tol=1e-14), (path, new, old)
    else:
        assert new == old, (path, new, old)


@pytest.mark.parametrize("label", CC.LABELS_C)
def test_json_consistent(label):
    r = _load(label)
    s = r["summary"]
    assert r["rules"]["base"] == [CC.Y_BASE, 24] and r["complex_character"] == (label in CC.COMPLEX)
    # the stored analysis is reproduced from the cached C values, up to rounding of the last bits
    r2 = CC.analyse(copy.deepcopy(r))
    _assert_reproduced(r2["summary"], s)
    floor = s["eps_Y"] + s["mp_dev"] + CC.EPS0
    for p in r["pick"]:
        lam, err = p["lambda_min_scaled"], p["err_bound"]
        assert p["verdict"] == CC.verdict(lam, err)
        assert err >= 2 * p["n"] * floor * (1 - 1e-9)                         # floor is in the bar
        assert abs(lam - p["lambda_min_scaled_gl32"]) <= err                     # 24 vs 32 within the bar
        assert p["verdict"] != "negative beyond error"                           # true character: no violation
    assert {k for c in r["cm"] for k in range(1, c["kmax"] + 1)} == {1, 2, 3, 4}
    assert not s["cm_verdict_counts"].get("negative beyond error")
    assert not s["pair_verdict_counts"].get("negative beyond error")
    assert s["n_mp"] >= 1 and s["mp_dev"] < 1e-12 and s["eps_Y"] < 1e-13
    assert min(p["span"][0] for p in r["pick"]) == 0.751


def test_recompute_small_pick_chi13_1():
    r = _load("chi13_1")
    rec = next(p for p in r["pick"] if p["n"] == 4 and p["span"][0] == 0.82)
    m = T.Model("chi13_1")
    cache = {}
    Cf = lambda a: cache.setdefault(a, T.counterterm(m, a, Y=CC.Y_BASE))
    P = CC.pick_exact(Cf, rec["nodes"])
    stored = dict((float(a), c) for a, c in r["C24"])
    # recomputation agrees with the stored values to rounding error (bit-identical only on the same platform)
    assert cache
    for a in cache:
        assert math.isclose(cache[a], stored[a], rel_tol=1e-13, abs_tol=0.0), (a, cache[a], stored[a])
    lam = float(np.linalg.eigvalsh(CC.scaled(P))[0])
    assert abs(lam - rec["lambda_min_scaled"]) <= rec["err_bound"]
    assert lam > rec["err_bound"]
