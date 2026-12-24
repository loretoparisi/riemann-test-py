"""Fast checks of the Step 4 Track 1 table (stored S3.4 fits vs e* = 2 alpha - 1 - Theta; numerical evidence, not proof)."""
import json

import pytest

from riemann_lab import s4_track1 as T


@pytest.fixture(scope="module")
def stored():
    return {c["source"]: c for c in T.load_cells()}


def test_predicted():
    assert T.predicted(1.0, 0.5) == pytest.approx(0.5)          # GRH: 2 alpha - 3/2
    assert T.predicted(0.9, 0.6) == pytest.approx(0.2)          # planted beta = 0.6
    assert T.predicted(0.8, 0.6) == pytest.approx(0.0)          # alpha* = (1 + beta)/2: divergent tail


def test_stored_cells(stored):
    true_L = [c for c in stored.values() if c["family"] == "true L"]
    assert len(true_L) == 67                                     # wave 1: 12 x 5, wave 4: 7 edges
    assert all(c["theta"] == 0.5 for c in true_L)
    assert max(abs(c["diff"]) for c in true_L) == pytest.approx(0.0363, abs=1e-4)   # the S3.4 report's own maximum
    c = stored["wave1/chi4_a0.90"]
    assert c["e_pred"] == pytest.approx(0.3) and abs(c["diff"]) <= c["tol"]
    cv = stored["wave3/planted_b0.6/converse_a0.9"]               # planted zero at beta = 0.6 seen at reachable n
    assert cv["theta"] == 0.6 and cv["e_fit"] == pytest.approx(0.2, abs=1e-4)
    dv = stored["wave3/planted_b0.6/converse_a0.8"]
    assert not dv["tail_finite"] and T._verdict(dv)[0] == "PASS"


def test_stored_only_verdicts(stored):
    """Without the closed form, every direct e* check that passes is a true-L or low-height planted cell."""
    for c in stored.values():
        v, _ = T._verdict(c)
        assert v in ("PASS", "FAIL")
        if c["family"] == "converse":
            assert v == "PASS"


def test_closed_form_spot_checks(stored):
    """Closed form on the data window reproduces the stored plain fits, and reaches e* at large n (a few seconds)."""
    for key in ("wave1/chi4_a1.00", "wave3/planted_b0.6/moved_k1_a1.0"):
        c = dict(stored[key])
        c["lead"] = T.lead_exponents(c)
        assert c["lead"]["e_win_plain"] == pytest.approx(c["e_fit_plain"], abs=1e-4)
        assert c["lead"]["e_far"] == pytest.approx(c["e_pred"], abs=T.FAR_TOL)
    assert T._verdict(c)[0] == "PRE"             # moved k = 1, beta 0.6: fit 0.444 vs e* 0.4 is a finite-n effect


def test_run_writes_json(tmp_path):
    out = tmp_path / "s4.json"
    rec = T.run(lead=False, verbose=False, out=out)
    d = json.loads(out.read_text())
    assert d["summary"]["cells"] == rec["summary"]["cells"] == 151
    assert d["summary"]["FAIL"] > 0                # pre-asymptotic cells cannot be explained without the closed form
