"""Fast checks of the S3.4 wave 5 constants aggregation and of one exact model decay (numerical evidence, not proof)."""
import json
import math

import numpy as np
import pytest

from riemann_lab import s34_constants as K
from riemann_lab import s34_decay as D


def _fake_record(alpha=0.9, A0=2e-4, T0=0.09, T1=0.045):
    ns = [2 ** k for k in range(0, 18)]
    gp = 2 * alpha - 1.5
    T_raw = {str(n): T1 * n ** -0.6 if n > 1 else T1 for n in ns}
    T_cl = {str(n): A0 * n ** -gp for n in ns if n >= 16}
    aps = D.alpha_primes(alpha)
    C_emp = {str(ap): [T1, 1] for ap in aps}
    C_cl = {str(ap): [A0 * 16.0 ** (1.5 - 2 * ap), 16] for ap in aps}
    return {"label": "fake", "alpha": alpha, "A0": A0, "T_0": T0, "T_n_raw": T_raw, "T_n_clean": T_cl,
            "A0_ratio_range": [0.95, 1.04], "C_emp": C_emp, "C_emp_clean": C_cl, "gamma_fit": gp, "theta_hat": 0.5,
            "_source": "wave1/fake_a0.90"}


def test_cell_row_structure():
    r = K.cell_row(_fake_record(), ripple_bound=0.05, I_of=lambda ap: 0.1, inv_L1_abs=4 / math.pi)
    assert r["R_measured"] == pytest.approx(0.05)
    assert r["R_measured_over_bound"] == pytest.approx(1.0)
    for row in r["constants"].values():
        assert row["C_raw_over_T1"] == pytest.approx(1.0)
        assert row["kappa_clean"] == pytest.approx(1.0)
        assert row["C_lean"] > row["C_raw"]
    # raw - clean relative to clean decays like n^(gp - 0.6) in the fake record
    assert r["raw_minus_clean_rel_slope"] == pytest.approx(0.3 - 0.6, abs=0.05)


def test_lean_constant_values():
    L = K.lean_constant(0.9, 0.8, 4 / math.pi, 0.1)
    z2 = math.pi ** 2 / 6
    Cp = 1.5 * (2 + 8 * z2 + 2 * (3 * z2 + 4 / math.pi))
    C3 = 6 + (z2 + 4 / math.pi) ** 2 / 0.8
    assert L["C_pointwise"] == pytest.approx(Cp)
    assert L["C_lean"] == pytest.approx(2 * Cp ** 2 * (C3 * 1.1 + 81 / 0.55))


def test_counterterm_fit_recovers_model():
    cells = []
    for a in (0.76, 0.8, 0.9, 1.0):
        g = 2 * a - 1.5
        v = 1e-3
        A0 = 2 ** (1.5 - 2 * a) * v / g
        cells.append({"alpha": a, "A0": A0, "T_0": v / g + 0.2 - 0.1 * g})
    fit = K.counterterm_fit(cells)
    assert fit["v_sum_d2"] == pytest.approx(1e-3)
    assert fit["u"] == pytest.approx(0.2) and fit["w"] == pytest.approx(-0.1)
    assert K.counterterm_at(fit, 0.85) == pytest.approx(1e-3 / 0.2 + 0.2 - 0.02)


def test_plain_json_safe():
    x = K.plain({"a": np.float64(1.5), "b": np.arange(3), "c": 1 + 2j, "d": (np.int64(2), float("nan"))})
    assert json.loads(json.dumps(x)) == {"a": 1.5, "b": [0, 1, 2], "c": [1.0, 2.0], "d": [2, None]}


@pytest.mark.skipif(not (D.OUT / "wave1" / "chi4_a0.90.json").exists(), reason="wave 1 results absent")
def test_aggregate_chi4_schema_and_sup_at_one():
    rec = K.aggregate("chi4", None, 4 / math.pi)
    assert all(k in rec for k in D.SCHEMA) and rec["alpha"] is None
    json.dumps(rec)
    row = rec["cells"]["0.90"]
    for ap, c in row["constants"].items():
        assert c["n_raw"] == 1 and c["C_raw"] == pytest.approx(row["T_1"])     # raw sup sits at n = 1
        assert 0.8 < c["kappa_clean"] < 1.2                                     # C_clean ~ A0 16^(3/2 - 2alpha')
    assert 0.1 < row["R_over_gp"] < 0.3                                         # ripple ~ 0.19 (2alpha - 3/2)


@pytest.mark.parametrize("s,alpha", [(0.25 + 3j, 0.9), (0.5 + 0j, 1.0)])
def test_model_term_decay(s, alpha):
    """Single residue term d x^-s (1 - e^-x)^3, exact binomial series: alternating asymptotics and tail exponent."""
    r = K.model_term_check(s, 1.0, alpha, nmax=2048)
    assert r["rel_vs_expansion_last_64"] < 1e-5
    assert r["max_rel_vs_leading_last_half"] < 1e-2
    assert r["block_slope"] == pytest.approx(r["block_slope_pred"], abs=0.01)


def test_model_K1_matches_majorana_reg():
    from riemann_lab import majorana_reg as R
    s = 0.25 + 3j
    a = R.tower_coeffs_model_exact([(s, 1.0)], 0.9, 256)
    b = K.model_tower(s, 1.0, 0.9, 256, K=1)
    assert np.max(np.abs(a - b)) <= 1e-12 * np.max(np.abs(a))
