"""Step 5 (pretentious route) numerics: uncertified floats, evidence not proof.

Checks the relations recorded in docs/plans/step5-pretentious/pretentious_results.json
(produced by pretentious_numerics.py) with loose tolerances, plus small independent
recomputations at x = 1e5.  Nothing here is interval-certified.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
RES_PATH = ROOT / "docs" / "plans" / "step5-pretentious" / "pretentious_results.json"
CHI4 = [0, 1, 0, -1]
XS = ["1e+04", "1e+05", "1e+06", "1e+07"]


@pytest.fixture(scope="module")
def res():
    with open(RES_PATH) as fh:
        return json.load(fh)


def _primes(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = False
    return np.nonzero(s)[0]


def _hardy_Z(t):
    t = mp.mpf(t)
    th = t / 2 * mp.log(4 / mp.pi) + mp.im(mp.loggamma(mp.mpf(3) / 4 + 1j * t / 2))
    return mp.re(mp.exp(1j * th) * mp.dirichlet(mp.mpf(0.5) + 1j * t, CHI4))


def test_label_uncertified(res):
    assert "uncertified" in res["label"]


def test_zeros_match_known_ordinates(res):
    """Uncertified floats: first ordinates of L(s,chi_-4) (PARI lfunzeros: 6.0209489046...)."""
    z = res["zeros_L_chi_minus4"]
    assert len(z) == 15
    known = [6.020948905, 10.24377030, 12.98809801, 16.34260720, 18.29199319]
    for a, b in zip(z, known):
        assert abs(a - b) < 1e-6
    mp.mp.dps = 20
    # Z changes sign across the first ordinate (independent recomputation)
    assert _hardy_Z(z[0] - 0.01) * _hardy_Z(z[0] + 0.01) < 0
    assert all(b > a for a, b in zip(z, z[1:]))


def test_D2_recomputed_x1e5(res):
    """Uncertified floats: direct recomputation of D^2(1e5, t) at the sampled t."""
    p = _primes(100000).astype(np.float64)
    chi = np.where(p % 4 == 1, 1.0, np.where(p % 4 == 3, -1.0, 0.0))
    for k, v in res["sample_x1e5"].items():
        t = float(k)
        d2 = float(np.sum((1 - chi * np.cos(t * np.log(p))) / p))
        assert abs(d2 - v) < 1e-5  # keys rounded to 6 decimals


def test_mertens_sum(res):
    """sum_{p<=x} 1/p - log log x -> M = 0.26149... (uncertified floats)."""
    for k in XS:
        assert abs(res["per_x"][k]["sum_1_over_p_minus_loglogx"] - res["mertens_M"]) < 5e-3


def test_halasz_relation_O1(res):
    """D^2 - (loglog x - log|L(1+1/log x+it)|) is O(1): mean ~ M + prime-power terms,
    spread bounded and non-increasing in x on the recorded range."""
    spreads = []
    for k in XS:
        d = res["per_x"][k]
        assert 0.2 < d["halasz_diff_mean"] < 0.35
        assert d["halasz_diff_max_abs_dev"] < 0.25
        spreads.append(d["halasz_diff_max_abs_dev"])
    assert all(b <= a + 1e-3 for a, b in zip(spreads, spreads[1:]))


def test_halasz_point_check_x1e5():
    """Independent point check of the Halasz relation at x=1e5, t in {0, 6.02, 30}."""
    x = 1e5
    p = _primes(int(x)).astype(np.float64)
    chi = np.where(p % 4 == 1, 1.0, np.where(p % 4 == 3, -1.0, 0.0))
    lx = math.log(x)
    mp.mp.dps = 15
    vals = []
    for t in (0.0, 6.0209489, 30.0):
        d2 = float(np.sum((1 - chi * np.cos(t * np.log(p))) / p))
        logL = float(mp.log(abs(mp.dirichlet(1 + 1 / lx + 1j * t, CHI4))))
        vals.append(d2 - (math.log(lx) - logL))
    assert max(vals) - min(vals) < 0.3
    assert all(0.1 < v < 0.45 for v in vals)


def test_D2_grows_like_loglog(res):
    """min_{t in [1,60]} D^2(x,t) tracks log log x: ratio in [0.8, 1], and
    D^2 - log log x at fixed t is nearly x-independent (uncertified floats)."""
    prev = None
    for k in XS:
        d = res["per_x"][k]
        assert 0.8 < d["D2_min_over_loglogx"] < 1.0
        gap = d["D2_min_t_ge_1"] - d["loglog_x"]
        if prev is not None:
            assert abs(gap - prev) < 0.02
        prev = gap
    g1 = f"{res['zeros_L_chi_minus4'][0]:.6f}"
    gaps = [res["per_x"][k]["D2_at_zero_ordinates"][g1] - res["per_x"][k]["loglog_x"] for k in XS]
    assert max(gaps) - min(gaps) < 0.02


def test_planted_offline_zero_shift(res):
    """Analytic model term, not data (no zero is planted in the computed D).
    Model shift x^{beta-1}/((1-beta)log x): invisible (< 5% of natural t-fluctuation)
    for beta <= 0.75 at x >= 1e5; decreasing in x; -> 0 for every beta < 1."""
    for k in XS[1:]:
        for b in ("0.6", "0.75"):
            assert res["per_x"][k]["planted"][b]["ratio_to_std_window"] < 0.1
    for b in ("0.6", "0.75", "0.9", "0.99"):
        s = [res["per_x"][k]["planted"][b]["shift"] for k in XS]
        assert all(y < x for x, y in zip(s, s[1:]))
        a = res["planted_shift_asymptotic"][b]
        assert a["1e1000"] < 1e-10
    # critical zeros: scale x^{-1/2} negligible vs fluctuation
    assert res["per_x"]["1e+07"]["critical_zero_scale_x^-1/2"] < 1e-3


def test_nit_classical_bound(res):
    """D^2(n^{it},1;x) = log(1+|t|log x) + O(1) for 0.05 <= t <= 1 (|gap| < 0.6),
    but not uniformly up to t = 60 (gap reaches ~ -4.3, i.e. ~ -log t)."""
    for k in XS:
        n = res["per_x"][k]["nit"]
        assert -0.6 < n["D2_minus_log1p_t_logx_min_t_le_1"] and n["D2_minus_log1p_t_logx_max_t_le_1"] < 0.6
        assert n["D2_minus_log1p_t_logx_min_all_t"] < -3.5
        assert n["halasz_diff_max_abs_dev"] < 0.6
