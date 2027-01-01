"""Step 5 (shifted-correlation route) numerics: uncertified floats, evidence not proof.

Checks docs/plans/step5-shifted-corr/shifted_corr_results.json (produced by
shifted_corr_numerics.py) with loose tolerances, plus small independent
recomputations at x = 1e4.  Nothing here is interval-certified.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
RES_PATH = ROOT / "docs" / "plans" / "step5-shifted-corr" / "shifted_corr_results.json"
C2 = 0.66016181584686957


@pytest.fixture(scope="module")
def res():
    with open(RES_PATH) as fh:
        return json.load(fh)


def _eps(h):
    return 0 if h % 2 else (1 if h % 4 == 0 else -1)


def _chi(n):
    r = np.asarray(n) % 4
    return np.where(r == 1, 1, np.where(r == 3, -1, 0))


def _primes(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = False
    return np.nonzero(s)[0]


def _lambda(n):
    lam = np.zeros(n + 1)
    for p in _primes(n):
        q = int(p)
        while q <= n:
            lam[q] = math.log(p)
            q *= int(p)
    return lam


def _mobius(n):
    mu = np.ones(n + 1, dtype=np.int64)
    for p in _primes(n):
        p = int(p)
        mu[::p] *= -1
        mu[:: p * p] = 0
    mu[0] = 0
    return mu


def test_label_uncertified(res):
    assert "uncertified" in res["label"]
    assert res["xmax"] == 10 ** 7


def test_chi_correlation_closed_form_small_x():
    """Exact (integers): sum_{n<=x} chi(n)chi(n+h) = eps(h) floor((x+1)/2), computed here."""
    X = 5000
    n = np.arange(1, X + 1)
    for h in range(1, 21):
        cs = np.cumsum(_chi(n) * _chi(n + h))
        assert np.array_equal(cs, _eps(h) * ((n + 1) // 2))


def test_chi_correlation_json(res):
    cc = res["chi_corr_exact"]
    assert cc["all_match"]
    for h, v in cc["per_h"].items():
        assert v["eps"] == _eps(int(h))
        for d, s in v["S_at_decades"].items():
            assert s == _eps(int(h)) * ((int(d) + 1) // 2)


def test_twisted_identity_and_recompute(res):
    """C(h;x) = eps(h) sum_{n odd} Lambda(n)Lambda(n+h); recompute C(h;1e4) from scratch."""
    ti = res["twisted_identity"]
    assert ti["max_rel_dev_h_le_20"] < 1e-12
    assert ti["max_abs_C_odd_h"] == 0.0
    X = 10 ** 4
    j = res["x_grid"].index(X)
    lam = _lambda(X + 40)
    a = lam * _chi(np.arange(X + 41))
    for h in range(1, 21):
        c = float(np.dot(a[1 : X + 1], a[1 + h : X + 1 + h]))
        odd = np.arange(1, X + 1) % 2 == 1
        u = float(np.dot(lam[1 : X + 1][odd], lam[1 + h : X + 1 + h][odd]))
        assert abs(c - _eps(h) * u) < 1e-6
        assert abs(c - res["C_small_h_grid"][str(h)][j]) < 1e-6 * max(1.0, abs(c))
        if h % 2:
            assert c == 0.0


def test_singular_series(res):
    p = _primes(10 ** 6)[1:]
    c2 = float(np.prod(1 - 1.0 / (p - 1.0) ** 2))
    assert abs(c2 - C2) < 1e-5
    ph = res["twin_twisted"]["per_h"]
    assert abs(ph["2"]["S_HL"] - 2 * C2) < 1e-12
    assert abs(ph["6"]["S_HL"] - 4 * C2) < 1e-12
    assert abs(ph["30"]["S_HL"] - 2 * C2 * 2 * 4 / 3) < 1e-12
    assert abs(ph["210"]["S_HL"] - 2 * C2 * 2 * (4 / 3) * (6 / 5)) < 1e-12
    for h, v in ph.items():
        assert v["eps"] == _eps(int(h))
        for d in v["C_at_decades"]:
            pred = v["eps"] * v["S_HL"] * int(d)
            assert abs(v["C_at_decades"][d] - pred - v["E_at_decades"][d]) < 1e-6 * int(d)
        # twisted main term is seen: relative error below 5% at x = 1e7
        assert v["rel_err_at_decades"]["10000000"] < 0.05


def test_mobius_recompute(res):
    X = 10 ** 4
    mu = _mobius(X + 20) * _chi(np.arange(X + 21))
    mob = res["mobius_liouville"]["mu"]
    for h in range(1, 11):
        s = int(np.dot(mu[1 : X + 1], mu[1 + h : X + 1 + h]))
        assert s == mob[str(h)]["at_decades"][str(X)]
        if h % 2:
            assert s == 0 and mob[str(h)]["identically_zero"]
    for h in range(1, 11, 2):
        assert res["mobius_liouville"]["lambda"][str(h)]["identically_zero"]


def test_variance_grows(res):
    for name in ("H=x^(1/3)", "H=x^(1/2)"):
        V = res["variance"][name]["V"]
        assert V[-1] > V[0] > 0
        # no better than square-root cancellation per lag: rms |E| grows at least like x^0.4
        assert res["variance"][name]["exp_rms_E"] > 0.4


def test_planted_consistency(res):
    pl = res["planted"]
    assert pl["fft_max_abs_err_vs_direct"] < 1e-3
    obs = res["planted_observed"]
    for g in (6.02, 10.0):
        r = [pl["runs"][f"b={b},g={g}"] for b in (0.6, 0.75, 0.9)]
        rat = [x["H=x^(1/2)"]["ratio_rms_shift_to_rms_E_even"] for x in r]
        assert rat[0] < rat[1] < rat[2]
        assert rat[0] < 1.0 < rat[2]
        for x in r:
            # quadratic m*m term close to 2 x^{2b-1}/(2b-1)
            assert 0.5 < x["shift_mm_h"]["2"] / x["mm_analytic_2x^(2b-1)/(2b-1)"] < 2.0
            assert x["H=x^(1/2)"]["V_planted_over_V_obs"] > 0.9
    assert obs["H=x^(1/2)"]["H"] == int(math.isqrt(10 ** 7))


# ---------------------------------------------------------------- S3 predictions P1-P3
S3_PATH = ROOT / "docs" / "plans" / "step5-shifted-corr" / "s3_predictions_results.json"
GAMMA0 = 6.0209


@pytest.fixture(scope="module")
def s3():
    with open(S3_PATH) as fh:
        return json.load(fh)


def _planted(N, lam, beta):
    n = np.arange(N + 1, dtype=float)
    n[0] = 1.0
    out = lam * (-2.0 * n ** (beta - 1) * np.cos(GAMMA0 * np.log(n)))
    out[0::2] = 0.0
    return out


def test_s3_small_x_recompute(s3):
    """Naive recomputation at x = 1e4 of V(x,H), Delta V, C(h), Delta C(h), R(x) against the JSON."""
    sm = s3["small_x"]
    X = sm["x"]
    assert X == 10 ** 4
    N = X + X // 60 + 2
    lam = _lambda(N)
    f = lam * _chi(np.arange(N + 1))
    F = np.concatenate([[0.0], np.cumsum(f[1:])])
    for h in (2, 4, 7):
        c = sum(f[n] * f[n + h] for n in range(1, X + 1))
        assert abs(c - sm["C_true"][str(h)]) < 1e-6 * max(1.0, abs(c))
    for beta in (0.6, 0.9):
        fp = f + _planted(N, lam, beta)
        Fp = np.concatenate([[0.0], np.cumsum(fp[1:])])
        d = sm["beta"][str(beta)]
        for row in d["rows"][::3]:
            H = row["H"]
            A = np.array([F[y + H] - F[y] for y in range(1, X + 1)])
            Ap = np.array([Fp[y + H] - Fp[y] for y in range(1, X + 1)])
            assert abs(A @ A - row["V_true"]) < 1e-8 * row["V_true"]
            assert abs((Ap @ Ap - A @ A) - row["dV"]) < 1e-7 * (Ap @ Ap)
        for h in (2, 3, 6):
            dc = float(fp[1 : X + 1] @ fp[1 + h : X + 1 + h] - f[1 : X + 1] @ f[1 + h : X + 1 + h])
            assert abs(dc - d["P2"]["dC"][str(h)]) < 1e-6 * max(1.0, abs(dc))
    x = sm["P3"]["x_grid"][0]
    R = sum((F[(11 * y) // 10] - F[y]) ** 2 for y in range(x, 2 * x)) / x ** 2
    assert abs(R - sm["P3"]["R_true"][0]) < 1e-9 * R


def test_s3_P1_variance(s3):
    m = s3["main"]
    assert m["x"] == 10 ** 7 and "uncertified" in s3["label"]
    b9 = m["beta"]["0.9"]
    for r in b9["rows"]:
        if 150 <= r["H"] <= 10 ** 7 // 60:
            assert abs(r["ratio_dV_over_H2Z1"] - 1) < 0.10
    # small-H failure: missing h = 0 diagonal, ratio ~ 1 + (log x - 1)/H
    assert b9["rows"][0]["ratio_dV_over_H2Z1"] > 10
    # beta = 0.6: cross term with the true zero 1/2 + 6.0209i is ~ +50% of the b-b part
    assert all(0.3 < r["cross_over_Vbb"] < 0.7 for r in m["beta"]["0.6"]["rows"])
    assert 60 < b9["Hstar_numeric"] < 160
    assert 3e3 < m["beta"]["0.75"]["Hstar_numeric"] < 8e3
    assert m["beta"]["0.6"]["Hstar_numeric"] is None  # no crossover up to H = x/60
    assert m["V_true_band_1e2_1e5"]["width"] < 2.0


def test_s3_P2_shifts(s3):
    m = s3["main"]
    p = m["beta"]["0.9"]["P2"]
    assert p["all_even_positive"] and p["max_abs_dC_odd"] == 0.0
    for h in (2, 4, 6, 10):
        assert abs(p["dC_over_S_Z1"][str(h)] - 1) < 0.05
    assert abs(p["ratio_2_4_6"][1] - 1) < 0.05 and abs(p["ratio_2_4_6"][2] - 2) < 0.1
    assert abs(m["C2_over_C4_true"] + 1) < 0.05


def test_s3_P3_plancherel(s3):
    p3 = s3["main"]["P3"]
    assert abs(p3["slope_true"]) < 0.1
    for b in ("0.75", "0.9"):
        pl = p3["planted"][b]
        assert abs(pl["slope_planted"] - pl["predicted_slope"]) < 0.06
    assert p3["planted"]["0.6"]["slope_planted"] < 0.1  # range too short at beta = 0.6


# ---------------------------------------------------------------- S4 controls O8', O8, O8''
O8_PATH = ROOT / "docs" / "plans" / "step5-shifted-corr" / "o8_controls_results.json"


@pytest.fixture(scope="module")
def o8():
    with open(O8_PATH) as fh:
        return json.load(fh)


def _dconv(a, b, n):
    c = np.zeros(n + 1)
    for d in range(1, n + 1):
        if a[d] != 0:
            c[d::d][: n // d] += a[d] * b[1 : n // d + 1]
    return c


def _dinv(a, n):
    inv, acc = np.zeros(n + 1), np.zeros(n + 1)
    for d in range(1, n + 1):
        inv[d] = 1.0 / a[1] if d == 1 else -acc[d] / a[1]
        if inv[d] != 0 and 2 * d <= n:
            acc[2 * d :: d] += inv[d] * a[2 : n // d + 1]
    return inv


def test_o8prime_json(o8):
    assert "uncertified" in o8["label"] and o8["xmax"] == 10 ** 7
    xs = o8["x_grid"]
    for b, d in o8["O8prime"].items():
        b0 = float(b)
        assert d["max_abs_f_n_le_1e6"] <= 1 + 1e-12 and d["max_abs_muF_n_le_1e6"] <= 1 + 1e-12
        assert d["sieve_vs_convolution_maxdiff_f"] < 1e-12 and d["sieve_vs_inverse_maxdiff_muF"] < 1e-12
        assert d["max_abs_LambdaF_over_Lambda"] <= 1 + 1e-12
        assert abs(d["dpsi_over_xb0"][-1] + 1 / b0) < 0.01 * (1 / b0)
        for h, r in d["transfer_ratio"].items():
            assert max(r) < 0.01  # bound holds with > 100x slack
        for h in ("2", "6"):
            v = d["dC_over_xb0"][h]
            assert abs(v[-1] / v[xs.index(10 ** 6)] - 1) < 0.02
        # smoothed partial sums reproduce the exact continuation and its sign change at b0
        for row in d["F_real_axis"]["rows"]:
            assert abs(row["smoothed"][-1] - row["exact"]) < 1e-5
        sg = [(r["sigma"] - b0, r["smoothed"][-1]) for r in d["F_real_axis"]["rows"]]
        assert all(v < 0 for s, v in sg if s < -1e-9) and all(v > 0 for s, v in sg if s > 1e-9)


def test_o8_json(o8):
    D2 = {"0.6": 0.62, "0.75": 0.85, "0.9": 1.39}  # s4 values = partial sums at x = 1e7
    for b, d in o8["O8"].items():
        b0 = float(b)
        assert d["max_abs_E1"] <= 1.0
        assert d["max_abs_LambdaF_minus_abs_Lambdachi"] == 0.0
        assert abs(d["D2"][-1] - D2[b]) < 0.01
        assert abs(d["dpsi_over_xb0"][-1] + 1 / b0) < 0.01 * (1 / b0)
        assert all(max(r) < 0.01 for r in d["transfer_ratio"].values())
        assert all(1.0 < c < 1.25 for c in d["countS_over_asymp"])
        rows = d["F_real_axis"]["rows"]
        for r in rows:
            if r["euler_with_tail"] is not None and r["sigma"] - b0 >= 0.05:
                assert abs(r["smoothed"][-1] / r["euler_with_tail"] - 1) < 0.02
            if r["sigma"] < b0 - 1e-9:
                assert r["smoothed"][-1] < 0
    # at b0 = 0.9 the partial sum 1.39 is not the limit (tail ~ E1((1-b0) log x) ~ 0.085)
    assert o8["O8"]["0.9"]["D2_limit_est"] > 1.45


def test_o8pp_json(o8):
    exp = {"2": 0.6942, "3": 0.8791, "4": 0.9468, "5": 0.9752, "8": 0.9971}
    for dd, e in o8["O8pp"].items():
        assert abs(e["beta0"] - exp[dd]) < 1e-4
        assert max(e["F_abs_at_zeros"]) < 1e-25 and min(e["L_abs_at_zeros"]) > 0.1
        assert e["max_re_other_zeros"] < 0 and e["periodic"] and e["period_sum"] == 0
        assert e["max_abs_f"] == 1.0 and e["not_periodic_mod_half"]
    assert abs(o8["O8pp"]["2"]["beta0"] - math.log2((1 + 5 ** 0.5) / 2)) < 1e-12


def test_o8pp_exact_small():
    """Exact (integers): f_d = chi * c_d is periodic mod 2^{d+2}, |f_d| <= 1, period sums 0; root of P_d."""
    import mpmath as mp

    n0 = 4096
    chi = _chi(np.arange(n0 + 1)).astype(float)
    for d in (2, 3, 4, 8):
        c = np.zeros(n0 + 1)
        c[1] = 1
        for k in range(1, d + 1):
            c[2 ** k] = -1
        f = _dconv(chi, c, n0).astype(np.int64)
        per = 2 ** (d + 2)
        assert np.array_equal(f[1 + per :], f[1 : n0 + 1 - per])
        assert f[1 : per + 1].sum() == 0 and np.max(np.abs(f)) == 1
        z = mp.findroot(lambda t: 1 - sum(t ** k for k in range(1, d + 1)), 0.6)
        b0 = -mp.log(z, 2)
        for k in (0, 1):
            s = b0 + 2j * mp.pi * k / mp.log(2)
            assert abs(1 - sum(mp.power(2, -j * s) for j in range(1, d + 1))) < 1e-12


def test_o8prime_bounds_small_exact():
    """n <= 1e4: f = chi * (mu_K n^{b0-1}), mu_K = (1*chi)^{-1}, by literal convolution; |f| <= 1, |mu_F| <= 1."""
    n0 = 10 ** 4
    chi = _chi(np.arange(n0 + 1)).astype(float)
    one = np.ones(n0 + 1)
    one[0] = 0
    muK = _dinv(_dconv(one, chi, n0), n0)
    assert muK[5] == -2 and muK[25] == 1 and muK[9] == -1 and muK[2] == -1 and muK[3] == 0
    nn = np.arange(1, n0 + 1, dtype=float)
    for b0 in (0.6, 0.75, 0.9):
        g = np.zeros(n0 + 1)
        g[1:] = muK[1:] * nn ** (b0 - 1)
        f = _dconv(chi, g, n0)
        assert np.max(np.abs(f[1:])) <= 1 + 1e-12
        assert abs(f[2] + 2 ** (b0 - 1)) < 1e-12 and abs(f[5] - (1 - 2 * 5 ** (b0 - 1))) < 1e-12
        muF = _dinv(f, 3000)
        assert np.max(np.abs(muF[1:])) <= 1 + 1e-9
