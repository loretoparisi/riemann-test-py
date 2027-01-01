#!/usr/bin/env python3
"""Test the falsifiable predictions P1-P3 of s3-explicit-formula-dictionary.md (section 7).

Uncertified floats (IEEE doubles); evidence, not proof.  chi = chi_{-4}, x <= 1e7.

Definitions (exact, as implemented):
  f(n)      = Lambda(n) chi(n)                                  (true data)
  f~(n)     = f(n) + Lambda(n) 1_{n odd} b(n)                   (planted data)
  b(n)      = -2 n^{beta0-1} cos(gamma0 log n),  gamma0 = 6.0209
  F(t)      = sum_{n<=t} f(n)   (psi(t, chi));   F~ likewise
  A(y)      = F(y+H) - F(y) = sum_{y<n<=y+H} f(n)
  V(x,H)    = sum_{y=1}^{x} A(y)^2                  (mean square of short sums,
              = sum_{|h|<H}(H-|h|) C(h) up to edge terms; not normalised by x)
  Delta V   = V~ - V = sum_y A_b(y)^2 + 2 sum_y A(y) A_b(y),  A_b = A~ - A
  Z1(x)     = 2 x^{2b-1}/(2b-1) + 2 Re(x^{2rho-1}/(2rho-1))     (s3, section 3)
  C(h)      = sum_{n<=x} f(n) f(n+h),  Delta C(h) = C~(h) - C(h)
  R(x)      = (1/x^2) sum_{y=x}^{2x-1} (F(floor(1.1 y)) - F(y))^2
              (integer-step Riemann sum for int_x^{2x} |psi(1.1y)-psi(y)|^2 dy / x^2)

P1 prediction: Delta V = H^2 Z1(x) (1 +- 10%) for H <= x/60; crossover H* (V~ = 2V) at x=1e7
   ~ 1e2 (b=0.9), 5e3 (0.75), 1.5e5 (0.6); V/(H x log(x/H)) in a band of width < 2 for 1e2<=H<=1e5.
P2 prediction (b=0.9, x=1e7): Delta C(h) ~ S(h) Z1 > 0 for even h, ~0 for odd h,
   Delta C(2):(4):(6) ~ 1:1:2; C(2)/C(4) ~ -1.
P3 prediction: log-log slope of R on true data |s| < 0.1 over x in [1e5, 1e7/2.2];
   planted slope ~ 2 b - 1.

Usage: OMP_NUM_THREADS=1 python s3_predictions_check.py [--xmax 1e7]
Writes s3_predictions_results.json next to this file.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from shifted_corr_numerics import C2, chi4_arr, fit_exponent, hl_series, primes_upto, von_mangoldt  # noqa: E402

OUT = os.path.join(HERE, "s3_predictions_results.json")
GAMMA0 = 6.0209
BETAS = (0.6, 0.75, 0.9)


def Z1(x: float, beta: float, gamma: float = GAMMA0) -> float:
    rho = complex(beta, gamma)
    return 2 * x ** (2 * beta - 1) / (2 * beta - 1) + 2 * (x ** (2 * rho - 1) / (2 * rho - 1)).real


def planted_part(N: int, lam: np.ndarray, beta: float, gamma: float = GAMMA0) -> np.ndarray:
    """Lambda(n) 1_{n odd} b(n) for n = 0..N."""
    n = np.arange(N + 1, dtype=float)
    n[0] = 1.0
    ln = np.log(n)
    b = -2.0 * np.exp((beta - 1) * ln) * np.cos(gamma * ln)
    out = lam[: N + 1] * b
    out[0::2] = 0.0
    return out


def cum(f: np.ndarray) -> np.ndarray:
    """F[t] = sum_{n<=t} f(n), t = 0..len-1 (f[0] = 0)."""
    return np.cumsum(f)


def short_sums(F: np.ndarray, x: int, H: int) -> np.ndarray:
    """A(y) = F(y+H) - F(y) for y = 1..x."""
    return F[1 + H : x + 1 + H] - F[1 : x + 1]


def variance_block(F, Fb, x, Hs):
    """V, Delta V, the b-b part and the cross part, for each H."""
    rows = []
    for H in Hs:
        A = short_sums(F, x, H)
        Ab = short_sums(Fb, x, H)
        V = float(A @ A)
        Vbb = float(Ab @ Ab)
        cross = float(2.0 * (A @ Ab))
        rows.append({"H": int(H), "V_true": V, "V_bb": Vbb, "V_cross": cross, "dV": Vbb + cross})
    return rows


def corr(f, g, x, h):
    return float(f[1 : x + 1] @ g[1 + h : x + 1 + h])


def R_stat(F, x):
    y = np.arange(x, 2 * x, dtype=np.int64)
    d = F[(11 * y) // 10] - F[y]
    return float(d @ d) / x ** 2


def log_interp_cross(Hs, ratios, level=2.0):
    """First H where ratio crosses `level` (log-log linear interpolation), or None."""
    for i in range(len(Hs) - 1):
        r0, r1 = ratios[i], ratios[i + 1]
        if (r0 - level) * (r1 - level) <= 0 and r0 != r1:
            l0, l1 = math.log(r0), math.log(r1)
            t = (math.log(level) - l0) / (l1 - l0)
            return float(math.exp(math.log(Hs[i]) + t * (math.log(Hs[i + 1]) - math.log(Hs[i]))))
    return None


def run(X: int, small: bool = False):
    t0 = time.time()
    HMAX = X // 60
    N = X + HMAX + 2
    primes = primes_upto(N)
    lam = von_mangoldt(N, primes)
    f = lam * chi4_arr(N)
    F = cum(f)
    Hs = sorted(set(int(round(v)) for v in np.logspace(0, math.log10(HMAX), 25 if not small else 8)))
    small_p = primes[primes < 10 ** 5].tolist()
    res = {"x": X, "H_grid": Hs, "beta": {}}

    # true correlations C(h), h = 1..12
    Ct = {h: corr(f, f, X, h) for h in range(1, 13)}
    res["C_true"] = {str(h): v for h, v in Ct.items()}
    res["C2_over_C4_true"] = Ct[2] / Ct[4]

    # P3 x-grid
    x3max = int(X / 2.2)
    x3min = max(10 ** 5 if not small else 500, 1)
    xs3 = sorted(set(int(round(v)) for v in np.logspace(math.log10(x3min), math.log10(x3max), 16)))
    R_true = [R_stat(F, x) for x in xs3]
    res["P3"] = {"x_grid": xs3, "R_true": R_true, "slope_true": fit_exponent(xs3, R_true), "planted": {}}

    for beta in BETAS:
        fb = planted_part(N, lam, beta)
        Fb = cum(fb)
        z1 = Z1(X, beta)
        sum_b2 = float(np.sum((2.0 * np.arange(1, X + 1, dtype=float) ** (beta - 1)
                               * np.cos(GAMMA0 * np.log(np.arange(1, X + 1, dtype=float)))) ** 2))
        diag = float(np.sum(fb[1 : X + 1] ** 2))  # sum Lambda^2 1_odd b^2  (h = 0 term)
        rows = variance_block(F, Fb, X, Hs)
        for r in rows:
            H = r["H"]
            r["pred_H2Z1"] = H * H * z1
            r["ratio_dV_over_H2Z1"] = r["dV"] / (H * H * z1)
            r["ratio_Vbb_over_H2Z1"] = r["V_bb"] / (H * H * z1)
            r["cross_over_Vbb"] = r["V_cross"] / r["V_bb"]
            r["V_planted_over_V_true"] = (r["V_true"] + r["dV"]) / r["V_true"]
            r["V_true_over_HxlogxH"] = r["V_true"] / (H * X * math.log(X / H))
            # diagnostic only (not a tuned prediction): add the h = 0 diagonal H * sum Lambda^2 1_odd b^2
            r["ratio_dV_over_H2Z1_plus_H_diag"] = r["dV"] / (H * H * z1 + H * diag)
        Hstar = log_interp_cross(Hs, [r["V_planted_over_V_true"] for r in rows])
        within = [r["H"] for r in rows if abs(r["ratio_dV_over_H2Z1"] - 1) <= 0.10]
        # P2
        Cp = {h: corr(f + fb, f + fb, X, h) for h in range(1, 13)}
        dC = {h: Cp[h] - Ct[h] for h in range(1, 13)}
        bb = {h: corr(fb, fb, X, h) for h in range(1, 13)}
        S = {h: hl_series(h, small_p) for h in range(1, 13)}
        p2 = {
            "dC": {str(h): dC[h] for h in dC},
            "dC_bb": {str(h): bb[h] for h in bb},
            "dC_cross": {str(h): dC[h] - bb[h] for h in dC},
            "S_HL": {str(h): S[h] for h in S},
            "dC_over_S_Z1": {str(h): (dC[h] / (S[h] * z1) if S[h] else None) for h in dC},
            "ratio_2_4_6": [1.0, dC[4] / dC[2], dC[6] / dC[2]],
            "max_abs_dC_odd": max(abs(dC[h]) for h in range(1, 13, 2)),
            "all_even_positive": all(dC[h] > 0 for h in range(2, 13, 2)),
        }
        # P3 planted
        Rp = [R_stat(F + Fb, x) for x in xs3]
        Rb = [R_stat(Fb, x) for x in xs3]
        res["P3"]["planted"][str(beta)] = {
            "R_planted": Rp, "R_b_only": Rb,
            "slope_planted": fit_exponent(xs3, Rp), "slope_b_only": fit_exponent(xs3, Rb),
            "predicted_slope": 2 * beta - 1,
            "slope_planted_top_half": fit_exponent(xs3[len(xs3) // 2 :], Rp[len(xs3) // 2 :]),
        }
        res["beta"][str(beta)] = {
            "Z1": z1, "Z1_nonosc": 2 * X ** (2 * beta - 1) / (2 * beta - 1), "sum_b2_n_le_x": sum_b2,
            "diag_sum_Lambda2_odd_b2": diag, "rows": rows, "Hstar_numeric": Hstar,
            "Hstar_predicted": {0.6: 1.5e5, 0.75: 5e3, 0.9: 1e2}[beta],
            "H_within_10pct": within, "P2": p2,
        }
        del fb, Fb
        print(f"beta={beta} H*={Hstar} t={time.time()-t0:.1f}s", flush=True)
    band = [r["V_true_over_HxlogxH"] for r in res["beta"]["0.9"]["rows"] if 100 <= r["H"] <= 10 ** 5]
    res["V_true_band_1e2_1e5"] = {"min": min(band) if band else None, "max": max(band) if band else None,
                                  "width": (max(band) / min(band)) if band else None}
    res["runtime_s"] = time.time() - t0
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=float, default=1e7)
    args = ap.parse_args()
    out = {"label": "uncertified floats (IEEE double sums); evidence not proof",
           "gamma0": GAMMA0, "betas": list(BETAS), "C2": C2,
           "main": run(int(args.xmax)), "small_x": run(10 ** 4, small=True)}
    with open(OUT, "w") as fh:
        json.dump(out, fh, indent=1)
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
