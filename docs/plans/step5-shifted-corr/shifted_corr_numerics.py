#!/usr/bin/env python3
"""Shifted-correlation numerics for chi = chi_{-4}  (uncertified floats).

Evidence, not proof.  All sums are IEEE doubles (integers where exact); nothing
here is interval-certified.

Scout question: does an unconditional power-saving estimate for
sum_{n<=x} f(n) conj f(n+h) constrain zeros of L(s,chi) with Re s bounded away from 1?

Computes:
  1. Exact closed form of S(h;x) = sum_{n<=x} chi(n) chi(n+h), h = 1..20, for all x <= XMAX.
  2. C(h;x) = sum_{n<=x} Lambda(n)chi(n) Lambda(n+h)chi(n+h) versus the twisted
     Hardy-Littlewood prediction eps(h) * S_HL(h) * x, where eps(h) = 0 (h odd),
     +1 (h = 0 mod 4), -1 (h = 2 mod 4).  Exact identity checked:
     C(h;x) = eps(h) * sum_{n<=x, n odd} Lambda(n)Lambda(n+h).
     Relative errors and fitted exponents of the running max |E|, E = C - pred*x.
  3. V(x,H) = sum_{h<=H} |C(h;x) - pred(h) x|^2 for H = x^{1/3}, x^{1/2}; growth exponent.
     Also the h-averaged signed sum A(x,H) = sum_{h<=H} (C(h;x) - pred(h) x).
  4. Moebius / Liouville twisted correlations for h = 1..10.
  5. Planted-zero model f~(n) = Lambda(n)chi(n) + m(n),
        m(n) = -2 cos(g log n) (n^{b-1} + n^{-b})   (n >= 2)
     (explicit-formula density of the quadruple b +- ig, 1-b +- ig), b in {0.6,0.75,0.9},
     g in {6.02, 10}.  Shift of C(h;1e7) and of V, A, relative to observed fluctuations.
     All lags h <= H computed at once by FFT correlation (checked against direct sums).

Usage:  OMP_NUM_THREADS=1 python shifted_corr_numerics.py [--xmax 1e7]
Writes shifted_corr_results.json next to this file.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import time

import numpy as np
from scipy import fft as sfft

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "shifted_corr_results.json")
C2 = 0.66016181584686957  # twin-prime constant prod_{p>2} (1 - 1/(p-1)^2)


# ----------------------------------------------------------------- sieves
def primes_upto(n: int) -> np.ndarray:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i :: 2 * i] = False
    return np.nonzero(s)[0].astype(np.int64)


def chi4_arr(n: int) -> np.ndarray:
    """chi_{-4}(k) for k = 0..n as int8."""
    k = np.arange(n + 1) % 4
    return np.where(k == 1, 1, np.where(k == 3, -1, 0)).astype(np.int8)


def von_mangoldt(n: int, primes: np.ndarray) -> np.ndarray:
    lam = np.zeros(n + 1)
    for p in primes:
        lp = math.log(p)
        q = int(p)
        while q <= n:
            lam[q] = lp
            q *= int(p)
    return lam


def mobius_liouville(n: int, primes: np.ndarray):
    mu = np.ones(n + 1, dtype=np.int8)
    lio = np.ones(n + 1, dtype=np.int8)
    for p in primes:
        p = int(p)
        mu[::p] *= -1
        q = p
        while q <= n:
            lio[::q] *= -1
            q *= p
        if p * p <= n:
            mu[:: p * p] = 0
    mu[0] = 0
    lio[0] = 0
    return mu, lio


def eps(h: int) -> int:
    return 0 if h % 2 else (1 if h % 4 == 0 else -1)


def hl_series(h: int, primes_small) -> float:
    """Untwisted Hardy-Littlewood singular series S(h) for even h (0 for odd h)."""
    if h <= 0 or h % 2:
        return 0.0
    s = 2 * C2
    m = h
    while m % 2 == 0:
        m //= 2
    for p in primes_small:
        if p * p > m:
            break
        if m % p == 0:
            s *= (p - 1) / (p - 2)
            while m % p == 0:
                m //= p
    if m > 1:
        s *= (m - 1) / (m - 2)
    return s


def fit_exponent(xs, ys):
    """Least-squares slope of log ys vs log xs (ys > 0)."""
    lx, ly = np.log(np.asarray(xs, float)), np.log(np.asarray(ys, float))
    A = np.vstack([lx, np.ones_like(lx)]).T
    slope, icpt = np.linalg.lstsq(A, ly, rcond=None)[0]
    return float(slope)


def running_max_abs(v):
    return np.maximum.accumulate(np.abs(v))


# ----------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=float, default=1e7)
    args = ap.parse_args()
    t0 = time.time()
    X = int(args.xmax)
    HMAX = int(math.isqrt(X))  # x^{1/2} at xmax
    N = X + HMAX + 2
    primes = primes_upto(N)
    chi = chi4_arr(N)
    lam = von_mangoldt(N, primes)
    a = lam * chi  # Lambda chi
    res = {
        "label": "uncertified floats (IEEE double sums; integer sums exact); evidence not proof",
        "xmax": X,
        "hmax": HMAX,
        "C2": C2,
    }
    # log-spaced x grid, including exact decades
    xg = sorted(set(int(round(v)) for v in np.logspace(4, math.log10(X), 31)) | {10 ** k for k in range(4, int(math.log10(X)) + 1)})
    xg = np.array(xg, dtype=np.int64)
    res["x_grid"] = xg.tolist()
    decades = [10 ** k for k in range(4, int(round(math.log10(X))) + 1)]

    # ---- 1. chi correlations: exact closed form for all x <= X
    one = {}
    chi_i = chi.astype(np.int64)
    oddcount = (np.arange(X + 1) + 1) // 2  # #{odd n <= x}
    for h in range(1, 21):
        cs = np.cumsum(chi_i[: X + 1] * chi_i[h : X + 1 + h])
        closed = eps(h) * oddcount
        one[str(h)] = {
            "eps": eps(h),
            "all_x_match": bool(np.array_equal(cs, closed)),
            "S_at_decades": {str(d): int(cs[d]) for d in decades},
        }
    res["chi_corr_exact"] = {
        "closed_form": "S(h;x) = eps(h) * floor((x+1)/2); eps = 0 (h odd), +1 (h=0 mod 4), -1 (h=2 mod 4)",
        "per_h": one,
        "all_match": all(v["all_x_match"] for v in one.values()),
    }
    print(f"[1] chi corr exact: {res['chi_corr_exact']['all_match']}  t={time.time()-t0:.1f}s", flush=True)

    # ---- 2/3. twisted Lambda correlations for h <= HMAX
    S_idx = np.nonzero(a[: X + 1])[0]  # support n <= X
    aS = a[S_idx]
    pos = np.searchsorted(S_idx, xg, side="right") - 1  # last support index <= x
    small_p = primes[primes < 10 ** 5].tolist()
    SHL = np.array([hl_series(h, small_p) for h in range(HMAX + 1)])
    pred = np.array([eps(h) * SHL[h] if h else 0.0 for h in range(HMAX + 1)])
    Cmat = np.zeros((HMAX + 1, len(xg)))
    for h in range(1, HMAX + 1):
        if h % 2:
            Cmat[h] = 0.0  # exact (see identity check below)
            continue
        cs = np.cumsum(aS * a[S_idx + h])
        Cmat[h] = cs[pos]
    Emat = Cmat - pred[:, None] * xg[None, :].astype(float)
    print(f"[2] C(h;x) h<={HMAX} done  t={time.time()-t0:.1f}s", flush=True)

    # identity checks for h <= 20 at all grid x (odd h: C = 0 exactly; even: eps * untwisted odd-n sum)
    odd_mask = (S_idx % 2 == 1)
    ident = {}
    max_rel = 0.0
    for h in range(1, 21):
        twisted = np.cumsum(aS * a[S_idx + h])[pos]
        untw = np.cumsum(np.where(odd_mask, lam[S_idx] * lam[S_idx + h], 0.0))[pos]
        diff = np.abs(twisted - eps(h) * untw)
        scale = np.maximum(1.0, np.abs(untw))
        max_rel = max(max_rel, float(np.max(diff / scale)))
        if h % 2:
            ident[str(h)] = float(np.max(np.abs(twisted)))
    res["twisted_identity"] = {
        "statement": "C(h;x) = eps(h) * sum_{n<=x, n odd} Lambda(n)Lambda(n+h) (exact; chi(n)chi(n+h) = eps(h) for odd n)",
        "max_rel_dev_h_le_20": max_rel,
        "max_abs_C_odd_h": max(ident.values()),
    }

    # per-h table for h in 2..20 even, plus a few larger
    hs_report = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 30, 210]
    per_h = {}
    for h in hs_report:
        E = Emat[h]
        rel = np.abs(E) / (SHL[h] * xg)
        rm = running_max_abs(E)
        per_h[str(h)] = {
            "eps": eps(h),
            "S_HL": SHL[h],
            "C_at_decades": {str(d): float(Cmat[h][list(xg).index(d)]) for d in decades},
            "E_at_decades": {str(d): float(E[list(xg).index(d)]) for d in decades},
            "rel_err_at_decades": {str(d): float(rel[list(xg).index(d)]) for d in decades},
            "exp_runmax_absE": fit_exponent(xg, rm),
            "saving_exponent": 1.0 - fit_exponent(xg, rm),
            "exp_absE_raw": fit_exponent(xg, np.abs(E) + 1.0),
        }
    res["twin_twisted"] = {
        "pred": "pred(h) = eps(h) * 2 C2 prod_{p|h, p>2} (p-1)/(p-2);  E = C(h;x) - pred(h) x",
        "per_h": per_h,
    }
    # C(h; x) for h <= 20 at all grid points, for the test recomputation
    res["C_small_h_grid"] = {str(h): Cmat[h].tolist() for h in range(1, 21)}
    even = np.arange(2, HMAX + 1, 2)
    sav = []
    for h in even[even <= 200]:
        sav.append(1.0 - fit_exponent(xg, running_max_abs(Emat[h])))
    res["twin_twisted"]["saving_exponent_h_le_200_even"] = {
        "median": float(np.median(sav)), "min": float(np.min(sav)), "max": float(np.max(sav)), "n": len(sav)}

    # ---- 3. averaged variance and signed average
    Vrec = {}
    for name, th in (("H=x^(1/3)", 1 / 3), ("H=x^(1/2)", 1 / 2)):
        Vs, As, Hs, rms = [], [], [], []
        for j, x in enumerate(xg):
            H = int(math.floor(x ** th + 1e-9))
            E = Emat[1 : H + 1, j]
            Vs.append(float(np.sum(E ** 2)))
            As.append(float(np.sum(E)))
            Hs.append(H)
            ne = H // 2
            rms.append(math.sqrt(Vs[-1] / max(ne, 1)))
        Vrec[name] = {
            "H": Hs,
            "V": Vs,
            "A_signed_sum": As,
            "rms_E_even_h": rms,
            "exp_V": fit_exponent(xg, Vs),
            "exp_V_over_H": fit_exponent(xg, np.array(Vs) / np.array(Hs)),
            "exp_V_over_H_xlog2": fit_exponent(xg, np.array(Vs) / (np.array(Hs) * xg * np.log(xg) ** 2)),
            "exp_rms_E": fit_exponent(xg, rms),
            "exp_runmax_absA": fit_exponent(xg, running_max_abs(np.array(As))),
        }
    res["variance"] = Vrec
    print(f"[3] variance done  t={time.time()-t0:.1f}s", flush=True)

    # ---- 4. Moebius / Liouville twisted correlations
    mu, lio = mobius_liouville(N, primes)
    mob = {}
    for nm, arr in (("mu", mu), ("lambda", lio)):
        f = (arr.astype(np.int64) * chi_i)
        d = {}
        for h in range(1, 11):
            cs = np.cumsum(f[1 : X + 1] * f[1 + h : X + 1 + h])  # cs[k] = sum_{n<=k+1}
            vals = cs[xg - 1]
            rm = running_max_abs(vals.astype(float))
            d[str(h)] = {
                "at_decades": {str(dd): int(cs[dd - 1]) for dd in decades},
                "identically_zero": bool(not np.any(cs)),
                "exp_runmax_abs": fit_exponent(xg, rm) if np.all(rm > 0) else None,
                "exp_runmax_abs_over_x": (fit_exponent(xg, rm) - 1.0) if np.all(rm > 0) else None,
            }
        mob[nm] = d
    res["mobius_liouville"] = mob
    del mu, lio
    print(f"[4] mobius done  t={time.time()-t0:.1f}s", flush=True)

    del chi_i, oddcount, lam, chi, S_idx, aS
    # ---- 5. planted-zero model at x = X via FFT correlation
    NF = 1 << int(math.ceil(math.log2(N + 1)))
    a1 = np.zeros(NF); a1[: X + 1] = a[: X + 1]
    a2 = np.zeros(NF); a2[: N] = a[: N]
    A1 = sfft.rfft(a1); del a1
    A2 = sfft.rfft(a2); del a2
    # FFT sanity: corr(a1,a2) vs direct C(h;X)
    cfft = sfft.irfft(np.conj(A1) * A2, n=NF)[: HMAX + 1]
    jX = list(xg).index(X)
    fft_err = float(np.max(np.abs(cfft[1:] - Cmat[1:, jX])))
    del cfft
    EX = Emat[1:, jX]
    Hh = np.arange(1, HMAX + 1)
    obs = {}
    for name, th in (("H=x^(1/3)", 1 / 3), ("H=x^(1/2)", 1 / 2)):
        H = int(math.floor(X ** th + 1e-9))
        e = EX[:H]
        ev = e[(Hh[:H] % 2) == 0]
        obs[name] = {"H": H, "V": float(np.sum(e ** 2)), "rms_E_even": float(np.sqrt(np.mean(ev ** 2))),
                     "A": float(np.sum(e)), "mean_absE_even": float(np.mean(np.abs(ev)))}
    res["planted_observed"] = obs

    planted = {"model": "m(n) = -2 cos(g log n) (n^(b-1) + n^(-b)), n>=2; f~ = Lambda chi + m",
               "fft_max_abs_err_vs_direct": fft_err, "x": X, "runs": {}}
    for b in (0.6, 0.75, 0.9):
        for g in (6.02, 10.0):
            m = np.zeros(NF)
            nn = np.arange(2, N, dtype=float)
            ln = np.log(nn)
            m[2:N] = -2.0 * np.cos(g * ln) * (np.exp((b - 1) * ln) + np.exp(-b * ln))
            del nn, ln
            m1 = m.copy(); m1[X + 1 :] = 0.0
            M1 = sfft.rfft(m1); del m1
            M2 = sfft.rfft(m); del m
            np.conj(M1, out=M1)
            T = M1 * M2
            Dmm = sfft.irfft(T, n=NF)[1 : HMAX + 1].copy()
            np.conj(A1, out=T)
            T *= M2                      # conj(A1) M2
            M2 += A2
            M2 *= M1                     # conj(M1) (A2 + M2)
            T += M2
            del M1, M2
            D = sfft.irfft(T, n=NF)[1 : HMAX + 1].copy()
            del T
            run = {"beta": b, "gamma": g,
                   "mm_analytic_2x^(2b-1)/(2b-1)": 2 * X ** (2 * b - 1) / (2 * b - 1),
                   "shift_h": {str(h): float(D[h - 1]) for h in (2, 4, 6, 12, 30)},
                   "shift_mm_h": {str(h): float(Dmm[h - 1]) for h in (2, 4, 6, 12, 30)}}
            for name, th in (("H=x^(1/3)", 1 / 3), ("H=x^(1/2)", 1 / 2)):
                H = obs[name]["H"]
                d = D[:H]
                e = EX[:H]
                ev = (Hh[:H] % 2) == 0
                Vp = float(np.sum((e + d) ** 2))
                run[name] = {
                    "rms_shift_all_h": float(np.sqrt(np.mean(d ** 2))),
                    "ratio_rms_shift_to_rms_E_even": float(np.sqrt(np.mean(d ** 2)) / obs[name]["rms_E_even"]),
                    "V_planted": Vp,
                    "V_planted_over_V_obs": Vp / obs[name]["V"],
                    "A_planted": float(np.sum(e + d)),
                    "A_shift": float(np.sum(d)),
                    "ratio_A_shift_to_sqrtV_obs": float(abs(np.sum(d)) / math.sqrt(obs[name]["V"])),
                    "ratio_A_shift_to_absA_obs": float(abs(np.sum(d)) / abs(obs[name]["A"])),
                }
            for h in (2, 4, 6):
                run[f"ratio_h{h}_shift_to_rms_E_even_sqrtx"] = float(abs(D[h - 1]) / obs["H=x^(1/2)"]["rms_E_even"])
            planted["runs"][f"b={b},g={g}"] = run
            print(f"[5] b={b} g={g} shift(2)={D[1]:.4g} t={time.time()-t0:.1f}s", flush=True)
    res["planted"] = planted
    res["runtime_s"] = time.time() - t0
    with open(OUT, "w") as fh:
        json.dump(res, fh, indent=1)
    print(f"wrote {OUT}  t={time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
