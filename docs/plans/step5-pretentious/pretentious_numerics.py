#!/usr/bin/env python3
"""Pretentious-distance numerics for f(n) = chi_{-4}(n) n^{-it}  (uncertified floats).

Evidence, not proof.  All numbers are IEEE doubles / mpmath at dps=20; nothing here
is interval-certified.

Computes, for x in {1e4, 1e5, 1e6, 1e7}:
  1. D^2(x,t) = sum_{p<=x} (1 - chi(p) cos(t log p)) / p  on a t-grid in [0,60],
     fine (step 0.01) within +-0.3 of the first 15 zero ordinates of L(s,chi_{-4}).
  2. Halasz-type comparison diff(t) = D^2 - (log log x - log|L(1+1/log x+it)|);
     reports mean and max |diff - mean| (the O(1)).
  3. Planted off-line zero model shift  x^{beta-1} / ((1-beta) log x)  versus the
     natural fluctuation of D^2(x,.) near gamma_1 (std over [gamma-1, gamma+1]) and
     versus the Halasz O(1) spread.
  4. min_{t in [1,60]} D^2(x,t) vs log log x; and for f = n^{it} the comparison
     D^2(n^{it},1;x) vs log(1+|t| log x).

Usage:  OMP_NUM_THREADS=1 python pretentious_numerics.py [--xmax 1e7]
Writes pretentious_results.json next to this file.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import time

import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "pretentious_results.json")
MERTENS_M = 0.2614972128476428  # Meissel-Mertens constant
CHI4 = [0, 1, 0, -1]


# ----------------------------------------------------------------- primes
def primes_upto(n: int) -> np.ndarray:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i :: 2 * i] = False
    return np.nonzero(s)[0].astype(np.int64)


def chi4(p: np.ndarray) -> np.ndarray:
    r = p % 4
    return np.where(r == 1, 1.0, np.where(r == 3, -1.0, 0.0))


# ----------------------------------------------------------------- zeros
def hardy_Z(t) -> mp.mpf:
    """Real-valued Z(t) = e^{i theta(t)} L(1/2+it, chi_{-4}); chi_{-4} odd, q=4."""
    t = mp.mpf(t)
    theta = t / 2 * mp.log(4 / mp.pi) + mp.im(mp.loggamma(mp.mpf(3) / 4 + 1j * t / 2))
    val = mp.exp(1j * theta) * mp.dirichlet(mp.mpf(0.5) + 1j * t, CHI4)
    return mp.re(val)


def find_zeros(n_zeros: int = 15, tmax: float = 60.0, step: float = 0.05) -> list[float]:
    mp.mp.dps = 20
    zs: list[float] = []
    t0, z0 = 0.5, hardy_Z(0.5)
    t = t0
    while t < tmax and len(zs) < n_zeros:
        t1 = t + step
        z1 = hardy_Z(t1)
        if z0 * z1 < 0:
            r = mp.findroot(hardy_Z, (t, t1), solver="anderson")
            zs.append(float(r))
        t, z0 = t1, z1
    return zs


# ----------------------------------------------------------------- sums
def build_grid(zeros: list[float]) -> np.ndarray:
    coarse = np.arange(0.0, 60.0 + 1e-9, 0.05)
    fine = [np.arange(g - 0.3, g + 0.3 + 1e-9, 0.01) for g in zeros]
    return np.unique(np.round(np.concatenate([coarse, *fine]), 6))


def prime_sums(primes: np.ndarray, xs: list[float], t: np.ndarray, block: int = 4096):
    """Return dict x -> (S1, Schi, Sc1, Schic) where
    S1 = sum 1/p, Schi = sum chi(p)/p (scalars),
    Sc1(t) = sum cos(t log p)/p, Schic(t) = sum chi(p) cos(t log p)/p (arrays)."""
    logp = np.log(primes.astype(np.float64))
    invp = 1.0 / primes.astype(np.float64)
    cw = chi4(primes) * invp
    out = {}
    acc1 = np.zeros_like(t)
    accc = np.zeros_like(t)
    s1 = 0.0
    sc = 0.0
    start = 0
    for x in sorted(xs):
        stop = int(np.searchsorted(primes, x, side="right"))
        for a in range(start, stop, block):
            b = min(a + block, stop)
            C = np.cos(np.outer(logp[a:b], t))
            acc1 += invp[a:b] @ C
            accc += cw[a:b] @ C
        s1 += float(invp[start:stop].sum())
        sc += float(cw[start:stop].sum())
        start = stop
        out[x] = (s1, sc, acc1.copy(), accc.copy())
    return out


def log_abs_L(sigma: float, t: np.ndarray, chi=CHI4) -> np.ndarray:
    mp.mp.dps = 20
    return np.array([float(mp.log(abs(mp.dirichlet(mp.mpf(sigma) + 1j * mp.mpf(float(tt)), chi)))) for tt in t])


def log_abs_zeta(sigma: float, t: np.ndarray) -> np.ndarray:
    mp.mp.dps = 20
    return np.array([float(mp.log(abs(mp.zeta(mp.mpf(sigma) + 1j * mp.mpf(float(tt)))))) for tt in t])


# ----------------------------------------------------------------- main
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=float, default=1e7)
    args = ap.parse_args()
    xs = [x for x in (1e4, 1e5, 1e6, 1e7) if x <= args.xmax]

    T0 = time.time()
    zeros = find_zeros(15)
    print("zeros:", [round(z, 6) for z in zeros], f"({time.time()-T0:.1f}s)")
    t = build_grid(zeros)
    print("grid points:", t.size)

    primes = primes_upto(int(max(xs)))
    print("primes:", primes.size, f"({time.time()-T0:.1f}s)")
    sums = prime_sums(primes, xs, t)
    print(f"prime sums done ({time.time()-T0:.1f}s)")

    g1 = zeros[0]
    win = (t >= g1 - 1.0) & (t <= g1 + 1.0)
    t_ge1 = t >= 1.0
    betas = [0.6, 0.75, 0.9, 0.99]

    # grid for n^{it} comparison: coarse points with t >= 0.05
    nit_mask = t >= 0.05

    res = {
        "label": "uncertified floats (IEEE double prime sums, mpmath dps=20 L-values); evidence not proof",
        "zeros_L_chi_minus4": zeros,
        "t_grid": {"n": int(t.size), "coarse_step": 0.05, "fine_step": 0.01, "fine_halfwidth": 0.3},
        "mertens_M": MERTENS_M,
        "per_x": {},
    }
    for x in xs:
        lx = math.log(x)
        llx = math.log(lx)
        s1, sc, c1, cc = sums[x]
        D2 = s1 - cc  # chi(2)=0 so the p=2 term contributes 1/2 to s1 and 0 to cc
        sigma = 1.0 + 1.0 / lx
        logL = log_abs_L(sigma, t)
        diff = D2 - (llx - logL)
        mean = float(diff.mean())
        spread = float(np.max(np.abs(diff - mean)))
        # natural fluctuation near gamma_1
        std_win = float(np.std(D2[win]))
        # pretentious distance to 1 of n^{it}
        D2_nit = s1 - c1
        logz = log_abs_zeta(sigma, t[nit_mask])
        diff_nit = D2_nit[nit_mask] - (llx - logz)
        gap_nit = D2_nit[nit_mask] - np.log1p(t[nit_mask] * lx)
        small_t = nit_mask & (t <= 1.0)
        gap_nit_small = D2_nit[small_t] - np.log1p(t[small_t] * lx)

        planted = {}
        for b in betas:
            shift = x ** (b - 1.0) / ((1.0 - b) * lx)
            planted[str(b)] = {
                "shift": shift,
                "ratio_to_std_window": shift / std_win,
                "ratio_to_halasz_spread": shift / spread,
            }
        imin = int(np.argmin(np.where(t_ge1, D2, np.inf)))
        at_zeros = {f"{g:.6f}": float(np.interp(g, t, D2)) for g in zeros}
        res["per_x"][f"{x:.0e}"] = {
            "x": x,
            "loglog_x": llx,
            "sum_1_over_p": s1,
            "sum_1_over_p_minus_loglogx": s1 - llx,
            "sum_chi_over_p": sc,
            "D2_at_t0": float(D2[0]),
            "D2_at_zero_ordinates": at_zeros,
            "D2_min_t_ge_1": float(D2[imin]),
            "argmin_t_ge_1": float(t[imin]),
            "D2_max_t_ge_1": float(np.max(D2[t_ge1])),
            "D2_min_over_loglogx": float(D2[imin]) / llx,
            "halasz_diff_mean": mean,
            "halasz_diff_max_abs_dev": spread,
            "halasz_diff_std": float(np.std(diff)),
            "std_D2_window_gamma1": std_win,
            "critical_zero_scale_x^-1/2": x ** -0.5,
            "planted": planted,
            "nit": {
                "halasz_diff_mean": float(diff_nit.mean()),
                "halasz_diff_max_abs_dev": float(np.max(np.abs(diff_nit - diff_nit.mean()))),
                "D2_minus_log1p_t_logx_min_all_t": float(gap_nit.min()),
                "D2_minus_log1p_t_logx_max_all_t": float(gap_nit.max()),
                "D2_minus_log1p_t_logx_min_t_le_1": float(gap_nit_small.min()),
                "D2_minus_log1p_t_logx_max_t_le_1": float(gap_nit_small.max()),
                "D2_min_t_ge_1": float(np.min(D2_nit[t_ge1])),
            },
        }
        print(f"x={x:.0e}: loglogx={llx:.4f} D2min(t>=1)={D2[imin]:.4f}@{t[imin]:.2f} "
              f"halasz mean={mean:.4f} spread={spread:.4f} stdwin={std_win:.4f} ({time.time()-T0:.1f}s)")

    # asymptotic planted shifts (analytic model only)
    asym = {}
    for b in betas:
        row = {}
        for e in (4, 7, 10, 20, 50, 100, 1000):
            lx = e * math.log(10)
            row[f"1e{e}"] = math.exp((b - 1.0) * lx) / ((1.0 - b) * lx)
        asym[str(b)] = row
    res["planted_shift_asymptotic"] = asym
    # sample curve for test reuse: D2 at a few t at x=1e5
    sample_t = [0.0, 3.0, zeros[0], 20.0, 45.5]
    p5 = primes[primes <= 100000].astype(np.float64)
    res["sample_x1e5"] = {
        f"{tt:.6f}": float(np.sum((1.0 - chi4(p5.astype(np.int64)) * np.cos(tt * np.log(p5))) / p5))
        for tt in sample_t
    }
    res["runtime_s"] = time.time() - T0
    with open(OUT, "w") as fh:
        json.dump(res, fh, indent=1)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
