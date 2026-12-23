"""S3.4 wave 5: the empirical constants C_emp(alpha, alpha') and what drives them (numerical evidence, not proof).

Input: the wave 1 grid (12 characters x alpha in {0.80, ..., 1.00}) and the wave 4 edge cells (alpha near 3/4 and the
alpha = 1 endpoint), as written by `s34_decay.run_cell`:

  C_emp[alpha']       = [sup_(1 <= n <= 2^19) T_n n^(2alpha - 2alpha'), argmax n]     raw tower,
  C_emp_clean[alpha'] = [sup_(n >= 16) T_n^clean n^(2alpha - 2alpha'), argmax n]      nontrivial-zero part only,

T_n = sum_(m >= n) |c_m(alpha)|^2. Structure separated here, per (character, alpha):

  (a) diagonal part    A0 n^-(2alpha - 3/2), A0 = 2^(3/2-2alpha) sum|d_rho|^2/(2alpha - 3/2) (`s33_tower.diag_amplitude`);
  (b) ripple           R = max_n |T_n^clean n^(2alpha-3/2)/A0 - 1| on [2^10, 2^17], against the pair bound
                       `s34_edges.ripple_scale` (sum_(i != j) |W_ij/E_ij| / sum_i W_ii/E_ii, proportional to 2alpha - 3/2);
  (c) unconditional    T_n^raw - T_n^clean (trivial zeros, small-x Taylor part, their cross terms with the zero part);
  (d) T_0              the full tower norm sum_(m >= 0)|c_m|^2, equal to the counterterm C(alpha) under GRH (Parseval,
                       `normF_eq_counterterm`); unconditional at alpha = 1.

and the explicit constant of the Lean proof of `tower_tail_grh` (`lean_constant`), whose only non-explicit input is
the weighted norm I(alpha') = int_0^oo |f_chi|^2 x^(1-2alpha') dx (= C(alpha') under GRH).

Run: python -m riemann_lab.s34_constants [aggregate | structure | all]
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np

from . import s34_decay as D

OUT = D.OUT
WAVE = "wave5"
ZETA2 = math.pi ** 2 / 6


# ------------------------------------------------------------------ loading
def cell_files(label: str) -> list[Path]:
    """wave 1 cells of `label`, then its wave 4 cells (alpha near 3/4, alpha = 1 at larger nmax)."""
    w1 = sorted((OUT / "wave1").glob(f"{label}_a*.json"))
    w4 = sorted((OUT / "wave4").glob(f"{label}_a*.json"))
    return w1 + w4


def load_cells(label: str) -> list[dict]:
    out = []
    for p in cell_files(label):
        d = json.loads(p.read_text())
        d["_source"] = f"{p.parent.name}/{p.stem}"
        out.append(d)
    return out


# ------------------------------------------------------------------ small fits
def slope(ns, y) -> float:
    """Least-squares slope of log|y| against log n."""
    ns, y = np.asarray(ns, float), np.abs(np.asarray(y))
    ok = y > 0
    return float(np.polyfit(np.log(ns[ok]), np.log(y[ok]), 1)[0])


def counterterm_fit(cells: list[dict]) -> dict:
    """T_0(alpha) = v/(2alpha - 3/2) + u + w (2alpha - 3/2), v = sum|d|^2 fixed (the diagonal pole at alpha = 3/4:
    |f|^2 ~ sum|d|^2 x^-1/2 at large x); u, w least squares over the cells. Returns the fit and its max relative misfit."""
    al = np.array([c["alpha"] for c in cells], float)
    T0 = np.array([c["T_0"] for c in cells], float)
    g = 2 * al - 1.5
    v = float(np.mean([c["A0"] * (2 * c["alpha"] - 1.5) * 2 ** (2 * c["alpha"] - 1.5) for c in cells]))
    A = np.stack([np.ones_like(g), g], 1)
    (u, w), *_ = np.linalg.lstsq(A, T0 - v / g, rcond=None)
    model = v / g + u + w * g
    return {"v_sum_d2": v, "u": float(u), "w": float(w), "max_rel_misfit": float(np.max(np.abs(model / T0 - 1)))}


def counterterm_at(fit: dict, alpha: float) -> float:
    g = 2 * alpha - 1.5
    return fit["v_sum_d2"] / g + fit["u"] + fit["w"] * g


# ------------------------------------------------------------------ the constant of the Lean proof
def lean_constant(alpha: float, alpha_p: float, inv_L1_abs: float, I_p: float) -> dict:
    """The constant that the proof of `tower_tail_grh_partial` (TowerTail.lean) builds, with every existential
    replaced by the value its proof supplies:

      C1 = 2 zeta(2)                    `norm_Gt_succ_sub_le`   |G(k+1) - G(k)| <= C1 k^-1/2
      C2 = 3 zeta(2) + |1/L(1)|         `norm_Gt_sub_fM_le`     |G(k) - f(2k)| <= C2 k^-1/2
      C0 = zeta(2) + |1/L(1)|           `norm_fM_sub_le`        |f(x) - f(y)| <= C0 |y - x| x^-1/2
      C3 = 6 + C0^2/(2alpha - 1)        `sum_fM_sq_le_integral`
      Cp = 3/2 (2 + 4 C1 + 2 C2)        `towerCoeff_pointwise`
      C  = 2 Cp^2 (C3 (I' + 1) + 81/delta),   delta = 2alpha - 5/4,  I' = int_0^oo |f|^2 x^(1-2alpha') dx.

    All of it is explicit except I' (finite under GRH, `integrableOn_fM_of_GRH`; = C(alpha') by `normF_eq_counterterm`)."""
    C1 = 2 * ZETA2
    C2 = 3 * ZETA2 + inv_L1_abs
    C0 = ZETA2 + inv_L1_abs
    C3 = 6 + C0 ** 2 / (2 * alpha - 1)
    Cp = 1.5 * (2 + 4 * C1 + 2 * C2)
    delta = 2 * alpha - 1.25
    return {"C1": C1, "C2": C2, "C0": C0, "C3": C3, "C_pointwise": Cp, "delta": delta, "I_alpha_p": I_p,
            "C_lean": 2 * Cp ** 2 * (C3 * (I_p + 1) + 81 / delta)}


def log10_explicit_inv_L_bound(alpha_p: float, q: int) -> dict:
    """log10 of the constants in `norm_inv_LFunction_le` (InvLBound.lean, under GRH) at d = 2alpha' - 3/2, the value
    `norm_H_le` uses: |1/L(w)| <= exp(16 c1/d) (2q)^K (|Im w| + 8)^K, K = 32/d, c1 = 1 + |log zeta(4)| + pi; the
    Gamma decay that has to beat it costs Gamma(Re s + k) with k ~ K + 2 (`norm_Gamma_mul_pow_le`). This is the
    route to an explicit I(alpha'); it gives astronomically large numbers."""
    d = 2 * alpha_p - 1.5
    c1 = 1 + abs(math.log(math.pi ** 4 / 90)) + math.pi
    K = 32 / d
    lC = (16 * c1 / d) / math.log(10) + K * math.log10(2 * q)
    lG = math.lgamma(K + 3) / math.log(10)
    return {"d": d, "K": K, "log10_C_invL": lC, "log10_Gamma_k": lG, "log10_total_order": lC + lG}


# ------------------------------------------------------------------ one cell
def cell_row(rec: dict, ripple_bound: float | None = None, I_of=None, inv_L1_abs: float | None = None) -> dict:
    """Constants and their structure for one (character, alpha) record."""
    a = rec["alpha"]
    gp = 2 * a - 1.5
    A0 = rec["A0"]
    T1 = rec["T_n_raw"]["1"]
    lo, hi = rec["A0_ratio_range"]
    R = max(hi - 1, 1 - lo)
    rows = {}
    for ap, (craw, nraw) in rec["C_emp"].items():
        cc, nc = rec["C_emp_clean"][ap]
        apf = float(ap)
        e = 2 * a - 2 * apf
        row = {"C_raw": craw, "n_raw": nraw, "C_clean": cc, "n_clean": nc, "exponent": e,
               "C_raw_over_T1": craw / T1, "C_raw_over_T0": craw / rec["T_0"],
               # clean sup sits at the cut n ~ 16: C_clean = A0 kappa 16^(3/2 - 2alpha')
               "kappa_clean": cc / (A0 * 16.0 ** (1.5 - 2 * apf)),
               "C_clean_over_A0": cc / A0}
        if I_of is not None and inv_L1_abs is not None:
            I_p = I_of(apf)
            L = lean_constant(a, apf, inv_L1_abs, I_p)
            row["C_lean"] = L["C_lean"]
            row["I_alpha_p_fit"] = I_p
            row["lean_over_raw"] = L["C_lean"] / craw
        rows[ap] = row
    # (c) unconditional part: raw - clean on the dyadic grid, and its decay relative to the clean tail
    ns = [n for n in (2 ** k for k in range(10, 18)) if str(n) in rec["T_n_clean"] and str(n) in rec["T_n_raw"]]
    Tr = np.array([rec["T_n_raw"][str(n)] for n in ns])
    Tc = np.array([rec["T_n_clean"][str(n)] for n in ns])
    diff = Tr - Tc
    out = {"alpha": a, "source": rec["_source"], "gamma_pred": gp, "A0": A0, "T_0": rec["T_0"], "T_1": T1,
           "T_1_over_T_0": T1 / rec["T_0"], "c0_sq": rec["T_0"] - T1,
           "R_measured": R, "R_over_gp": R / gp, "A0_ratio_range": [lo, hi],
           "raw_minus_clean_rel": {str(n): float(x) for n, x in zip(ns, diff / Tc)},
           "raw_minus_clean_rel_slope": slope(ns, diff / Tc) if np.all(np.abs(diff) > 0) else None,
           "gamma_fit": rec["gamma_fit"], "theta_hat": rec["theta_hat"], "constants": rows}
    if ripple_bound is not None:
        out["ripple_bound"] = ripple_bound
        out["ripple_bound_over_gp"] = ripple_bound / gp
        out["R_measured_over_bound"] = R / ripple_bound
    return out


# ------------------------------------------------------------------ aggregation per character
def aggregate(label: str, ripple: dict | None = None, inv_L1_abs: float | None = None, structure: dict | None = None
              ) -> dict:
    """One wave 5 record for `label` with all SCHEMA keys (alpha = None); C_emp is the constants table."""
    t0 = time.time()
    cells = load_cells(label)
    w1 = [c for c in cells if c["_source"].startswith("wave1/")]
    fit = counterterm_fit([c for c in cells if c["alpha"] < 0.999 or c["_source"].startswith("wave1/")])
    rows = {}
    for c in cells:
        key = c["_source"].split("/", 1)[1] if c["_source"].startswith("wave4/") else "%.2f" % c["alpha"]
        if c["_source"].startswith("wave4/"):
            key = "w4:" + key
        rb = None if ripple is None else ripple.get("%.2f" % c["alpha"])
        rows[key] = cell_row(c, rb, (lambda ap: counterterm_at(fit, ap)) if label != "zeta" else None, inv_L1_abs)
    ref = w1[0] if w1 else cells[0]
    by_a = {"%.2f" % c["alpha"]: c for c in w1}
    rec = {
        "label": label, "alpha": None, "nmax": ref["nmax"], "K_fft": ref["K_fft"], "N_moebius": ref["N_moebius"],
        "T_zeros": ref["T_zeros"], "method": "aggregate of wave1/wave4",
        "gamma_fit": {k: c["gamma_fit"] for k, c in by_a.items()},
        "gamma_pred": {k: c["gamma_pred"] for k, c in by_a.items()},
        "theta_hat": {k: c["theta_hat"] for k, c in by_a.items()},
        "A0_ratio": {k: c["A0_ratio"] for k, c in by_a.items()},
        "C_emp": {k: {ap: [r["C_raw"], r["n_raw"], r["C_clean"], r["n_clean"]] for ap, r in row["constants"].items()}
                  for k, row in rows.items()},
        "C_emp_columns": ["C_raw", "argmax_n_raw", "C_clean", "argmax_n_clean"],
        "runtime_s": 0.0, "git_sha": ref.get("git_sha", "unknown"),
        "real": ref.get("real"), "parity": ref.get("parity"), "gamma1": ref.get("gamma1"),
        "cells": rows, "counterterm_fit": fit, "inv_L1_abs": inv_L1_abs,
        "sources": [c["_source"] for c in cells],
        "note": "numerical evidence, not proof",
    }
    if structure is not None:
        rec["structure"] = structure
    rec["runtime_s"] = round(time.time() - t0, 3)
    return plain(rec)


def plain(x):
    """Convert numpy scalars / arrays / complex to JSON-safe Python values (complex -> [re, im])."""
    if isinstance(x, dict):
        return {str(k): plain(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [plain(v) for v in x]
    if isinstance(x, np.ndarray):
        return plain(x.tolist())
    if isinstance(x, (complex, np.complexfloating)):
        return [float(x.real), float(x.imag)]
    if isinstance(x, (np.floating,)):
        return float(x)
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, (np.bool_,)):
        return bool(x)
    if isinstance(x, float) and not math.isfinite(x):
        return None
    return x


# ------------------------------------------------------------------ structure: what drives the decay
def model_tower(s: complex, d: complex, alpha: float, nmax: int, K: int = 3) -> np.ndarray:
    """Exact tower coefficients of the single residue term D(x) = d x^-s (1 - e^-x)^K (K >= 1; K = 1 is
    `majorana_reg.tower_coeffs_model_exact`). Laplace(D)(p) = d Gamma(1-s) sum_k binom(K,k) (-1)^k (p+k)^(s-1) and, with
    p = (1+r)/(1-r), (p+k)^(s-1) (1-r)^(-2alpha) = (1+k)^(s-1) (1 - q_k r)^(s-1) (1-r)^(1-s-2alpha), q_k = (k-1)/(k+1):
    exact binomial series, no FFT. Only k = 0 (q = -1) is singular at r = -1 (the alternating part); the factor
    (1 - e^-x)^K ~ x^K makes the small-x (r = 1) part of size m^(Re s + alpha - 3/2 - K), i.e. m^(2 Re s + 2alpha - 2 - K)
    relative to the alternating part: negligible when K > 2 Re s + 2alpha - 2."""
    import mpmath as mp
    from . import majorana_reg as R
    A = 1 - s - 2 * alpha
    a1 = R._binom_series(A, nmax, -1.0)
    tot = np.zeros(nmax, dtype=complex)
    for k in range(K + 1):
        q = (k - 1) / (k + 1)
        tot += math.comb(K, k) * (-1) ** k * (1 + k) ** (s - 1) * np.convolve(R._binom_series(s - 1, nmax, -q), a1)[:nmax]
    m = np.arange(nmax, dtype=float)
    return d * complex(mp.gamma(1 - s)) * tot * np.exp(R._lognorm(m, alpha))


def model_term_check(s: complex, d: complex, alpha: float, nmax: int = 2048, m_lo: int = 256, K: int = 3) -> dict:
    """Exact model tower of D(x) = d x^-s (1 - e^-x)^K (`model_tower`) against (i) the alternating expansion
    `s33_tower.pred_alt` (kmax = 3) and (ii) the leading term (-1)^m d 2^(1-s-2alpha) m^-s N_m; block-sum exponent
    of |c_m|^2 against 2 - 2alpha - 2 Re s (so the tail T_n ~ n^(2 - 2alpha - 2 Re s))."""
    from . import s33_tower as S
    c = model_tower(s, d, alpha, nmax, K)
    m = np.arange(m_lo, nmax)
    p = S.pred_alt([(s, d)], alpha, m)
    lead = d * (-1.0) ** m * 2.0 ** (1 - s - 2 * alpha) * np.exp(-s * np.log(m)) * np.exp(S.lognorm(m.astype(float), alpha))
    rel_exp = np.abs(c[m_lo:] - p) / np.abs(p)
    rel_lead = np.abs(c[m_lo:] - lead) / np.abs(lead)
    ns = [n for n in (2 ** k for k in range(6, 20)) if 2 * n <= nmax]
    c2 = np.abs(c) ** 2
    B = np.array([c2[n:2 * n].sum() for n in ns])
    return {"s": [s.real, s.imag], "alpha": alpha, "nmax": nmax, "K": K,
            "max_rel_vs_expansion": float(rel_exp.max()), "rel_vs_expansion_last_64": float(rel_exp[-64:].max()),
            "max_rel_vs_leading_last_half": float(rel_lead[(nmax - m_lo) // 2:].max()),
            "block_slope": slope(ns, B), "block_slope_pred": 2 - 2 * alpha - 2 * s.real}


_MS: dict = {}


def f_values(label: str, x: np.ndarray, Nmob: int = 200000) -> np.ndarray:
    """f_chi(x) = M_chi(x) - e^-x/L(1, chi) (`hlr.MobiusSum`)."""
    from . import hlr
    chi = D.character(label)
    if (label, Nmob) not in _MS:
        _MS.clear()
        _MS[(label, Nmob)] = hlr.MobiusSum(Nmob, chi)
    Ms = _MS[(label, Nmob)]
    c1 = complex(hlr.inv_L1(chi))
    return np.array([Ms(float(v))[0] - math.exp(-v) * c1 for v in x])


def f_prime(label: str, x: np.ndarray, Nmob: int = 100000) -> np.ndarray:
    """f'(x) = -sum mu chi(n) n^-3 e^(-x/n^2) + e^-x/L(1) (absolutely convergent; tail <= 1/(2 Nmob^2))."""
    from . import hlr
    from .criteria import mobius_array
    chi = D.character(label)
    mu = mobius_array(Nmob).astype(float)
    n = np.arange(Nmob + 1, dtype=float)
    c = mu.astype(complex) if chi is None else mu * np.array(chi.values, complex)[np.arange(Nmob + 1) % chi.q]
    w = (c[1:] / n[1:] ** 3)
    c1 = complex(hlr.inv_L1(chi))
    out = np.empty(len(x), complex)
    for i, v in enumerate(x):
        out[i] = -np.dot(w, np.exp(-v / n[1:] ** 2)) + math.exp(-v) * c1
    return out


def small_tower(label: str, alpha: float, nmax: int = 4096, K_fft: int = 2 ** 16, N: int = 3000) -> np.ndarray:
    """c_m(alpha), m < nmax, as `s34_decay.tower` but without writing the Laplace cache."""
    from . import hlr, majorana_reg as R
    chi = D.character(label)
    rho, r = R.circle(K_fft)
    H = D.holo(chi, N)
    keep = H.cn != 0
    H.cn, H.n2 = H.cn[keep], H.n2[keep]
    p = (1 + r) / (1 - r)
    F = R.laplace_M(H, p)
    G = (1 - r) ** (-2 * alpha) * (F - complex(hlr.inv_L1(chi)) / (p + 1))
    return R.coeffs_from_values(G, rho, nmax, alpha)


def pointwise_check(label: str, alpha: float, nmax: int = 4096, K_fft: int = 2 ** 16, f2m=None) -> dict:
    """The "tower samples f at x = 2m" rule: c_m against (-1)^m 2^(1-alpha) m^(1/2-alpha) f_chi(2m), with the true
    f_chi from the Moebius sum (no zeros used). Block-l2 relative error and block mass ratio on dyadic blocks."""
    c = small_tower(label, alpha, nmax, K_fft)
    m = np.arange(1, nmax)
    if f2m is None:
        f2m = f_values(label, 2.0 * m)
    lead = (-1.0) ** m * 2 ** (1 - alpha) * m ** (0.5 - alpha) * f2m
    out = {}
    for k in range(4, int(math.log2(nmax))):
        n = 2 ** k
        sl = slice(n - 1, 2 * n - 1)
        cb, lb = c[n:2 * n], lead[sl]
        out[str(n)] = {"l2_rel_err": float(np.sqrt(np.sum(np.abs(cb - lb) ** 2) / np.sum(np.abs(cb) ** 2))),
                       "mass_ratio": float(np.sum(np.abs(cb) ** 2) / np.sum(np.abs(lb) ** 2))}
    ns = [int(k) for k in out if int(k) >= 64]
    return {"label": label, "alpha": alpha, "nmax": nmax, "K_fft": K_fft, "blocks": out,
            "err_slope": slope(ns, [out[str(n)]["l2_rel_err"] for n in ns])}


def lipschitz_check(label: str, xmax: float = 1e5, npts: int = 600) -> dict:
    """sup x^(1/2)|f'(x)| on [1, xmax] (the unconditional Lean rate, constant C0 = zeta(2) + |1/L(1)|) and the GRH-type
    rates sup x^(5/4)|f'(x)|, sup x^(1/4)|f(x)| on [10, xmax] against sum|d||s| and sum|d| (zeros up to T = 60)."""
    from . import hlr
    x = np.geomspace(1.0, xmax, npts)
    fp = f_prime(label, x)
    xs = x[x >= 10]
    fv = f_values(label, xs)
    nt, _ = D.residue_terms(label)
    chi = D.character(label)
    c1 = abs(complex(hlr.inv_L1(chi)))
    return {"label": label, "xmax": xmax,
            "sup_sqrtx_fprime": float(np.max(np.sqrt(x) * np.abs(fp))), "lean_C0": ZETA2 + c1,
            "sup_x54_fprime": float(np.max(xs ** 1.25 * np.abs(fp[x >= 10]))),
            "sum_abs_d_s": float(sum(abs(d * s) for s, d in nt)),
            "sup_x54_fprime_x_ge_1e3": float(np.max(x[x >= 1e3] ** 1.25 * np.abs(fp[x >= 1e3]))),
            "sup_x14_f": float(np.max(xs ** 0.25 * np.abs(fv))), "sum_abs_d": float(sum(abs(d) for s, d in nt)),
            "sup_x14_f_x_ge_1e3": float(np.max(xs[xs >= 1e3] ** 0.25 * np.abs(fv[xs >= 1e3]))),
            "fprime_slope_x_ge_100": slope(x[x >= 100], fp[x >= 100])}


def generic_counterexample(alpha: float = 0.9, mmax: int = 4096, nodes: int = 4000) -> dict:
    """Tower of the plan's counterexample f = |x - 1|^-0.45 1_[0.5, 1.5] (in every H_beta, not smooth):
    c_m = N_m int e^-x L_m^(2alpha-1)(2x) f(x) dx, by the substitution |x - 1| = u^(1/0.55) (smooth integrand) and
    Gauss-Legendre in u; L_m by the three-term recurrence. Returns the block slope of |c_m|^2 (expected -1.05)."""
    from . import s33_tower as S
    a = 2 * alpha - 1
    p = 0.55
    U = 0.5 ** p
    t, w = np.polynomial.legendre.leggauss(nodes)
    u = (t + 1) * U / 2
    wu = w * U / 2 / p
    xs = np.concatenate([1 + u ** (1 / p), 1 - u ** (1 / p)])
    ws = np.concatenate([wu, wu]) * np.exp(-xs)
    y = 2 * xs
    L0, L1 = np.ones_like(y), 1 + a - y
    cs = [np.dot(ws, L0), np.dot(ws, L1)]
    for m in range(1, mmax - 1):
        L0, L1 = L1, ((2 * m + 1 + a - y) * L1 - (m + a) * L0) / (m + 1)
        cs.append(np.dot(ws, L1))
    mm = np.arange(mmax, dtype=float)
    c = np.array(cs) * np.exp(S.lognorm(mm, alpha))
    ns = [2 ** k for k in range(6, int(math.log2(mmax)))]
    c2 = c ** 2
    B = [c2[n:2 * n].sum() for n in ns]
    return {"alpha": alpha, "mmax": mmax, "block_slope": slope(ns, B),
            "local_c2_slopes": [math.log2(B[i + 1] / B[i]) - 1 for i in range(len(B) - 1)],
            "c2_slope": slope(ns, B) - 1, "c2_slope_expected": -1.05,
            "fchi_c2_slope_GRH": 0.5 - 2 * alpha,
            "weighted_series_exponent": slope(ns, B) - 1 + 2 * (alpha - 0.8),
            "note": "sum m^(2alpha-2alpha') |c_m|^2 diverges iff exponent >= -1 (alpha' = 0.8)"}


def ripple_bounds(label: str, alphas) -> dict:
    from . import s34_edges as E
    nt, _ = D.residue_terms(label)
    return {"%.2f" % a: E.ripple_scale(nt, a)["bound"] for a in alphas}


def all_alphas(label: str) -> list:
    return sorted({round(c["alpha"], 2) for c in load_cells(label)})


def main(cmd: str = "all", labels=D.LABELS) -> None:
    from . import hlr
    for lab in labels:
        t = time.time()
        rip = ripple_bounds(lab, all_alphas(lab))
        inv = None if lab == "zeta" else abs(complex(hlr.inv_L1(D.character(lab))))
        sp = OUT / WAVE / f"structure_{lab}.json"
        structure = json.loads(sp.read_text()) if sp.exists() else None
        rec = aggregate(lab, rip, inv, structure)
        print(D.write(rec, WAVE, f"constants_{lab}"), round(time.time() - t, 1), flush=True)


def structure_main(labels) -> None:
    """Pointwise rule and Lipschitz checks (a few minutes per label); written to results/s34/wave5/structure_<label>.json."""
    for lab in labels:
        t = time.time()
        f2m = f_values(lab, 2.0 * np.arange(1, 4096))
        rec = {"label": lab, "pointwise": {"%.2f" % a: pointwise_check(lab, a, f2m=f2m) for a in (0.8, 0.9, 1.0)},
               "lipschitz": lipschitz_check(lab)}
        (OUT / WAVE).mkdir(parents=True, exist_ok=True)
        (OUT / WAVE / f"structure_{lab}.json").write_text(json.dumps(plain(rec), indent=1) + "\n")
        print(lab, round(time.time() - t, 1), flush=True)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "aggregate"
    labs = sys.argv[2:] or list(D.LABELS)
    if cmd == "structure":
        structure_main(labs)
    elif cmd == "generic":
        r = {"%.2f" % a: generic_counterexample(a) for a in (0.85, 0.9, 1.0)}
        r["model_terms"] = [model_term_check(complex(s), 1.0, a) for s in (0.25 + 3j, 0.25 + 7.0j, 0.5 + 0j, 1.0 + 0.5j, 1.5 + 0j)
                            for a in (0.8, 0.9, 1.0)]
        (OUT / WAVE).mkdir(parents=True, exist_ok=True)
        (OUT / WAVE / "generic_and_model.json").write_text(json.dumps(plain(r), indent=1) + "\n")
        print(json.dumps(plain(r), indent=1))
    else:
        main(cmd, labs)
