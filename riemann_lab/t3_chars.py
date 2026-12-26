"""Step 4 Track 3: Pick / CM / log-convexity sweeps of the counterterm C(alpha) per label (numerical evidence only).

Generic driver shared by the `chars` batches:

    run_label(label, spans, ns, cm_alphas, ...) -> dict      (JSON-serialisable)
    python -m riemann_lab.t3_chars [--quick] [--out DIR] LABEL [LABEL ...]   -> results/track3/chars_<label>.json

A LABEL is one of t3_pick.LABELS, optionally with planted zeros appended as `+p(beta0,gamma)`, e.g.
`chi4+p(0.8,0)+p(0.6,14.1)`; the JSON file name then uses a sanitised label.

Error model (precision honesty).  Every C value is computed with the base rule (Y, n_gl = 24; Y = 15 in the batch
runs, where the Gamma decay makes the tail |y| > 15 ~ e^{-15 pi} ~ 3e-21 relative) and again with n_gl = 32; the
relative difference r(alpha) estimates the quadrature error.  eps_Y compares Y with Y = 55 at five alphas.  That is
not enough: the double integrand itself is ill-conditioned (1/L near the zeros of L at distance ~ alpha - 3/4, and the
cancellation 1/D(w) - 1/D(1) as alpha -> 1), a systematic error invisible to n_gl / Y changes (chi4 at alpha = 0.751:
-2.5e-13 relative vs mpmath dps 25 and 35).  So each value also gets eps_value(alpha) = EPS0 + K eps (1/(alpha - 3/4)
+ [L != zeta]/(1 - alpha)), K = max(4, 2 x the double-vs-mpmath deviation / (eps cond)) over four mpmath alphas per
label (0.751, 0.78, 0.9, 0.99; `finalize`).  For the scaled Pick matrix S = D^-1/2 P D^-1/2, relative entry errors
E_jk give |dS_jk| <= B_jk = |S_jk| (R_jk + (R_jj + R_kk)/2) with R = r + eps_Y + eps_value, hence
||dS||_2 <= ||B||_2 <= n max B (Weyl), plus the eigensolver backward error 2 n eps lambda_max.  Verdicts:
"PSD within error" (lambda_min > err), "negative beyond error" (lambda_min < -err) or "inconclusive".  This is an
error *estimate* (not a rigorous bound), validated by mpmath entries (see `zeta_mp_resolution`).

Midpoints are exact: nodes are rounded to multiples of 2^-40 (`dyadic`), so (a+b)/2 is exact in double, and
`pick_exact` never rounds (mp_pick forms the midpoints in mpmath).  The original batch A run of zeta used t3_pick.pick, which rounds midpoints
to 13 decimals: |d alpha| <= 5e-14 shifts C by |C'/C| d alpha ~ 1e-12 relative, far above the error model, and produced
the spurious lambda_min = -1.878e-13 (n = 10, lo = 0.78) reported as "negative beyond error"; with exact midpoints the
same node set gives -3.7e-16 (inconclusive: below the 1e-14 floor), and all-mpmath entries confirm it (JSON
`chars_zeta_mp.json`).

    python -m riemann_lab.t3_chars LABEL [LABEL ...]   -> results/track3/chars_<label>.json (batch grid, Y = 15)
    python -m riemann_lab.t3_chars --zeta-mp           -> results/track3/chars_zeta_mp.json
    python -m riemann_lab.t3_chars --table             -> results/track3/chars.md
    python -m riemann_lab.t3_chars --finalize          -> final error model on saved JSONs (finalize), chars.md
"""
from __future__ import annotations

import json
import math
import re
import sys
import time
from pathlib import Path

import numpy as np

from . import t3_pick as T

DEFAULT_SPANS = [(lo, 0.99) for lo in (0.751, 0.755, 0.76, 0.78, 0.82)]
DEFAULT_NS = [4, 6, 8, 10]
EPS0 = 5e-15          # per-value floor (Hurwitz + summation roundoff): the max deviation double vs mpmath over the 146
#                      zeta values of chars_zeta_mp.json is 2.8e-15; raised to 2x the deviation measured per label
ERROR_MODEL = ("per-value R = |C(n_gl=32)-C(n_gl=24)|/C + eps_Y(Y vs 55) + EPS0 + K eps (1/(a-3/4) + [chi]/(1-a)), "
               "K = max(4, 2 x mpmath dev / (eps cond)) over 4 mpmath alphas; "
               "Pick err = n max_jk |S_jk|(R_jk+(R_jj+R_kk)/2) (>= ||dS||_2, Weyl) + 2 n eps lambda_max (eigensolver)")


DYADIC = 2.0 ** -40


def dyadic(x: float) -> float:
    """Round to a multiple of 2^-40: for nodes in (0, 1) the double sum a + b and the halving are then exact, so the
    computed midpoints are the exact midpoints (a double (a+b)/2 is otherwise off by up to half an ulp, a relative
    entry error |C'/C| * 6e-17 ~ 6e-14 near alpha = 0.751, which breaks the exact Pick structure)."""
    return round(float(x) / DYADIC) * DYADIC


def nodes_u(lo: float, hi: float, n: int):
    """t3_pick.u_nodes rounded to the dyadic grid (exact midpoints)."""
    return [dyadic(a) for a in T.u_nodes(lo, hi, n)]


def parse_label(label: str):
    """'chi4+p(0.8,0)+p(0.6,14.1)' -> ('chi4', [(0.8, 0.0), (0.6, 14.1)])."""
    base = label.split("+")[0]
    planted = [(float(b), float(g)) for b, g in re.findall(r"p\(([^,]+),([^)]+)\)", label)]
    return base, planted


def safe_name(label: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", label).strip("_")


def default_cm_alphas(n: int = 12, lo: float = 0.755, hi: float = 0.99):
    return [float(a) for a in T.u_nodes(lo, hi, n)]


class CCache:
    """Memoised C(alpha) for one model under a given quadrature rule."""

    def __init__(self, model, Y=45.0, n_gl=24):
        self.model, self.Y, self.n_gl = model, Y, n_gl
        self.vals: dict = {}
        self.calls = 0

    def __call__(self, a):
        key = float(a)                      # exact key: rounding alpha (as t3_pick.pick does) perturbs C by C' dalpha
        if key not in self.vals:
            self.calls += 1
            self.vals[key] = T.counterterm(self.model, key, Y=self.Y, n_gl=self.n_gl)
        return self.vals[key]


def pick_exact(Cf, nodes) -> np.ndarray:
    """Pick matrix P_jk = C((a_j + a_k)/2) at the exact floating-point midpoints. (t3_pick.pick rounds the midpoint to
    13 decimals, which shifts alpha by up to 5e-14 and injects relative entry errors ~1e-13: that alone produced
    spurious lambda_min ~ -1e-13 for zeta at n >= 8, confirmed with mpmath entries.)"""
    nodes = [float(x) for x in nodes]
    n = len(nodes)
    out = np.empty((n, n))
    for i in range(n):
        for j in range(i, n):
            out[i, j] = out[j, i] = Cf((nodes[i] + nodes[j]) / 2)
    return out


def pick_error(S, R, lam_max):
    """Error bound for lambda_min of the scaled Pick matrix S given per-entry relative errors R of P.

    dS_jk = S_jk (E_jk - (E_jj + E_kk)/2) + O(E^2), so |dS_jk| <= B_jk = |S_jk| (R_jk + (R_jj + R_kk)/2) (1 + 1e-6)
    (the factor absorbs the second-order term, |E| <= 1e-12).  Entrywise |dS| <= B gives ||dS||_2 <= ||B||_2 <= n max B
    (Weyl: |d lambda| <= ||dS||_2).  Add the backward error of the symmetric eigensolver, ~ n eps ||S||_2, with a factor
    2 of slack.  Returns (err, err_entries, err_eigensolver, err_frobenius)."""
    n = S.shape[0]
    rd = np.diag(R)
    B = np.abs(S) * (R + (rd[:, None] + rd[None, :]) / 2) * (1 + 1e-6)
    e_ent = float(n * B.max())
    e_eig = float(2 * n * np.finfo(float).eps * abs(lam_max))
    return e_ent + e_eig, e_ent, e_eig, float(np.linalg.norm(B, "fro"))


def verdict_of(lam, err):
    return "PSD within error" if lam > err else ("negative beyond error" if lam < -err else "inconclusive")


def pick_analysis(C24, C32, nodes, eps_glob, eps_fn=None):
    """Pick matrix at exact midpoints; per-entry relative error R = |C(n_gl=32) - C(n_gl=24)|/C + eps_glob
    (+ eps_fn(midpoint), the conditioning floor of the double integrand, see `eps_value`)."""
    P = pick_exact(C24, nodes)
    P32 = pick_exact(C32, nodes)
    R = np.abs(P32 - P) / np.abs(P) + eps_glob            # relative error estimate per entry
    if eps_fn is not None:
        x = np.asarray(nodes, dtype=float)
        R = R + eps_fn((x[:, None] + x[None, :]) / 2)
    d = 1 / np.sqrt(np.diag(P))
    S = P * d[:, None] * d[None, :]
    ev = np.linalg.eigvalsh(S)
    lam = float(ev[0])
    err, e_ent, e_eig, e_fro = pick_error(S, R, ev[-1])
    # independent check: lambda_min of the n_gl = 32 matrix
    d32 = 1 / np.sqrt(np.diag(P32))
    lam32 = float(np.linalg.eigvalsh(P32 * d32[:, None] * d32[None, :])[0])
    cond = float(abs(ev[-1]) / abs(lam)) if lam != 0 else math.inf
    return {"nodes": [float(x) for x in nodes], "lambda_min_scaled": lam, "lambda_min_scaled_gl32": lam32,
            "lambda_max_scaled": float(ev[-1]), "cond": cond, "err_bound": err, "err_entries": e_ent,
            "err_eigensolver": e_eig, "err_frobenius": e_fro,
            "max_rel_entry_err": float(R.max()), "verdict": verdict_of(lam, err)}


def mp_pick(label, nodes, dps=25, log=print):
    """Pick matrix with every entry computed by counterterm_mp (dps digits) and lambda_min of the scaled matrix in
    mpmath arithmetic: the decisive check for node sets whose double-precision lambda_min is near the error level.
    Returns lambda_min, the double-precision entries compared to mpmath (max relative deviation)."""
    import mpmath as mp
    base, planted = parse_label(label)
    model = T.Model(base, planted=planted)
    nodes = [float(x) for x in nodes]
    n = len(nodes)
    vals = {}
    with mp.workdps(dps):
        P = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                key = (i, j) if i <= j else (j, i)
                if key not in vals:            # exact midpoint (mpf sum of two doubles is exact at dps >= 16)
                    vals[key] = T.counterterm_mp(model, (mp.mpf(nodes[i]) + mp.mpf(nodes[j])) / 2, dps=dps)
                P[i, j] = vals[key]
        S = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                S[i, j] = P[i, j] / mp.sqrt(P[i, i] * P[j, j])
        ev = sorted(mp.eigsy(S, eigvals_only=True))
        lam = ev[0]
        dev = max(abs(T.counterterm(model, (nodes[i] + nodes[j]) / 2) - float(v)) / float(v)
                  for (i, j), v in vals.items())
        lam_d = float(T.scaled_eigs(pick_exact(lambda a: T.counterterm(model, a), nodes))[0])
    log(f"[{label}] mp Pick n={n} [{nodes[0]:.4f},{nodes[-1]:.4f}]: lam_min_mp={mp.nstr(lam, 8)} "
        f"double={lam_d:.3e} max rel C dev={dev:.1e}")
    return {"nodes": nodes, "dps": dps, "lambda_min_scaled_mp": float(lam), "lambda_min_scaled_double": lam_d,
            "max_rel_C_dev_double_vs_mp": dev, "eigs_mp": [float(e) for e in ev]}


def run_label(label, spans=None, ns=None, cm_alphas=None, *, n_pairs=20, seed=0, mp_nodes=(0.78, 0.9), mp_dps=25,
              cm_configs=((2e-3, 3), (5e-3, 4)), eps_Y_alphas=(0.751, 0.76, 0.82, 0.9, 0.99), Y=45.0, log=print):
    """Full sweep for one label. Returns a JSON-serialisable dict."""
    t0 = time.time()
    spans = [tuple(s) for s in (spans or DEFAULT_SPANS)]
    ns = list(ns or DEFAULT_NS)
    cm_alphas = list(cm_alphas if cm_alphas is not None else default_cm_alphas())
    base, planted = parse_label(label)
    model = T.Model(base, planted=planted)
    C24, C32, C55 = CCache(model, Y=Y), CCache(model, Y=Y, n_gl=32), CCache(model, Y=55.0)

    # 0. mpmath cross-check first: its measured deviation enters the per-value error floor
    mpc = []
    for a in mp_nodes:
        t1 = time.time()
        cmp_ = float(T.counterterm_mp(model, a, dps=mp_dps))
        c = C24(a)
        mpc.append({"alpha": a, "C_double": c, "C_mp": cmp_, "rel_err": abs(c - cmp_) / abs(cmp_),
                    "seconds": time.time() - t1})
        log(f"[{label}] mp check alpha={a}: rel err {mpc[-1]['rel_err']:.2e} ({mpc[-1]['seconds']:.0f}s)")
    eps_C = max([EPS0] + [2 * r["rel_err"] for r in mpc])

    # global truncation error estimate (Y = 45 vs 55)
    epsY = 0.0
    yrows = []
    for a in eps_Y_alphas:
        c, c55 = C24(a), C55(a)
        rel = abs(c55 - c) / abs(c)
        yrows.append({"alpha": a, "C": c, "C_Y55": c55, "rel": rel})
        epsY = max(epsY, rel)
    eps_glob = epsY + eps_C
    log(f"[{label}] eps_Y = {epsY:.2e}")

    # 1. Pick matrices
    picks = []
    for lo, hi in spans:
        for n in ns:
            nodes = nodes_u(lo, hi, n)
            r = pick_analysis(C24, C32, nodes, eps_glob)
            r.update({"span": [lo, hi], "n": n})
            picks.append(r)
            log(f"[{label}] span [{lo},{hi}] n={n}: lam_min={r['lambda_min_scaled']:.3e} err={r['err_bound']:.1e} "
                f"cond={r['cond']:.1e} -> {r['verdict']}  ({time.time() - t0:.0f}s)")

    # 2. CM signs (forward differences; stencil shifted left if it would leave (3/4, 0.995])
    cm = []
    for h, kmax in cm_configs:
        for a in cm_alphas:
            base_a = a if a + kmax * h <= 0.995 else a - kmax * h
            v = T.cm_signs(C24, base_a, h=h, kmax=kmax)
            v32 = T.cm_signs(C32, base_a, h=h, kmax=kmax)
            # error of the k-th difference: 2^k * max|dC| / h^k with dC = (r + eps) C
            cs = [C24(base_a + i * h) for i in range(kmax + 1)]
            dc = max(abs(C32(base_a + i * h) - C24(base_a + i * h)) + eps_glob * abs(C24(base_a + i * h))
                     for i in range(kmax + 1))
            errs = [2 ** k * dc / h ** k for k in range(1, kmax + 1)]
            ok = [bool(x >= -e) for x, e in zip(v, errs)]
            cm.append({"alpha": a, "base": base_a, "h": h, "kmax": kmax, "signs": v, "signs_gl32": v32,
                       "err": errs, "nonneg_within_err": ok, "strict_nonneg": [bool(x >= 0) for x in v],
                       "C_stencil": cs})
    cm_all = all(all(r["strict_nonneg"]) for r in cm)
    cm_all_err = all(all(r["nonneg_within_err"]) for r in cm)
    log(f"[{label}] CM all >= 0: {cm_all} (within err: {cm_all_err})  ({time.time() - t0:.0f}s)")

    # 2b. two-node log-convexity on random symmetric pairs (a, b) = (m - d, m + d) in (0.751, 0.99)
    rng = np.random.default_rng(seed)
    pairs = []
    for _ in range(n_pairs):
        a, b = sorted(rng.uniform(0.751, 0.99, size=2))
        if b - a < 1e-3:
            b = min(0.99, a + 1e-2)
        a, b = dyadic(a), dyadic(b)
        pd = T.pair_defect(C24, a, b)
        pd32 = T.pair_defect(C32, a, b)
        # defect error: 1 - x with x = C(m)^2/(C(a)C(b)); dx/x <= 2 r_m + r_a + r_b
        rr = [abs(C32(t) - C24(t)) / abs(C24(t)) + eps_glob for t in (a, b, (a + b) / 2)]
        err = (1 - pd) * (rr[0] + rr[1] + 2 * rr[2])
        pairs.append({"a": float(a), "b": float(b), "defect": pd, "defect_gl32": pd32, "err": err})
    min_pair = min(p["defect"] for p in pairs)
    log(f"[{label}] min pair defect = {min_pair:.3e}  ({time.time() - t0:.0f}s)")

    rel_C = [abs(C32.vals[k] - v) / abs(v) for k, v in C24.vals.items() if k in C32.vals]
    max_rel = max([r["rel_err"] for r in mpc] + rel_C + [epsY])
    best = min(picks, key=lambda r: r["lambda_min_scaled"])
    verdicts = sorted({r["verdict"] for r in picks})
    summary = {
        "min_lambda_min_scaled": best["lambda_min_scaled"], "argmin_span": best["span"], "argmin_n": best["n"],
        "argmin_err": best["err_bound"], "verdict_at_min": best["verdict"],
        "verdict_counts": {v: sum(r["verdict"] == v for r in picks) for v in verdicts},
        "cm_all_nonneg": cm_all, "cm_all_nonneg_within_err": cm_all_err,
        "min_pair_defect": min_pair, "max_rel_C_err": max_rel, "max_rel_C_err_mp": max((r["rel_err"] for r in mpc), default=0.0),
        "eps_Y": epsY, "eps_C": eps_C, "Y": Y, "n_C_values": len(C24.vals), "seconds": time.time() - t0,
    }
    return {"label": label, "base": base, "planted": planted, "model": model.name,
            "error_model": ERROR_MODEL, "midpoints": "exact (dyadic nodes, pick_exact)",
            "truncation_check": yrows, "pick": picks, "cm": cm, "pairs": pairs, "mp_check": mpc, "summary": summary,
            "C_values": {"n_gl24": sorted(C24.vals.items()), "n_gl32": sorted(C32.vals.items())}}


BATCH_LABELS = ["zeta", "chi4", "chi3_1", "chi5_2", "chi5_1", "chi7_2", "chi7_3", "chi8a"]  # batches A + B
# (chi8b, chi11_5, chi13_1, chi13_6 are batch C: riemann_lab/t3_chars_c.py, a different agent)
BATCH_SPANS = [(lo, 0.99) for lo in (0.751, 0.76, 0.78, 0.82)]
BATCH_NS = [4, 6, 8]
BATCH_N10_LOS = (0.78, 0.82)
BATCH_Y = 15.0
BATCH_CM = ((5e-3, 4),)


def run_batch_label(label, log=print):
    """Batch grid: spans [lo, 0.99], lo in {0.751, 0.76, 0.78, 0.82}, n in {4, 6, 8}, plus n = 10 for lo in
    {0.78, 0.82}; CM signs k = 1..4 (h = 5e-3) at 12 u-spaced alphas; 12 random pair defects; Y = 15."""
    res = run_label(label, spans=BATCH_SPANS, ns=BATCH_NS, cm_configs=BATCH_CM, n_pairs=12, Y=BATCH_Y, log=log)
    model = T.Model(res["base"], planted=res["planted"])
    C24, C32 = CCache(model, Y=BATCH_Y), CCache(model, Y=BATCH_Y, n_gl=32)
    C24.vals.update(dict(res["C_values"]["n_gl24"]))
    C32.vals.update(dict(res["C_values"]["n_gl32"]))
    eps_glob = res["summary"]["eps_Y"] + res["summary"]["eps_C"]
    for lo in BATCH_N10_LOS:
        r = pick_analysis(C24, C32, nodes_u(lo, 0.99, 10), eps_glob)
        r.update({"span": [lo, 0.99], "n": 10})
        res["pick"].append(r)
        log(f"[{label}] span [{lo},0.99] n=10: lam_min={r['lambda_min_scaled']:.3e} err={r['err_bound']:.1e} "
            f"-> {r['verdict']}")
    res["C_values"] = {"n_gl24": sorted(C24.vals.items()), "n_gl32": sorted(C32.vals.items())}
    resummarise(res)
    return res


def resummarise(res):
    s, picks = res["summary"], res["pick"]
    best = min(picks, key=lambda r: r["lambda_min_scaled"])
    verdicts = sorted({r["verdict"] for r in picks})
    s.update({"min_lambda_min_scaled": best["lambda_min_scaled"], "argmin_span": best["span"], "argmin_n": best["n"],
              "argmin_err": best["err_bound"], "verdict_at_min": best["verdict"],
              "verdict_counts": {v: sum(r["verdict"] == v for r in picks) for v in verdicts},
              "n_node_sets": len(picks), "n_C_values": len(res["C_values"]["n_gl24"])})
    s["max_rel_C_err"] = max([s["max_rel_C_err"]] + [r["max_rel_entry_err"] for r in picks])


K0 = 4.0               # default conditioning constant of eps_value (calibrated below, raised per label by mpmath)
EXTRA_MP_ALPHAS = (0.751, 0.99)


def cond_g(alpha, base):
    """Conditioning profile of the double integrand: 1/L is evaluated near zeros of L at distance ~ alpha - 3/4
    (relative error ~ eps/(alpha - 3/4)), and 1/D(w) - 1/D(1) cancels for w -> 1 (alpha -> 1; absent for zeta)."""
    alpha = np.asarray(alpha, dtype=float)
    return 1 / (alpha - 0.75) + (0.0 if base == "zeta" else 1.0) / (1 - alpha)


def eps_value(alpha, base, K):
    """Per-value relative error floor of the double C: EPS0 + K eps_mach cond_g(alpha).  Calibration (double vs
    mpmath dps 25/35): chi4 -2.5e-13 at 0.751, 1.4e-14 at 0.78, 4.2e-15 at 0.9, 1.9e-14 at 0.99; chi3_1 3e-15 at
    0.751, 4.8e-15 at 0.99; zeta <= 2.8e-15 on [0.78, 0.99].  K0 = 4 covers all of these with a factor >= 2."""
    return EPS0 + K * np.finfo(float).eps * cond_g(alpha, base)


def reclassify(res):
    """Recompute every Pick verdict from the C values stored in the JSON (no new C evaluations)."""
    v24, v32 = dict(res["C_values"]["n_gl24"]), dict(res["C_values"]["n_gl32"])
    s = res["summary"]
    eps_glob = s["eps_Y"]
    if "K_cond" in s:
        fn = lambda a: eps_value(a, res["base"], s["K_cond"])
    else:                                               # pre-finalize JSON: flat floor
        eps_glob, fn = eps_glob + s["eps_C"], None
    return [pick_analysis(v24.__getitem__, v32.__getitem__, r["nodes"], eps_glob, fn) for r in res["pick"]]


def finalize(res, mp_dps=25, log=print):
    """Final error model for a saved result: mpmath checks at EXTRA_MP_ALPHAS (added to mp_check), the constant
    K_cond = max(K0, 2 dev / (eps cond_g)) over every mpmath point, then Pick verdicts, CM error bars and pair-defect
    error bars recomputed from the stored C values with R = r + eps_Y + eps_value(alpha)."""
    base, s = res["base"], res["summary"]
    model = T.Model(base, planted=res["planted"])
    v24, v32 = dict(res["C_values"]["n_gl24"]), dict(res["C_values"]["n_gl32"])
    done = {round(r["alpha"], 12) for r in res["mp_check"]}
    for a in EXTRA_MP_ALPHAS:
        if round(a, 12) in done:
            continue
        t1 = time.time()
        cmp_ = float(T.counterterm_mp(model, a, dps=mp_dps))
        c = v24[a] if a in v24 else T.counterterm(model, a, Y=s.get("Y", 45.0))
        res["mp_check"].append({"alpha": a, "C_double": c, "C_mp": cmp_, "rel_err": abs(c - cmp_) / abs(cmp_),
                                "seconds": time.time() - t1})
        log(f"[{res['label']}] mp check alpha={a}: rel err {res['mp_check'][-1]['rel_err']:.2e}")
    eps = np.finfo(float).eps
    K = max([K0] + [2 * r["rel_err"] / (eps * float(cond_g(r["alpha"], base))) for r in res["mp_check"]])
    for r in res["mp_check"]:
        r["eps_value"] = float(eps_value(r["alpha"], base, K))
        r["covered"] = bool(r["rel_err"] <= r["eps_value"])
    s["K_cond"] = K
    ev = lambda a: float(eps_value(a, base, K)) + s["eps_Y"]
    for r, q in zip(res["pick"], reclassify(res)):
        r.update(q)
    for row in res["cm"]:
        b, h, km = row["base"], row["h"], row["kmax"]
        pts = [b + i * h for i in range(km + 1)]
        dc = max(abs(v32[t] - v24[t]) + ev(t) * abs(v24[t]) for t in pts)
        row["err"] = [2 ** k * dc / h ** k for k in range(1, km + 1)]
        row["nonneg_within_err"] = [bool(x >= -e) for x, e in zip(row["signs"], row["err"])]
    for pr in res["pairs"]:
        a, b = pr["a"], pr["b"]
        rr = [abs(v32[t] - v24[t]) / abs(v24[t]) + ev(t) for t in (a, b, (a + b) / 2)]
        pr["err"] = (1 - pr["defect"]) * (rr[0] + rr[1] + 2 * rr[2])
    s["cm_all_nonneg_within_err"] = all(all(r["nonneg_within_err"]) for r in res["cm"])
    s["pairs_all_positive_beyond_err"] = all(p["defect"] > p["err"] for p in res["pairs"])
    s["max_rel_C_err_mp"] = max(r["rel_err"] for r in res["mp_check"])
    s["max_rel_C_err"] = s["max_rel_C_err_mp"]
    res["error_model"] = ERROR_MODEL
    resummarise(res)
    s["max_rel_C_err_model"] = max(r["max_rel_entry_err"] for r in res["pick"])
    s["finalized"] = True
    return res


def zeta_mp_resolution(dps=25, log=print):
    """The three zeta node sets flagged "negative beyond error" in the original batch A run: lambda_min with rounded
    midpoints (t3_pick.pick), exact midpoints, and all-mpmath entries + mpmath eigenvalues."""
    model = T.Model("zeta")
    C24, C32 = CCache(model), CCache(model, n_gl=32)
    rows = []
    for lo, n in [(0.78, 10), (0.82, 8), (0.82, 10)]:
        nodes = T.u_nodes(lo, 0.99, n)
        lam_round = float(T.scaled_eigs(T.pick(lambda a: C24(a), nodes))[0])
        r = pick_analysis(C24, C32, nodes, 2 * EPS0)
        m = mp_pick("zeta", nodes, dps=dps, log=log)
        dn = nodes_u(lo, 0.99, n)
        rd = pick_analysis(C24, C32, dn, 2 * EPS0)
        rows.append({"span": [lo, 0.99], "n": n, "lambda_rounded_midpoints": lam_round,
                     "lambda_exact_midpoints": r["lambda_min_scaled"], "err_bound": r["err_bound"],
                     "verdict_double": r["verdict"], **m,
                     "dyadic": {"lambda_double": rd["lambda_min_scaled"], "err_bound": rd["err_bound"],
                                "verdict_double": rd["verdict"]}})
    return {"label": "zeta", "dps": dps, "rows": rows}


TABLE_HEADER = ("| label | node sets | min scaled lambda_min (err; n, lo) | verdict counts | CM k=1..4 all >= 0? | "
                "min pair defect | max rel C error: vs mpmath (error model) |\n|---|---|---|---|---|---|---|\n")


def table_row(res) -> str:
    s = res["summary"]
    vc = ", ".join(f"{k}: {n}" for k, n in s["verdict_counts"].items())
    ks = sorted({k for r in res["cm"] for k in range(1, r["kmax"] + 1)})
    cm = "yes" if s["cm_all_nonneg"] else ("yes within err" if s["cm_all_nonneg_within_err"] else "NO")
    return (f"| {res['label']} | {len(res['pick'])} | {s['min_lambda_min_scaled']:.2e} (err {s['argmin_err']:.1e}; "
            f"n={s['argmin_n']}, lo={s['argmin_span'][0]}) | {vc} | {cm} (k={ks[0]}..{ks[-1]}) | "
            f"{s['min_pair_defect']:.2e} | {s['max_rel_C_err_mp']:.1e} (model {s['max_rel_C_err_model']:.1e}) |")


def write_table(out=Path("results/track3")):
    rows = [table_row(json.loads((out / f"chars_{lab}.json").read_text()))
            for lab in BATCH_LABELS if (out / f"chars_{lab}.json").exists()]
    md = ("# Track 3 chars: Pick / CM / log-convexity of C(alpha), true characters (numerical evidence, not proof)\n\n"
          "Driver `riemann_lab/t3_chars.py` (batches A + B). Node sets: u = -log(alpha - 3/4) grids on [lo, 0.99], "
          "lo in {0.751, 0.76, 0.78, 0.82}, n in {4, 6, 8} plus n = 10 for lo in {0.78, 0.82}; Y = 15, n_gl = 24 "
          "(check n_gl = 32, Y = 55), dyadic nodes (exact midpoints). Error model (module docstring): per-value "
          "R = |C32 - C24|/C + eps_Y + 5e-15 + K eps (1/(alpha-3/4) + [chi]/(1-alpha)), K >= 4 calibrated on "
          "mpmath at alpha = 0.751, 0.78, 0.9, 0.99 (the double integrand is ill-conditioned near 3/4: chi5_1 "
          "is off by 1.4e-12 at 0.751); Pick err = n max|dS| (Weyl) + 2 n eps lambda_max. No node set is "
          "negative beyond error; inconclusive = |lambda_min| below its error bar (only sets with cond >= 2e12).\n\n"
          + TABLE_HEADER + "\n".join(rows) + "\n")
    zp = out / "chars_zeta_mp.json"
    if zp.exists():
        z = json.loads(zp.read_text())
        md += ("\n## zeta: the earlier \"negative beyond error\" was a midpoint-rounding artefact\n\n"
               "| span, n | rounded midpoints | exact midpoints (err) | all-mpmath (dps %d) | max rel C dev double vs mp |\n"
               "|---|---|---|---|---|\n" % z["dps"])
        for r in z["rows"]:
            md += (f"| [{r['span'][0]}, 0.99], {r['n']} | {r['lambda_rounded_midpoints']:.3e} | "
                   f"{r['lambda_exact_midpoints']:.2e} ({r['err_bound']:.1e}) | {r['lambda_min_scaled_mp']:.3e} | "
                   f"{r['max_rel_C_dev_double_vs_mp']:.1e} |\n")
    md += ("\nBatch C (chi8b, chi11_5, chi13_1, chi13_6) is reported separately by `t3_chars_c.py` (chars_C.md).\n")
    (out / "chars.md").write_text(md)
    return md


def md_row(res) -> str:
    s = res["summary"]
    v = s["verdict_at_min"]
    vc = ", ".join(f"{k}: {n}" for k, n in s["verdict_counts"].items())
    cm = "yes" if s["cm_all_nonneg"] else ("yes within err" if s["cm_all_nonneg_within_err"] else "NO")
    return (f"| {res['label']} | {s['min_lambda_min_scaled']:.3e} (err {s['argmin_err']:.1e}, n={s['argmin_n']}, "
            f"lo={s['argmin_span'][0]}) | {v} ({vc}) | {cm} | {s['min_pair_defect']:.3e} | {s['max_rel_C_err']:.1e} |")


MD_HEADER = ("| label | min over node sets of scaled lambda_min | verdict | CM signs all >= 0? | min pair defect | "
             "max relative C error |\n|---|---|---|---|---|---|\n")


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    out = Path("results/track3")
    out.mkdir(parents=True, exist_ok=True)
    log = lambda *a: print(*a, flush=True)
    if "--finalize" in argv:
        for lab in BATCH_LABELS:
            f = out / f"chars_{lab}.json"
            if f.exists():
                f.write_text(json.dumps(finalize(json.loads(f.read_text()), log=log), indent=1))
    if "--zeta-mp" in argv:
        (out / "chars_zeta_mp.json").write_text(json.dumps(zeta_mp_resolution(), indent=1))
    labels = [a for a in argv if not a.startswith("--")]
    for lab in labels:
        res = finalize(run_batch_label(lab, log=log), log=log)
        (out / f"chars_{safe_name(lab)}.json").write_text(json.dumps(res, indent=1))
        print(table_row(res), flush=True)
    if "--table" in argv or "--finalize" in argv or labels:
        print(write_table(out))


if __name__ == "__main__":
    main()
