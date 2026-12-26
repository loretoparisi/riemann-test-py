"""Step 4 Track 3, `chars` batch C: chi8b, chi11_5, chi13_1, chi13_6 (true characters, no planted zeros).

Numerical evidence on the counterterm C(alpha) of `t3_pick` (not a proof of anything). Of these four labels only
chi13_1 is a complex character (chi8b, chi11_5, chi13_6 are real); the batch letter C is not "complex".

Three passes, all C values cached in the JSON so the analysis can be redone without recomputation:

1. double pass: C(alpha) with base rule (Y = 15, n_gl = 24), check rule (Y = 15, n_gl = 32), and a truncation check
   (Y = 55, n_gl = 24) at 5 alphas. Y = 15 instead of 45 for wall time: the Gamma factor makes the tail |y| > 15 ~
   e^{-15 pi} relative, and the Y = 55 comparison (eps_Y) enters every error bar.
2. mpmath pass: C at 1-2 alphas with dps = 18, Gauss-Legendre of degree 16 (the double rules use 24/32) on the same
   graded panels, with mp.dirichlet instead of the vectorised Hurwitz code. chi8b also keeps the two values of the
   earlier adaptive check (t3_pick.counterterm_mp, tanh-sinh, dps 25, Y = 40) at alpha = 0.78, 0.9 (`LEGACY_MP`).
3. analysis (`analyse`), honest error model for each Pick matrix S = D^-1/2 P D^-1/2 (scaled, D = diag P):
     per-entry relative error r_jk = |C32 - C24|/C24 + eps_floor,  eps_floor = eps_Y + max mp deviation + 1e-15;
     |dS_jk| <= |S_jk| (r_jk + (r_jj + r_kk)/2) (first order);
     err = n * max_jk |dS_jk| + n * eps_mach * ||S||_2      (Weyl: |d lambda| <= ||dS||_2 <= n max|dS_jk|; the second
                                                             term is the backward error floor of eigvalsh).
   Verdict: "PSD within error" if lambda_min > err, "negative beyond error" if lambda_min < -err, else "inconclusive".
   The floor includes the mpmath deviation, so a systematic error shared by n_gl = 24 and 32 (same panels) is not missed
   (the flaw behind the zeta lambda_min = -1.9e-13 vs err 3.3e-14 report in t3_chars: midpoint rounding and an error
   estimate from two rules sharing the same error).
   We also record lambda_min of the n_gl = 32 matrix and check |lambda24 - lambda32| <= err.

Grid (bounded by wall time): Pick spans [lo, 0.99], lo in {0.751, 0.76, 0.82}, n in {4, 6, 8}, plus the short span
[0.751, 0.85] (n = 6), all u = -log(alpha - 3/4) spaced (dense towards 3/4, where the critical-line
zeros put the 1/|alpha - 3/4| singularity). CM signs (-1)^k Delta_h^k C / h^k, k = 1..4, h = 2e-3, at 12
u-spaced alphas in [0.755, 0.99]; 12 random pair defects (two-node log-convexity).

    python -m riemann_lab.t3_chars_c [--quick] [LABEL ...]   -> results/track3/chars_<label>.json, chars_c.md
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np

from . import t3_pick as T

LABELS_C = ["chi13_1", "chi8b", "chi11_5", "chi13_6"]   # complex label first
COMPLEX = {"chi13_1"}
Y_BASE, Y_CHECK = 15.0, 55.0
LOS = (0.751, 0.76, 0.82)                  # wall time: ~0.3-1.3 s per C value per rule
SPANS = [((lo, 0.99), n) for lo in LOS for n in (4, 6, 8)] + [((0.751, 0.85), 6)]
CM_CONFIGS = ((2e-3, 4),)
N_PAIRS = 12
EPS_Y_ALPHAS = (0.751, 0.76, 0.82, 0.9, 0.99)
MP_ALPHAS = {"chi8b": (0.9,), "chi11_5": (0.9,), "chi13_1": (0.9, 0.76), "chi13_6": (0.9,)}   # wall time: 0.76 costs ~5 min
LEGACY_MP = {"chi8b": [                                  # earlier session, t3_pick.counterterm_mp (dps 25, Y 40)
    {"alpha": 0.78, "C_double": 0.06889101500262682, "C_mp": 0.06889101500262594, "rel_dev": 1.2691069101812257e-14,
     "method": "t3_pick.counterterm_mp adaptive tanh-sinh, dps 25, Y 40", "seconds": 5120.8},
    {"alpha": 0.9, "C_double": 0.01318587627840103, "C_mp": 0.01318587627840104, "rel_dev": 6.577960536526303e-16,
     "method": "t3_pick.counterterm_mp adaptive tanh-sinh, dps 25, Y 40", "seconds": 52.2}]}
EPS0, EPS_MACH = 1e-15, float(np.finfo(float).eps)
OUT = Path("results/track3")


def cm_alphas(n=12, lo=0.755, hi=0.99):
    return [float(a) for a in T.u_nodes(lo, hi, n)]


def pair_list(n=12, seed=0):
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(n):
        a, b = sorted(rng.uniform(0.751, 0.99, size=2))
        if b - a < 1e-3:
            b = min(0.99, a + 1e-2)
        out.append((float(a), float(b)))
    return out


class Cache:
    def __init__(self, model, Y, n_gl, vals=None):
        self.model, self.Y, self.n_gl = model, Y, n_gl
        self.vals = dict(vals or {})

    def __call__(self, a):
        a = float(a)
        if a not in self.vals:
            self.vals[a] = T.counterterm(self.model, a, Y=self.Y, n_gl=self.n_gl)
        return self.vals[a]


def pick_exact(Cf, nodes):
    """P_jk = C((a_j + a_k)/2) at the exact floating-point midpoints (no rounding of the key)."""
    nodes = [float(x) for x in nodes]
    n = len(nodes)
    P = np.empty((n, n))
    for i in range(n):
        for j in range(i, n):
            P[i, j] = P[j, i] = Cf((nodes[i] + nodes[j]) / 2)
    return P


def scaled(P):
    d = 1 / np.sqrt(np.diag(P))
    return P * d[:, None] * d[None, :]


def required_alphas(quick=False):
    """All alphas the double pass needs (for both rules)."""
    spans = [((0.76, 0.99), 4)] if quick else SPANS
    al = set()
    for (lo, hi), n in spans:
        nd = T.u_nodes(lo, hi, n)
        al |= {(float(x) + float(y)) / 2 for x in nd for y in nd}
    cfg = CM_CONFIGS[:1] if quick else CM_CONFIGS
    for h, k in cfg:
        for a in (cm_alphas(2) if quick else cm_alphas()):
            b = a if a + k * h <= 0.995 else a - k * h
            al |= {b + i * h for i in range(k + 1)}
    for a, b in pair_list(2 if quick else N_PAIRS):
        al |= {a, b, (a + b) / 2}
    return sorted(al), spans, cfg


def double_pass(label, quick=False, log=print):
    t0 = time.time()
    model = T.Model(label)
    alphas, spans, cfg = required_alphas(quick)
    C24, C32, C55 = Cache(model, Y_BASE, 24), Cache(model, Y_BASE, 32), Cache(model, Y_CHECK, 24)
    for a in (EPS_Y_ALPHAS[3:4] if quick else EPS_Y_ALPHAS):
        C24(a), C55(a)
    for i, a in enumerate(alphas):
        C24(a), C32(a)
        if i % 50 == 0:
            log(f"[{label}] double {i}/{len(alphas)} ({time.time() - t0:.0f}s)")
    return {"label": label, "complex_character": label in COMPLEX, "quick": quick,
            "rules": {"base": [Y_BASE, 24], "check_gl": [Y_BASE, 32], "check_Y": [Y_CHECK, 24]},
            "spans": [[list(s), n] for s, n in spans], "cm_configs": [list(c) for c in cfg],
            "cm_alphas": cm_alphas(2) if quick else cm_alphas(), "pairs_ab": pair_list(2 if quick else N_PAIRS),
            "C24": sorted(C24.vals.items()), "C32": sorted(C32.vals.items()), "C55": sorted(C55.vals.items()),
            "mp": [] if quick else [dict(r) for r in LEGACY_MP.get(label, [])], "seconds_double": time.time() - t0}


# ------------------------------------------------------------------ independent mpmath values
_GLMP: dict = {}


def _gl_mp(n, dps):
    key = (n, dps)
    if key not in _GLMP:
        with mp.workdps(dps + 10):
            x0 = np.polynomial.legendre.leggauss(n)[0]
            xs, ws = [], []
            for x in x0:
                x = mp.mpf(x)
                for _ in range(5):
                    p0, p1 = mp.legendre(n, x), mp.legendre(n - 1, x)
                    dp = n * (x * p0 - p1) / (x * x - 1)
                    x -= p0 / dp
                p0, p1 = mp.legendre(n, x), mp.legendre(n - 1, x)
                dp = n * (x * p0 - p1) / (x * x - 1)
                xs.append(x)
                ws.append(2 / ((1 - x * x) * dp * dp))
        _GLMP[key] = (xs, ws)
    return _GLMP[key]


def counterterm_mp_gl(label, alpha, dps=18, n=16, width=0.5, Y=Y_BASE):
    """C(alpha) in mpmath: GL of degree n (16, unlike the double rules 24/32) on the graded panels."""
    from . import hlr, s34_decay as D
    model = T.Model(label)
    chi = D.character(label)
    br = T._panels(float(alpha), model, Y, width)
    with mp.workdps(dps):
        xs, ws = _gl_mp(n, dps)
        vals = [mp.mpc(v) for v in chi.values]
        inv1 = hlr.inv_L1(chi)
        a = mp.mpf(alpha)

        def f(y):
            s = (1 - a) + 1j * y
            return abs(mp.gamma(s) * (1 / mp.dirichlet(1 - 2 * s, vals) - inv1)) ** 2
        tot = mp.mpf(0)
        for lo, hi in zip(br[:-1], br[1:]):
            lo, hi = mp.mpf(lo), mp.mpf(hi)
            h, c = (hi - lo) / 2, (hi + lo) / 2
            tot += h * mp.fsum(w * f(c + h * x) for x, w in zip(xs, ws))
        return tot / (2 * mp.pi)


def mp_pass(res, alphas, log=print):
    C24 = dict((float(a), c) for a, c in res["C24"])
    model = T.Model(res["label"])
    for r in res["mp"]:                      # legacy values: compare against the current base-rule double value
        if not r["method"].startswith("mp GL") and not r.get("refreshed"):
            a = float(r["alpha"])
            if a not in C24:
                C24[a] = T.counterterm(model, a, Y=Y_BASE)
            r.update({"C_double_legacy_run": r["C_double"], "C_double": C24[a], "refreshed": True,
                      "rel_dev": abs(C24[a] - r["C_mp"]) / abs(r["C_mp"])})
    res["C24"] = sorted(C24.items())
    for a in alphas:
        if any(r["alpha"] == a and r["method"].startswith("mp GL") for r in res["mp"]):
            continue
        t1 = time.time()
        v = float(counterterm_mp_gl(res["label"], a))
        c = C24.get(a, T.counterterm(model, a, Y=Y_BASE))
        res["mp"].append({"alpha": a, "C_double": c, "C_mp": v, "rel_dev": abs(c - v) / abs(v),
                          "method": "mp GL deg 16, dps 18, width 0.5, Y 15", "seconds": time.time() - t1})
        log(f"[{res['label']}] mp alpha={a}: rel dev {res['mp'][-1]['rel_dev']:.2e} ({time.time() - t1:.0f}s)")
    return res


# ------------------------------------------------------------------ analysis from cached values
def verdict(lam, err):
    return "PSD within error" if lam > err else ("negative beyond error" if lam < -err else "inconclusive")


def analyse(res):
    C24 = dict((float(a), c) for a, c in res["C24"])
    C32 = dict((float(a), c) for a, c in res["C32"])
    C55 = dict((float(a), c) for a, c in res["C55"])
    eps_Y = max(abs(C55[a] - C24[a]) / abs(C24[a]) for a in C55)
    mp_dev = max((r["rel_dev"] for r in res["mp"]), default=0.0)
    floor = eps_Y + mp_dev + EPS0
    rel = lambda a: abs(C32[a] - C24[a]) / abs(C24[a]) + floor
    picks = []
    for (lo, hi), n in res["spans"]:
        nodes = [float(x) for x in T.u_nodes(lo, hi, n)]
        P = pick_exact(C24.__getitem__, nodes)
        P32 = pick_exact(C32.__getitem__, nodes)
        R = pick_exact(rel, nodes)
        S = scaled(P)
        ev = np.linalg.eigvalsh(S)
        lam, lam32 = float(ev[0]), float(np.linalg.eigvalsh(scaled(P32))[0])
        rd = np.diag(R)
        dS = np.abs(S) * (R + (rd[:, None] + rd[None, :]) / 2)
        err = float(n * dS.max() + n * EPS_MACH * abs(ev[-1]))
        picks.append({"span": [lo, hi], "n": n, "nodes": nodes, "lambda_min_scaled": lam,
                      "lambda_min_scaled_gl32": lam32, "lambda_max_scaled": float(ev[-1]),
                      "cond": float(abs(ev[-1] / lam)) if lam else math.inf, "err_bound": err,
                      "gl32_within_err": bool(abs(lam - lam32) <= err), "max_rel_entry_err": float(R.max()),
                      "verdict": verdict(lam, err)})
    cm = []
    for h, k in res["cm_configs"]:
        k = int(k)
        for a in res["cm_alphas"]:
            b = a if a + k * h <= 0.995 else a - k * h
            st = [b + i * h for i in range(k + 1)]
            v = T.cm_signs(C24.__getitem__, b, h=h, kmax=k)
            v32 = T.cm_signs(C32.__getitem__, b, h=h, kmax=k)
            dc = max(rel(x) * abs(C24[x]) for x in st)
            errs = [2 ** j * dc / h ** j for j in range(1, k + 1)]
            cm.append({"alpha": a, "base": b, "h": h, "kmax": k, "signs": v, "signs_gl32": v32, "err": errs,
                       "strict_nonneg": [bool(x >= 0) for x in v],
                       "sign_verdict": [verdict(x, e) for x, e in zip(v, errs)]})
    pairs = []
    for a, b in res["pairs_ab"]:
        m = (a + b) / 2
        pd = 1 - C24[m] ** 2 / (C24[a] * C24[b])
        err = (1 - pd) * (rel(a) + rel(b) + 2 * rel(m))
        pairs.append({"a": a, "b": b, "defect": pd, "err": err, "verdict": verdict(pd, err)})
    best = min(picks, key=lambda r: r["lambda_min_scaled"])
    vs = [r["verdict"] for r in picks]
    cmv = [x for r in cm for x in r["sign_verdict"]]
    res.update({"error_model": "r = |C32-C24|/C24 + eps_Y + max mp dev + 1e-15; Pick err = n max|S_jk|(r_jk + "
                               "(r_jj+r_kk)/2) + n eps ||S||_2 (Weyl)",
                "pick": picks, "cm": cm, "pairs": pairs,
                "summary": {"eps_Y": eps_Y, "mp_dev": mp_dev, "n_mp": len(res["mp"]), "floor": floor,
                            "min_lambda_min_scaled": best["lambda_min_scaled"], "argmin_err": best["err_bound"],
                            "argmin_span": best["span"], "argmin_n": best["n"], "verdict_at_min": best["verdict"],
                            "verdict_counts": {v: vs.count(v) for v in sorted(set(vs))},
                            "all_gl32_within_err": all(r["gl32_within_err"] for r in picks),
                            "cm_strict_all_nonneg": all(all(r["strict_nonneg"]) for r in cm),
                            "cm_verdict_counts": {v: cmv.count(v) for v in sorted(set(cmv))},
                            "min_pair_defect": min(p["defect"] for p in pairs),
                            "pair_verdict_counts": {v: [p["verdict"] for p in pairs].count(v)
                                                    for v in sorted({p["verdict"] for p in pairs})},
                            "max_rel_C_err": max(max(abs(C32[a] - C24[a]) / abs(C24[a]) for a in C32), eps_Y,
                                                 mp_dev),
                            "n_C_values": len(C24)}})
    return res


MD_HEADER = ("| label | complex? | node sets | min scaled lambda_min (err; span, n) | Pick verdict counts | "
             "CM signs k=1..4 ok? | min pair defect | max rel C error (gl, Y, mp) |\n|---|---|---|---|---|---|---|---|\n")


def md_row(res):
    s = res["summary"]
    cmc = s["cm_verdict_counts"]
    cm_ok = "NO" if cmc.get("negative beyond error") else "yes"
    cm_txt = f"{cm_ok} ({', '.join(f'{k}: {v}' for k, v in cmc.items())})"
    return (f"| {res['label']} | {'yes' if res['complex_character'] else 'no'} | {len(res['pick'])} "
            f"| {s['min_lambda_min_scaled']:.3e} (err {s['argmin_err']:.1e}; {s['argmin_span']}, n={s['argmin_n']}) "
            f"| {', '.join(f'{k}: {v}' for k, v in s['verdict_counts'].items())} | {cm_txt} "
            f"| {s['min_pair_defect']:.2e} | {s['max_rel_C_err']:.1e} (eps_Y {s['eps_Y']:.0e}, mp {s['mp_dev']:.0e}, "
            f"{s['n_mp']} mp nodes) |")


MD_NOTES = """
Notes.
* Every Pick matrix is PSD beyond its error bar, every CM sign k = 1..4 is positive beyond its bar, every pair defect
  is positive beyond its bar. The tightest case is chi13_6 on [0.82, 0.99], n = 8: lambda_min = 1.2e-12 vs err
  3.6e-13 (only a factor 3.4); the n = 8 sets on [0.82, 0.99] are at the edge of double precision (cond ~ 1e11-1e12).
* chi13_1 (the only complex character here): the mpmath value at alpha = 0.76 deviates from the double value by
  9.6e-14 relative (vs 1e-16 at 0.9); this deviation is in the error floor of every entry of that label.
* An earlier run of the batch-C driver (killed) used t3_chars code that rounded alpha keys to 13 decimals; its C
  values differ from the exact-alpha ones by up to 3.6e-12 relative and its chi8b lambda_min on [0.82, 0.99], n = 8
  (1.2597e-11, err 2.5e-14) differs from the exact one (1.2957e-11) by 3.6e-13, i.e. 14x its error bar. The current
  error model (mpmath deviation in the floor, n max|dS| Weyl bound) gives 2.7e-13 there; the shift itself is not an
  error of the current values (exact alphas; the refined rule width 0.25, n_gl 32 agrees to 1e-15 at alpha = 0.757).
"""


def write_md(labels, out=OUT):
    rows = []
    for lab in labels:
        p = out / f"chars_{lab}.json"
        if p.exists():
            r = json.loads(p.read_text())
            if "summary" in r and "cm_verdict_counts" in r["summary"]:
                rows.append(md_row(r))
    md = ("# Track 3 chars batch C: chi8b, chi11_5, chi13_1, chi13_6\n\n"
          "Numerical evidence only (not a proof). True characters, no planted zeros; only chi13_1 is complex.\n"
          "Driver `riemann_lab/t3_chars_c.py`. Base rule Y = 15, n_gl = 24; per-value error |C(n_gl=32) - C(n_gl=24)| "
          "plus a floor eps_Y (Y = 55 check at 5 alphas) + max mpmath deviation (independent dps-18 GL at alpha = 0.9, "
          "plus 0.76 for chi13_1 and the adaptive 0.78 check for chi8b) + 1e-15. Pick error: Weyl, err = n max|dS_jk| + n eps ||S||_2 on the "
          "diagonally scaled matrix. Node sets: [lo, 0.99], lo in {0.751, 0.76, 0.82}, n in {4, 6, 8}, plus "
          "[0.751, 0.85] with n = 6, u = -log(alpha - 3/4) spaced. CM: forward "
          "differences k = 1..4, h = 2e-3, 12 alphas in [0.755, 0.99] (\"inconclusive\" = |value| below its "
          "error bar, never counted as a sign; \"PSD within error\" in the CM column means the sign value is > 0 beyond "
          "its bar).\n\n" + MD_HEADER + "\n".join(rows) + "\n" + MD_NOTES)
    (out / "chars_c.md").write_text(md)
    return md


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    quick = "--quick" in argv
    labels = [a for a in argv if not a.startswith("--")] or LABELS_C
    OUT.mkdir(parents=True, exist_ok=True)
    pr = lambda m: print(m, flush=True)
    path = lambda lab: OUT / (f"chars_{lab}" + ("_quick" if quick else "") + ".json")
    for lab in labels:                                       # pass 1: double precision
        p = path(lab)
        if p.exists() and "C24" in json.loads(p.read_text()):
            pr(f"[{lab}] double pass cached")
            continue
        res = analyse(double_pass(lab, quick=quick, log=pr))
        p.write_text(json.dumps(res, indent=1))
        pr(f"[{lab}] double pass done ({res['seconds_double']:.0f}s)")
    for k in range(2):                                       # pass 2: mpmath, first node of every label, then second
        for lab in labels:
            p = path(lab)
            res = json.loads(p.read_text())
            al = MP_ALPHAS[lab][:1] if quick else MP_ALPHAS[lab][k:k + 1]
            if quick and k:
                continue
            res = analyse(mp_pass(res, al, log=pr))
            p.write_text(json.dumps(res, indent=1))
            pr(md_row(res))
    if not quick:
        pr(write_md(labels))


if __name__ == "__main__":
    main()
