"""Step 4 Track 1: the optimal tower tail exponent e*(alpha) = 2 alpha - 1 - Theta against the stored S3.4 fits
(numerical evidence, not proof).

Lean (Step 4 Track 1) proves that the optimal exponent e in sum_(m >= n) |c_m(alpha)|^2 << n^(-e) is
e*(alpha) = 2 alpha - 1 - Theta_chi, Theta_chi = sup Re rho, so GRH <=> e* = 2 alpha - 3/2, and that a planted zero at
beta > 1/2 gives e* = 2 alpha - 1 - beta (the tail diverges, e* <= 0, for alpha <= alpha* = (1 + beta)/2).

This module reads only results/s34/wave{1,3,4}/*.json (no tower is recomputed) and tabulates per cell
(character or model, alpha): the stored fitted exponent, the prediction 2 alpha - 1 - Theta (Theta = 1/2 for the 12
true L-functions, whose zeros the S3.4 cache checked on the line to height 1000; Theta = beta for the planted series),
the difference and a pass/fail.

Fitted exponent: the S3.4 estimator, least squares log T_n = log A - e log n + ripple terms at `s34_decay.ripple_freqs`
on the cleaned tower, n in [2^10, 2^17] (`gamma_fit` in wave 1/4, `tower.gamma_fit_ripple` in wave 3).

Tolerance. The S3.4 report states no tolerance for the exponent (it reports max |gamma_fit - pred| = 0.0363 and calls
it ripple-limited), so the tolerance is max(3 sigma, 1e-4), with the floor 10x the ~1e-5 absolute accuracy the report
(wave 4) gives for long-window fits and sigma a per-cell systematic error read from the stored fits:
  * true L (wave 1, 4): sigma = max(|tower fit - expansion fit|, half-spread of the expansion fit over the windows
    [2^10, 2^k], k = 17, 18, 19 (`fits.expansion_by_range`), LS slope standard error rms / sqrt(Sxx));
  * planted (wave 3): sigma = max(|plain fit - ripple fit|, rms / sqrt(Sxx)) (no window scan was stored).

Finite-n diagnosis (closed form, cheap: a few seconds per character). The leading-order closed form of the tail,
T_n ~ 2^(2-2alpha) sum_(j,k) d_j conj(d_k) 2^(-S) n^e / (-e) (`s34_falsify.lead_logT`, residue terms from the zero cache),
fitted with the same estimator on the same window, gives the finite-window prediction e_win (the plain LS fits of
tower and closed form agree to 6e-5 in every cell; the ripple fits to 5e-5; the plain pair is compared); its secant between
n = 2^(K/2) and 2^K, K = 10^5, gives the closed form's asymptotic exponent e_far. A cell that misses e* is classified
  * pre-asymptotic when the stored fit equals e_win (within the cell tolerance) and e_far equals e* (within 1e-3, or
    the closed form diverges where e* <= 0): the data window [2^10, 2^17] is below the crossover where the
    Theta-term dominates (moved zeros with small residue ~ e^(-pi gamma/4)), so the miss is a finite-n effect;
  * unexplained otherwise (counted as FAIL).
Cells whose stored tail is infinite (alpha <= alpha*) pass when e* <= 0 (divergence read off the model's residue terms, not observed in the tower).

Run:  python -m riemann_lab s4-track1 [--no-lead]   (writes results/s4_track1.json)
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
S34 = ROOT / "results" / "s34"
OUT = ROOT / "results" / "s4_track1.json"
N_SIGMA = 3.0
TOL_FLOOR = 1e-4                 # 10x the ~1e-5 absolute accuracy of long-window fits (S3.4 report, wave 4)
FAR_K = 1e5                      # log2 n of the far secant
FAR_TOL = 1e-3


def predicted(alpha: float, theta: float) -> float:
    return 2 * alpha - 1 - theta


def _log_grid(lo: float, hi: float, per_octave: int = 18) -> list:
    """`s34_decay.log_grid` (copied so that the stored-only path imports nothing heavy)."""
    k = int(round((hi - lo) * per_octave)) + 1
    return sorted({int(round(2 ** t)) for t in np.linspace(lo, hi, k)})


def _slope_se(rms: float | None, n_range) -> float:
    if rms is None:
        return 0.0
    x = np.log(np.array(_log_grid(math.log2(n_range[0]), math.log2(n_range[1])), float))
    return float(rms / math.sqrt(np.sum((x - x.mean()) ** 2)))


# ------------------------------------------------------------------ stored cells
def _true_cell(d: dict, source: str) -> dict:
    f = d["fits"]
    rng = f["clean"]["n_range"]
    by = f.get("expansion_by_range", {})
    wins = [by[k] for k in ("17", "18", "19") if k in by]
    half_spread = (max(wins) - min(wins)) / 2 if wins else 0.0
    parts = {"tower_vs_expansion": abs(f["clean"]["ripple"] - f["expansion"]["ripple"]),
             "window_half_spread": half_spread, "slope_se": _slope_se(f["clean"]["ripple_rms"], rng)}
    return dict(source=source, label=d["label"], family="true L", model=d["label"], beta=None, theta=0.5,
                alpha=float(d["alpha"]), e_fit=float(d["gamma_fit"]), e_fit_plain=f["clean"]["plain"], n_range=rng,
                tail_finite=True, sigma=max(parts.values()), sigma_parts=parts)


def _planted_cell(c: dict, t: dict, source: str, label: str, family: str, beta: float, k: int | None) -> dict:
    rng = [2 ** 10, 2 ** 17]
    finite = bool(t["T_finite"]) and t.get("gamma_fit_ripple") is not None
    parts = {}
    if finite:
        parts = {"plain_vs_ripple": abs(t["gamma_fit"] - t["gamma_fit_ripple"]),
                 "slope_se": _slope_se(t["gamma_fit_rms"], rng)}
    return dict(source=source, label=label, family=family, model=f"{label}:{family}:b{beta}", beta=beta, theta=beta,
                k=k, alpha=float(c["alpha"]), e_fit=t.get("gamma_fit_ripple"), e_fit_plain=t.get("gamma_fit"),
                n_range=rng, tail_finite=finite, sigma=max(parts.values()) if parts else None, sigma_parts=parts,
                off_over_on=(c.get("amplitude") or {}).get("max_off_over_Aon"))


def load_cells(s34: Path = S34) -> list:
    """All cells with a stored tower fit (wave 1 grid, wave 4 edges, wave 3 planted / moved-zero towers)."""
    cells = []
    for p in sorted((s34 / "wave1").glob("*.json")):
        cells.append(_true_cell(json.loads(p.read_text()), f"wave1/{p.stem}"))
    for p in sorted((s34 / "wave4").glob("*.json")):
        cells.append(_true_cell(json.loads(p.read_text()), f"wave4/{p.stem}"))
    for p in sorted((s34 / "wave3").glob("planted_b*.json")):
        d = json.loads(p.read_text())
        b = float(d["beta0"])
        for key, c in d["cells"].items():
            if "tower" not in c:
                continue                                # lead-only cells (moved k = 2, 5): no tower fit stored
            fam = c["family"]
            k = None if fam == "converse" else int(fam.split("_k")[1])
            cells.append(_planted_cell(c, c["tower"], f"wave3/{p.stem}/{key}", "chi4", fam, b, k))
    for p in sorted((s34 / "wave3").glob("moved_*.json")):
        d = json.loads(p.read_text())
        lab = p.stem.replace("moved_", "")
        for key, c in d["cells"].items():
            if "tower" in c:
                cells.append(_planted_cell(c, c["tower"], f"wave3/{p.stem}/{key}", lab, "moved_k1", float(c["beta"]), 1))
    for c in cells:
        c["e_pred"] = predicted(c["alpha"], c["theta"])
        c["diff"] = None if c["e_fit"] is None else c["e_fit"] - c["e_pred"]
        c["tol"] = None if c["sigma"] is None else max(N_SIGMA * c["sigma"], TOL_FLOOR)
    return cells


# ------------------------------------------------------------------ closed form (cheap spot checks)
def _terms(c: dict) -> list:
    from . import s34_decay as D, s34_falsify as F
    if c["family"] == "true L":
        return D.residue_terms(c["label"])[0]
    if c["family"] == "converse":
        return list(F.planted_terms(c["beta"]))
    return F.moved_lead_terms(c["label"], c["beta"], c["k"])


def lead_exponents(c: dict, terms=None) -> dict:
    """Closed-form exponents of one cell: e_win (plain and ripple fit on the data window, divergent terms dropped)
    and e_far (secant at log2 n = K/2 .. K, inf-divergent -> None)."""
    from . import s34_decay as D, s34_falsify as F, s33_tower as S
    terms = _terms(c) if terms is None else terms
    a = c["alpha"]
    keep = [(s, d) for s, d in terms if 2 - 2 * a - 2 * s.real < -1e-12]
    dropped = len(terms) - len(keep)
    ns = _log_grid(math.log2(c["n_range"][0]), math.log2(c["n_range"][1]))
    T = np.exp(F.lead_logT(keep, a, np.log(np.array(ns, float))))
    fr = D.ripple_freqs(c["label"])
    e_plain, e_rip = S.gamma_fit(T, ns)[0], S.gamma_fit(T, ns, fr)[0]
    L = np.array([FAR_K / 2, FAR_K]) * math.log(2)
    lt = F.lead_logT(terms, a, L)
    e_far = None if not np.all(np.isfinite(lt)) else float(-(lt[1] - lt[0]) / (L[1] - L[0]))
    return dict(e_win=e_rip, e_win_plain=e_plain, e_far=e_far, lead_diverges=e_far is None, dropped_terms=dropped)


def _verdict(c: dict) -> tuple:
    e_pred = c["e_pred"]
    if not c["tail_finite"]:
        return ("PASS", "divergent tail, e* <= 0") if e_pred <= 1e-12 else ("FAIL", "stored tail infinite, e* > 0")
    if e_pred > 1e-12 and abs(c["diff"]) <= c["tol"]:
        return "PASS", "e_fit = e* within tol"
    lead = c.get("lead")
    if lead is None:
        return "FAIL", "misses e*; no closed-form diagnosis (--no-lead)"
    win_ok = abs(c["e_fit_plain"] - lead["e_win_plain"]) <= c["tol"]     # like-for-like: plain LS on both sides
    far_ok = lead["e_far"] is None and e_pred <= 1e-12 or lead["e_far"] is not None and abs(lead["e_far"] - e_pred) <= FAR_TOL
    if win_ok and far_ok:
        return "PRE", "pre-asymptotic: e_fit = closed-form window fit, closed form -> e* at large n"
    return "FAIL", f"misses e*; closed form window ok={win_ok}, far ok={far_ok}"


def run(lead: bool = True, write: bool = True, verbose: bool = True, s34: Path = S34, out: Path = OUT) -> dict:
    t0 = time.time()
    cells = load_cells(s34)
    cache: dict = {}
    if lead:
        for c in cells:
            key = (c["family"], c["label"], c["beta"], c.get("k"))
            if key not in cache:
                cache[key] = _terms(c)
            c["lead"] = lead_exponents(c, cache[key])
    for c in cells:
        c["verdict"], c["reason"] = _verdict(c)
    n = len(cells)
    n_pass = sum(c["verdict"] == "PASS" for c in cells)
    n_pre = sum(c["verdict"] == "PRE" for c in cells)
    n_fail = n - n_pass - n_pre
    graded = [c for c in cells if c["tail_finite"] and c["e_pred"] > 1e-12]
    direct = [c for c in graded if abs(c["diff"]) <= c["tol"]]
    true_L = [c for c in graded if c["family"] == "true L"]
    summary = dict(
        cells=n, PASS=n_pass, PRE=n_pre, FAIL=n_fail, ok=n_pass + n_pre,
        direct_e_star_checks=len(graded), direct_e_star_pass=len(direct),
        divergent_cells=sum(not c["tail_finite"] for c in cells),
        true_L_cells=len(true_L), true_L_pass=sum(c["verdict"] == "PASS" for c in true_L),
        max_abs_diff_true_L=max(abs(c["diff"]) for c in true_L),
        worst_true_L=sorted(((c["source"], round(c["diff"], 6), round(c["tol"], 6)) for c in true_L),
                            key=lambda r: -abs(r[1]))[:5],
        worst_planted=sorted(((c["source"], round(c["diff"], 6), round(c["tol"], 6), c["verdict"]) for c in graded
                              if c["family"] != "true L"), key=lambda r: -abs(r[1]))[:8],
        result="PASS" if n_fail == 0 else "FAIL", runtime_s=None)
    if lead:
        fin = [c for c in cells if c["tail_finite"]]
        summary["max_abs_fit_minus_closed_form_window"] = max(abs(c["e_fit"] - c["lead"]["e_win"]) for c in fin)
        summary["max_abs_fit_minus_closed_form_window_plain"] = max(abs(c["e_fit_plain"] - c["lead"]["e_win_plain"])
                                                                    for c in fin)
        summary["PRE_cells"] = [c["source"] for c in cells if c["verdict"] == "PRE"]
        far = [abs(c["lead"]["e_far"] - c["e_pred"]) for c in cells if c["lead"]["e_far"] is not None]
        summary["max_abs_closed_form_far_minus_e_star"] = max(far) if far else None
    summary["runtime_s"] = round(time.time() - t0, 1)
    rec = dict(method=__doc__.split("\n\n")[0], n_sigma=N_SIGMA, far_K_log2n=FAR_K, far_tol=FAR_TOL, lead=lead,
               summary=summary, cells=cells)
    if verbose:
        print(format_table(cells, lead))
        print(format_summary(summary))
    if write:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(rec, indent=1, default=float) + "\n")
        if verbose:
            print(f"wrote {out.relative_to(ROOT) if out.is_relative_to(ROOT) else out}")
    if verbose:
        print(f"result: {summary['result']} {summary['ok']}/{n} "
              f"(direct {summary['PASS']}, pre-asymptotic {summary['PRE']}, fail {summary['FAIL']})")
    return rec


def _f(x, w=9, p=5):
    return f"{'-':>{w}}" if x is None else f"{x:{w}.{p}f}"


def format_table(cells: list, lead: bool) -> str:
    h = (f"{'source':<34} {'model':<20} {'Theta':>5} {'alpha':>5} {'e_fit':>9} {'e*':>8} {'diff':>9} {'tol':>8}"
         + (f" {'e_win':>9} {'e_far':>9}" if lead else "") + "  verdict")
    L = ["Step 4 Track 1: stored S3.4 tail exponents vs e*(alpha) = 2 alpha - 1 - Theta "
         "(numerical evidence, not proof)", h]
    for c in cells:
        model = c["label"] if c["family"] == "true L" else f"{c['label']} {c['family']}"
        row = (f"{c['source'][:34]:<34} {model[:20]:<20} {c['theta']:5.2f} {c['alpha']:5.2f} {_f(c['e_fit'])} "
               f"{c['e_pred']:8.4f} {_f(c['diff'])} {_f(c['tol'], 8, 5)}")
        if lead:
            ld = c["lead"]
            row += f" {_f(ld['e_win'])} {'div' if ld['e_far'] is None else _f(ld['e_far']):>9}"
        L.append(row + f"  {c['verdict']}")
    return "\n".join(L)


def format_summary(s: dict) -> str:
    L = [f"cells {s['cells']}: PASS {s['PASS']}, PRE (pre-asymptotic, explained by the closed form) {s['PRE']}, "
         f"FAIL {s['FAIL']}; divergent tails (alpha <= alpha*) {s['divergent_cells']}",
         f"direct e* check (finite tail, e* > 0): {s['direct_e_star_pass']}/{s['direct_e_star_checks']} within 3 sigma",
         f"true L-functions (Theta = 1/2): {s['true_L_pass']}/{s['true_L_cells']}, max |e_fit - e*| = "
         f"{s['max_abs_diff_true_L']:.4f}",
         "worst true L: " + "; ".join(f"{a} {b:+.4f} (tol {t:.4f})" for a, b, t in s["worst_true_L"]),
         "worst planted: " + "; ".join(f"{a} {b:+.4f} (tol {t:.4f}) {v}" for a, b, t, v in s["worst_planted"])]
    if "max_abs_fit_minus_closed_form_window" in s:
        L.append(f"closed form: max |e_fit - e_win| = {s['max_abs_fit_minus_closed_form_window']:.2e} (ripple fits), "
                 f"{s['max_abs_fit_minus_closed_form_window_plain']:.2e} (plain fits), "
                 f"max |e_far - e*| = {s['max_abs_closed_form_far_minus_e_star']:.2e}")
    L.append("PRE = finite-n: the stored fit misses e* beyond tolerance but equals the closed-form fit on the same "
             "window, and the closed form reaches e* at large n; the data window does not confirm e* in these cells")
    L.append(f"runtime {s['runtime_s']} s")
    return "\n".join(L)


if __name__ == "__main__":
    import sys
    run(lead="--no-lead" not in sys.argv)
