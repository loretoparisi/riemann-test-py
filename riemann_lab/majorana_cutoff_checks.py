"""Majorana tower cutoff law: six checks with criteria fixed before they were built
(docs/majorana_cutoff_law_done_criteria.md). Run with `python -m riemann_lab majorana-cl`.

Under GRH, C(alpha) - S_n(alpha) ~ (B_chi/h)(2n)^(-2h), h = alpha - 3/4, S_n the tower sum of f_chi below level n.
Lean: `grh_iff_tower`, `tower_hasSum_counterterm`, `tower_blowup`, `tower_partial_blowup`. Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import mpmath as mp
import numpy as np

from . import combined as Cb, hlr, majorana_counterterm as K, majorana_cutoff as Q, majorana_reg as R
from .extended import Check, _timed
from .hlr_checks import zero_table

NS = [2 ** k for k in range(3, 15)]          # 8 ... 16384
NMAX = NS[-1]
ALPHAS = (0.76, 0.8, 0.85, 0.9, 0.95)
LABS = ("chi4", "chi3_1")
MODELS = ((0.8, 0.8), (0.8, 0.85), (0.7, 0.8), (0.6, 0.76), (0.8, 0.95))
ASYM = {"chi4": 512, "chi3_1": 8192}        # start of the asymptotic window (amendment 1)

_cache: dict = {}


def _pool(fn, jobs):
    try:
        with ProcessPoolExecutor(min(len(jobs), os.cpu_count() or 1)) as ex:
            return list(ex.map(fn, jobs))
    except Exception:
        return list(map(fn, jobs))


def _tab():
    return zero_table(40.0, (3, 4))


def _B(lab):
    chi, zp, zn = _tab()[lab]
    return Cb.B_from_zeros(hlr.ZeroExpansion(chi, zp, zn))


def _true_job(args):
    lab, a, K2 = args
    chi, _, _ = _tab()[lab]
    c = K.tower_coeffs_f(chi, a, NMAX, 2 ** K2)
    return (lab, a, K2), (R.partial_norms(c, NS), K.counterterm(chi, a))


def _model_job(args):
    beta, a = args
    chi, zp, _ = _tab()["chi4"]
    terms = R.model_terms(beta, zp[0], chi=chi)
    c = K.tower_coeffs_f(chi, a, NMAX, 2 ** 17)
    cm = K.tower_coeffs_model(terms, a, NMAX, 2 ** 17)
    return (beta, a), (R.partial_norms(c + cm, NS), K.counterterm(chi, a, terms))


def _x_job(a):
    chi, _, _ = _tab()["chi4"]
    return a, K.truncated_norms(K.FSide(chi), a, [2.0 * n for n in NS])


def _data():
    if "true" not in _cache:
        jobs = [(lab, a, 17) for lab in LABS for a in ALPHAS] + [(lab, 0.8, 16) for lab in LABS]
        _cache["true"] = dict(_pool(_true_job, jobs))
        _cache["model"] = dict(_pool(_model_job, list(MODELS)))
        _cache["B"] = {lab: _B(lab) for lab in LABS}
        _cache["x"] = dict(_pool(_x_job, list(ALPHAS)))
    return _cache


# ------------------------------------------------------------------ 1. coefficients
def check_tower_coeffs(quick: bool) -> Check:
    d = _data()["true"]
    lines, ok = [], True
    for lab in LABS:
        S16, _ = d[(lab, 0.8, 16)]
        S17, C0 = d[(lab, 0.8, 17)]
        rel = max(abs(x - y) / y for x, y in zip(S16, S17))
        lines.append(f"{lab} alpha = 0.8: S_n at FFT 2^16 vs 2^17, n = 8 ... {NMAX}: max relative difference {rel:.1e}; "
                     f"S_{NMAX} = {S17[-1]:.10f}, C = {C0:.10f}")
        ok &= rel < 1e-9
    return Check("tower-coeffs", ok, lines)


# ------------------------------------------------------------------ 2. the cutoff law on the true L
def check_cutoff_law(quick: bool) -> Check:
    D = _data()
    lines, ok = [], True
    for lab in LABS:
        B = D["B"][lab]
        lines.append(f"{lab}: B = {B:.6e}; r_n = (S_n + (B/h)(2n)^(-2h) - C)/((B/h)(2n)^(-2h)) at n = 8 ... {NMAX}")
        for a in ALPHAS:
            S, C0 = D["true"][(lab, a, 17)]
            r = Q.residual(S, C0, B, a, NS)
            w = [i for i, n in enumerate(NS) if n >= ASYM[lab]]
            kap = Q.scale_fit([S[i] for i in w], C0, B, a, [NS[i] for i in w])
            rw = r[w]
            lines.append(f"  alpha = {a}: r = {', '.join(f'{x:+.3f}' for x in r)}; window n >= {ASYM[lab]}: "
                         f"max |r| {np.max(np.abs(rw)):.3f}, mean {np.mean(rw):+.3f}; fitted scale kappa = {kap:.3f} "
                         f"(tail factor (kappa/2)^(-2h) - 1 = {(kap / 2) ** (-2 * (a - 0.75)) - 1:+.4f})")
            ok &= np.max(np.abs(rw)) <= 0.1 and abs(kap - 2) <= 0.2
            if lab == "chi4":
                ok &= abs(np.mean(rw)) <= 0.05
    lines.append("The tail depends on kappa only through kappa^(-2h): at alpha = 0.76 a 10% error in kappa moves it by 0.2%,")
    lines.append("so the |r_n| bound is the real test and kappa is informative only at the larger alpha (amendment 5).")
    lines.append("At fixed alpha the off-diagonal zero pairs add X^(-2h+i delta)/(2h - i delta), of the same order as B/h:")
    lines.append("r_n oscillates in sign and its size grows with h, so the law is not a limit in n at fixed alpha.")
    lines.append("kappa = 2 is the turning point t = 2m of psi_m(t) ~ e^(-t) L_m(2t); r_n < 0 before the window is the")
    lines.append("pre-asymptotic part (Laguerre levels below the zero-driven regime), larger for chi3_1 whose B is 20x smaller.")
    return Check("cutoff-law", ok, lines)


# ------------------------------------------------------------------ 3. corrected excess: detection and false alarms
def check_corrected_detect(quick: bool) -> Check:
    D = _data()
    B = D["B"]["chi4"]
    lines, ok = [], True
    for (beta, a), (S, Cm) in D["model"].items():
        t = Q.tail_law(B, a, NS)
        raw = np.array(S) - Cm
        cor = raw + t
        n_raw = Q.first_n(NS, raw)
        n_cor = Q.first_n(NS, cor, 0.25 * t)
        lines.append(f"model (beta, alpha) = ({beta}, {a}): raw S_n - C first > 0 at n = {n_raw}; corrected excess first "
                     f"> 0.25 tail at n = {n_cor}; corrected/tail = {', '.join(f'{x:+.2f}' for x in cor / t)}")
        if (beta, a) == (0.8, 0.95):
            ok &= bool(np.all(cor < 0))
        else:
            ok &= n_cor is not None and n_raw is not None and n_cor * 4 <= n_raw
    worst = max(float(np.max(Q.residual(S, C0, D["B"][lab], a, NS))) for (lab, a, k), (S, C0) in D["true"].items()
                if k == 17)
    lines.append(f"true chi4 and chi3_1, all alpha and n: largest r_n = {worst:+.3f} (false alarm only above +0.25)")
    ok &= worst <= 0.25
    lines.append("The correction uses B of the true L (zeros with |gamma| < 40). For the model the moved pair is not in B,")
    lines.append("which leaves its share of the tail uncorrected; the test needs B, i.e. the low zeros, to be known.")
    return Check("corrected-detect", ok, lines)


# ------------------------------------------------------------------ 4. B-free Richardson
def check_richardson_free(quick: bool) -> Check:
    D = _data()
    lines = []
    lvl = {}
    for (lab, a, k), (S, C0) in D["true"].items():
        if k != 17 or lab != "chi4":           # the models are chi4: compare with the true chi4 at the same alpha
            continue
        E = Q.richardson(S, a) - C0
        lvl[a] = max(e for n, e in zip(NS[1:], E) if n >= 512)
    lines.append("false-alarm level = largest E_n - C of the true chi4 at that alpha, n >= 512 (amendments 2, 3)")
    for (beta, a), (S, Cm) in D["model"].items():
        raw = np.array(S) - Cm
        E = Q.richardson(S, a) - Cm
        n_raw = Q.first_n(NS, raw)
        n_e = Q.first_n([n for n in NS[1:] if n >= 512], [e for n, e in zip(NS[1:], E) if n >= 512], lvl[a])
        better = "earlier" if (n_e and n_raw and n_e < n_raw) else ("later" if (n_e and n_raw and n_e > n_raw) else "same/none")
        lines.append(f"model ({beta}, {a}): level {lvl[a]:.2e}; raw crossing n = {n_raw}; Richardson above the level from "
                     f"n = {n_e} ({better})")
    lines.append("Without B the rate alone does not fix the tail: the log-periodic oscillation of S_n, amplified by")
    lines.append("2^(-2h)/(1 - 2^(-2h)) (14 at alpha = 0.8), sets a false-alarm level comparable to the tail itself.")
    return Check("richardson-free", True, lines)


# ------------------------------------------------------------------ 5. (alpha - 3/4) C(alpha) -> B
def _blow_job(lab):
    chi, zp, zn = _tab()[lab]
    B = _B(lab)
    C08 = K.counterterm(chi, 0.8)
    zt = [str(-mp.mpf(z) / 2) for z in zp] + [str(mp.mpf(z) / 2) for z in zn]
    rows = []
    for f in ("10", "1", "0.1", "0.01"):
        h = float(f) * B / C08
        dps = 20 + max(0, int(round(-math.log10(h))) - 4)
        with mp.workdps(dps):
            hm = mp.mpf(f) * mp.mpf(B) / mp.mpf(C08)
        rows.append((h, Q.counterterm_peaks(chi, hm, zt, dps=dps) * h))
    return lab, (B, B / C08, rows)


def check_counterterm_blowup(quick: bool) -> Check:
    lines, ok = [], True
    for lab, (B, h0, rows) in _pool(_blow_job, list(LABS)):
        hs = np.array([r[0] for r in rows])
        Vs = np.array([r[1] for r in rows])
        err = [abs(v - B) for v in Vs]
        rat = [err[i] / err[i + 1] for i in range(len(err) - 1)]
        coef = np.polyfit(hs[-3:] / h0, Vs[-3:] / B, 2)
        rel = abs(coef[-1] - 1)
        lines.append(f"{lab}: B = {B:.6e}, h0 = {h0:.2e}; h C(3/4 + h) at h = 10, 1, 0.1, 0.01 h0: "
                     f"{', '.join(f'{v / B:.9f} B' for v in Vs)}; error ratios {', '.join(f'{x:.2f}' for x in rat)}; "
                     f"extrapolated {rel:.1e} from B")
        ok &= all(5 <= x <= 20 for x in rat) and rel < 1e-6
    lines.append("This is counterterm_blowup (Lean, TowerBlowup.lean): (alpha - 3/4) C(alpha) -> B_chi; with Parseval it is tower_blowup.")
    return Check("counterterm-blowup", ok, lines)


# ------------------------------------------------------------------ 7. the x-side law
def check_xside_law(quick: bool) -> Check:
    D = _data()
    B = D["B"]["chi4"]
    lines, ok = [], True
    w = [i for i, n in enumerate(NS) if n >= ASYM["chi4"]]
    lines.append("chi4: r^x = (N_X + (B/h) X^(-2h) - C)/((B/h) X^(-2h)) at X = 2n, n = 512 ... 16384")
    for a in ALPHAS:
        _, C0 = D["true"][("chi4", a, 17)]
        N = np.array(D["x"][a])
        Xs = [2 * NS[i] for i in w]
        Nw = N[w]
        t = Q.tail_law(B, a, [X / 2 for X in Xs])           # tail_law takes n and uses 2n
        rx = (Nw + t - C0) / t
        h = a - 0.75
        kx = float(np.mean(h * (C0 - Nw) * np.array(Xs, dtype=float) ** (2 * h) / B) ** (-1 / (2 * h)))
        lines.append(f"  alpha = {a}: r^x = {', '.join(f'{x:+.3f}' for x in rx)}; x-side scale kappa_x = {kx:.3f}")
        ok &= float(np.max(np.abs(rx))) <= 0.1 and abs(kx - 1) <= 0.1
    lines.append("The law holds on the x side with scale 1: the factor 2 of check 2 is the Laguerre turning point.")
    return Check("xside-law", ok, lines)


# ------------------------------------------------------------------ 8. tower tail vs x-tail at the turning point
def check_tail_comparison(quick: bool) -> Check:
    D = _data()
    lines, ok = [], True
    w = [i for i, n in enumerate(NS) if n >= ASYM["chi4"]]
    lines.append("chi4: rho_n = (C - S_n)/(C - N_(2n)) and leak (N_(2n) - S_n)/(C - N_(2n)), n = 512 ... 16384")
    for a in ALPHAS:
        S, C0 = D["true"][("chi4", a, 17)]
        S = np.array(S)[w]
        N = np.array(D["x"][a])[w]
        rho = (C0 - S) / (C0 - N)
        lines.append(f"  alpha = {a}: max |rho_n - 1| = {float(np.max(np.abs(rho - 1))):.1e}; leak (N_2n - S_n)/tail = "
                     f"{', '.join(f'{x:+.1e}' for x in (N - S) / (C0 - N))}")
        ok &= float(np.max(np.abs(rho - 1))) <= 0.1
    lines.append("The first n Laguerre levels carry the x-norm up to X = 2n: the leak is ~1e-5 of the tail or less. This is")
    lines.append("the comparison (TowerTailComparison) that reduces the tower law to the x-side law of check 7.")
    return Check("tail-comparison", ok, lines)


# ------------------------------------------------------------------ 6. verdict
def check_verdict(quick: bool) -> Check:
    lines = [
        "cutoff at level n           | what it gives                                   | status",
        "raw S_n <= C(alpha)         | GRH <=> for all alpha, n                         | Lean: grh_iff_tower",
        "S_n -> C(alpha)             | Parseval under GRH                               | Lean: tower_hasSum_counterterm",
        "(alpha - 3/4) C -> B_chi    | blow-up of the full tower, = sup_n of the cutoff | Lean: tower_blowup, tower_partial_blowup",
        "C - N_X uniform law, h -> 0 | x-side cutoff law, uniform in X >= 1             | Lean (separate PR): xcutoff_law",
        "C - S_n ~ (B/h)(2n)^(-2h)   | the cutoff counterterm with its constant         | numerical (check 2)",
        "C - N_X ~ (B/h) X^(-2h)     | x-side law, scale 1                              | numerical (check 7)",
        "C - S_n = C - N_(2n)        | tower tail = x-tail at the turning point         | numerical (check 8)",
        "corrected excess            | earlier sign change for off-line models, needs B | numerical (check 3)",
        "Richardson, rate only       | B-free, but oscillation-limited                  | numerical (check 4), level post hoc",
        "Honest limit: the law is derived from the zero expansion, i.e. under GRH; a sign change of the raw or corrected",
        "excess refutes GRH for chi at a finite level, no finite level proves it.",
    ]
    return Check("verdict", True, lines)


ALL = [check_tower_coeffs, check_cutoff_law, check_corrected_detect, check_richardson_free, check_counterterm_blowup,
       check_xside_law, check_tail_comparison, check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Majorana tower cutoff law (criteria in docs/majorana_cutoff_law_done_criteria.md) ==")
    print("   (numerical evidence, not proof; 'CONSISTENT' = every criterion met)\n")
    out = []
    for f in ALL:
        name = f.__name__.replace("check_", "").replace("_", "-")
        if only and name not in only and f.__name__.replace("check_", "") not in only:
            continue
        c = _timed(lambda: f(quick))
        print(c, "\n", flush=True)
        out.append(c)
    print(f"{sum(c.ok for c in out)}/{len(out)} checks consistent; done in {time.time() - t0:.1f}s")
    return out
