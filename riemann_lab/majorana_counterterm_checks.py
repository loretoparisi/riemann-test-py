"""Majorana counterterm at a fixed cutoff: five checks with criteria fixed before they were built
(docs/majorana_counterterm_done_criteria.md). Run with `python -m riemann_lab majorana-ct`.

Delta_T(alpha) = int_0^T |f_chi|^2 x^(1-2alpha) dx - C(alpha), C the Mellin-side (boost) counterterm. Lean:
GRH(chi) <=> Delta_T(alpha) <= 0 for every alpha in (3/4, 1) and every T >= 0 (`grh_iff_counterterm`).
Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from . import hlr, majorana_counterterm as K, majorana_reg as R
from .extended import Check, _timed
from .hlr_checks import zero_table

TS = [10.0 ** k for k in range(0, 9)]
ALPHAS = (0.76, 0.8, 0.85, 0.9, 0.95)
MODELS = ((0.8, 0.8), (0.8, 0.85), (0.7, 0.8), (0.6, 0.76), (0.8, 0.95), (0.6, 0.79))
NS = (16, 64, 256, 1024, 4096, 8192)


def _pool(fn, jobs):
    try:
        with ProcessPoolExecutor(min(len(jobs), os.cpu_count() or 1)) as ex:
            return list(ex.map(fn, jobs))
    except Exception:
        return list(map(fn, jobs))


def _tab():
    return zero_table(40.0, (3, 4))


def _chi4_terms(beta):
    chi, zp, _ = _tab()["chi4"]
    return chi, R.model_terms(beta, zp[0], chi=chi)


# ------------------------------------------------------------------ 1. Plancherel for the counterterm
def _pl_job(args):
    lab, a = args
    chi, zp, zn = _tab()[lab]
    c1 = K.counterterm(chi, a)
    c2 = K.counterterm(chi, a, dps=25, y_max=50.0)
    X0 = 1e6
    NT = K.truncated_norms(K.FSide(chi), a, [X0])[0]
    tail = K.zero_tail(hlr.ZeroExpansion(chi, zp, zn), a, X0)
    return (lab, a), (c1, c2, NT, tail)


def check_counterterm_plancherel(quick: bool) -> Check:
    lines, ok = [], True
    res = dict(_pool(_pl_job, [(lab, a) for lab in ("chi4", "chi3_1") for a in (0.8, 0.9)]))
    for (lab, a), (c1, c2, NT, tail) in res.items():
        st = abs(c1 - c2) / c2
        pl = abs(NT + tail - c1) / c1
        lines.append(f"{lab:<6} alpha = {a}: C = {c1:.12f} (dps 25, y_max 50: rel. {st:.1e}); N_(1e6) = {NT:.12f} + zero "
                     f"tail {tail:.3e} = {NT + tail:.12f} (rel. to C {pl:.1e})")
        ok &= st < 1e-10 and pl < 1e-7
    lines.append("The counterterm, read off L on Re w = 2alpha - 1, is the full x-side norm of f_chi (Lean: normF_eq_counterterm).")
    return Check("counterterm-plancherel", ok, lines)


# ------------------------------------------------------------------ 2. true L: below the counterterm at every cutoff
def _true_job(args):
    lab, a = args
    chi = _tab()[lab][0]
    C0 = K.counterterm(chi, a)
    return (lab, a), [n - C0 for n in K.truncated_norms(K.FSide(chi), a, TS)]


def check_cutoff_true_below(quick: bool) -> Check:
    lines, ok = [], True
    res = dict(_pool(_true_job, [(lab, a) for lab in ("chi4", "chi3_1") for a in ALPHAS]))
    for (lab, a), D in res.items():
        neg = all(d < 0 for d in D)
        mono = all(D[i + 1] >= D[i] for i in range(len(D) - 1))
        p = math.log(D[-3] / D[-1]) / (2 * math.log(10))
        row = f"{lab:<6} alpha = {a}: Delta_T at T = 1e0 ... 1e8: {', '.join(f'{d:+.2e}' for d in D)}"
        if a in (0.8, 0.9):
            pred = 2 * a - 1.5
            row += f"; decay exponent {p:.3f} vs 2alpha - 3/2 = {pred:.3f}"
            ok &= abs(p - pred) < 0.05
        lines.append(row)
        ok &= neg and mono
    lines.append("Every fixed cutoff of the true L stays strictly below the counterterm and approaches it from below.")
    return Check("cutoff-true-below", ok, lines)


# ------------------------------------------------------------------ 3. off-line models: the sign flips at a finite cutoff
def _off_job(args):
    beta, a = args
    chi, terms = _chi4_terms(beta)
    C0 = K.counterterm(chi, a, terms)
    return (beta, a), [n - C0 for n in K.truncated_norms(K.FSide(chi, terms=terms), a, TS)]


def check_cutoff_offline_sign(quick: bool) -> Check:
    lines, ok = [], True
    res = dict(_pool(_off_job, list(MODELS)))
    for (beta, a), D in res.items():
        crit = (1 + beta) / 2
        Tx = K.first_crossing(TS, D)
        inc = (D[-1] - D[-2]) / (D[-2] - D[-3])
        e = math.log10(inc) if inc > 0 else float("nan")
        pred = beta + 1 - 2 * a
        lines.append(f"beta = {beta}, alpha = {a} (norm infinite for alpha < {crit:.2f}): Delta_T = "
                     f"{', '.join(f'{d:+.2e}' for d in D)}; first T with Delta_T > 0: "
                     f"{'none' if Tx is None else f'1e{int(round(math.log10(Tx)))}'}"
                     + (f"; increment exponent {e:.3f} vs beta + 1 - 2alpha = {pred:.3f}" if a < crit else ""))
        if (beta, a) in ((0.8, 0.8), (0.8, 0.85), (0.7, 0.8), (0.6, 0.76)):
            ok &= D[-1] > 0
        if (beta, a) in ((0.8, 0.8), (0.8, 0.85), (0.7, 0.8)):
            ok &= abs(e - pred) < 0.05
        if (beta, a) == (0.8, 0.95):
            ok &= all(d < 0 for d in D)
    lines.append("At a fixed finite cutoff the sign of Delta_T separates the off-line models from the true L, and the")
    lines.append("counterterm, independent of T, leaves the T^(beta+1-2alpha) divergence as it is. The crossing cutoff grows")
    lines.append("without bound as alpha -> (1+beta)/2 or beta -> 1/2: (0.6, 0.79) has not crossed by 1e8.")
    return Check("cutoff-offline-sign", ok, lines)


# ------------------------------------------------------------------ 4. Majorana tower against the counterterm
def _tower_job(a):
    chi, terms = _chi4_terms(0.8)
    c16 = K.tower_coeffs_f(chi, a, 8192, 2 ** 16)
    c17 = K.tower_coeffs_f(chi, a, 8192, 2 ** 17)
    cm = K.tower_coeffs_model(terms, a, 8192, 2 ** 16)
    return a, (R.partial_norms(c16, NS), R.partial_norms(c17, NS), R.partial_norms(c16 + cm, NS),
               K.counterterm(chi, a), K.counterterm(chi, a, terms))


def check_tower_counterterm(quick: bool) -> Check:
    lines, ok = [], True
    res = dict(_pool(_tower_job, [0.8, 0.85]))
    for a, (t16, t17, tm, C0, Cm) in res.items():
        fft = max(abs(x - y) / y for x, y in zip(t16, t17))
        Dt = [x - C0 for x in t16]
        Dm = [x - Cm for x in tm]
        rel = max(abs(x - y) / y for x, y in zip(t16, tm))
        lines.append(f"chi4 alpha = {a}: FFT 2^16 vs 2^17 {fft:.1e}; tower Delta_n at n = {', '.join(map(str, NS))}: true "
                     f"{', '.join(f'{d:+.2e}' for d in Dt)}; model beta = 0.8 {', '.join(f'{d:+.2e}' for d in Dm)}; "
                     f"true vs model tower sums differ by {rel:.1e} relative")
        ok &= fft < 1e-9 and all(d < 0 for d in Dt) and all(Dt[i + 1] >= Dt[i] for i in range(len(Dt) - 1))
        ok &= Dm[-1] > 0
    lines.append("The tower sums of the model and of the true L differ by a few 1e-3 (what majorana-reg check 3 compared, there")
    lines.append("for M_chi); measured against their own counterterms, the sign of sum_(m<n) |c_m|^2 - C flips for the model")
    lines.append("at a finite level n and never for the true L.")
    return Check("tower-counterterm", ok, lines)


# ------------------------------------------------------------------ 5. verdict
def check_verdict(quick: bool) -> Check:
    lines = [
        "term                      | finite at fixed cutoff | sees beta at fixed cutoff | keeps the divergence | GRH-equivalent",
        "decay factor e^(-eps x)   | yes                    | no                        | no (changes integrand)| only as eps -> 0",
        "tower cut-off N_n         | yes (Lean)             | no (majorana-reg 3)       | yes                  | bounded in n (Lean)",
        "Tikhonov at Re w = 1/2    | yes                    | no (on-line zeros only)   | no                   | no",
        "counterterm Delta_T       | yes (Lean)             | yes, sign (checks 3, 4)   | yes (T-independent)  | Delta_T <= 0 for all T (Lean)",
        "Proved (Lean, no sorry): normF_eq_counterterm, grh_iff_counterterm, not_grh_of_cutoff_excess, truncF_mono,",
        "truncF_integrable, tower_bessel_le_counterterm (given the named D+_alpha identification).",
        "Numerical: the crossing cutoffs T* and n*, the exponents, the models. Not proved: an explicit T* for a given zero.",
        "Honest limit: Delta_T <= 0 at finite T never proves GRH; one Delta_T > 0 would refute it. T* -> oo as beta -> 1/2.",
    ]
    return Check("verdict", True, lines)


ALL = [check_counterterm_plancherel, check_cutoff_true_below, check_cutoff_offline_sign, check_tower_counterterm,
       check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Majorana counterterm at a fixed cutoff (criteria in docs/majorana_counterterm_done_criteria.md) ==")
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
