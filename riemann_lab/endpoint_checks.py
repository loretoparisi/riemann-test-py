"""Step 2: checks for the alpha = 1 endpoint, with done criteria fixed before they were built
(docs/endpoint_done_criteria.md). Run with `python -m riemann_lab endpoint [--quick]`.

int_0^oo |f_chi|^2 x^(-1) dx = C(1) = (1/2pi) int |H(it)|^2 dt (unconditional: Re w = 1 has no zeros of L), Parseval in
Majorana's tower at alpha = 1 (sum_m |c_m(1)|^2 = C(1)), and the size of 1/L(1 + it) that the Lean proof bounds by
(|t| + 2)^4. Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import os
import time
from concurrent.futures import ProcessPoolExecutor

import mpmath as mp
import numpy as np

from . import hlr, endpoint as E
from .extended import Check, _timed
from .hlr_checks import zero_table

CHARS = ("chi4", "chi5_1", "chi5_2")
NS = (50, 200, 800, 2000)

_cache: dict = {}


def _pool(fn, jobs):
    try:
        with ProcessPoolExecutor(min(len(jobs), os.cpu_count() or 1)) as ex:
            return list(ex.map(fn, jobs))
    except Exception:
        return list(map(fn, jobs))


def _tab(quick: bool):
    """label -> (chi, zp, zn); zeros below 80 (40 in --quick)."""
    return zero_table(40.0 if quick else 80.0, (4, 5))


def _ze(quick: bool, lab: str) -> hlr.ZeroExpansion:
    key = ("ze", quick, lab)
    if key not in _cache:
        _cache[key] = hlr.ZeroExpansion(*_tab(quick)[lab])
    return _cache[key]


def _c1_job(chi):
    return chi.label, E.C1_mp(chi)


def _C1(quick: bool) -> dict:
    """C(1) by tanh-sinh + mp.dirichlet (the reference value for E2 and E3), one process per character."""
    if "C1" not in _cache:
        tab = _tab(quick)
        _cache["C1"] = dict(_pool(_c1_job, [tab[lab][0] for lab in CHARS]))
    return _cache["C1"]


# ------------------------------------------------------------------ E1. Mellin side
def check_mellin(quick: bool) -> Check:
    tab = _tab(quick)
    Cmp = _C1(quick)
    lines, ok = [], True
    for lab in CHARS:
        chi = tab[lab][0]
        gl = E.C1_vec(chi)
        gl2 = E.C1_vec(chi, 40.0, 0.5)
        cut = E.cut_bound(chi, 30.0) / gl
        h0, h0l = E.H0(chi), E.H0_limit(chi)
        e_h0 = abs(h0l / h0 - 1)
        e_mp, e_gl = abs(gl / Cmp[lab] - 1), abs(gl / gl2 - 1)
        txt = ""
        if chi.is_real:
            sym = max(abs(abs(E.H_it(chi, t)) / abs(E.H_it(chi, -t)) - 1) for t in (0.5, 3.0, 10.0))
            ok &= sym <= 1e-12
            txt = f"; |H(it)|/|H(-it)| - 1 {sym:.1e}"
        lines.append(f"{lab:<7} C(1) = {Cmp[lab]:.13f} (tanh-sinh, mp.dirichlet); Gauss-Legendre + vectorised L {gl:.13f} "
                     f"(rel {e_mp:.1e}); width 1/|t|<=30 vs 0.5/|t|<=40 {e_gl:.1e}; cut at |t| = 30 {cut:.1e}")
        lines.append(f"        H(0) = 2L'(1)/L(1)^2 = {h0.real:.12f}{h0.imag:+.12f}i; Richardson limit of H(it) {e_h0:.1e}{txt}")
        ok &= e_mp <= 1e-11 and e_gl <= 1e-12 and cut <= 1e-30 and e_h0 <= 1e-8
    lines.append("C(1) only reads L on Re w = 1 (no zeros there): finite for every chi, no GRH. |H(it)|^2 ~ e^(-pi|t|)/|t|.")
    return Check("mellin", ok, lines)


# ------------------------------------------------------------------ E2. x side
def _xside_job(args):
    chi, zp, zn = args
    ze = hlr.ZeroExpansion(chi, zp, zn)
    A = E.x_side_series(chi, ze, h=0.1)
    A2 = E.x_side_series(chi, ze, h=0.2)
    B = E.x_side_mobius(chi, ze)
    f = E.f_series(chi, 1.0)
    with mp.workdps(30):
        b1 = complex(hlr.inv_L1(chi) - 1 / hlr.L_of(chi)(3))
    x = 1e-6
    small = abs(f(x) / x - b1) / abs(b1)
    return chi.label, (A, A2, B, b1, small)


def check_x_side(quick: bool) -> Check:
    tab = _tab(quick)
    Cmp = _C1(quick)
    res = dict(_pool(_xside_job, [tab[lab] for lab in CHARS]))
    lines, ok = [], True
    for lab in CHARS:
        A, A2, B, b1, small = res[lab]
        C = Cmp[lab]
        eA, eB, eAB = abs(A["total"] / C - 1), abs(B["total"] / C - 1), abs(A["total"] / B["total"] - 1)
        eh = abs(A["total"] / A2["total"] - 1)
        lines.append(f"{lab:<7} A (series on [1e-8, 50] + zero tail {A['tail']:.4e}) = {A['total']:.13f}, rel to C(1) {eA:.1e}; "
                     f"B (Moebius N = 1e5 on [1e-6, 1e4] + zero tail {B['tail']:.4e}) = {B['total']:.13f}, rel {eB:.1e}; "
                     f"A vs B {eAB:.1e}; h = 0.1 vs 0.2 {eh:.1e}")
        lines.append(f"        f(0+) = 0, f'(0) = 1/L(1) - 1/L(3) = {b1.real:.10f}{b1.imag:+.10f}i; |f(1e-6)/1e-6 - f'(0)|/|f'(0)| {small:.1e}")
        ok &= eA <= 1e-11 and eB <= 1e-11 and eAB <= 1e-11 and eh <= 1e-12 and small <= 1e-5
    lines.append("int_0^oo |f|^2 dx/x = C(1) from the x side two ways (series / Moebius sum, zero tail in closed form):")
    lines.append("the endpoint Plancherel identity holds to the precision of the quadratures.")
    return Check("x-side", ok, lines)


# ------------------------------------------------------------------ E3. tower at alpha = 1
def _tower_job(args):
    chi, nmax, K1, K2, N1, N2 = args
    S = E.partial_sums(E.tower_coeffs(chi, nmax, K1, N1))
    SK = E.partial_sums(E.tower_coeffs(chi, nmax, K2, N1))
    SN = E.partial_sums(E.tower_coeffs(chi, nmax, K1, N2))
    return chi.label, (S, float(np.max(np.abs(SK - S))), float(np.max(np.abs(SN - S))))


def check_tower(quick: bool) -> Check:
    tab = _tab(quick)
    Cmp = _C1(quick)
    nmax, K1, K2, N2 = (2048, 2 ** 15, 2 ** 16, 6000) if quick else (4096, 2 ** 16, 2 ** 17, 10000)
    res = dict(_pool(_tower_job, [(tab[lab][0], nmax, K1, K2, 3000, N2) for lab in CHARS]))
    ns = list(NS) + ([] if quick else [4000])
    nfit = np.unique(np.round(np.logspace(math.log10(200), math.log10(2000), 11)).astype(int))
    lines, ok = [], True
    for lab in CHARS:
        S, eK, eN = res[lab]
        C = Cmp[lab]
        ze = _ze(quick, lab)
        gap_all = C - S
        gap = np.array([gap_all[n - 1] for n in ns])
        law = E.gap_law(ze, ns)
        ratio = gap / law
        mono = bool(np.all(np.diff(S) >= 0))
        below = float(gap_all.min())
        sl = E.loglog_fit(nfit, [gap_all[n - 1] for n in nfit])
        sl_law = E.loglog_fit(nfit, E.gap_law(ze, nfit))
        lines.append(f"{lab:<7} FFT 2^{int(math.log2(K1))} vs 2^{int(math.log2(K2))} {eK:.1e}, Holo N = 3000 vs {N2} {eN:.1e}; "
                     f"S_n nondecreasing: {mono}; min_(n<={nmax}) C(1) - S_n = {below:.3e} > 0")
        lines.append(f"        S_n at n = " + ", ".join(f"{n}: {S[n - 1]:.12f}" for n in ns))
        lines.append(f"        gap C(1) - S_n: " + ", ".join(f"{g:.4e}" for g in gap) +
                     "; gap/tail(2n): " + ", ".join(f"{r:.5f}" for r in ratio))
        lines.append(f"        log-log slope of the gap on [200, 2000]: {sl:+.4f} (tail(2n): {sl_law:+.4f}; zeros only: -1/2)")
        i200, i2000 = ns.index(200), ns.index(2000)
        ok &= eK <= 1e-12 and eN <= 1e-12 and mono and below > 1e-10
        ok &= bool(np.all(np.diff(gap) < 0)) and gap[i2000] <= gap[0] / 5
        ok &= bool(np.all(np.abs(ratio[i200:i2000 + 1] - 1) <= 1e-2)) and abs(ratio[i2000] - 1) <= 1e-3
        ok &= abs(sl - sl_law) <= 0.02 and sl <= -0.4
    lines.append("S_n increases to C(1) from below (Parseval at alpha = 1); the levels m >= n carry the x-side tail beyond")
    lines.append("x = 2n. The rate is set by the expansion: n^(-1/2) from the zeros, n^(-1) from the trivial x^(-1/2) term")
    lines.append("of even chi (chi5_2); chi4 (B = 4e-5) sits in between on this range through its trivial x^(-1) term and")
    lines.append("the cross terms. tail(2n) from the full expansion reproduces every slope.")
    return Check("tower", ok, lines)


# ------------------------------------------------------------------ E4. 1/L(1 + it)
def _invL_job(args):
    chi, T = args
    t, v = E.inv_L_scan(chi, T)
    pts = [p for p in (0.5, 7.0, -7.0, 63.0, -63.0, 300.0, -300.0, 999.0, -999.0) if abs(p) <= T]
    s = np.array([complex(1, p) for p in pts])
    with mp.workdps(25):
        ref = np.array([complex(hlr.L_of(chi)(mp.mpc(1, p))) for p in pts])
    eL = float(np.max(np.abs(E.L_vec(chi, s) / ref - 1)))
    r = v / np.log(np.abs(t) + 3)
    peaks = E.refine_peaks(chi, t, v)
    win = E.window_max(t, r, (10.0, 100.0, T))
    winv = E.window_max(t, v, (10.0, 100.0, T))
    p4 = v / (np.abs(t) + 2) ** 4
    return chi.label, dict(eL=eL, peaks=peaks, win=win, winv=winv, p4=float(p4.max()),
                           p4hi=float(p4[np.abs(t) >= 100].max()), vmax=float(v.max()), tmax=float(t[v.argmax()]),
                           mean=float(v.mean()))


def check_inv_L_bound(quick: bool) -> Check:
    tab = _tab(quick)
    T = 200.0 if quick else 1000.0
    res = dict(_pool(_invL_job, [(tab[lab][0], T) for lab in CHARS]))
    lines, ok = [], True
    for lab in CHARS:
        d = res[lab]
        ref = max(abs(pr / pg - 1) for _, pg, pr in d["peaks"])
        lines.append(f"{lab:<7} vectorised L vs mp.dirichlet on Re s = 1: {d['eL']:.1e}; top-5 peaks of R refined: {ref:.1e}")
        lines.append(f"        max R = |1/L(1+it)|/log(|t|+3) over |t| <= 10, [10, 100], [100, {T:.0f}]: " +
                     ", ".join(f"{w:.4f}" for w in d["win"]) + "; max |1/L| there: " + ", ".join(f"{w:.4f}" for w in d["winv"]) +
                     f" (overall {d['vmax']:.4f} at t = {d['tmax']:.2f}; mean {d['mean']:.3f})")
        lines.append(f"        max |1/L|/(|t|+2)^4: {d['p4']:.3e} (at t = 0: |1/L(1)|/16), on |t| >= 100: {d['p4hi']:.2e}")
        ok &= d["eL"] <= 1e-12 and ref <= 1e-3
        ok &= max(d["win"]) <= 3 and d["win"][-1] <= d["win"][0]
        ok &= d["p4"] <= 0.2 and d["p4hi"] <= 1e-6
    lines.append("|1/L(1 + it)| stays below 3.1 on the scanned range and R decreases window by window: consistent with the")
    lines.append("classical O(log|t|) and far below the (|t| + 2)^4 that the Lean proof uses (3-4-1); the polynomial bound")
    lines.append("is all the endpoint Plancherel needs, since Gamma(it) decays like e^(-pi|t|/2).")
    return Check("inv-L-bound", ok, lines)


# ------------------------------------------------------------------ E5. verdict
def check_verdict(quick: bool) -> Check:
    lines = ["statement                                              | status            | where checked",
             "int_0^oo |f_chi|^2 dx/x = (1/2pi) int |H(it)|^2 dt = C(1) | Lean, no GRH      | mellin, x-side",
             "H analytic at 0, H(0) = 2L'(1)/L(1)^2                  | Lean              | mellin",
             "sum_m |c_m(1)|^2 = C(1) (Parseval, Majorana tower)      | Lean, no GRH      | tower",
             "S_n <= C(1), S_n nondecreasing                          | follows (Bessel)  | tower",
             "C(1) - S_n ~ tail of the x-side integral beyond 2n      | numerical law     | tower",
             "|1/L(1+it)| <= C(|t|+2)^4 (3-4-1)                       | Lean              | inv-L-bound (O(log|t|) seen)",
             "At alpha = 1 the line Re w = 2alpha - 1 = 1 carries no zeros: C(1) is finite for every chi, and the",
             "identity says nothing about GRH. Numerical evidence for the statements, not proof."]
    return Check("verdict", True, lines)


ALL = [check_mellin, check_x_side, check_tower, check_inv_L_bound, check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Step 2, the alpha = 1 endpoint (criteria in docs/endpoint_done_criteria.md) ==")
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
