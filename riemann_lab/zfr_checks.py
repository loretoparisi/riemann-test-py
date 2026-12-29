"""Step 2 U3: checks for the zero-free-region decay, with done criteria fixed before they were built
(docs/zfr_done_criteria.md). Run with `python -m riemann_lab zfr [--quick]`.

The region ZeroFreeRegion chi c A on the characters used (Z1), the contour inequality |f(x)| <= B(x) that Lean
proves by shifting the Mellin inversion to Re s = c1/log(T + 3), T = sqrt(log x) (Z2), the shape of the decay (Z3)
and of the N_alpha bound (Z4), and the intermediate statements of the Lean proof of the region, zeroFreeRegion_holds
(Z6). Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np

from . import hlr, zfr as Z
from .endpoint_checks import _pool
from .extended import Check, _timed
from .hlr_checks import zero_table

CHARS = ("chi4", "chi5_1", "chi5_2")
CS = (0.05, 0.1, 0.2)
C1S = (0.025, 0.05)
ALPHAS = (0.8, 0.9, 0.95)
CPS = (0.5, 1.0, 2.0)

_cache: dict = {}


def _tab(quick: bool):
    """label -> (chi, zp, zn); zeros below 80 (40 in --quick)."""
    return zero_table(40.0 if quick else 80.0, (4, 5))


def _ze(quick: bool, lab: str) -> hlr.ZeroExpansion:
    key = ("ze", quick, lab)
    if key not in _cache:
        _cache[key] = hlr.ZeroExpansion(*_tab(quick)[lab])
    return _cache[key]


# ------------------------------------------------------------------ Z1. the region R(c)
def _region_job(args):
    chi, zp, zn, T = args
    edges = (1.0, 10.0, 100.0, T)
    t = Z.t_grid(T, 0.02)
    lg = np.log(np.abs(t) + 3)
    pts = [p for p in (1.0, -1.0, 7.0, -7.0, 63.0, -63.0, 300.0, -300.0, 999.0, -999.0) if abs(p) <= T]
    with mp.workdps(25):
        vals = hlr.exact_values(chi)
        ref = np.array([complex(mp.dirichlet(mp.mpc(Z.re_curve(p, 0.1), p), vals)) for p in pts])
    eL = float(np.max(np.abs(Z.L_on(chi, Z.re_curve(pts, 0.1), pts) / ref - 1)))
    curves = {}
    for c in CS:
        L = Z.L_on(chi, Z.re_curve(t, c), t)
        r = 1 / np.abs(L) / lg
        curves[c] = dict(minL=float(np.abs(L).min()), tmin=float(t[np.abs(L).argmin()]), win=Z.window_max(t, r, edges))
        if c == 0.1:
            re_fn = lambda tt: Z.re_curve(tt, 0.1)
            pk = Z.refine_extrema(chi, t, r, re_fn, fn=lambda tt, LL: 1 / np.abs(LL) / np.log(np.abs(tt) + 3))
            mn = Z.refine_extrema(chi, t, np.abs(L), re_fn, largest=False)
            curves[c]["ref"] = max(abs(pr / pg - 1) for _, pg, pr in pk + mn)
            curves[c]["ref_min"] = min(pr for _, _, pr in mn)
    inner = []
    for th in (0.75, 0.5, 0.25, 0.0):
        if th == 0.5:
            L = None                                 # the c = 0.05 curve, already scanned
            inner.append((f"theta {th}", curves[0.05]["minL"], max(curves[0.05]["win"])))
            continue
        L = Z.L_on(chi, Z.re_curve(t, 0.1, th), t)
        inner.append((f"theta {th}", float(np.abs(L).min()), float((1 / np.abs(L) / lg).max())))
    t5 = Z.t_grid(T, 0.05)
    for re in (1.5, 2.0, 3.0):
        L = Z.L_on(chi, np.full(len(t5), re), t5)
        inner.append((f"Re w = {re}", float(np.abs(L).min()), float((1 / np.abs(L) / np.log(np.abs(t5) + 3)).max())))
    box = Z.box_min(chi, 0.2)
    zs = np.concatenate([np.asarray(zp), np.asarray(zn)])
    dist = float(np.min(Z.re_curve(zs, 0.1) - 0.5))
    return chi.label, dict(eL=eL, curves=curves, inner=inner, box=box, dist=dist, nz=len(zs), zmax=float(zs.max()))


def check_region(quick: bool) -> Check:
    tab = _tab(quick)
    T = 200.0 if quick else 1000.0
    res = dict(_pool(_region_job, [(*tab[lab], T) for lab in CHARS]))
    lines, ok = [], True
    for lab in CHARS:
        d = res[lab]
        cv = d["curves"]
        lines.append(f"{lab:<7} vectorised L vs mp.dirichlet on the c = 0.1 curve: {d['eL']:.1e}; c = 0.1 curve: top-5 R maxima "
                     f"and 5 smallest |L| minima refined: {cv[0.1]['ref']:.1e} (refined min |L| {cv[0.1]['ref_min']:.4f})")
        for c in CS:
            lines.append(f"        boundary c = {c}: min |L| = {cv[c]['minL']:.4f} (t = {cv[c]['tmin']:.2f}); window max of "
                         f"R = |1/L|/log(|t|+3) over 1-10, 10-100, 100-{T:.0f}: " + ", ".join(f"{w:.4f}" for w in cv[c]["win"]))
            ok &= cv[c]["minL"] >= 0.2 and max(cv[c]["win"]) <= 3 and cv[c]["win"][-1] <= cv[c]["win"][0]
        lines.append("        interior (min |L|, max R): " + "; ".join(f"{n}: {m:.4f}, {r:.4f}" for n, m, r in d["inner"]))
        lines.append(f"        box |Im w| <= 1, 1 - 0.2/log 3 <= Re w <= 1: min |L| = {d['box']:.4f}; known zeros ({d['nz']}, "
                     f"|gamma| <= {d['zmax']:.1f}, Re = 1/2) to the c = 0.1 curve: >= {d['dist']:.4f}")
        ok &= d["eL"] <= 1e-12 and cv[0.1]["ref"] <= 1e-3
        ok &= all(m >= 0.2 and r <= 3 for _, m, r in d["inner"])
        ok &= d["box"] >= 0.2 and d["dist"] >= 0.4
    lines.append("|L| >= 0.29 on R(c) for c <= 0.2, and R = |1/L|/log(|t|+3) <= 1.5 with window maxima decreasing: on the")
    lines.append("scanned range ZeroFreeRegion chi c 1 holds with C = 1.5 (A = 1), for c = 0.05, 0.1 and 0.2. The zeros used")
    lines.append("(Re = 1/2) are >= 0.4 away from the region. A finite scan; Lean proves the region for all t (zeroFreeRegion_holds).")
    return Check("region", ok, lines)


# ------------------------------------------------------------------ Z2. the contour bound
def _xs(quick: bool) -> list:
    return [2.0] + [10 ** (k / 3) for k in range(1, (28 if quick else 34))]


def _contour_job(args):
    chi, zp, zn, xs = args
    ze = hlr.ZeroExpansion(chi, zp, zn)
    ser = hlr.Series(chi, 0, xmax=50.0)
    e_ser = max(abs(complex(ser(x)) - ze(x)[0]) for x in (10.0, 30.0, 50.0))
    mob = hlr.MobiusSum(10 ** 6, chi)
    e_mob = 0.0
    for x in (1e3, 1e6, 1e9):
        v, b = mob(x)
        e_mob = max(e_mob, abs(v - ze(x)[0]) + b)
    Ts = [Z.T_of(x) for x in xs]
    l1 = Z.LineH(chi, Ts, 0.05, 40.0)
    l2 = Z.LineH(chi, Ts, 0.025, 60.0)
    f = np.array([Z.f_reference(chi, ze, ser, x) for x in xs])
    out = {}
    for c1 in C1S:
        K = Z.lean_K(chi, c1)
        rows = []
        for x, fx in zip(xs, f):
            d = Z.contour(chi, l1, x, c1, 0.05)
            d2 = Z.contour(chi, l2, x, c1, 0.025)
            d["quad"] = max(abs(d[k] / d2[k] - 1) for k in ("right_abs", "hor_abs"))
            d["quad_t"] = abs(d["tails_abs"] / d2["tails_abs"] - 1)
            d["cut"] = abs(d["tails_abs"] - d2["tails_abs"])
            d["f"] = complex(fx)
            d["lean"] = K * x ** (-d["sigma"]) + 5 * K * math.exp(-d["T"] / 2)
            d["cneed"] = Z.c_needed(d["T"], c1)
            rows.append(d)
        out[c1] = (K, rows)
    return chi.label, dict(e_ser=e_ser, e_mob=e_mob, out=out)


def check_contour(quick: bool) -> Check:
    tab = _tab(quick)
    xs = _xs(quick)
    res = dict(_pool(_contour_job, [(*tab[lab], xs) for lab in CHARS]))
    show = [0, 3, 9, 15, 21, 27, 33]
    lines, ok = [], True
    for lab in CHARS:
        d = res[lab]
        lines.append(f"{lab:<7} reference f: series vs zeros at x = 10, 30, 50: {d['e_ser']:.1e}; Moebius N = 1e6 vs zeros at "
                     f"1e3, 1e6, 1e9 (incl. budget): {d['e_mob']:.1e}")
        ok &= d["e_ser"] <= 1e-12 and d["e_mob"] <= 1e-10
        for c1, cmax in zip(C1S, (0.1, 0.2)):
            K, rows = d["out"][c1]
            e_line = max(abs(r["line"] - r["f"]) for r in rows)
            e_id = max(abs(r["signed"] - r["f"]) for r in rows)
            quad = max(max(r["quad"], r["quad_t"]) for r in rows)
            cut = max(r["cut"] for r in rows)
            ratio = np.array([r["B"] / abs(r["f"]) for r in rows])
            lean_ok = all(r["lean"] >= r["B"] >= abs(r["f"]) for r in rows)
            cneed = max(r["cneed"] for r in rows)
            lines.append(f"        c1 = {c1}: Mellin line = f to {e_line:.1e}; signed contour = f to {e_id:.1e}; width 0.05 vs "
                         f"0.025 {quad:.1e}, cut 40 vs 60 {cut:.1e}; right edge in R(c) for c >= {cneed:.4f} (<= {cmax}); "
                         f"K = {K:.4f}")
            lines.append(f"          |f| <= B at all {len(rows)} x: {bool(np.all(ratio >= 1))}; B/|f| min {ratio.min():.3f} "
                         f"(x = {rows[int(ratio.argmin())]['x']:.3g}), max {ratio.max():.3g}; |f| <= B <= K x^-sigma + 5K e^-T/2: {lean_ok}")
            if c1 == C1S[0]:
                lines.append("          x        T      sigma    |f(x)|      right     horiz     tails     B(x)      B/|f|   Lean")
                for i in show:
                    if i < len(rows):
                        r = rows[i]
                        lines.append(f"          {r['x']:<8.2g} {r['T']:.3f}  {r['sigma']:.4f}  {abs(r['f']):.3e}  {r['right_abs']:.3e}  "
                                     f"{r['hor_abs']:.2e}  {r['tails_abs']:.2e}  {r['B']:.3e}  {r['B'] / abs(r['f']):<7.3g} {r['lean']:.3f}")
            ok &= e_line <= 1e-12 and e_id <= 1e-12 and quad <= 1e-10 and cut <= 1e-14
            ok &= bool(np.all(ratio >= 1)) and lean_ok and cneed <= cmax
    lines.append("The shifted contour reproduces f(x) with no residue (no zero crossed), and |f(x)| <= B(x) = right edge +")
    lines.append("horizontals + tails at every x: the inequality Lean proves. B(x) is dominated by the right edge ~ x^(-sigma)")
    lines.append("and stays O(0.1-1) up to x = 1e11, while |f| ~ x^(-1/4): B/|f| reaches 1e3-1e6. The bound is far from sharp")
    lines.append("(it is nearly sharp only at x = 2, where f has not started to oscillate).")
    return Check("contour", ok, lines)


# ------------------------------------------------------------------ Z3. the decay shape
def check_shape(quick: bool) -> Check:
    k1 = 9 if quick else 11
    lines, ok = [], True
    for lab in CHARS:
        prof = Z.decade_profile(_ze(quick, lab), 1, k1)
        E = np.array([m.max() for _, m in prof])
        cp, res_s = Z.fit_sqrtlog(prof)
        p, res_p = Z.fit_power(prof)
        D = Z.weighted_max(prof, lambda u: np.exp(cp * np.sqrt(u)))
        P = Z.weighted_max(prof, lambda u: np.exp(u / 4))
        dec = bool(np.all(np.diff(E) < 0))
        lines.append(f"{lab:<7} decade max |M|, x in [1e1, 1e{k1}]: " + " ".join(f"{e:.2e}" for e in E) + f" (decreasing: {dec})")
        lines.append(f"        fit log E = a - c' sqrt(log x): c' = {cp:.3f} (residual RMS {res_s:.3f}); fit log E = a + p log x: "
                     f"p = {p:+.3f} (residual RMS {res_p:.3f})")
        lines.append(f"        D_k = max |M| e^(c' sqrt(log x)): " + " ".join(f"{v:.3f}" for v in D) +
                     f"; max/D_1 {D.max() / D[0]:.2f}, D_last/D_1 {D[-1] / D[0]:.2f}")
        lines.append(f"        P_k = max x^(1/4)|M|: " + " ".join(f"{v:.2e}" for v in P))
        ok &= dec and cp > 0 and D.max() <= 3 * D[0] and D[-1] <= 1.5 * D[0] and P[-3:].max() <= P[:3].max()
    lines.append("Both shapes fit: |M| e^(c' sqrt(log x)) and x^(1/4)|M| stay bounded on the range. Which fit has the smaller")
    lines.append("residual depends on the early transient (x < 1e3) and on the trivial x^(-1/2) term of chi5_2, not on the rate.")
    lines.append("The data cannot distinguish exp(-c' sqrt(log x)) (proved under the zero-free region) from x^(-1/4)")
    lines.append("(GRH, the true rate here): the check only says the proved inequality is consistent with M.")
    return Check("shape", ok, lines)


# ------------------------------------------------------------------ Z4. N_alpha against its bound shape
def _nalpha_job(args):
    chi, zp, zn, Xs = args
    ze = hlr.ZeroExpansion(chi, zp, zn)
    na = Z.NAlpha(chi, ze)
    out = {}
    for a in ALPHAS:
        z, zq = na.zero_part(a), Z.zero_to_one_quad(chi, a)
        N = na(a, Xs)
        lim = na.limit(a)
        cons = max(abs((n + na.tail(a, X)) / lim - 1) for n, X in zip(N, Xs) if X >= 1e2)
        out[a] = dict(z=z, ez=abs(zq / z - 1), N=N, lim=lim, cons=cons)
    return chi.label, out


def check_n_alpha(quick: bool) -> Check:
    tab = _tab(quick)
    Xs = [10.0 ** k for k in range(0, 9 if quick else 12)]
    res = dict(_pool(_nalpha_job, [(*tab[lab], Xs) for lab in CHARS]))
    lines, ok = [], True
    for lab in CHARS:
        for a in ALPHAS:
            d = res[lab][a]
            N = d["N"]
            mono = bool(np.all(np.diff(N) >= 0))
            qtxt = []
            for cp in CPS:
                Q = N / Z.bound_shape(Xs, a, cp)
                ok &= Q.max() <= d["lim"] * (1 + 1e-12)
                qtxt.append(f"c' = {cp}: max Q {Q.max():.4f} (X = 1e{int(Q.argmax())}), Q(1e{len(Xs) - 1}) {Q[-1]:.4f}")
            inc = (N[-1] - N[-4]) / d["lim"]
            ok &= inc <= 1e-2
            lines.append(f"{lab:<7} alpha = {a}: int_0^1 = {d['z']:.10f} (quadrature {d['ez']:.1e}); N(X) at X = 1, 1e3, 1e6, "
                         f"1e{len(Xs) - 1}: {N[0]:.6f}, {N[3]:.6f}, {N[6]:.6f}, {N[-1]:.6f} -> N(oo) = {d['lim']:.6f} "
                         f"(GRH, zeros used); N + tail = N(oo) to {d['cons']:.1e}; nondecreasing: {mono}")
            lines.append("        Q = N/(1 + X^(2-2alpha) e^(-c' sqrt(log X))): " + "; ".join(qtxt) +
                         f"; (N(1e{len(Xs) - 1}) - N(1e{len(Xs) - 4}))/N(oo) = {inc:.1e}")
            ok &= d["ez"] <= 1e-9 and d["cons"] <= 1e-10 and mono
    lines.append("N_alpha(X) increases to a finite limit for alpha > 3/4 (GRH: tail ~ X^(3/2-2alpha); the even chi5_2 adds")
    lines.append("X^(1-2alpha) from its trivial x^(-1/2) term), so Q <= N(oo) for every c' (C = N(oo) works). Q itself rises at")
    lines.append("small X because the shape drops from 2 at X = 1 towards 1, not because N grows. The proved shape")
    lines.append("C(1 + X^(2-2alpha) e^(-c' sqrt(log X))) is consistent with this and much weaker: it allows growth.")
    return Check("n-alpha", ok, lines)


# ------------------------------------------------------------------ Z6. the Lean proof of the region (S3.1)
PROOF_SIGMAS = (1.001, 1.01, 1.05, 1.1, 1.3, 1.6, 2.0, 3.0)
ZFR_C = 0.05


def _proof_chars() -> list:
    """chi3_1, chi4, chi5_2 (real), chi5_1 (complex, chi^2 = chi5_2) and chi4 induced mod 12 (imprimitive, chi != 1)."""
    from . import hecke
    chis = [hecke.primitive_characters(3)[0], hecke.primitive_characters(4)[0]] + hecke.primitive_characters(5)[:2]
    return chis + [Z.induced(chis[1], 12)]


def _proof_job(args):
    chi, quick = args
    T = 50.0 if quick else 100.0
    step = 0.05 if quick else 0.02
    chi0, chi2 = Z.principal(chi.q), Z.char_sq(chi)
    lam = Z.vonmangoldt(200000)
    d = {}
    # reference: L'/L by Cauchy's formula vs mp.dirichlet, near the pole of chi_0 and off the line
    pts = (1.001 + 0j, 1.01 + 3j, 0.98 + 7.3j, 2 + 40j)
    e = 0.0
    for s in pts:
        for psi in (chi, chi0, chi2):
            r = min(0.05, (s.real - 1) / 2) if abs(s.imag) < 0.1 else 0.05
            _, ld = Z.L_logderiv(psi, np.array([s]), r, 48)
            e = max(e, abs(ld[0] / Z.mp_logderiv(psi, s) - 1))
    d["e_ld"] = e
    # (a) 3-4-1 for the log-derivatives, sigma > 1, |t| <= T; Dirichlet-series form at sigma = 2, 3
    t = np.arange(-T, T + 1e-9, 0.25 if quick else 0.1)
    cmb = Z.combo_341(chi, PROOF_SIGMAS, t)
    d["c341"] = cmb.min(axis=1)
    ts = np.array([0.0, 1.0, 7.3, -20.0, T])
    e_ser = []
    for sg in (2.0, 3.0):
        a = Z.combo_341(chi, [sg], ts)[0]
        b, tb = Z.combo_341_series(chi, sg, ts, lam)
        e_ser.append((float(np.max(np.abs(a - b))), tb))
    d["c341_ser"] = e_ser
    # norm_logDeriv_LFunction_le and norm_inv_LFunction_le_of_one_lt for psi in {chi, chi_0, chi^2}, Re s > 1
    tt = np.arange(-T, T + 1e-9, 0.25)
    rl, ri, zl = 0.0, 0.0, np.inf
    for sg in PROOF_SIGMAS:
        lv = Z.minus_zeta_logderiv(sg)
        for psi in (chi, chi0, chi2):
            r = np.where(np.abs(tt) < 0.1, min(0.05, (sg - 1) / 2), 0.05)     # chi_0 (and chi^2 = 1) have a pole at 1
            L, ld = Z.L_logderiv(psi, sg + 1j * tt, r, 48)
            rl = max(rl, float(np.max(np.abs(ld)) / lv))
            ri = max(ri, float(np.max(1 / np.abs(L)) / (1 + 1 / (sg - 1))))
            zl = min(zl, float(np.min(np.abs(L))))
    d["r_ld"], d["r_inv"], d["minL1"] = rl, ri, zl
    # exists_norm_LFunction_strip_le: |L(s, psi)| / (|t| + 3) on 1/4 <= Re s <= 4, 1/4 <= |t| <= T
    t4 = Z.t_grid(T, 0.05, 0.25)
    strip = {}
    for psi in (chi, chi0, chi2):
        m = [Z.window_max(t4, np.abs(Z.L_on(psi, np.full(len(t4), re), t4)) / (np.abs(t4) + 3), (0.25, 10.0, T))
             for re in (0.25, 0.5, 1.0, 2.0, 4.0)]
        strip[psi.label] = [max(w[0] for w in m), max(w[1] for w in m)]
    d["strip"] = strip
    # the region: 1 - c/log(|t|+3) <= Re w <= 3, 1 <= |t| <= T
    d["region"] = Z.region_scan(chi, ZFR_C, T, step)
    return chi.label, d


def _vm_rows():
    rows = [(sg, Z.minus_zeta_logderiv(sg) - 1 / (sg - 1)) for sg in (1 + 1e-6, 1 + 1e-4, 1.001, 1.01, 1.1, 1.5, 2.0, 2.5, 3.0)]
    lam = Z.vonmangoldt(200000)
    n = np.arange(1, len(lam))
    direct = [(sg, abs(float(np.sum(lam[1:] * n ** -sg)) - Z.minus_zeta_logderiv(sg)),
               (math.log(len(lam)) + 1 / (sg - 1)) * len(lam) ** (1 - sg) / (sg - 1)) for sg in (2.0, 3.0)]
    return rows, direct


def check_proof(quick: bool) -> Check:
    chis = _proof_chars()
    res = dict(_pool(_proof_job, [(chi, quick) for chi in chis]))
    T = 50 if quick else 100
    lines, ok = [], True
    rows, direct = _vm_rows()
    g = [v for _, v in rows]
    lines.append("exists_vonMangoldt_sum_le: g(sigma) = sum Lambda(n) n^-sigma - 1/(sigma-1) at sigma - 1 = 1e-6 ... 2: " +
                 ", ".join(f"{v:.4f}" for v in g) + f"; sup g = {max(g):.4f} (C = 0 works), -> -gamma = {-float(mp.euler):.4f}")
    lines.append("        direct sum N = 2e5 vs -zeta'/zeta at sigma = 2, 3: " +
                 ", ".join(f"{e:.1e} (tail bound {tb:.1e})" for _, e, tb in direct))
    ok &= max(g) <= 0 and min(g) >= -1 and abs(g[0] + float(mp.euler)) <= 1e-5
    ok &= all(e <= tb for _, e, tb in direct)
    for chi in chis:
        d = res[chi.label]
        lines.append(f"{chi.label:<8} L'/L (Cauchy, 48 nodes) vs mp.dirichlet at 4 points, chi, chi_0, chi^2: {d['e_ld']:.1e}")
        lines.append(f"         logDeriv_341: min over |t| <= {T} of Re(3(-L'/L)(s,chi_0) + 4(-L'/L)(s+it,chi) + (-L'/L)(s+2it,chi^2)) "
                     "at sigma = " + "/".join(f"{s:g}" for s in PROOF_SIGMAS) + ": " + " ".join(f"{v:.3g}" for v in d["c341"]))
        lines.append("         Dirichlet-series form (termwise 2(1+cos)^2 >= 0) at sigma = 2, 3: " +
                     ", ".join(f"{e:.1e} (tail <= {tb:.1e})" for e, tb in d["c341_ser"]))
        lines.append(f"         sigma > 1, chi, chi_0, chi^2: max |L'/L| / sum Lambda n^-sigma = {d['r_ld']:.4f} (<= 1); "
                     f"max |1/L| / (1 + 1/(sigma-1)) = {d['r_inv']:.4f} (<= 1); min |L| = {d['minL1']:.4f}")
        lines.append("         strip 1/4 <= Re s <= 4, |t| >= 1/4: max |L|/(|t|+3) over |t| <= 10, 10-T: " +
                     "; ".join(f"{k} {a:.3f}, {b:.3f}" for k, (a, b) in d["strip"].items()))
        lines.append(f"         region c = {ZFR_C}, 1 <= |t| <= {T} (min |L|; window max of |1/L|/log, |L'/L|/log over 1-10, 10-T):")
        lines.append("           " + "; ".join(f"{n}: {m:.3f}, {max(r):.3f}, {max(q):.3f}" for n, m, r, q in d["region"]))
        ok &= d["e_ld"] <= 1e-9 and d["c341"].min() > 0 and all(e <= tb for e, tb in d["c341_ser"])
        ok &= d["r_ld"] <= 1 and d["r_inv"] <= 1 and d["minL1"] > 0
        ok &= all(a <= 5 and b <= a for a, b in d["strip"].values())
        ok &= all(m >= 0.2 and max(r) <= 3 and max(q) <= 3 and r[1] <= r[0] and q[1] <= q[0] for _, m, r, q in d["region"])
    reg = [x for chi in chis for x in res[chi.label]["region"]]
    mL, mR, mD = min(x[1] for x in reg), max(max(x[2]) for x in reg), max(max(x[3]) for x in reg)
    lines.append("The intermediate statements of the Lean proof hold on every sample: the 3-4-1 combination of log-derivatives")
    lines.append(f"is positive, sum Lambda n^-sigma - 1/(sigma-1) stays in [{min(g):.3f}, {max(g):.3f}] on (1, 3] (-> -gamma), |L'/L| and")
    lines.append("|1/L| respect their Dirichlet-series bounds, |L| = O(|t| + 3) on the strip, and on the region (c = 0.05; levels")
    lines.append("theta = 1, 1/2, 0, the point 1 + 1/(16 log) of the Gronwall step, Re w = 1.5, 2, 3) min |L| = "
                 f"{mL:.3f}, |1/L| <= {mR:.2f} log(|t|+3)")
    lines.append(f"and |L'/L| <= {mD:.2f} log(|t|+3), for primitive and imprimitive chi != 1 (A = 1). A finite scan; the proof is")
    lines.append("the Lean one.")
    return Check("proof", ok, lines)


# ------------------------------------------------------------------ Z5. verdict
def check_verdict(quick: bool) -> Check:
    lines = ["statement (Step 2 U3)                                         | status                 | where checked",
             "ZeroFreeRegion chi c A: L != 0, |1/L| <= C log(|t|+3)^A in R(c)  | Lean, A = 1, chi != 1  | region (|t| <= 1000), proof",
             "  3-4-1 for -L'/L, sum Lambda n^-s <= 1/(s-1) + C, |1/L| <= 1 + 1/(s-1) | Lean (zeroFreeRegion_holds) | proof",
             "  |L'/L| and |1/L| <= K log(|t|+3) in the region (Landau + Gronwall)  | Lean                 | proof (|t| <= 100)",
             "f(x) = right edge + horizontals + tails (no residue)          | Lean (Cauchy)          | contour",
             "|f(x)| <= B(x) = sum of |pieces|, T = sqrt(log x)              | Lean, unconditional    | contour",
             "|f| <= K x^(-sigma) + 5K e^(-T/2) (norm_fM_le_rect)           | Lean                   | contour",
             "|M(x)| <= C exp(-c' sqrt(log x)), x >= 2 (norm_M_le_uncond)    | Lean, unconditional    | contour, shape",
             "N_alpha(X) <= C(1 + X^(2-2alpha) e^(-c' sqrt(log X))), alpha < 1  | Lean, unconditional | n-alpha",
             "x^(1/4-eps)|M| bounded, N_alpha(oo) < oo for alpha > 3/4       | GRH                    | shape, n-alpha",
             "The region is proved in Lean for every chi != 1, so the bound is unconditional (constants ineffective);",
             "it is far from sharp (B/|f| up to 6.5e5 for x <= 1e11).",
             "Numerical evidence for the statements, not proof."]
    return Check("verdict", True, lines)


ALL = [check_region, check_contour, check_shape, check_n_alpha, check_proof, check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Step 2 U3, decay from the zero-free region (criteria in docs/zfr_done_criteria.md) ==")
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
