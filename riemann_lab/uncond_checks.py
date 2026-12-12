"""Step 2, PR U1: checks for the unconditional statements, with done criteria fixed before they were built
(docs/uncond_done_criteria.md). Run with `python -m riemann_lab uncond [--quick]`.

M_chi -> 0 (Landau + partial summation), the tail int_1^oo |M|^2 x^(1-2alpha) dx is finite for alpha > 1, and the
eps-cut integral at 0 diverges like |1/L(1)|^2 eps^(2-2alpha)/(2alpha-2) for alpha >= 1. The planted zero of `converse`
shows that M -> 0 survives an off-line zero while the rate does not. Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np

from . import converse as V, hlr, uncond as U
from .extended import Check, _timed
from .hlr_checks import zero_table

LABELS = ("zeta", "chi4", "chi5_1", "chi5_2")
CHARS = ("chi4", "chi5_1", "chi5_2")
TAIL_ALPHAS = (1.1, 1.5)
EPS_ALPHAS = (1.0, 1.1, 1.5)
EPSS = (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12)
CUTS = (20.0, 30.0, 50.0)

_cache: dict = {}


def _setup(quick: bool):
    key = ("tab", quick)
    if key not in _cache:
        T = 40.0 if quick else 80.0
        tab = zero_table(T, (4, 5))
        _cache[key] = {lab: (tab[lab][0], hlr.ZeroExpansion(*tab[lab])) for lab in LABELS}
    return _cache[key]


def _planted():
    if "F" not in _cache:
        chi, zp, zn = zero_table(40.0, (4,))["chi4"]
        _cache.update(F=V.MD(chi, zp, zn), c=V.lead_coeff(chi))
    return _cache["F"], _cache["c"]


# ------------------------------------------------------------------ 1. M -> 0, against the zero expansion
def check_decay(quick: bool) -> Check:
    fns = _setup(quick)
    N = 10 ** 6 if quick else 10 ** 7
    xmax = 9 if quick else 11
    xs = np.logspace(2, xmax, 10)
    Ts = [10 ** 4, 10 ** 5, 10 ** 6] if quick else [10 ** 5, 10 ** 6, 10 ** 7]
    lines, ok = [], True
    for lab in LABELS:
        chi, ze = fns[lab]
        ser = hlr.Series(chi, 0, xmax=100.0)
        e_ser = max(abs(complex(ser(x)) - ze(x)[0]) * x ** 0.25 for x in (1.0, 10.0, 50.0, 100.0))
        mob = hlr.MobiusSum(N, chi)
        e_mob, sup_pts = 0.0, 0.0
        for x in xs:
            v, b = mob(float(x))
            e_mob = max(e_mob, (abs(v - ze(float(x))[0]) + b) * x ** 0.25)
            sup_pts = max(sup_pts, abs(v - ze.trivial_part(float(x))) * x ** 0.25)
        st = U.decade_stats(ze, 2, xmax)
        A, B = ze.amplitude, float(np.sum(np.abs(ze.c) ** 2))
        env = st["env"]
        dec = bool(np.all(np.diff(env) < 0))
        slope_nt = U.loglog_slope(st["k"], st["env_nt"])
        slope = U.loglog_slope(st["k"], env)
        bfit = U.sqrtlog_coeff(st["k"], env)
        rms = st["rms14"] / math.sqrt(B)
        lan = U.landau_ratio(U.mobius_chi(N, chi), Ts)
        lines.append(f"{lab:<7} series vs zeros x^1/4|diff| {e_ser:.1e}; Moebius (N = {N:.0e}) vs zeros incl. budget "
                     f"{e_mob:.1e} on [1e2, 1e{xmax}]")
        lines.append(f"        decade max |M|, x in [1e2, 1e{xmax}]: " + " ".join(f"{e:.2e}" for e in env) +
                     f"  (decreasing: {dec}; slope {slope:+.3f}; sqrt-log fit b = {bfit:.2f})")
        lines.append(f"        x^1/4 |M - trivial|: sup {max(st['sup14'].max(), sup_pts):.4e} <= A = {A:.4e}; decade RMS/sqrt(B) "
                     f"{rms.min():.3f}..{rms.max():.3f}; envelope slope of |M - trivial| {slope_nt:+.4f} (GRH: -1/4)")
        lines.append(f"        Landau max_[T/10,T] |A(t)|/t at T = " + ", ".join(f"{T:.0e}: {r:.2e}" for T, r in zip(Ts, lan)))
        ok &= e_ser <= 1e-10 and e_mob <= 1e-8
        ok &= dec and env[-1] <= env[0] / 10
        ok &= max(st["sup14"].max(), sup_pts) <= A * (1 + 1e-6)
        ok &= bool(np.all((rms >= 0.8) & (rms <= 1.25)))
        ok &= abs(slope_nt + 0.25) <= 0.02 and bfit > 0
        ok &= lan[0] > lan[1] > lan[2] and lan[2] <= 1e-2
    lines.append("M -> 0 for every function (unconditional); the x^(-1/4) envelope with x^1/4|M - trivial| <= A is the")
    lines.append("GRH signature of zeros on the line (zeta: the trivial x^(-3/2) dominates until x ~ 1e9, A = 2.9e-5).")
    return Check("decay", ok, lines)


# ------------------------------------------------------------------ 2. the tail for alpha > 1
def check_tail(quick: bool) -> Check:
    fns = _setup(quick)
    Xs = [1e3, 1e5, 1e7, 1e9] + ([] if quick else [1e11])
    lines, ok = [], True
    for lab in LABELS:
        chi, ze = fns[lab]
        head = U.HeadIntegral(chi, CUTS)
        B = float(np.sum(np.abs(ze.c) ** 2))
        for a in TAIL_ALPHAS:
            Iinf = []
            for X0 in CUTS:
                s, c, _ = U.expansion_terms(ze, X0, tol=1e-24)
                Iinf.append(head(a, X0) + U.closed_tail(s, c, a, X0))
            Iinf = np.array(Iinf)
            spread = float(np.max(np.abs(Iinf / Iinf[1] - 1)))
            X0 = 30.0
            s, c, _ = U.expansion_terms(ze, X0, tol=1e-24)
            IX = head(a, X0) + U.expansion_integral(s, c, a, X0, Xs)
            tails = np.array([U.closed_tail(s, c, a, X) for X in Xs])
            cons = float(np.max(np.abs((IX + tails) / Iinf[1] - 1)))
            seg = np.array([U.expansion_integral(s, c, a, X1, [X2])[0] for X1, X2 in zip(Xs[:-1], Xs[1:])])
            segc = float(np.max(np.abs(seg / (tails[:-1] - tails[1:]) - 1)))
            r_unc = tails * np.array(Xs) ** (2 * a - 2)
            grh = float(tails[-1] * Xs[-1] ** (2 * a - 1.5) * (2 * a - 1.5) / B)
            lines.append(f"{lab:<7} alpha = {a}: I(oo) = {Iinf[1]:.10e} (X0 = 20/30/50 spread {spread:.1e}); I(X) + tail(X) = "
                         f"I(oo) to {cons:.1e}; int_Xi^Xi+1 vs tail(Xi) - tail(Xi+1) {segc:.1e}; tail(X) X^(2alpha-2) at X = " +
                         ", ".join(f"{X:.0e}: {r:.2e}" for X, r in zip(Xs, r_unc)) +
                         f"; GRH ratio tail X^(2alpha-3/2)(2alpha-3/2)/B at {Xs[-1]:.0e}: {grh:.3f}")
            ok &= spread <= 1e-10 and cons <= 1e-10
            ok &= bool(np.all(seg > 0)) and segc <= 1e-8 and bool(np.all(np.diff(r_unc) < 0))
            if not quick:           # both items are stated at X = 1e11 (chi5_2's x^-1/2 trivial term dominates below)
                ok &= r_unc[-1] <= 1e-3 * r_unc[0] and 0.5 <= grh <= 2
    lines.append("The tail beyond X is o(X^(2-2alpha)) (unconditional: M bounded and -> 0); with the zeros on the line")
    lines.append("it is ~ B X^(3/2-2alpha)/(2alpha-3/2), B = sum |c_rho|^2 (the ratio oscillates by the cross terms).")
    return Check("tail", ok, lines)


# ------------------------------------------------------------------ 3. the divergence at 0 for alpha >= 1
def check_zero_end(quick: bool) -> Check:
    with mp.workdps(40):            # I_eps ~ |a0|^2/eps = 1e12 at alpha = 1.5: the subtractions need > 16 digits
        return _zero_end(quick)


def _zero_end(quick: bool) -> Check:
    fns = _setup(quick)
    epss = EPSS
    lines, ok = [], True
    for lab in CHARS + ("zeta",):
        chi, _ = fns[lab]
        a = U.series_coeffs(chi)
        a0sq = abs(a[0]) ** 2
        b1 = float(2 * mp.re(a[0] * mp.conj(a[1])))
        alphas = EPS_ALPHAS if lab != "zeta" else TAIL_ALPHAS
        for al in alphas:
            I = [U.eps_closed(a, al, e) for e in epss]
            qd = float(max(abs(q / float(Ii) - 1) for q, Ii in zip(U.eps_quad(chi, al, epss), I)))
            ok &= qd <= 1e-10
            if lab == "zeta":
                inc = [float(abs(I[i + 1] - I[i])) for i in range(len(I) - 1)]
                lines.append(f"{lab:<7} alpha = {al}: 1/zeta(1) = 0, I_eps converges: I = {float(I[-1]):.10e}; increments "
                             + ", ".join(f"{v:.1e}" for v in inc) + f"; quad vs closed {qd:.1e}")
                ok &= bool(np.all(np.diff(inc) < 0)) and inc[-1] <= 1e-9
                continue
            if al == 1.0:
                pred = [a0sq * mp.log(1 / mp.mpf(e)) for e in epss]
                lead = [float(abs(Ii / p - 1)) for Ii, p in zip(I, pred)]
                R = [I[i] - a0sq * mp.log(1 / mp.mpf(e)) for i, e in enumerate(epss)]
                inc = [float(abs(R[i + 1] - R[i])) for i in range(len(R) - 1)]
                lines.append(f"{lab:<7} alpha = 1: I_eps/(|1/L(1)|^2 log(1/eps)) - 1 at eps = " +
                             ", ".join(f"{e:.0e}: {v:.1e}" for e, v in zip(epss, lead)) +
                             f"; I - |a0|^2 log(1/eps) -> {float(R[-1]):.10f} (increments " +
                             ", ".join(f"{v:.1e}" for v in inc) + f"); quad vs closed {qd:.1e}")
                ok &= bool(np.all(np.diff(lead) < 0)) and inc[-1] <= 1e-9
                continue
            pred = [a0sq * mp.mpf(e) ** (2 - 2 * mp.mpf(al)) / (2 * mp.mpf(al) - 2) for e in epss]
            lead = [float(abs(Ii / p - 1)) for Ii, p in zip(I, pred)]
            R = [I[i] - a0sq * (mp.mpf(e) ** (2 - 2 * mp.mpf(al)) - 1) / (2 * mp.mpf(al) - 2) for i, e in enumerate(epss)]
            if al == 1.5:
                R2 = [R[i] - b1 * mp.log(1 / mp.mpf(e)) for i, e in enumerate(epss)]
                inc = [float(abs(R2[i + 1] - R2[i])) for i in range(len(R2) - 1)]
                tail_txt = (f"R - b1 log(1/eps) -> {float(R2[-1]):.10f}, b1 = 2Re(a0 conj a1) = {b1:.6f} "
                            "(increments " + ", ".join(f"{v:.1e}" for v in inc) + ")")
                ok &= inc[-1] <= 1e-9
            else:
                inc = [float(abs(R[i + 1] - R[i])) for i in range(len(R) - 1)]
                tail_txt = (f"R = I - |a0|^2 (eps^(2-2alpha) - 1)/(2alpha-2) -> {float(R[-1]):.10f} (increments " +
                            ", ".join(f"{v:.1e}" for v in inc) + ")")
                fac = [inc[i] / inc[i + 1] for i in range(1, len(inc) - 1)]
                ok &= bool(all(f >= 10 for f in fac))
            lines.append(f"{lab:<7} alpha = {al}: I_eps (2alpha-2) eps^(2alpha-2)/|1/L(1)|^2 - 1 at eps = " +
                         ", ".join(f"{e:.0e}: {v:.1e}" for e, v in zip(epss, lead)) + f"; {tail_txt}; quad vs closed {qd:.1e}")
            ok &= bool(np.all(np.diff(lead) < 0)) and lead[-1] <= 1e-2
    lines.append("For chi != 1, M(0+) = 1/L(1) != 0 makes int_0^1 diverge for every alpha >= 1 at the predicted rate;")
    lines.append("zeta (1/zeta(1) = 0) is the exception: its eps-cut integrals converge for alpha < 2.")
    return Check("zero-end", ok, lines)


# ------------------------------------------------------------------ 4. planted zero: M_D -> 0, but at rate x^-0.1
def check_planted(quick: bool) -> Check:
    F, c = _planted()
    fns = _setup(quick)
    _, ze = fns["chi4"]
    N = 10 ** 6 if quick else 10 ** 7
    xs = [1e3, 1e6, 1e9] + ([] if quick else [1e11])
    Ts = [10 ** 4, 10 ** 5, 10 ** 6] if quick else [10 ** 5, 10 ** 6, 10 ** 7]
    lines, ok = [], True
    ds = U.PlantedSum(N)
    diff = max(abs(F(x)[0] - ds(x)) for x in xs)
    lines.append(f"M_D by composition sum r^k M_chi(x/4^k) vs direct Dirichlet sum (N = {N:.0e}, tails at 70 digits) at x = "
                 + ", ".join(f"{x:.0e}" for x in xs) + f": max |diff| {diff:.1e}")
    ok &= diff <= 1e-9
    X = np.exp(np.linspace(math.log(1e6), math.log(1e11), 801))
    sl = float(np.polyfit(np.log(X), np.log(np.abs(F(X))), 1)[0])
    lim = F(1e11)[0] * 1e11 ** 0.1 / c
    envD = U.envelope(F, 2, 11)
    envC = U.decade_stats(ze, 6, 11)["env"]
    slC = U.loglog_slope(range(6, 11), envC)
    g = float(abs(F(1e11)[0]) * 1e11 ** 0.25 / (abs(F(1e6)[0]) * 1e6 ** 0.25))
    lines.append(f"slope of log|M_D| on [1e6, 1e11]: {sl:+.6f} (predicted -(1 - beta0)/2 = -0.1); x^0.1 M_D(1e11)/c = {lim:.6f}")
    lines.append(f"decade max |M_D|, 1e2 ... 1e11: " + " ".join(f"{e:.3f}" for e in envD) +
                 f" (decreasing: {bool(np.all(np.diff(envD) < 0))}) -> M_D -> 0")
    lines.append(f"chi_-4 itself: decade-envelope slope on [1e6, 1e11] {slC:+.4f} (-1/4); x^1/4|M_D| grows x{g:.2f} from 1e6 to "
                 f"1e11 (predicted 10^0.75 = 5.62) and reaches {abs(F(1e11)[0]) * 1e11 ** 0.25:.1f} >> A(chi_-4) = {ze.amplitude:.4f}")
    lan = U.landau_ratio(ds.coeffs(), Ts)
    lsl = float(np.polyfit(np.log(Ts), np.log(lan), 1)[0])
    lanC = U.landau_ratio(U.mobius_chi(N, V.chi4()), Ts)
    lines.append("Landau max_[T/10,T] |A_D(t)|/t at T = " + ", ".join(f"{T:.0e}: {r:.2e}" for T, r in zip(Ts, lan)) +
                 f" (log-slope {lsl:+.3f}, predicted beta0 - 1 = -0.2); chi_-4: " + ", ".join(f"{r:.2e}" for r in lanC))
    ok &= abs(sl + 0.1) <= 1e-3 and abs(lim - 1) <= 1e-3 and bool(np.all(np.diff(envD) < 0))
    ok &= abs(slC + 0.25) <= 0.03 and g >= 4 and abs(F(1e11)[0]) * 1e11 ** 0.25 > ze.amplitude
    ok &= lan[0] > lan[1] > lan[2] and abs(lsl + 0.2) <= 0.1
    lines.append("The planted zero leaves M_D -> 0 (A_D(t) = o(t), same partial summation) but sets the rate x^-0.1:")
    lines.append("M -> 0 is unconditional, the rate x^(-(1-Theta)/2) is where the zeros enter.")
    return Check("planted", ok, lines)


# ------------------------------------------------------------------ 5. verdict
def check_verdict(quick: bool) -> Check:
    lines = ["statement (PR U1)                                  | status      | where checked",
             "M_chi(x) -> 0 (Landau A(t) = o(t) + partial summation) | proved      | decay, planted",
             "int_1^oo |M|^2 x^(1-2alpha) < oo, alpha > 1, tail o(X^(2-2alpha)) | proved | tail",
             "int_eps^1 ~ |1/L(1)|^2 eps^(2-2alpha)/(2alpha-2) (log at 1) | proved | zero-end",
             "x^(1/4)|M - trivial| <= A, slope -1/4              | GRH         | decay (zeros on the line)",
             "tail ~ B X^(3/2-2alpha)/(2alpha-3/2)                | GRH         | tail",
             "M_D ~ c x^(-(1-beta0)/2) for a planted zero         | converse    | planted",
             "The limit M -> 0 is the same with or without the planted zero; only the rate sees Theta.",
             "Numerical evidence for the statements, not proof."]
    return Check("verdict", True, lines)


ALL = [check_decay, check_tail, check_zero_end, check_planted, check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Step 2 U1, unconditional statements (criteria in docs/uncond_done_criteria.md) ==")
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
