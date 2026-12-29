"""Step 2, U4: checks for the zeta case, with done criteria fixed before they were built (docs/zeta_done_criteria.md).
Run with `python -m riemann_lab zeta-u4 [--quick] [--only ...]`; the full run writes results/zeta_u4_report.txt.

H_zeta(s) = Gamma(s)/zeta(1 - 2s) = -2 Gamma(s+1)/Z1(1 - 2s) is analytic at 0 with value -2 (S1); it is the Mellin
transform of M_zeta (S2); x^(1/4)|M_zeta| stays bounded, the RH signature (S3); the norm int_0^oo |M_zeta|^2 x^(1-2alpha)
is finite for alpha in (3/4, 1), equals the line integral of |H_zeta|^2 and grows like B/(alpha - 3/4) (S4); a planted
zero at beta = 0.8 makes it diverge exactly for alpha <= (1 + beta)/2 (S5). Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import os
import time

import mpmath as mp
import numpy as np

from . import combined as Cb, converse as V, hlr, uncond as U, zeta_u4 as Z
from .extended import Check, _timed

RADII = (1e-2, 1e-3, 1e-4, 1e-5, 1e-6)
STRIP = (-0.9, -0.7, -0.3, complex(-0.5, 3.0), -0.05, -0.001)
RH_SIDE = (0.0, 0.1, 0.2, complex(0.1, 2.0))
NORM_ALPHAS = (0.8, 0.9, 0.95)
LINE_CS = (0.05, 0.1, 0.15, 0.2, 0.24)
GROWTH_HS = tuple(10.0 ** -k for k in range(1, 13))

_cache: dict = {}


def _setup():
    if "ze" not in _cache:
        ze = Z.expansion(80.0)
        _cache.update(ze=ze, ser=hlr.Series(None, 0, xmax=100.0), ser50=hlr.Series(None, 0, xmax=50.0))
    return _cache["ze"], _cache["ser"], _cache["ser50"]


# ------------------------------------------------------------------ S1. analyticity at s = 0
def check_analytic(quick: bool) -> Check:
    sc = Z.analytic_scan(RADII)
    lines, ok = [], True
    g2 = float(2 * mp.euler)
    ratios = [sc["e1"][i] / sc["e1"][i + 1] for i in range(len(RADII) - 1)]
    for r, d0, d1, e1, cl in zip(RADII, sc["d0"], sc["d1"], sc["e1"], sc["clean"]):
        lines.append(f"|s| = {r:.0e} (8 directions): max |H(s) + 2|/|s| = {d0:.6f}; max |(H(s) + 2)/s + 2 gamma| = {e1:.3e} "
                     f"(/|s| = {d1:.4f}); clean form vs Gamma(s)/zeta(1-2s) {cl:.1e}")
        ok &= d0 <= 1.5 and d1 <= 5 and cl <= 1e-25
    lines.append("error of (H + 2)/s + 2 gamma per decade of |s|: " + ", ".join(f"{x:.2f}" for x in ratios) + " (O(|s|): 10)")
    ok &= all(5 <= x <= 20 for x in ratios)
    with mp.workdps(40):
        cl01 = max(float(abs(Z.H_clean(s) / Z.H(s) - 1)) for s in (mp.mpf("0.1"), mp.mpf("-0.1"), mp.mpc(0, "0.1")))
        h0 = Z.H_clean(0)
        lines.append(f"|s| = 0.1: clean form vs Gamma(s)/zeta(1-2s) {cl01:.1e}; clean form at s = 0: {mp.nstr(h0, 30)} "
                     f"(Z1(1) = {mp.nstr(Z.Z1_stieltjes(1), 5)}); -2 gamma = {-g2:.10f}")
        ok &= cl01 <= 1e-25 and h0 == -2
    lines.append("H_zeta(s) = Gamma(s)/zeta(1-2s) = -2 Gamma(s+1)/Z1(1-2s), Z1(w) = (w-1) zeta(w) entire with Z1(1) = 1 (Z1 here")
    lines.append("from the Stieltjes series, independent of mp.zeta): the poles cancel, H(0) = -2, H(s) = -2 - 2 gamma s + O(s^2).")
    return Check("analytic", ok, lines)


# ------------------------------------------------------------------ S2. Mellin
def check_mellin(quick: bool) -> Check:
    ze, _, ser = _setup()
    lines, ok = [], True
    for s in STRIP + RH_SIDE:
        ex = Z.H_value(s)
        errs = [abs(Z.mellin_x(s, ser, ze, X0) - ex) / abs(ex) for X0 in (30.0, 50.0)]
        rh = s in RH_SIDE
        tol = 1e-12 if rh else 1e-14
        v = Z.mellin_x(s, ser, ze, 50.0)
        lines.append(f"s = {s!s:<10} {'(RH side)' if rh else '(strip)  '} int_0^oo M x^(s-1) dx = {v.real:+.15f}"
                     f"{v.imag:+.3e}i; H(s) = {ex.real:+.15f}{ex.imag:+.3e}i; rel. err (X0 = 30, 50) "
                     f"{errs[0]:.1e}, {errs[1]:.1e}")
        ok &= max(errs) <= tol
        if s == 0:
            ok &= abs(v + 2) <= 2e-12
    lines.append("-1 < Re s < 0: the Mellin identity is a theorem (Fubini). 0 <= Re s < 1/4: the integral converges because")
    lines.append("the zeros used (below height 80) are on the line; that convergence for all such s is RH. int M dx/x = -2.")
    return Check("mellin", ok, lines)


# ------------------------------------------------------------------ S3. the RH signature
def check_rh_signature(quick: bool) -> Check:
    ze, ser, _ = _setup()
    N = 10 ** 6 if quick else 10 ** 7
    xmax = 9 if quick else 11
    kmax = 8 if quick else 10
    A, B2 = ze.amplitude, float(np.sum(np.abs(ze.c) ** 2))
    lines, ok = [], True
    e_ser = max(abs(complex(ser(x)) - ze(x)[0]) * x ** 0.25 for x in (1.0, 10.0, 50.0, 100.0))
    mob = hlr.MobiusSum(N, None)
    e_mob = 0.0
    for x in np.logspace(2, xmax, 20):
        v, b = mob(float(x))
        e_mob = max(e_mob, (abs(v - ze(float(x))[0]) + b) * x ** 0.25)
    lines.append(f"series vs zero expansion, x in {{1, 10, 50, 100}}: x^1/4|diff| {e_ser:.1e}; Moebius (N = {N:.0e}) vs zero "
                 f"expansion at 20 points in [1e2, 1e{xmax}], incl. budget: {e_mob:.1e}")
    ok &= e_ser <= 1e-10 and e_mob <= 1e-8
    P = Z.decade_p14(ze, 0, kmax + 1)
    p0 = Z.small_x_p14(ser)
    lines.append(f"decade max x^1/4 |M|, k = 0 ... {kmax} (x in [10^k, 10^(k+1))): " + " ".join(f"{p:.4e}" for p in P) +
                 f"; on (0, 1]: {p0:.4f}; A = sum |c_rho| = {A:.6e}")
    lines.append("   P_k / A for k >= 7: " + ", ".join(f"{p / A:.6f}" for p in P[7:]))
    ok &= max(P.max(), p0) <= 1 and bool(np.all((P[7:] >= 0.99 * A) & (P[7:] <= 1.001 * A)))
    mob6 = hlr.MobiusSum(10 ** 6, None)
    k1 = 8
    Pm, wm = Z.mobius_scan(mob6, ze, 2, k1, 300)
    Pe = Z.decade_p14(ze, 2, k1)
    q = Pm / Pe
    lines.append(f"Moebius sum alone (N = 1e6, 300 points per decade), decade max x^1/4|M|, k = 2 ... {k1 - 1}: " +
                 " ".join(f"{p:.4e}" for p in Pm) + "; / expansion-grid max: " + ", ".join(f"{v:.4f}" for v in q) +
                 f"; pointwise vs expansion incl. budget {wm:.1e}")
    ok &= bool(np.all((q >= 0.98) & (q <= 1 + 1e-6)))
    st = U.decade_stats(ze, 2, xmax)
    sup = float(st["sup14"].max())
    rms = st["rms14"] / math.sqrt(B2)
    sl = U.loglog_slope(st["k"], st["env_nt"])
    lines.append(f"sup x^1/4 |M - trivial| on [1e2, 1e{xmax}] = {sup:.6e} = {sup / A:.6f} A; decade RMS / (sum |c|^2)^1/2 "
                 f"{rms.min():.3f} ... {rms.max():.3f}; envelope slope of |M - trivial| {sl:+.4f} (RH: -1/4)")
    ok &= sup <= A * (1 + 1e-6) and bool(np.all((rms >= 0.8) & (rms <= 1.25))) and abs(sl + 0.25) <= 0.02
    lines.append("x^(1/4)|M_zeta| is bounded: it falls while the trivial x^(-3/2) term dominates and settles at A = sum |c_rho|")
    lines.append("from x ~ 1e7 (Hardy-Littlewood: RH <=> M = O(x^(-1/4+eps))). The zero expansion uses on-line zeros below 80;")
    lines.append(f"the Moebius sum (no zeros) agrees with it to 1e-8 x^(-1/4) up to 1e{xmax}.")
    return Check("rh-signature", ok, lines)


# ------------------------------------------------------------------ S4. norms
def check_norms(quick: bool) -> Check:
    ze, _, ser = _setup()
    Bc = Z.B_const(ze)
    B2 = 2 * Bc
    lines, ok = [], True
    Xs = [1e3, 1e5, 1e7, 1e9, 1e11]
    for a in NORM_ALPHAS:
        c = 1 - a
        xs = [Cb.line_norm_x(c, ser, ze, X0) for X0 in (20.0, 30.0, 50.0)]
        spread = max(abs(v / xs[1] - 1) for v in xs)
        m = Cb.line_norm_mellin(None, c)
        pi = Z.partial_integrals(a, ser, ze, Xs)
        cons = float(np.max(np.abs((pi["IX"] + pi["tails"]) / pi["Iinf"] - 1)))
        segc = float(np.max(np.abs(pi["seg"] / (pi["tails"][:-1] - pi["tails"][1:]) - 1)))
        grh = float(pi["tails"][-1] * Xs[-1] ** (2 * a - 1.5) * (2 * a - 1.5) / B2)
        lines.append(f"alpha = {a}: N = {xs[1]:.12f} (X0 = 20/30/50 spread {spread:.1e}); (1/2pi) int |H(c+it)|^2 dt = {m:.12f} "
                     f"(rel. {abs(m / xs[1] - 1):.1e}); I(X) + tail(X) = N to {cons:.1e}; segments vs tail differences "
                     f"{segc:.1e}; tail(1e11) = {pi['tails'][-1]:.3e}, RH ratio tail X^(2alpha-3/2)(2alpha-3/2)/sum|c|^2 = {grh:.3f}")
        ok &= spread <= 1e-12 and abs(m / xs[1] - 1) <= 1e-9 and cons <= 1e-12
        ok &= bool(np.all(pi["seg"] > 0)) and segc <= 1e-8 and 0.5 <= grh <= 2
    rows = []
    for c in LINE_CS:
        x = Cb.line_norm_x(c, ser, ze, 30.0)
        m = Cb.line_norm_mellin(None, c)
        rows.append((c, m, abs(m / x - 1)))
        ok &= math.isfinite(m) and abs(m / x - 1) <= 1e-9
    lines.append("line integrals, c in (0, 1/4): " + ", ".join(f"c = {c}: {m:.10f} ({d:.0e})" for c, m, d in rows))
    hN = [h * Z.norm_near_quarter(h, ser, ze) for h in GROWTH_HS]
    err = [abs(v / Bc - 1) for v in hN]
    rat = [err[i] / err[i + 1] for i in range(len(err) - 1)]
    lim = Z.growth_limit(GROWTH_HS, hN, Bc)
    Nbg = Z.norm_near_quarter(1e-6, ser, ze)
    lines.append(f"growth as alpha -> 3/4+: B = (1/2) sum |c_rho|^2 = {Bc:.6e}; N(alpha = 3/4 + h) at h = " +
                 ", ".join(f"{h:.0e}: {v / h:.6g}" for h, v in zip(GROWTH_HS, hN)))
    lines.append("   hN/B at h = " + ", ".join(f"{h:.0e}: {v / Bc:.6g}" for h, v in zip(GROWTH_HS, hN)) +
                 f"; error ratios per decade (last three) {', '.join(f'{x:.3f}' for x in rat[-3:])}; extrapolated hN(0)/B - 1 = "
                 f"{lim / Bc - 1:.1e}; background N_bg ~ {Nbg - Bc / 1e-6:.6f}, onset h0 = B/N_bg = {Bc / (Nbg - Bc / 1e-6):.2e}")
    ok &= err[-1] <= 1e-2 and all(9 <= x <= 11 for x in rat[-3:]) and abs(lim / Bc - 1) <= 1e-6
    for h in ((1e-2,) if quick else (1e-2, 1e-9)):
        dps = 20 + max(0, int(round(-math.log10(h))) - 4)
        with mp.workdps(40):
            zz = [mp.zetazero(k).imag for k in range(1, 9)]
            zt = [-z / 2 for z in zz] + [z / 2 for z in zz]
        with mp.workdps(dps):
            c = mp.mpf(1) / 4 - mp.mpf(h)
        m = Cb.line_norm_mellin(None, c, t_max=24.0, zeros_t=zt, h_hint=h, dps=dps)
        x = Z.norm_near_quarter(h, ser, ze)
        lines.append(f"   line integral at h = {h:.0e}: {m:.12g} vs x side {x:.12g} (rel. {abs(m / x - 1):.1e})")
        ok &= abs(m / x - 1) <= 1e-9
    lines.append("The norm is finite on (3/4, 1) and equals the Plancherel line integral; it stays ~1.25 until h ~ B/N_bg ~ 2e-10")
    lines.append("and then grows like B/(alpha - 3/4) (diagonal of the zero terms). On-line zeros used, so finite by construction:")
    lines.append("this tests the identities and the size of the blow-up, not RH.")
    return Check("norms", ok, lines)


# ------------------------------------------------------------------ S5. threshold on a planted zero
def check_planted(quick: bool) -> Check:
    ze, _, ser = _setup()
    beta = Z.BETA
    astar = (1 + beta) / 2
    F = Z.planted_md(beta)
    c = Z.planted_coeff(beta)
    c2 = c * c
    cr = Z.planted_residue(beta)
    lines, ok = [], True
    N = 10 ** 6 if quick else 10 ** 7
    ds = Z.PlantedSum(N, beta)
    diff = max(abs(F(x)[0] - ds(x)[0]) + ds(x)[1] for x in (1e3, 1e6, 1e9))
    lines.append(f"D(w) = zeta(w)(1 - 2^(beta - w)), beta = {beta}: M_D = sum r^k M_zeta(x/4^k) vs direct Dirichlet sum (N = {N:.0e}) "
                 f"at x = 1e3, 1e6, 1e9: max |diff| + budget {diff:.1e}")
    lines.append(f"c = Gamma(p)/(2 log 2 zeta(beta)) = {c:.12f}; -lim (s - p) Gamma(s)/D(1-2s) = {cr:.12f} (rel. {abs(cr / c - 1):.1e})")
    ok &= diff <= 1e-9 and abs(cr / c - 1) <= 1e-9
    pm = V.period_mean(F, astar, 1e8)
    Nt = V.norm_grid(F, astar, [1e6, 1e8])
    g = (Nt[1] - Nt[0]) / (c2 * math.log(100))
    lines.append(f"alpha* = (1 + beta)/2 = {astar}: mean of dN/dlog X over [1e8, 4e8) / c^2 - 1 = {pm / c2 - 1:+.1e}; "
                 f"(N(1e8) - N(1e6))/(c^2 log 100) = {g:.6f}: logarithmic divergence")
    ok &= abs(pm / c2 - 1) <= 1e-4 and abs(g - 1) <= 1e-3
    a = 0.95
    Xs = np.logspace(5, 8, 13)
    N1 = V.norm_grid(F, a, Xs)
    v = N1 + c2 * Xs ** (1 + beta - 2 * a) / (2 * a - 1 - beta)
    spread = float(v.max() / v.min() - 1)
    lines.append(f"alpha = 0.95: N(X) + c^2 X^(-0.1)/0.1 over [1e5, 1e8]: {v.min():.6f} ... {v.max():.6f} (spread {spread:.1e}): converges")
    ok &= spread <= 1e-4
    a = 0.85
    sl = V.log_slope(F, a, 1e6, 1e11)
    lines.append(f"alpha = 0.85: log-slope of dN/dlog X on [1e6, 1e11] = {sl:.6f} (1 + beta - 2alpha = 0.1): N ~ X^0.1, diverges")
    ok &= abs(sl - 0.1) <= 1e-3
    zrows = []
    for al in (0.85, 0.9):
        x = Cb.line_norm_x(1 - al, ser, ze, 30.0)
        m = Cb.line_norm_mellin(None, 1 - al)
        zrows.append(f"alpha = {al}: {x:.10f} (line integral rel. {abs(m / x - 1):.0e})")
        ok &= math.isfinite(x) and abs(m / x - 1) <= 1e-9
    lines.append("zeta itself (no planted zero), finite: " + "; ".join(zrows))
    lines.append("Threshold: a finite norm at alpha excludes zeros with Re w > 2alpha - 1. N_D is finite at 0.95 (excludes Re w > 0.9;")
    lines.append("beta = 0.8 is allowed) and infinite for alpha <= 0.9 = (1 + beta)/2, exactly where the planted zero is not excluded.")
    return Check("planted", ok, lines)


# ------------------------------------------------------------------ 6. verdict
def check_verdict(quick: bool) -> Check:
    lines = ["statement (Step 2 U4, zeta)                              | status   | where checked",
             "H_zeta(s) = Gamma(s)/zeta(1-2s) = -2Gamma(s+1)/Z1(1-2s), H(0) = -2 | proved | analytic",
             "int_0^oo M_zeta x^(s-1) dx = H_zeta(s), -1 < Re s < 0      | proved   | mellin",
             "the same on 0 <= Re s < 1/4 (int M dx/x = -2)            | RH       | mellin (zeros on the line)",
             "x^(1/4)|M_zeta| bounded, sup x^(1/4)|M - trivial| <= A     | RH+simple+conv | rh-signature",
             "N(alpha) < oo, = (1/2pi) int |H(c+it)|^2, alpha in (3/4,1) | RH <=>   | norms (Lean: Hardy-Littlewood L^2)",
             "(alpha - 3/4) N(alpha) -> B = (1/8) sum |Gamma/zeta'|^2   | RH+simple+conv | norms",
             "finite N at alpha excludes Re w > 2alpha - 1; planted beta: N = oo iff alpha <= (1+beta)/2 | threshold | planted",
             "conv: absolute convergence of the zero sum; RH alone gives only M_zeta = O(x^(-1/4+eps)).",
             "Numerical evidence for the statements, not proof."]
    return Check("verdict", True, lines)


ALL = [check_analytic, check_mellin, check_rh_signature, check_norms, check_planted, check_verdict]


def run(quick: bool = False, only=None, out: str | None = None):
    t0 = time.time()
    buf = []

    def emit(s=""):
        print(s, flush=True)
        buf.append(s)

    emit("== riemann-lab: Step 2 U4, the zeta case (criteria in docs/zeta_done_criteria.md) ==")
    emit("   (numerical evidence, not proof; 'CONSISTENT' = every criterion met)\n")
    res = []
    for f in ALL:
        name = f.__name__.replace("check_", "").replace("_", "-")
        if only and name not in only and f.__name__.replace("check_", "") not in only:
            continue
        c = _timed(lambda: f(quick))
        emit(str(c) + "\n")
        res.append(c)
    emit(f"{sum(c.ok for c in res)}/{len(res)} checks consistent; done in {time.time() - t0:.1f}s")
    if out is None and not quick and not only:
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results", "zeta_u4_report.txt")
    if out:
        os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
        with open(out, "w") as fh:
            fh.write("\n".join(buf) + "\n")
    return res
