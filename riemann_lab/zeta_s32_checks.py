"""Step 3 S3.2: checks for the zeta parity results, with done criteria in docs/zeta_s32_done_criteria.md.
Run with `python -m riemann_lab zeta-s32 [--quick] [--only ...]`; the full run writes results/zeta_s32_report.txt.

The polynomial bound for 1/Z1 on 1 <= Re w <= 3 (A1), the endpoint Plancherel identity
int_0^oo |M_zeta|^2 dx/x = C_zeta(1) = (1/2pi) int |H_zeta(iy)|^2 dy and Mellin inversion on Re s = 0 (A2), the Majorana
tower for zeta: Parseval at alpha = 1 and bounded partial sums for alpha in (3/4, 1) (A3), the classical zero-free
region with |1/zeta| << log t (A4), and the decay |M_zeta(x)| <= C exp(-c' sqrt(log x)) with the truncated-norm bound
(A5), the explicit inputs and constants of the effective zero-free region (A6), and the explicit Gamma / Z1 / strip
inputs with the explicit H_zeta bound and M_zeta decay (A7). Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import os
import time

import mpmath as mp
import numpy as np

from . import combined as Cb, endpoint as E, hlr, lean_bridge as LB, majorana_counterterm as K, uncond as U
from . import zeta_s32 as S, zeta_u4 as Z, zfr as F
from .endpoint_checks import _pool
from .extended import Check, _timed

RES = (1.0, 1.05, 1.5, 2.0, 3.0)
INV_XS = (0.5, 2.0, 10.0, 50.0)
TOWER_ALPHAS = (0.8, 0.9, 0.95)
NS = (50, 200, 800, 2000)
C_REGION = 0.05
C1S = (0.025, 0.05)
CPS = (0.5, 1.0, 2.0)
NORM_ALPHAS = (0.6, 0.8, 0.95)
DECAY_XS = (2.0, 10.0, 100.0, 1e3, 1e5, 1e7, 1e9, 1e11)

_cache: dict = {}


def _setup():
    if "ze" not in _cache:
        _cache.update(ze=Z.expansion(80.0), ser=hlr.Series(None, 0, xmax=100.0), ser30=hlr.Series(None, 0, xmax=30.0))
    return _cache["ze"], _cache["ser"], _cache["ser30"]


def _C1() -> float:
    """C_zeta(1) by tanh-sinh + mp.zeta (the reference value for A2 and A3)."""
    if "C1" not in _cache:
        _cache["C1"] = S.C1_mp()
    return _cache["C1"]


# ------------------------------------------------------------------ A1. 1/Z1 on 1 <= Re w <= 3
def check_inv_zeta1(quick: bool) -> Check:
    T = 200.0 if quick else 1000.0
    pts = np.array([1 + 0.5j, 1 + 7j, 1 - 63j, 1.05 + 150j, 2 - 199j, 3 + 5j])
    with mp.workdps(25):
        ref = np.array([complex((mp.mpc(w) - 1) * mp.zeta(mp.mpc(w))) for w in pts])
        near = np.array([1 + 0.2j, 1.1 + 0j, 1 - 0.15j, 1.2 + 0.1j])
        ref_near = np.array([complex(Z.Z1_stieltjes(mp.mpc(w))) for w in near])
    e_vec = float(np.max(np.abs(S.zeta1_vec(pts) / ref - 1)))
    e_near = float(np.max(np.abs(S.zeta1_vec(near) / ref_near - 1)))
    circ = 1 + 0.24 * np.exp(2j * math.pi * np.arange(16) / 16)
    seam = float(np.max(np.abs(S.zeta1_vec(circ, near=0.3) / S.zeta1_vec(circ, near=0.01) - 1)))
    lines = [f"vectorised Z1 = (w - 1) zeta(w) vs mpmath at 6 points of 1 <= Re w <= 3: {e_vec:.1e}; Stieltjes branch "
             f"(|w - 1| < 1/4) vs zeta_u4.Z1_stieltjes: {e_near:.1e}; both branches on |w - 1| = 0.24: {seam:.1e}"]
    ok = e_vec <= 1e-12 and e_near <= 1e-12 and seam <= 1e-12
    sc = S.inv_zeta1_scan(RES, T)
    t = sc["t"]
    edges = (0.0, 10.0, 100.0, T)
    for re in RES:
        v = sc[re]
        win = S.window_max(t, v, edges)
        k = S.poly_exponent(t, v)
        lg = float(np.max(v * (np.abs(t) + 1) / np.log(np.abs(t) + 3)))
        lines.append(f"Re w = {re:<4}: max |1/Z1| over |t| <= 10, [10, 100], [100, {T:.0f}]: " +
                     ", ".join(f"{w:.4f}" for w in win) + f"; growth exponent K (dyadic windows) {k:+.3f}; "
                     f"max (|t| + 1)|1/Z1|/log(|t| + 3) = {lg:.4f}")
        ok &= max(win) <= 1.0 + 1e-12 and win[-1] < win[0] and k <= 0 and lg <= 2
    lines.append("|1/Z1(w)| <= 1 on the strip, attained at w = 1 (Z1(1) = 1): the Lean bound C(|Im w| + 2)^K holds with")
    lines.append("C = 1, K = 0 on this range. 1/Z1 = 1/((w - 1) zeta(w)) even decays like log(|t|)/|t| (classical O(log t)")
    lines.append("for 1/zeta on Re w = 1); the proof only needs some polynomial, since Gamma decays like e^(-pi|t|/2).")
    return Check("inv-zeta1", ok, lines)


# ------------------------------------------------------------------ A2. the endpoint
def _xside_job(which):
    ze = Z.expansion(80.0)
    if which == "A":
        return which, S.x_side(ze)
    if which == "A2":
        return which, S.x_side(ze, h=0.2)
    return which, S.x_side_mobius(ze)


def check_endpoint(quick: bool) -> Check:
    _, ser, _ = _setup()
    C1 = _C1()
    gl, gl2 = S.C1_vec(), S.C1_vec(40.0, 0.5)
    cut = S.C1_cut(30.0) / C1
    h0, h0v = S.H_series_at_zero()
    e_mp, e_gl = abs(gl / C1 - 1), abs(gl / gl2 - 1)
    sym = max(abs(abs(complex(S.H_mp(complex(0, y)))) / abs(complex(S.H_mp(complex(0, -y)))) - 1) for y in (0.5, 3.0, 10.0))
    lines = [f"C_zeta(1) = (1/2pi) int |H_zeta(iy)|^2 dy = {C1:.13f} (tanh-sinh, mp.zeta); Gauss-Legendre + vectorised Z1 "
             f"{gl:.13f} (rel {e_mp:.1e}); width 1/|y|<=30 vs 0.5/|y|<=40 {e_gl:.1e}; cut at |y| = 30 {cut:.1e}",
             f"H_zeta(0) = {h0.real:+.12f} (Stieltjes form), vectorised H at 0: {h0v.real:+.12f}; |H(iy)|/|H(-iy)| - 1 {sym:.1e}"]
    ok = e_mp <= 1e-12 and e_gl <= 1e-12 and cut <= 1e-30 and h0 == -2 and abs(h0v + 2) <= 1e-14 and sym <= 1e-12
    line = S.LineH()
    rows, e_inv, e_lean = [], 0.0, 0.0
    for x in INV_XS:
        m = complex(ser(x)).real
        inv = line.inverse(x)
        lean = LB.Mt_direct(None, x).real
        e_inv = max(e_inv, abs(inv - m))
        e_lean = max(e_lean, abs(lean - m))
        rows.append(f"x = {x:g}: {m:+.15f}")
    lines.append("Mellin inversion on Re s = 0, (1/2pi) int H(iy) x^(-iy) dy vs the power series: max |diff| "
                 f"{e_inv:.1e}; Lean Mzeta = sum mu(n)/n (e^(-x/n^2) - 1) (n <= 2e5) vs series {e_lean:.1e}; " + ", ".join(rows))
    ok &= e_inv <= 1e-13 and e_lean <= 1e-10
    res = dict(_pool(_xside_job, ["A", "A2", "B"]))
    A, A2, B = res["A"], res["A2"], res["B"]
    eA, eB, eAB, eh = (abs(A["total"] / C1 - 1), abs(B["total"] / C1 - 1), abs(A["total"] / B["total"] - 1),
                       abs(A["total"] / A2["total"] - 1))
    with mp.workdps(30):
        b1 = float(-1 / mp.zeta(3))
    small = abs(complex(ser(1e-6)).real / 1e-6 - b1) / abs(b1)
    lines.append(f"x side: A (series on [1e-8, 50] + zero tail {A['tail']:.4e}) = {A['total']:.13f}, rel to C(1) {eA:.1e}; "
                 f"B (Moebius N = 1e5 on [1e-6, 1e4] + zero tail {B['tail']:.4e}) = {B['total']:.13f}, rel {eB:.1e}; "
                 f"A vs B {eAB:.1e}; h = 0.1 vs 0.2 {eh:.1e}")
    lines.append(f"M_zeta(0+) = 0 and M_zeta'(0) = -1/zeta(3) = {b1:.12f}: |M(1e-6)/1e-6 - M'(0)|/|M'(0)| {small:.1e}")
    ok &= eA <= 1e-12 and eB <= 1e-12 and eAB <= 1e-12 and eh <= 1e-12 and small <= 1e-5
    lines.append("int_0^oo |M_zeta|^2 dx/x = C_zeta(1) from the x side two ways: the endpoint Plancherel identity for zeta")
    lines.append("holds to the precision of the quadratures. It reads zeta only on Re w = 1 (no zeros): no RH.")
    return Check("endpoint", ok, lines)


# ------------------------------------------------------------------ A3. the tower
def _tower_job(args):
    alpha, nmax, K1, K2, N1, N2 = args
    S1 = np.cumsum(np.abs(K.tower_coeffs_f(None, alpha, nmax, K1, N1)) ** 2)
    SK = np.cumsum(np.abs(K.tower_coeffs_f(None, alpha, nmax, K2, N1)) ** 2)
    SN = np.cumsum(np.abs(K.tower_coeffs_f(None, alpha, nmax, K1, N2)) ** 2) if N2 else S1
    return alpha, (S1, float(np.max(np.abs(SK - S1))), float(np.max(np.abs(SN - S1))))


def check_tower(quick: bool) -> Check:
    ze, _, ser30 = _setup()
    C1 = _C1()
    nmax, K1, K2, N2 = (2048, 2 ** 15, 2 ** 16, 6000) if quick else (4096, 2 ** 16, 2 ** 17, 10000)
    jobs = [(1.0, nmax, K1, K2, 3000, N2)] + [(a, nmax, K1, K2, 3000, 0) for a in TOWER_ALPHAS]
    res = dict(_pool(_tower_job, jobs))
    ns = list(NS) + ([] if quick else [4000])
    i200, i2000 = ns.index(200), ns.index(2000)
    lines, ok = [], True
    S1, eK, eN = res[1.0]
    gap_all = C1 - S1
    gap = np.array([gap_all[n - 1] for n in ns])
    law = E.gap_law(ze, ns)
    ratio = gap / law
    nfit = np.unique(np.round(np.logspace(math.log10(200), math.log10(2000), 11)).astype(int))
    sl = E.loglog_fit(nfit, [gap_all[n - 1] for n in nfit])
    sl_law = E.loglog_fit(nfit, E.gap_law(ze, nfit))
    mono = bool(np.all(np.diff(S1) >= 0))
    lines.append(f"alpha = 1: FFT 2^{int(math.log2(K1))} vs 2^{int(math.log2(K2))} {eK:.1e}, Holo N = 3000 vs {N2} {eN:.1e}; "
                 f"S_n nondecreasing: {mono}; min_(n<={nmax}) C(1) - S_n = {gap_all.min():.3e} > 0")
    lines.append("   S_n at n = " + ", ".join(f"{n}: {S1[n - 1]:.13f}" for n in ns) + f" (C(1) = {C1:.13f})")
    lines.append("   gap C(1) - S_n: " + ", ".join(f"{g:.4e}" for g in gap) + "; gap/tail(2n): " +
                 ", ".join(f"{r:.5f}" for r in ratio) + f"; log-log slope on [200, 2000] {sl:+.4f} (tail(2n) {sl_law:+.4f})")
    ok &= eK <= 1e-12 and eN <= 1e-12 and mono and gap_all.min() > 0
    ok &= bool(np.all(np.diff(gap) < 0)) and bool(np.all(np.abs(ratio[i200:i2000 + 1] - 1) <= 1e-2))
    ok &= abs(sl - sl_law) <= 0.05 and sl <= -2.5
    s2, c2 = Cb._terms(ze, 100.0, tol=1e-24)
    for a in TOWER_ALPHAS:
        Sa, eKa, _ = res[a]
        Na = Cb.line_norm_x(1 - a, ser30, ze, 30.0)
        g = np.array([Na - Sa[n - 1] for n in ns])
        lw = np.array([U.closed_tail(s2, c2, a, 2 * n) for n in ns])
        r = g / lw
        mono_a = bool(np.all(np.diff(Sa) >= 0))
        below = float((Na - Sa).min())
        lines.append(f"alpha = {a}: N(alpha) = int |M|^2 x^(1-2alpha) = {Na:.12f}; S_n at n = " +
                     ", ".join(f"{n}: {Sa[n - 1]:.12f}" for n in ns) + f"; FFT {eKa:.1e}; nondecreasing {mono_a}; "
                     f"min N - S_n {below:.2e}; gap/tail(2n) " + ", ".join(f"{v:.4f}" for v in r))
        ok &= eKa <= 1e-12 and mono_a and below > 0 and bool(np.all(np.abs(r[i200:i2000 + 1] - 1) <= 0.05))
        ok &= g[i2000] <= g[0] / 1000
    lines.append("Parseval at alpha = 1: S_n increases to C_zeta(1) from below; the gap is the x-side tail beyond 2n, here")
    lines.append("~n^(-3) from the trivial x^(-3/2) term (the zero part, 4B(2n)^(-1/2), is below 1e-10). For alpha in (3/4, 1)")
    lines.append("the tower sums are bounded by the finite norm N(alpha) and converge to it (bounded <=> finite norm; with")
    lines.append("on-line zeros below 80 used for the reference tail, so this tests the identities, not RH).")
    return Check("tower", ok, lines)


# ------------------------------------------------------------------ A4. the zero-free region
def check_region(quick: bool) -> Check:
    T = 100.0
    step = 0.02 if quick else 0.005
    lines, ok = [], True
    pts = [p for p in (1.0, -1.0, 7.0, -7.0, 14.13, 63.0, -63.0, 99.0)]
    with mp.workdps(25):
        ref = np.array([complex(mp.zeta(mp.mpc(F.re_curve(p, C_REGION), p))) for p in pts])
    eZ = float(np.max(np.abs(S.zeta_vec(F.re_curve(pts, C_REGION) + 1j * np.array(pts)) / ref - 1)))
    lines.append(f"c = {C_REGION}, 1 <= |t| <= {T:.0f} (step {step}): vectorised zeta vs mp.zeta on the boundary curve {eZ:.1e}")
    ok &= eZ <= 1e-12
    for name, mn, win in S.region_scan(C_REGION, T, step):
        lines.append(f"   {name:<12} min |zeta| = {mn:.4f}; max |1/zeta|/log(|t| + 3) over [1, 10], [10, 100]: " +
                     ", ".join(f"{w:.4f}" for w in win))
        ok &= mn >= 0.2 and max(win) <= 1.5
    bm, bre, bt = S.box_min(C_REGION, T, 12 if quick else 24, step)
    lines.append(f"   2-D grid of the region (boundary to Re w = 3): min |zeta| = {bm:.4f} at w = {bre:.4f}{bt:+.3f}i")
    ok &= bm >= 0.2
    n0, marg = S.zero_margins(C_REGION, T)
    lines.append(f"   the {n0} zeros 1/2 + i gamma with gamma <= {T:.0f}: smallest margin (1 - c/log(gamma + 3)) - 1/2 = {marg:.4f} > 0")
    ok &= n0 == 29 and marg > 0
    lines.append("zeta has no zero in R(c) on this range and |1/zeta| <= 1.2 log(|t| + 3) (rising from 0.92 to 1.11 between the windows): the")
    lines.append("shape of zeroFreeRegion_zeta (a finite scan, not a proof of the region; any c <= 1/8 works here, the")
    lines.append("zeros found are on Re w = 1/2).")
    return Check("region", ok, lines)


# ------------------------------------------------------------------ A5. decay and the truncated norm
def check_decay(quick: bool) -> Check:
    ze, ser, ser30 = _setup()
    lines, ok = [], True
    Ts = [F.T_of(x) for x in DECAY_XS]
    line = S.LineH(Ts)
    for c1 in C1S:
        Kc = S.lean_K(c1)
        e_sig, worst, ratio_max, cneed = 0.0, 0.0, 0.0, 0.0
        for x in DECAY_XS:
            d = S.contour(line, x, c1)
            m = S.M_reference(ze, ser, x)
            e_sig = max(e_sig, abs(d["signed"] - m))
            maj = Kc * x ** (-d["sigma"]) + 5 * Kc * math.exp(-d["T"] / 2)
            worst = max(worst, abs(m) / d["B"], d["B"] / maj)
            ratio_max = max(ratio_max, d["B"] / max(abs(m), 1e-300))
            cneed = max(cneed, F.c_needed(d["T"], c1))
        lines.append(f"c1 = {c1}: K = max |H_zeta| e^|Im s| on the thin region = {Kc:.4f}; shifted contour vs M_zeta at "
                     f"{len(DECAY_XS)} x in [2, 1e11]: max |diff| {e_sig:.1e}; max of |M|/B and B/(K x^-sigma + 5K e^-T/2): "
                     f"{worst:.4f} (<= 1); B/|M| up to {ratio_max:.1e}; right edge needs c >= {cneed:.4f}")
        ok &= e_sig <= 1e-13 and worst <= 1 and cneed <= 0.15
    N = 10 ** 6 if quick else 10 ** 7
    xmax = 9 if quick else 11
    mob = hlr.MobiusSum(N, None)
    e_mob = 0.0
    for x in np.logspace(2, xmax, 8):
        v, b = mob(float(x))
        e_mob = max(e_mob, abs(v - ze(float(x))[0]) + b)
    lines.append(f"Moebius sum (N = {N:.0e}, no zeros) vs zero expansion at 8 points of [1e2, 1e{xmax}], incl. budget: {e_mob:.1e}")
    ok &= e_mob <= 1e-12
    prof = F.decade_profile(ze, 0, 11)
    for cp in CPS:
        wm = F.weighted_max(prof, lambda u: np.exp(cp * np.sqrt(u)))
        lines.append(f"   c' = {cp}: decade max of |M| exp(c' sqrt(log x)), x in [1, 1e11): " + " ".join(f"{v:.3e}" for v in wm))
        ok &= float(wm[-1]) < float(wm.max()) and float(wm.max()) <= 10
    cs, rs = F.fit_sqrtlog(prof[3:])
    p, rp = F.fit_power(prof[3:])
    lines.append(f"   decade maxima on [1e3, 1e11): sqrt-log fit c' = {cs:.3f} (RMS {rs:.3f}), power fit p = {p:+.3f} (RMS {rp:.3f})")
    Xs = np.logspace(1.5, 11, 20)
    for a in NORM_ALPHAS:
        IX = S.truncated_norms(a, ser30, ze, Xs)
        mono = bool(np.all(np.diff(IX) >= 0))
        rr = [float(np.max(IX / F.bound_shape(Xs, a, cp))) for cp in CPS]
        lines.append(f"   alpha = {a}: N_alpha(X), X = 10^1.5 ... 10^11: {IX[0]:.6f} ... {IX[-1]:.10f} (nondecreasing {mono}); "
                     "max N_alpha(X)/(1 + X^(2-2alpha) e^(-c' sqrt(log X))) for c' = " + ", ".join(f"{cp}: {v:.4f}" for cp, v in zip(CPS, rr)))
        ok &= mono and max(rr) <= 2
    lines.append("|M_zeta(x)| stays below the Lean majorant K x^(-sigma) + 5K e^(-T/2) (T = sqrt(log x), sigma = c1/log(T + 3))")
    lines.append("and |M| exp(c' sqrt(log x)) is bounded for c' <= 2: the shape of norm_Mzeta_le_zfr. The bound is far from")
    lines.append("sharp: the data decay like x^(-1/4) (RH), which no finite range can tell from exp(-c' sqrt(log x)).")
    return Check("decay", ok, lines)


# ------------------------------------------------------------------ A6. the effective constants
def check_effective(quick: bool) -> Check:
    lines, ok = [], True
    cm, c_src = S.lean_constant("cZetaZFR")
    Ci, Ci_src = S.lean_constant("CZetaInv")
    c, lgCi = float(cm), float(mp.log10(Ci))
    lines.append(f"constants read from the Lean files: cZetaZFR = {c_src} = {c:.3e}, CZetaInv = {Ci_src} = "
                 f"{mp.nstr(Ci, 4)} (log10 = {lgCi:.6g})")
    ok &= 0 < c <= 0.125 and Ci > 0
    # (a) sum Lambda(n) n^(-sigma) <= 1/(sigma - 1) + 1 on (1, 3]
    sig = 1 + np.logspace(-6, math.log10(2), 25 if quick else 80)
    gap = S.vm_gap(sig)
    egam = abs(gap[0] + float(mp.euler))
    with mp.workdps(30):
        ref = {s0: float(-mp.zeta(s0, derivative=1) / mp.zeta(s0)) for s0 in (2, 3)}
    e_dir = max(abs(S.vm_sum_direct(float(s0), 10 ** 5 if quick else 10 ** 6) / ref[s0] - 1) for s0 in (2, 3))
    inc = bool(np.all(np.diff(gap) > 0))
    lines.append(f"(a) -zeta'/zeta(sigma) - 1/(sigma - 1) on sigma in (1, 3] ({len(sig)} points): range "
                 f"[{gap.min():+.6f}, {gap.max():+.6f}] (-> -gamma = {-float(mp.euler):+.6f} as sigma -> 1+, |diff| at "
                 f"1 + 1e-6 {egam:.1e}; increasing {inc}); the Lean bound is <= +1. Direct sieve sum vs mpmath at sigma = 2, 3: {e_dir:.1e}")
    ok &= gap.max() <= 1 and egam <= 1e-5 and inc and e_dir <= 1e-5
    # (b) |zeta(s)| <= 11 (|Im s| + 3) on 1/4 <= Re s <= 4, |Im s| >= 1/4
    T = 300.0 if quick else 1000.0
    step = 0.05 if quick else 0.02
    rmax, rre, rt = S.strip_ratio(T, step, None if not quick else np.linspace(0.25, 4.0, 16))
    with mp.workdps(25):
        e_b = abs(abs(complex(mp.zeta(mp.mpc(rre, rt)))) / (rt + 3) / rmax - 1)
    lines.append(f"(b) max |zeta(s)|/(|Im s| + 3) on 1/4 <= Re s <= 4, 1/4 <= |Im s| <= {T:.0f} (step {step}): {rmax:.4f} at "
                 f"s = {rre:.3f} + {rt:.2f}i (mp.zeta there: rel {e_b:.1e}); the Lean constant is 11 ({11 / rmax:.1f} x the max)")
    ok &= rmax <= 11 and e_b <= 1e-12
    # (c) Z1(w) != 0 on 9/10 <= Re w (<= 3 scanned), |Im w| <= 1/2
    zmin, wmin = S.low_strip_min(*((106, 51) if quick else (421, 201)))
    with mp.workdps(25):
        e_c = abs(abs(complex(Z.Z1_stieltjes(mp.mpc(wmin)))) / zmin - 1)
    lines.append(f"(c) min |Z1(w)| on the grid of 9/10 <= Re w <= 3, |Im w| <= 1/2: {zmin:.6f} at w = {wmin.real:.3f}"
                 f"{wmin.imag:+.3f}i (Stieltjes series in mpmath: rel {e_c:.1e}) > 0; for Re w > 3, |Z1| >= "
                 f"|w - 1|(2 - zeta(3)) > 0: zeta != 0 on the half-strip except at the pole w = 1")
    ok &= zmin > 0.5 and e_c <= 1e-12
    # (d) the zeros up to height 1000 vs the explicit region
    rep, g = S.zeros_upto(1000.0)
    marg = S.explicit_margin(c, g)
    lines.append(f"(d) zeros 0 < gamma <= 1000: {rep.sign_changes} sign changes of Z = N(1000) - N(10) = {rep.expected} "
                 f"(all on Re = 1/2); smallest margin (1 - cZetaZFR/log(gamma + 3)) - 1/2 = {marg:.6f} > 0")
    ok &= rep.all_on_line and rep.expected == 649 and marg > 0
    # (e) the distance to the truth
    Tr = 200.0 if quick else 1000.0
    reg = S.region_scan(c / 4, Tr, 0.05 if quick else 0.02, thetas=(1.0,), extra=(), edges=(1.0, 10.0, Tr))
    inv_true = max(reg[0][2])
    lines.append(f"(e) |1/zeta(w)|/log(|Im w| + 3) on the boundary Re w = 1 - (cZetaZFR/4)/log(|Im w| + 3), 1 <= |Im w| <= "
                 f"{Tr:.0f}: max {inv_true:.4f} (min |zeta| {reg[0][1]:.4f}); CZetaInv/that = 10^{lgCi - math.log10(inv_true):.6g}")
    ok &= inv_true <= Ci
    for name, R in S.LITERATURE_R:
        lines.append(f"    {name}: no zeros for sigma >= 1 - 1/({R} log|t|), |t| >= 2, i.e. c = 1/{R} = {1 / R:.5f}; "
                     f"(1/R)/cZetaZFR = {1 / (R * c):.2e}")
    lines.append("    (for |t| >= 2, 1/(R log|t|) >= 1/(R log(|t| + 3)), so each implies the Lean form with c = 1/R; literature")
    lines.append("    values are context only. RH is verified to height 3e12 (Platt-Trudgian 2021), so below that height the region")
    lines.append("    holds for every c < (1/2) log(14.13 + 3) = 1.42; the small Lean c comes from the explicit Landau / 3-4-1 inputs.)")
    lines.append("The explicit inputs hold with large margins: sum Lambda(n) n^(-sigma) - 1/(sigma - 1) stays in [-gamma, -0.335],")
    lines.append("|zeta|/(|t| + 3) <= ~1.24 (vs 11), |Z1| >= ~0.94 on the low strip. A finite scan, not a proof.")
    return Check("effective", ok, lines)


# ------------------------------------------------------------------ A7. more explicit inputs, H_zeta and M_zeta decay
def check_effective2(quick: bool) -> Check:
    lines, ok = [], True
    c = float(S.lean_constant("cZetaZFR")[0])
    KH, KH_src = S.lean_constant("KHzeta")
    CM, CM_src = S.lean_constant("CMzeta")
    cMm, cM_src = S.lean_constant("cMzeta")
    cM, lgKH, lgCM = float(cMm), float(mp.log10(KH)), float(mp.log10(CM))
    lines.append(f"constants read from the Lean files: KHzeta = {KH_src} (log10 = {lgKH:.6g}), CMzeta = {CM_src} "
                 f"(log10 = {lgCM:.6g}), cMzeta = {cM_src} = {cM:.3e}")
    ok &= KH > 0 and CM > 0 and cM > 0
    # (a) |Gamma(z)| <= 100 (1 + |y|)^2 e^(-pi|y|/2) on -1/4 <= Re z <= 7/4, |z| >= 1/4
    ym = 40.0 if quick else 100.0
    gr, gz = S.gamma_ratio_max(41 if quick else 161, ym, 0.02 if quick else 0.005)
    with mp.workdps(25):
        e_a = abs(abs(complex(mp.gamma(mp.mpc(gz)))) * (1 + abs(gz.imag)) ** -2 * math.exp(math.pi * abs(gz.imag) / 2) / gr - 1)
    lines.append(f"(a) max |Gamma(z)|/((1 + |y|)^2 e^(-pi|y|/2)) on -1/4 <= Re z <= 7/4, |Im z| <= {ym:.0f}, |z| >= 1/4 (and the "
                 f"arc |z| = 1/4): {gr:.6f} at z = {gz.real:.3f}{gz.imag:+.3f}i (|Gamma(-1/4)| = 4.9017; mp.gamma: rel "
                 f"{e_a:.1e}); the Lean constant is A = {S.GAMMA_A:.0f} ({S.GAMMA_A / gr:.1f} x the max)")
    ok &= gr <= S.GAMMA_A and e_a <= 1e-10
    # (b) Re Z1'/Z1(sigma) >= -2/3 on [1, 3]
    sig = np.concatenate([[1.0], 1 + np.logspace(-6, math.log10(2), 25 if quick else 80)])
    ld = S.zeta1_logderiv(sig)
    with mp.workdps(30):
        e_b = abs(float(mp.diff(lambda w: (w - 1) * mp.zeta(w), 3) / (2 * mp.zeta(3))) - ld[-1])
    lines.append(f"(b) Z1'/Z1(sigma) on [1, 3] ({len(sig)} points): range [{ld.min():.6f}, {ld.max():.6f}] (gamma_0 = "
                 f"{float(mp.euler):.6f} at sigma = 1, decreasing to {ld[-1]:.6f} at 3; mp.diff at 3: |diff| {e_b:.1e}); the "
                 f"Lean bound is >= -2/3 (margin {ld.min() + 2 / 3:.4f})")
    ok &= ld.min() >= -2 / 3 and e_b <= 1e-12 and bool(np.all(np.diff(ld) < 0))
    # (c) |Z1(w)| >= 1/10 on 9/10 <= Re w <= 3, |Im w| <= 1
    zmin, wmin = S.low_strip_min(*((106, 101) if quick else (421, 401)), 3.0, 1.0)
    with mp.workdps(25):
        e_c = abs(abs(complex(Z.Z1_stieltjes(mp.mpc(wmin)))) / zmin - 1)
    lines.append(f"(c) min |Z1(w)| on the grid of 9/10 <= Re w <= 3, |Im w| <= 1: {zmin:.6f} at w = {wmin.real:.3f}"
                 f"{wmin.imag:+.3f}i (Stieltjes series: rel {e_c:.1e}); the Lean bound is 1/10 ({zmin * 10:.2f} x)")
    ok &= zmin >= 0.1 and e_c <= 1e-12
    # (d) zeta != 0 on |Im w| <= 1, Re w >= 1 - cZetaZFR/2, w != 1
    smin, sw = S.strip_zeta_min(c, *((101, 101) if quick else (401, 401)))
    lines.append(f"(d) min |zeta(w)| on the grid of 1 - cZetaZFR/2 <= Re w <= 3, |Im w| <= 1, |w - 1| >= 0.05: {smin:.6f} at "
                 f"w = {sw.real:.6f}{sw.imag:+.3f}i; near w = 1, |zeta| = |Z1|/|w - 1| >= (c)/0.05; for Re w > 3, |zeta| >= "
                 f"2 - zeta(3) > 0 (trivial: 1 - cZetaZFR/2 > 9/10, so (c) already excludes zeros)")
    ok &= smin > 0.5
    # (e) |H_zeta(s)| e^|Im s| on the thin region vs KHzeta
    Th = 200.0 if quick else 1000.0
    hm, hs = S.H_thin_max(c, Th, 0.01 if quick else 0.005)
    e_e = abs(abs(complex(S.H_mp(hs))) * math.exp(abs(hs.imag)) / hm - 1)
    lines.append(f"(e) max |H_zeta(s)| e^|Im s| on 0 <= Re s <= (cZetaZFR/16)/log(|Im s| + 3), |Im s| <= {Th:.0f}: {hm:.6f} at "
                 f"s = {hs.real:.1e}{hs.imag:+.3f}i (H_mp: rel {e_e:.1e}); log10 KHzeta = {lgKH:.6g}, i.e. a margin of "
                 f"10^{lgKH - math.log10(hm):.6g}")
    ok &= math.log10(hm) <= lgKH and e_e <= 1e-10
    # (f) |M_zeta(x)| vs CMzeta exp(-cMzeta sqrt(log x)) on [2, 1e11]
    ze, ser, _ = _setup()
    prof = F.decade_profile(ze, 0, 11)
    u = np.concatenate([p[0] for p in prof])
    a = np.concatenate([p[1] for p in prof])
    k = u >= math.log(2)
    u, a = u[k], a[k]
    lw = np.log10(a) + cM * np.sqrt(u) / math.log(10)
    i = int(a.argmax())
    e_f = max(abs(S.M_reference(ze, ser, x) - float(ze(x)[0].real)) for x in (2.0, 5.0, 20.0, 90.0))
    lines.append(f"(f) |M_zeta(x)| on x in [2, 1e11] ({len(u)} points, zero expansion; vs the power series at x = 2, 5, 20, 90: "
                 f"{e_f:.1e}): max {a[i]:.6f} at x = {math.exp(u[i]):.4f}; max log10(|M| exp(cMzeta sqrt(log x))) = "
                 f"{lw.max():.6f} vs log10 CMzeta = {lgCM:.6g}: the bound holds with a margin of 10^{lgCM - lw.max():.6g}")
    ok &= bool(lw.max() <= lgCM) and e_f <= 1e-10
    lines.append("The new explicit inputs hold with wide margins: |Gamma| / shape <= ~4.90 (vs 100), Z1'/Z1 >= ~0.335 (vs -2/3),")
    lines.append("|Z1| >= ~0.943 (vs 1/10) on the box. The H_zeta and M_zeta constants are astronomically large (they come")
    lines.append("from CZetaInv); the bounds are numerals, not sharp. A finite scan, not a proof.")
    return Check("effective2", ok, lines)


# ------------------------------------------------------------------ 7. verdict
def check_verdict(quick: bool) -> Check:
    lines = ["statement (Step 3 S3.2, zeta)                                      | status            | where checked",
             "|1/Z1(w)| <= C (|Im w| + 2)^K on 1 <= Re w <= 3                     | Lean              | inv-zeta1 (C = 1, K = 0 seen)",
             "M_zeta = inverse Mellin of H_zeta on Re s = 0                       | Lean, no RH       | endpoint",
             "int_0^oo |M_zeta|^2 dx/x = C_zeta(1) = (1/2pi) int |H_zeta(iy)|^2 dy  | Lean, no RH       | endpoint",
             "sum_m |c_m^zeta(1)|^2 = C_zeta(1) (Parseval, Majorana tower)         | Lean, no RH       | tower",
             "tower bounded at alpha <=> finite norm; RH <=> bounded on (3/4, 1)  | Lean (equivalence)| tower (bounded, -> N(alpha))",
             "zeta != 0, |1/zeta| <= C log(|t| + 3) on R(c), |t| >= 1              | Lean, no RH       | region (c = 0.05, |t| <= 100)",
             "|M_zeta(x)| <= C exp(-c' sqrt(log x)), x >= 2                       | Lean, no RH       | decay",
             "int_0^X |M_zeta|^2 x^(1-2alpha) <= C (1 + X^(2-2alpha) e^(-c' sqrt(log X))) | Lean, no RH | decay",
             "sum Lambda(n) n^(-sigma) <= 1/(sigma-1) + 1 on (1, 3]; |zeta| <= 11(|t| + 3) on the strip | Lean | effective (a), (b)",
             "Z1(w) != 0 on Re w >= 9/10, |Im w| <= 1/2 (and zeta != 0 there, w != 1) | Lean           | effective (c)",
             "explicit region: Re rho <= 1 - cZetaZFR/log(|Im rho| + 3), |Im rho| >= 1/2 | Lean, no RH  | effective (d), (e)",
             "|1/zeta(w)| <= CZetaInv log(|Im w| + 3) on the region with cZetaZFR/4  | Lean, no RH       | effective (e)",
             "|Gamma(z)| <= 100 (1 + |y|)^2 e^(-pi|y|/2) on -1/4 <= Re z <= 7/4, |z| >= 1/4 | Lean      | effective2 (a)",
             "Re Z1'/Z1 >= -2/3 on [1, 3]; |Z1| >= 1/10 on Re w in [9/10, 3], |Im w| <= 1 | Lean       | effective2 (b), (c)",
             "zeta != 0 on |Im w| <= 1, Re w >= 1 - cZetaZFR/2, w != 1             | Lean              | effective2 (d)",
             "|H_zeta(s)| <= KHzeta e^(-|Im s|) on 0 <= Re s <= (cZetaZFR/16)/log(|Im s| + 3) | Lean, no RH | effective2 (e)",
             "|M_zeta(x)| <= CMzeta exp(-cMzeta sqrt(log x)), x >= 2               | Lean, no RH       | effective2 (f)",
             "Numerical evidence for the statements, not proof."]
    return Check("verdict", True, lines)


ALL = [check_inv_zeta1, check_endpoint, check_tower, check_region, check_decay, check_effective, check_effective2, check_verdict]


def run(quick: bool = False, only=None, out: str | None = None):
    t0 = time.time()
    buf = []

    def emit(s=""):
        print(s, flush=True)
        buf.append(s)

    emit("== riemann-lab: Step 3 S3.2, zeta parity (criteria in docs/zeta_s32_done_criteria.md) ==")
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
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results", "zeta_s32_report.txt")
    if out:
        os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
        with open(out, "w") as fh:
            fh.write("\n".join(buf) + "\n")
    return res
