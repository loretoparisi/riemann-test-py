"""Step 1 converse on a planted off-line real zero: checks with done criteria fixed before they were built
(docs/converse_done_criteria.md). Run with `python -m riemann_lab converse [--quick]`.

D(w) = L(w, chi_{-4})(1 - 2^beta0 2^-w), beta0 = 0.8, has a real zero at beta0 and M_D = sum_k r^k M_chi(x/4^k),
r = 2^(beta0 - 1). The Mellin residue at p = (1 - beta0)/2 predicts M_D ~ c x^(-p), so the weighted norm
int |M_D|^2 x^(1 - 2 alpha) dx diverges exactly for alpha <= alpha* = (1 + beta0)/2 (logarithmically at alpha*).
Numerical evidence, not proof.
"""
from __future__ import annotations

import math
import time

import numpy as np

from . import converse as V, majorana_reg as R
from .extended import Check, _timed
from .hlr_checks import zero_table

B0 = V.BETA0
ASTAR = (1 + B0) / 2
SLOPE_ALPHAS = (0.75, 0.85, 0.9, 0.92, 0.95)
TOWER_ALPHAS = (0.8, 0.9, 0.95)
DH_EPS = (0.01, 0.003, 0.001)

_cache: dict = {}


def _setup():
    if "F" not in _cache:
        chi, zp, zn = zero_table(40.0, (4,))["chi4"]
        _cache.update(chi=chi, zp=zp, zn=zn, F=V.MD(chi, zp, zn), E=V.Expansion(chi, zp, zn),
                      c=V.lead_coeff(chi), C=V.C0(chi))
    return _cache


# ------------------------------------------------------------------ 1. the identity M_D = sum r^k M_chi(x/4^k)
def check_identity(quick: bool) -> Check:
    d = _setup()
    F, E, C = d["F"], d["E"], d["C"]
    lines, ok = [], True
    xs = [0.5, 5.0, 29.9, 30.1, 50.0, 500.0, 5000.0]
    worst = {}
    for N in (10 ** 5, 2 * 10 ** 5):
        ds = V.DirichletSum(N)
        worst[N] = max(abs(F(x)[0] - ds(x)) for x in xs)
    lines.append(f"composition sum_k r^k M_chi(x/4^k) vs direct Dirichlet sum sum_(m<=N) a_m/m e^(-x/m^2) + tails, "
                 f"x in {{{', '.join(f'{x:g}' for x in xs)}}}: max |diff| {worst[10**5]:.1e} (N = 1e5), "
                 f"{worst[2 * 10**5]:.1e} (N = 2e5)")
    ok &= max(worst.values()) <= 1e-11
    X = np.exp(np.linspace(math.log(30.0), math.log(1e8), 400))
    rel = float(np.max(np.abs(F(X) - E(X)) / np.abs(E(X))))
    lines.append(f"composition vs full residue expansion of Gamma(s)/D(1-2s) (planted zeros |k| <= 6, zeros of L "
                 f"|gamma| < 40 with factor 1/(1 - 2^(beta0 - rho)), trivial zeros), x in [30, 1e8]: max rel. diff {rel:.1e}")
    ok &= rel <= 1e-11
    m0 = F(np.array([1e-12]))[0]
    lines.append(f"M_D(0+) = {m0:.12f} vs 1/D(1) = 1/(L(1, chi)(1 - r)) = {C:.12f}")
    ok &= abs(m0 - C) <= 1e-10
    return Check("identity", ok, lines)


# ------------------------------------------------------------------ 2. the leading coefficient
def check_leading_coeff(quick: bool) -> Check:
    d = _setup()
    F, E, c, chi = d["F"], d["E"], d["c"], d["chi"]
    lines, ok = [], True
    cr = V.lead_coeff_residue(chi)
    lines.append(f"c = Gamma(p)/(2 log 2 L(beta0, chi)) = {c:.10f} (p = {(1 - B0) / 2:g}); -(s-p) Gamma(s)/D(1-2s) at "
                 f"s = p + 1e-12: {cr:.10f}; sign +")
    ok &= c > 0 and abs(cr - c) / c <= 1e-9 and abs(c - 9.22872) <= 5e-5
    x = 1e7
    v = F(x)[0]
    lines.append(f"M_D(1e7) = {v:.6f} vs c 1e7^(-0.1) = {c * x ** -0.1:.6f} (rel. diff {v / (c * x ** -0.1) - 1:+.1e})")
    ok &= abs(v / (c * x ** -0.1) - 1) <= 1e-3
    c1 = V.planted_coeff(chi, B0, 1)[1]
    lines.append(f"ripple from the planted zeros beta0 +- 2 pi i k/log 2: |c_1|/c = {abs(c1) / c:.2e} (period log 4 in log x)")
    X = np.exp(np.linspace(math.log(1e3), math.log(1e8), 2000))
    rest = (F(X) - E.planted_part(X) - E.trivial_part(X)) * X ** 0.25
    A = float(np.sum(np.abs(E.c[:-len(E.planted)])))
    lines.append(f"x^(1/4) |M_D - planted terms - trivial terms (x^-1, x^-2, ...)| on [1e3, 1e8]: max "
                 f"{np.max(np.abs(rest)):.3e} <= amplitude of the on-line zeros sum |c_rho/(1 - 2^(beta0-rho))| = {A:.3e}: "
                 "the rest is the on-line x^(-1/4) part")
    ok &= float(np.max(np.abs(rest))) <= A * 1.01
    return Check("leading-coeff", ok, lines)


# ------------------------------------------------------------------ 3. integrand log-slopes
def check_slopes(quick: bool) -> Check:
    F = _setup()["F"]
    lines, ok = [], True
    for a in SLOPE_ALPHAS:
        s = V.log_slope(F, a, 1e6, 1e8)
        pred = 1 + B0 - 2 * a
        lines.append(f"alpha = {a}: slope of log(dN/dlog X) on [1e6, 1e8] = {s:+.5f}, predicted 1 + beta0 - 2 alpha = "
                     f"{pred:+.5f} (diff {s - pred:+.1e})")
        ok &= abs(s - pred) <= 1e-3
    lines.append("Divergent for alpha < alpha* = 0.9, logarithmic at alpha*, convergent above.")
    return Check("slopes", ok, lines)


# ------------------------------------------------------------------ 4. logarithmic divergence at alpha*
def check_threshold(quick: bool) -> Check:
    d = _setup()
    F, c = d["F"], d["c"]
    c2 = c * c
    lines, ok = [], True
    devs = []
    for X in (1e5, 1e6, 1e7, 1e8):
        pm = V.period_mean(F, ASTAR, X)
        pt = F(X)[0] ** 2 * X ** (2 - 2 * ASTAR)
        devs.append(pm / c2 - 1)
        lines.append(f"X = {X:.0e}: dN/dlog X at alpha* = {pt:.4f} (pointwise), {pm:.5f} (mean over [X, 4X)); "
                     f"c^2 = {c2:.5f}; mean/c^2 - 1 = {pm / c2 - 1:+.1e}")
    ok &= abs(devs[-1]) <= 1e-4 and abs(devs[-1]) < abs(devs[0])
    N = V.norm_grid(F, ASTAR, [1e6, 1e8])
    g = (N[1] - N[0]) / (c2 * math.log(100))
    lines.append(f"N(1e8) - N(1e6) = {N[1] - N[0]:.4f} vs c^2 log 100 = {c2 * math.log(100):.4f} (ratio {g:.6f}): "
                 "N grows like c^2 log X, the endpoint divergence")
    ok &= abs(g - 1) <= 1e-3
    return Check("threshold", ok, lines)


# ------------------------------------------------------------------ 5. convergence above alpha*
def check_convergence(quick: bool) -> Check:
    d = _setup()
    F, c = d["F"], d["c"]
    a = 0.95
    e = 1 + B0 - 2 * a                       # -0.1
    Xs = np.logspace(5, 8, 13)
    N1 = V.norm_grid(F, a, Xs, h=0.1)
    N2 = V.norm_grid(F, a, Xs, h=0.05)
    v = N1 + c * c * Xs ** e / (-e)
    spread = float(v.max() / v.min() - 1)
    quad = float(np.max(np.abs(N2 / N1 - 1)))
    lines = [f"alpha = 0.95: N(X) + c^2 X^(-0.1)/0.1 at X = 1e5 ... 1e8 (13 points): {v.min():.6f} ... {v.max():.6f}, "
             f"relative spread {spread:.1e}",
             f"N(1e8) = {N1[-1]:.6f}, predicted limit N(oo) ~ {np.mean(v):.6f}; panels h = 0.1 vs 0.05: {quad:.1e}"]
    ok = spread <= 1e-4 and quad <= 1e-10
    return Check("convergence", ok, lines)


# ------------------------------------------------------------------ 6. the Majorana tower of f = M_D - C e^-x
def check_tower(quick: bool) -> Check:
    d = _setup()
    F, chi, C, c = d["F"], d["chi"], d["C"], d["c"]
    nmax = 1600 if quick else 6400
    K1, K2 = (2 ** 13, 2 ** 14) if quick else (2 ** 15, 2 ** 16)
    NS = [n for n in (25, 50, 100, 200, 400, 800, 1600, 3200, 6400) if n <= nmax]
    lines, ok = [f"Laguerre parameter 2 alpha - 1; f = M_D - C e^-x, C = 1/D(1) = {C:.10f}; n up to {nmax}"], True
    for a in TOWER_ALPHAS:
        cK = V.tower_coeffs(chi, a, nmax, K2)
        S = np.array(R.partial_norms(cK, NS))
        S1 = np.array(R.partial_norms(V.tower_coeffs(chi, a, nmax, K1), NS))
        fft = float(np.max(np.abs(S1 / S - 1)))
        Nx = V.norm_grid(F, a, [2.0 * n for n in NS], C=C)
        q = S / Nx
        lines.append(f"alpha = {a}: FFT {K1} vs {K2}: {fft:.1e}; S_n / int_0^2n |f|^2 x^(1-2alpha) dx at n = "
                     + ", ".join(f"{n}: {x:.5f}" for n, x in zip(NS, q)))
        ok &= fft <= 1e-10
        tol = {50: 5e-3, 400: 5e-4, 1600: 1e-4}
        for n, t in tol.items():
            if n in NS:
                ok &= abs(q[NS.index(n)] - 1) <= t
        ok &= bool(np.all(np.diff(np.abs(q - 1)) < 0))
        if a == ASTAR:
            inc = (S[1:] - S[:-1]) / (c * c * math.log(2))
            lines.append("   at alpha*: (S_2n - S_n)/(c^2 log 2) at n = " +
                         ", ".join(f"{n}: {x:.5f}" for n, x in zip(NS, inc)))
            w = [i for i, n in enumerate(NS[:-1]) if n >= 200]
            ok &= float(np.max(np.abs(inc[w] - 1))) <= 3e-3
        else:
            pred = 2 ** (1 + B0 - 2 * a)
            dy = (S[2:] - S[1:-1]) / (S[1:-1] - S[:-2])
            lines.append(f"   dyadic ratio (S_4n - S_2n)/(S_2n - S_n), predicted 2^(1+beta0-2alpha) = {pred:.5f}: " +
                         ", ".join(f"n = {n}: {x:.5f}" for n, x in zip(NS, dy)))
            w = [i for i, n in enumerate(NS[:-2]) if n >= 200]
            ok &= float(np.max(np.abs(dy[w] - pred))) <= 2e-3
    lines.append("The tower partial sums follow the x-side norm with the turning point t = 2n: the divergence rate")
    lines.append("n^(1+beta0-2alpha) (alpha < alpha*), log n (alpha*) and convergence (alpha > alpha*) are seen level by level.")
    return Check("tower", ok, lines)


# ------------------------------------------------------------------ 7. Davenport-Heilbronn, Mellin side only
def check_dh_mellin(quick: bool) -> Check:
    rho = V.dh_zero()
    res = [V.dh_ratio(e, rho) for e in DH_EPS]
    rs = [x["ratio"] for x in res]
    rich = rs[-1] + (rs[-1] - rs[-2]) * DH_EPS[-1] / (DH_EPS[-2] - DH_EPS[-1])
    absf = abs(complex(V.dh_f(rho)))
    lines = [f"Davenport-Heilbronn f: off-line zero rho = {complex(rho).real:.15f} + {complex(rho).imag:.15f}i, "
             f"|f(rho)| = {absf:.1e}; R = -Gamma(p)/(2 f'(rho)), |R| = {abs(res[0]['R']):.3e}",
             "(c - sigma) int_(|t - Im p| < 0.3) |Gamma(s)/f(1-2s)|^2 dt / (pi |R|^2) at c - sigma = " +
             ", ".join(f"{e}: {r:.4f}" for e, r in zip(DH_EPS, rs)) + f"; linear extrapolation to 0: {rich:.5f}",
             "Mellin side only (f has no Euler product, so no M is built from it): the endpoint mechanism is the pole",
             "of Gamma(s)/f(1-2s), the same for any Dirichlet series with an off-line zero."]
    ok = absf <= 1e-12 and rs[0] < rs[1] < rs[2] and rs[-1] >= 0.98 and abs(rich - 1) <= 1e-3
    return Check("dh-mellin", ok, lines)


# ------------------------------------------------------------------ 8. verdict
def check_verdict(quick: bool) -> Check:
    d = _setup()
    c = d["c"]
    lines = [f"planted D = L(chi_-4)(1 - 2^beta0 2^-w), beta0 = {B0}: alpha* = (1 + beta0)/2 = {ASTAR}, c = {c:.5f}",
             "prediction                          | where checked",
             "M_D = sum r^k M_chi(x/4^k)          | identity (direct Dirichlet sum, residue expansion)",
             "M_D ~ c x^(-(1-beta0)/2), c > 0     | leading-coeff",
             "dN/dlog X ~ c^2 X^(1+beta0-2alpha)  | slopes",
             "dN/dlog X -> c^2 at alpha*          | threshold (log divergence: the strict endpoint)",
             "N finite for alpha > alpha*         | convergence",
             "tower S_n tracks N_2n, same rates   | tower",
             "pole of Gamma(s)/f(1-2s) (DH)       | dh-mellin (full run only)",
             "So the norm is infinite exactly on alpha <= (1 + beta0)/2: an off-line zero at beta0 is detected by every",
             "alpha in (3/4, alpha*], including the endpoint. Numerical evidence on one planted series, not proof."]
    return Check("verdict", True, lines)


ALL = [check_identity, check_leading_coeff, check_slopes, check_threshold, check_convergence, check_tower,
       check_dh_mellin, check_verdict]


def run(quick: bool = False, only=None):
    t0 = time.time()
    print("== riemann-lab: Step 1 converse on a planted off-line zero (criteria in docs/converse_done_criteria.md) ==")
    print("   (numerical evidence, not proof; 'CONSISTENT' = every criterion met)\n")
    out = []
    for f in ALL:
        name = f.__name__.replace("check_", "").replace("_", "-")
        if only and name not in only and f.__name__.replace("check_", "") not in only:
            continue
        if quick and f is check_dh_mellin:
            continue
        c = _timed(lambda: f(quick))
        print(c, "\n", flush=True)
        out.append(c)
    print(f"{sum(c.ok for c in out)}/{len(out)} checks consistent; done in {time.time() - t0:.1f}s")
    return out
