"""Step 3 S3.3 (sub-problem 4): optimisation of the explicit zeta constants of the Lean proof chain.

Exploratory numerics only: nothing here is a proof. The Lean files (read-only for this step)

    ZetaExplicit.lean, ZetaZFRExplicit.lean, ZetaInvExplicit.lean, ZetaExplicitAux.lean,
    ZetaHzetaExplicit.lean, ZetaDecayExplicit.lean

prove, with fully explicit but very weak constants,

    zeta(rho) = 0, |Im rho| >= 1/2   =>   Re rho <= 1 - cZetaZFR / log(|Im rho| + 3),   cZetaZFR = 1e-10,
    |1/zeta(w)| <= CZetaInv log(|Im w| + 3) = exp(1700/c) log(..)   on 1 - (c/4)/log(..) <= Re w <= 3,
    |H_zeta(s)| <= KHzeta e^(-|Im s|),  KHzeta = exp(2000/c),  on 0 <= Re s <= (c/16)/log(..),
    |M_zeta(x)| <= CMzeta exp(-cMzeta sqrt(log x)),  cMzeta = c/100,  CMzeta = 100 KHzeta.

The zero-free region proof (`zzfrx_main`) is modelled as follows. Put ell = log(g + 3), g = |Im rho| >= 1/2, a zero
rho = beta + i g and the three centres z_k = 1 + d + k i g (k = 0, 1, 2).

* Lambda-sum (`vonMangoldt_sum_le_explicit`):   -Re zeta'/zeta(1 + d) <= 1/d + lam,           lam = 1.
* Strip bound (`norm_riemannZeta_strip_le_explicit`): |zeta(z)| <= Cm (|Im z| + 3), Cm = 11, on the Landau discs
  (|Im z| + 3 <= 2 (g + 3) on both discs), and 1/|zeta(z_k)| <= 1 + 1/d (`norm_inv_LFunction_le_of_one_lt`), so
  log max|zeta|/|zeta(z_k)| <= M = log(2 Cm) + theta ell + log(1 + 1/d),  theta = 1.
* Landau (`landau_logDeriv_48`): on the disc of radius R = 1/4 (forced: |g| >= 1/2 and the strip needs
  |Im z| >= 1/4),  -Re zeta'/zeta(z_k) <= (K/R)(M + 1) - [k = 1] 1/(1 + d - beta),  K = 48.
* 3-4-1 (`logDeriv_341`) with weights (a0, a1, a2) = (3, 4, 1):
        a1/e <= a0 (1/d + lam) + (a1 + a2)(K/R)(M + 1),       e = 1 + d - beta.
  If a0 lam + (a1 + a2)(K/R)(M + 1) <= kappa/d for every ell >= ell_min, then e >= a1 d/(a0 + kappa) and
        beta <= 1 - d (a1 - a0 - kappa)/(a0 + kappa),   i.e.  c = d ell (a1 - a0 - kappa)/(a0 + kappa).

Level A ("same proof, other numbers"): exactly the Lean structure. d = 1/(T^2 ell), the private lemma
`zzfrx_ball_bound` bounds 1 + T^2 ell <= (g + 3) e^(2T), so M = log Cm + log 2 + 2 ell + 2T; the condition `hW`
is a0 lam + W (K/R)(M + 1) <= kappa T^2 ell (Lean: T = 4000, kappa = 1/2, W = 5, K/R = 192, 20*48 = W K/R) and
c = (a1 - a0 - kappa)/((a0 + kappa) T^2) (Lean takes 1/(8 T^2) <= 1/(7 T^2)). Only numerals change.

Level B ("same lemmas, new parameterisation"): d = 1/(D ell) and the honest M = log(2 Cm) + theta ell + log(1 + D ell)
(no e^(2T) detour). For a Lean-friendly proof, M is made linear in ell with
log(1 + D ell) <= log(1 + D) + log ell <= log(1 + D) + log eta + ell/eta - 1 (ell >= 1, any eta > 0). The condition is
then linear in ell, so checked at ell = ell_min plus the slope. Variant "exact" keeps log(1 + D ell) (convex check).

Downstream (`ZetaInvExplicit`, `ZetaHzetaExplicit`, `ZetaDecayExplicit`): region c_inv = nu c (Lean nu = 1/4 < 1/2),
centre s1 = 1 + eps/ell (Lean eps = 1/16), Landau radius 1/2, Gronwall from b = 1 + beta0/ell (Lean beta0 = 1):
    k = (1/2 - nu) c/(eps + c/2),  B = (1/eps + 1) + (K/R')A,  KL = (2 + 1/k) B,
    log CZetaInv = log(1 + 1/beta0) + KL (beta0 + nu c),
    log KHzeta = max(log 288000, log 28800 + log CZetaInv),   c1 = nu c/4,
    cMzeta <= c1/3 (Lean's log(T+3) <= 3T; c1/log 4 with the sharp bound),  CMzeta = 6 e^cM KHzeta.
Lean form: A = log 22 + 1/eps + 2 (from 1 + 16 ell <= e^(16 ell)), giving B = 2129; new form uses
log(1 + ell/eps) <= log(1 + 1/eps) + ell - 1, A = log 22 + log(1 + 1/eps) + 2.

`run()` returns the report (results/s33_constants_report.txt).
"""
from __future__ import annotations

import math
from dataclasses import dataclass, replace
from fractions import Fraction

import numpy as np
from scipy.optimize import brentq, linprog, minimize, minimize_scalar

C_LEAN = 1e-10                       # the original cZetaZFR, before S3.3 step 4 (Lean now has 5e-5)
LIT_INV = 5.558691                   # literature: 1/c for zeta (Mossinghoff-Trudgian-Yang), log|t| normalisation
LOG_3_5 = math.log(3.5)
EULER_GAMMA = 0.5772156649015329


@dataclass(frozen=True)
class ZFR:
    """Lemma constants of the zero-free-region chain (defaults = the Lean values)."""
    K: float = 48.0                  # Landau constant (landau_logDeriv_48)
    R: float = 0.25                  # Landau radius in zzfrx_landau
    Cm: float = 11.0                 # |zeta| <= Cm (|t| + 3)^theta on the strip
    theta: float = 1.0
    ball: float = 2.0                # |Im z| + 3 <= ball (g + 3) on the discs
    a0: float = 3.0
    a1: float = 4.0
    a2: float = 1.0
    lam: float = 1.0                 # sum Lambda(n) n^-s <= 1/(s-1) + lam
    ell_min: float = 1.0             # Lean uses ell >= 1 (true minimum log 3.5)

    @property
    def W(self) -> float:
        return self.a1 + self.a2

    @property
    def KR(self) -> float:
        return self.K / self.R

    @property
    def Mc(self) -> float:          # constant part of log max|zeta| on the discs
        return math.log(self.Cm) + self.theta * math.log(self.ball)

    def c_of(self, kappa: float, inv_d_ell: float) -> float:
        """c = d ell (a1 - a0 - kappa)/(a0 + kappa) with 1/(d ell) = inv_d_ell."""
        return (self.a1 - self.a0 - kappa) / ((self.a0 + kappa) * inv_d_ell)


LEAN = ZFR()


def landau_K_center(s: float = 0.0, r: float | None = None) -> float:
    """Landau constant for |z - z0| <= s R (zeros in R/2), from Borel-Caratheodory on radius (s + r) R inside R/2 and
    Cauchy on radius r R: K = 2 (s + r)/((1/2 - s - r) r). Lean: s = 1/4, r = 1/8 -> 48. r = None: optimal r."""
    f = lambda rr: 2 * (s + rr) / ((0.5 - s - rr) * rr)
    if r is not None:
        return f(r)
    if s == 0:
        return 4.0                   # limit r -> 0; any fixed r gives 2/(1/2 - r)
    res = minimize_scalar(f, bounds=(1e-9, 0.5 - s - 1e-9), method="bounded", options={"xatol": 1e-12})
    return float(res.fun)


# ----------------------------------------------------------------------------------------------- level A
def levelA_slack(T: float, kappa: float, cs: ZFR = LEAN, crude: bool = False) -> float:
    """min over ell >= ell_min of kappa T^2 ell - [a0 lam + W (K/R)(M + 1)], M = log Cm + log 2 + 2 ell + 2 T
    (with theta: log Cm + theta log 2 + theta ell + ell + 2T). Linear in ell. crude: Lean's log 11 <= 10, log 2 <= 1."""
    Mc = (10.0 + 1.0) if crude else cs.Mc
    slope = kappa * T * T - cs.W * cs.KR * (cs.theta + 1.0)
    if slope < 0:
        return -math.inf
    lhs0 = cs.a0 * cs.lam + cs.W * cs.KR * (Mc + (cs.theta + 1.0) * cs.ell_min + 2 * T + 1)
    return kappa * T * T * cs.ell_min - lhs0


def levelA_feasible(T: float, kappa: float, c: float, cs: ZFR = LEAN, crude: bool = False) -> bool:
    if not (0 < kappa < cs.a1 - cs.a0) or T <= 0:
        return False
    d_max = 1 / (T * T * cs.ell_min)
    side = d_max <= 1 / 9 and d_max + c / cs.ell_min <= cs.R / 2
    return side and levelA_slack(T, kappa, cs, crude) >= 0 and c <= cs.c_of(kappa, T * T) * (1 + 1e-12)


def levelA_Tmin(kappa: float, cs: ZFR = LEAN, crude: bool = False) -> float:
    """Smallest T with levelA_slack >= 0 (root of kappa ell_m T^2 - 2 W KR T - const)."""
    Mc = 11.0 if crude else cs.Mc
    a = kappa * cs.ell_min
    b = 2 * cs.W * cs.KR
    c0 = cs.a0 * cs.lam + cs.W * cs.KR * (Mc + (cs.theta + 1.0) * cs.ell_min + 1)
    T = (b + math.sqrt(b * b + 4 * a * c0)) / (2 * a)
    T = max(T, math.sqrt(cs.W * cs.KR * (cs.theta + 1.0) / kappa), 3.0)
    return T


def optimize_levelA(cs: ZFR = LEAN, crude: bool = False) -> dict:
    span = cs.a1 - cs.a0
    f = lambda k: -cs.c_of(k, levelA_Tmin(k, cs, crude) ** 2)
    ks = np.linspace(1e-3 * span, span * (1 - 1e-3), 2001)
    vals = np.array([f(k) for k in ks])
    i = int(np.argmin(vals))
    lo, hi = ks[max(i - 1, 0)], ks[min(i + 1, len(ks) - 1)]
    res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-12})
    k = float(res.x)
    T = levelA_Tmin(k, cs, crude)
    return dict(kappa=k, T=T, c=-float(res.fun), grid_c=-float(vals[i]))


# ----------------------------------------------------------------------------------------------- level B
def _lhs_lin_const(cs: ZFR, D: float, eta: float) -> float:
    return cs.a0 * cs.lam + cs.W * cs.KR * (cs.Mc + math.log1p(D) + math.log(eta) - 1 + 1)


def levelB_slack(D: float, kappa: float, eta: float | None, cs: ZFR = LEAN) -> float:
    """min over ell >= ell_min of kappa D ell - [a0 lam + W (K/R)(M + 1)].
    eta given: linearised M (log ell <= log eta + ell/eta - 1). eta None: exact M = Mc + theta ell + log(1 + D ell)."""
    WK = cs.W * cs.KR
    if eta is not None:
        slope = kappa * D - WK * (cs.theta + 1 / eta)
        if slope < 0:
            return -math.inf
        return kappa * D * cs.ell_min - _lhs_lin_const(cs, D, eta) - WK * (cs.theta + 1 / eta) * cs.ell_min
    slope_inf = kappa * D - WK * cs.theta
    if slope_inf <= 0:
        return -math.inf
    g = lambda l: kappa * D * l - cs.a0 * cs.lam - WK * (cs.Mc + cs.theta * l + math.log1p(D * l) + 1)
    # convex in ell: stationary point 1 + D ell = WK D/(kappa D - WK theta)
    l_star = (WK * D / slope_inf - 1) / D
    return g(max(cs.ell_min, l_star))


def levelB_side_ok(D: float, c: float, cs: ZFR = LEAN) -> bool:
    d_max = 1 / (D * cs.ell_min)
    return d_max <= 2 and (d_max + c / cs.ell_min) <= cs.R / 2 and 1 + d_max + cs.R <= 4


def levelB_feasible(D: float, kappa: float, eta: float | None, c: float, cs: ZFR = LEAN) -> bool:
    if not (0 < kappa < cs.a1 - cs.a0) or D <= 0:
        return False
    return (levelB_slack(D, kappa, eta, cs) >= 0 and levelB_side_ok(D, c, cs)
            and c <= cs.c_of(kappa, D) * (1 + 1e-12))


def levelB_Dmin(kappa: float, eta: float | None, cs: ZFR = LEAN) -> float:
    """Smallest D with levelB_slack >= 0 (slack is eventually increasing in D)."""
    lo = 1e-6
    WK = cs.W * cs.KR
    th = cs.theta + (1 / eta if eta is not None else 0.0)
    lo = max(lo, WK * th / kappa * (1 + 1e-12))
    lo = max(lo, WK / (kappa * cs.ell_min))           # slack increasing in D beyond this point
    h = lambda D: levelB_slack(D, kappa, eta, cs)
    if h(lo) >= 0:
        return lo
    hi = 2 * lo
    while h(hi) < 0:
        hi *= 2
        if hi > 1e30:
            return math.inf
    return brentq(h, lo, hi, xtol=1e-12 * hi, rtol=1e-14)


def _cB(kappa: float, eta: float | None, cs: ZFR) -> float:
    span = cs.a1 - cs.a0
    if not (0 < kappa < span) or (eta is not None and eta <= 0):
        return 0.0
    D = levelB_Dmin(kappa, eta, cs)
    if not math.isfinite(D):
        return 0.0
    c = cs.c_of(kappa, D)
    if not levelB_side_ok(D, c, cs):     # side conditions never bind for the cases here; enforce by raising D
        D2 = max(D, (1 / cs.ell_min) / (cs.R / 2 - c / cs.ell_min) if cs.R / 2 > c / cs.ell_min else math.inf)
        c = cs.c_of(kappa, D2)
    return c


def optimize_levelB(cs: ZFR = LEAN, exact: bool = False, tol: float = 1e-9) -> dict:
    """Grid over (kappa, log eta), Nelder-Mead from the best grid point, then a refined grid around the optimum;
    repeat until the optimum moves by < tol (relative). exact: eta absent (1-D search in kappa)."""
    span = cs.a1 - cs.a0
    history = []
    if exact:
        ks = np.linspace(1e-3 * span, span * (1 - 1e-3), 801)
        vals = [_cB(k, None, cs) for k in ks]
        i = int(np.argmax(vals))
        res = minimize_scalar(lambda k: -_cB(k, None, cs), bounds=(ks[max(i - 1, 0)], ks[min(i + 1, 800)]),
                              method="bounded", options={"xatol": 1e-12})
        k = float(res.x)
        D = levelB_Dmin(k, None, cs)
        return dict(kappa=k, eta=None, D=D, c=cs.c_of(k, D), grid_c=float(vals[i]), history=[float(vals[i])])
    kc, lc, kw, lw = 0.5 * span, 2.0, 0.5 * span, 4.0
    best = (0.0, kc, lc)
    for it in range(8):
        ks = np.linspace(max(kc - kw, 1e-4 * span), min(kc + kw, span * (1 - 1e-4)), 41)
        ls = np.linspace(lc - lw, lc + lw, 41)
        for k in ks:
            for l in ls:
                v = _cB(float(k), math.exp(l), cs)
                if v > best[0]:
                    best = (v, float(k), float(l))
        nm = minimize(lambda p: -_cB(p[0], math.exp(p[1]), cs), x0=[best[1], best[2]], method="Nelder-Mead",
                      options={"xatol": 1e-10, "fatol": 1e-16, "maxiter": 4000})
        if -nm.fun > best[0]:
            best = (-float(nm.fun), float(nm.x[0]), float(nm.x[1]))
        history.append(best[0])
        kc, lc = best[1], best[2]
        kw, lw = kw / 4, lw / 4
        if it >= 2 and abs(history[-1] - history[-2]) <= tol * history[-1]:
            break
    k, eta = best[1], math.exp(best[2])
    D = levelB_Dmin(k, eta, cs)
    return dict(kappa=k, eta=eta, D=D, c=cs.c_of(k, D), history=history)


def lean_ready_B(opt: dict, cs: ZFR = LEAN, kden: int = 100) -> dict:
    """Round to Lean-friendly numbers: kappa = p/kden (floor), eta integer, D integer (ceil of the new minimum),
    c = m * 10^-e rounded down to 2 significant digits. Re-checked for feasibility."""
    k = Fraction(math.floor(opt["kappa"] * kden), kden)
    eta = max(1, round(opt["eta"])) if opt["eta"] is not None else None
    D = math.ceil(levelB_Dmin(float(k), eta, cs))
    c_raw = cs.c_of(float(k), D)
    e = math.floor(math.log10(c_raw)) - 1
    c = float(f"{math.floor(c_raw / 10 ** e)}e{e}")
    return dict(kappa=k, eta=eta, D=D, c=c, c_raw=c_raw,
                slack=levelB_slack(D, float(k), eta, cs), ok=levelB_feasible(D, float(k), eta, c, cs))


def lean_crude_B(kappa: Fraction, cs: ZFR = LEAN, log22: float = 4.0, step: int = 100) -> dict:
    """Level B with only integer log bounds (as nlinarith-friendly as `zinv_log22`): log(2 Cm) <= log22 and
    log(1 + D) <= ceil(log(1 + D)) =: L, eta = 1. Condition at ell = 1 (slope automatic):
        a0 lam + W (K/R)(log22 + L + 2) <= kappa D.   Smallest D on a `step` grid; c = (a1-a0-kappa)/((a0+kappa) D)."""
    k = float(kappa)
    D = step
    while True:
        L = math.ceil(math.log1p(D))
        if cs.a0 * cs.lam + cs.W * cs.KR * (log22 + L + cs.theta + 1) <= k * D:
            break
        D += step
    c_raw = cs.c_of(k, D)
    e = math.floor(math.log10(c_raw))
    c = float(f"{math.floor(c_raw / 10 ** e)}e{e}")
    return dict(kappa=kappa, D=D, L=L, c_raw=c_raw, c=c, ok=levelB_feasible(D, k, 1.0, c, cs))


# ----------------------------------------------------------------------------------------------- 3-4-1 weights (LP)
def min_a0_lp(a1: float, a2: float, n: int = 2001) -> float:
    """LP: min a0 s.t. a0 + a1 cos x + a2 cos 2x >= 0 on a grid of x (cos 2x = 2 y^2 - 1, y in [-1, 1])."""
    y = np.linspace(-1, 1, n)
    A_ub = -np.ones((n, 1))
    b_ub = a1 * y + a2 * (2 * y * y - 1)
    res = linprog(c=[1.0], A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)], method="highs")
    return float(res.x[0])


def best_weights(cs: ZFR, a2_grid=None) -> dict:
    """Outer grid on a2 (a1 = 4), inner LP for the least admissible a0, then the level-B optimum."""
    if a2_grid is None:
        a2_grid = np.linspace(0.4, 2.0, 17)
    out = []
    for a2 in a2_grid:
        a0 = min_a0_lp(4.0, float(a2)) * (1 + 1e-9)
        if a0 >= 4.0:
            continue
        cw = replace(cs, a0=a0, a1=4.0, a2=float(a2))
        out.append((optimize_levelB(cw, tol=1e-6)["c"], float(a2), a0))
    out.sort(reverse=True)
    return dict(c=out[0][0], a2=out[0][1], a0=out[0][2], table=out)


# ----------------------------------------------------------------------------------------------- downstream
def inv_chain(c: float, nu: float = 0.25, eps: float = 1 / 16, beta0: float = 1.0, lean_form: bool = True,
              K: float = 48.0, Rp: float = 0.5, Cm: float = 11.0) -> dict:
    """Constants of ZetaInvExplicit / ZetaHzetaExplicit / ZetaDecayExplicit as functions of c and the free choices."""
    if not (0 < nu < 0.5) or eps <= 0 or beta0 <= 0 or eps + nu * c > Rp / 4:
        return dict(ok=False, logCZ=math.inf)
    L22 = math.log(2 * Cm)
    # Lean form: zinv_log22 (log 22 <= 4), M = log 22 + 17 ell (1 + 16 ell <= e^(16 ell)), M + 1 <= 22 ell
    A = (4.0 + 1 / eps + 2) if lean_form else (L22 + math.log1p(1 / eps) + 2)
    B = (1 / eps + 1) + (K / Rp) * A
    k = (0.5 - nu) * c / (eps + c / 2)
    KL = (2 + 1 / k) * B
    logCZ = math.log1p(1 / beta0) + KL * (beta0 + nu * c)
    logKH = max(math.log(288000), math.log(28800) + logCZ)
    c1 = nu * c / 4
    cM = min(c1 / 3, 0.5)
    logCM = math.log(6) + cM + logKH
    return dict(ok=True, A=A, B=B, k=k, KL=KL, logCZ=logCZ, logKH=logKH, c_inv=nu * c, c1=c1, cM=cM,
                cM_sharp=min(c1 / math.log(4), 0.5), logCM=logCM)


def optimize_inv(c: float, nu: float = 0.25, K: float = 48.0) -> dict:
    """Minimise log CZetaInv over (eps, beta0) (new form), Nelder-Mead in log variables from a grid start."""
    f = lambda p: inv_chain(c, nu, math.exp(p[0]), math.exp(p[1]), lean_form=False, K=K)["logCZ"]
    best = (math.inf, None)
    for le in np.linspace(math.log(c) - 1, math.log(0.12), 40):
        for lb in np.linspace(math.log(c) - 3, 2, 40):
            v = f((le, lb))
            if v < best[0]:
                best = (v, (le, lb))
    nm = minimize(f, x0=list(best[1]), method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12})
    p = nm.x if nm.fun < best[0] else best[1]
    out = inv_chain(c, nu, math.exp(p[0]), math.exp(p[1]), lean_form=False, K=K)
    out.update(eps=math.exp(p[0]), beta0=math.exp(p[1]))
    return out


# ----------------------------------------------------------------------------------------------- report
def sensitivity(cB: dict | None = None) -> list[tuple[str, float, str]]:
    """Rows (label, c, note) on top of level B (linearised, Lean-friendly)."""
    rows = []
    base = LEAN
    rows.append(("Lean as proved: T=4000, kappa=1/2, c=1/(8T^2)", 1 / (8 * 4000.0 ** 2), "declared 1e-10"))
    a = optimize_levelA(base)
    rows.append(("A: same proof, optimal T, kappa", a["c"], f"T={a['T']:.1f}, kappa={a['kappa']:.4f}"))
    b = cB or optimize_levelB(base)
    rows.append(("B: same lemmas, d=1/(D ell), honest M", b["c"], f"D={b['D']:.4g}, kappa={b['kappa']:.4f}, "
                                                                     f"eta={b['eta']:.3g}"))
    bx = optimize_levelB(base, exact=True)
    rows.append(("B-exact: no linearisation of log(1+D ell)", bx["c"], f"D={bx['D']:.4g}, kappa={bx['kappa']:.4f}"))
    variants = [
        ("+ ell_min = log 3.5 (true min, Lean uses 1)", dict(ell_min=LOG_3_5)),
        ("+ Lambda-sum lam: 1 -> -gamma_E", dict(lam=-EULER_GAMMA)),
        ("+ strip constant Cm: 11 -> 3", dict(Cm=3.0)),
        ("+ Landau K: 48 -> 32/7 (centre, Cauchy radius R/16)", dict(K=32 / 7)),
        ("+ Landau K: 48 -> 4 (centre, limit)", dict(K=4.0)),
        ("+ R: 1/4 -> 0.6 (|gamma| >= 0.85, extend ne_zero_low)", dict(R=0.6)),
        ("+ strip growth theta: 1 -> 1/2", dict(theta=0.5)),
        ("+ strip growth theta: 1 -> 1/4", dict(theta=0.25)),
    ]
    for label, kw in variants:
        o = optimize_levelB(replace(base, **kw), tol=1e-6)
        rows.append((label, o["c"], f"D={o['D']:.4g}, kappa={o['kappa']:.4f}, eta={o['eta']:.3g}"))
    comb1 = replace(base, ell_min=LOG_3_5, K=32 / 7)
    o = optimize_levelB(comb1, tol=1e-6)
    rows.append(("combined: K=32/7, ell_min=log 3.5", o["c"], f"D={o['D']:.4g}, kappa={o['kappa']:.4f}"))
    comb2 = replace(comb1, R=0.6, lam=-EULER_GAMMA)
    o = optimize_levelB(comb2, tol=1e-6)
    rows.append(("combined + R=0.6 + lam=-gamma", o["c"], f"D={o['D']:.4g}, kappa={o['kappa']:.4f}"))
    comb3 = replace(comb2, theta=0.25)
    o = optimize_levelB(comb3, tol=1e-6)
    rows.append(("combined + theta=1/4", o["c"], f"D={o['D']:.4g}, kappa={o['kappa']:.4f}"))
    w = best_weights(base)
    rows.append(("weights (a0,a1,a2) LP-optimised (deg 2), Lean consts", w["c"],
                 f"a0={w['a0']:.4f}, a1=4, a2={w['a2']:.3f} (3-4-1: a2=1, a0=3)"))
    rows.append(("literature (MTY 2022; classical, not Landau)", 1 / LIT_INV, "1/5.558691, log|t| normalisation"))
    return rows


def _round1(x: float) -> float:
    """Round down to one significant digit."""
    e = math.floor(math.log10(x))
    return float(f"{math.floor(x / 10 ** e)}e{e}")


def run() -> str:
    lines = ["S3.3 sub-problem 4: optimisation of the explicit zeta constants (model of the Lean proof chain)", ""]
    # (a) sanity
    okA = levelA_feasible(4000.0, 0.5, C_LEAN) and levelA_feasible(4000.0, 0.5, C_LEAN, crude=True)
    lines.append("(a) sanity: Lean parameters T=4000, kappa=1/2 feasible in the level-A model with c = 1e-10: "
                 f"{okA}; slack of hW at ell=1: {levelA_slack(4000.0, 0.5):.4g} (exact logs), "
                 f"{levelA_slack(4000.0, 0.5, crude=True):.4g} (log 11<=10, log 2<=1)")
    lines.append(f"    c reachable with T=4000, kappa=1/2: (1-k)/((3+k)T^2) = {LEAN.c_of(0.5, 4000.0 ** 2):.4g}; "
                 f"Lean proves 1/(8T^2) = {1 / (8 * 4000.0 ** 2):.4g} and declares 1e-10")
    lines.append("")
    # (b)
    a = optimize_levelA()
    ac = optimize_levelA(crude=True)
    Tn = math.ceil(levelA_Tmin(0.6, crude=True))
    cA_lean = LEAN.c_of(0.6, Tn ** 2)
    lines.append("(b) best c with the existing lemma structure")
    lines.append(f"  level A (only numerals change): kappa = {a['kappa']:.6f}, T = {a['T']:.3f}, c = {a['c']:.6g}"
                 f" (grid {a['grid_c']:.6g}); with Lean's crude logs: T = {ac['T']:.3f}, c = {ac['c']:.6g}")
    lines.append(f"    Lean-ready: kappa = 3/5, T >= {Tn}, c <= (2/5)/((18/5) T^2) = 1/(9 T^2) = {cA_lean:.4g};"
                 f" with T = 3300, c = 1e-8: feasible(crude) = {levelA_feasible(3300.0, 0.6, 1e-8, crude=True)}, "
                 f"slack = {levelA_slack(3300.0, 0.6, crude=True):.4g}")
    b = optimize_levelB()
    lines.append(f"  level B (same lemmas; zzfrx_ball_bound/zzfrx_main re-parameterised): kappa = {b['kappa']:.6f}, "
                 f"eta = {b['eta']:.6f}, D = {b['D']:.6f}, c = {b['c']:.6g}")
    lines.append("    convergence history (grid+NM rounds): " + ", ".join(f"{h:.10g}" for h in b["history"]))
    r = lean_ready_B(b)
    lines.append(f"    Lean-ready: kappa = {r['kappa']}, eta = {r['eta']}, D = {r['D']}, c = {r['c']:.3g} "
                 f"(raw {r['c_raw']:.5g}), slack = {r['slack']:.4g}, feasible = {r['ok']}")
    bk = optimize_levelB(replace(LEAN, K=32 / 7))
    rk = lean_ready_B(bk, replace(LEAN, K=32 / 7))
    lines.append(f"  level B with Landau-at-centre K = 32/7 (candidate lemma 2): kappa = {bk['kappa']:.6f}, "
                 f"D = {bk['D']:.6f}, c = {bk['c']:.6g}; Lean-ready: kappa = {rk['kappa']}, eta = {rk['eta']}, "
                 f"D = {rk['D']}, c = {rk['c']:.3g}, slack = {rk['slack']:.4g}, feasible = {rk['ok']}")
    for lab, cs_ in (("K=48", LEAN), ("K=32/7", replace(LEAN, K=32 / 7))):
        q = lean_crude_B(Fraction(12, 25), cs_)
        lines.append(f"    crude-log Lean variant ({lab}): log 22 <= 4, log(1+D) <= {q['L']}, kappa = 12/25, eta = 1: "
                     f"D = {q['D']}, c = {q['c']:.2g} (raw {q['c_raw']:.4g}), feasible = {q['ok']}")
    bx = optimize_levelB(exact=True)
    lines.append(f"  level B exact (no linearisation): kappa = {bx['kappa']:.6f}, D = {bx['D']:.6f}, c = {bx['c']:.6g}")
    lines.append("")
    # (c)
    lines.append("(c) sensitivity (each '+' row: level B with that single lemma constant sharpened)")
    lines.append(f"  {'variant':58s} {'c':>12s} {'1/c':>12s}  note")
    for label, c, note in sensitivity(b):
        lines.append(f"  {label:58s} {c:12.4e} {1 / c:12.4g}  {note}")
    lines.append(f"  Landau constants: K(s=1/4, r=1/8) = {landau_K_center(0.25, 0.125):.4g} (Lean), "
                 f"K(s=0, r=1/16) = {landau_K_center(0.0, 1 / 16):.4g}, K(s=1/16, opt r) = {landau_K_center(1 / 16):.4g}")
    lines.append("")
    # (d)
    lines.append("(d) downstream constants (log of CZetaInv, KHzeta, CMzeta; decay rate cMzeta)")
    L = inv_chain(C_LEAN)
    lines.append(f"  Lean choices at c = 1e-10: k = {L['k']:.4g}, B = {L['B']:.6g} (Lean 2129), "
                 f"log CZetaInv = {L['logCZ']:.6g} (Lean 1700/c = {1700 / C_LEAN:.4g}), "
                 f"log KHzeta = {L['logKH']:.6g} (Lean {2000 / C_LEAN:.4g}), cM <= c/48 (Lean c/100)")
    for label, c in (("level A Lean-ready", 1e-8), ("level B Lean-ready", r["c"]), ("K=32/7 Lean-ready", rk["c"])):
        Lc = inv_chain(c)
        lines.append(f"  {label}: c = {c:.4g}; Lean choices (nu=1/4, eps=1/16, beta0=1): log CZetaInv = "
                     f"{Lc['logCZ']:.5g}, log CMzeta = {Lc['logCM']:.5g}, cM = c/48 = {Lc['cM']:.4g}")
        for nu in (0.25, 0.45):
            o = optimize_inv(c, nu)
            lines.append(f"    optimised nu={nu}: eps = {o['eps']:.4g}, beta0 = {o['beta0']:.4g}, "
                         f"log CZetaInv = {o['logCZ']:.5g}, log KHzeta = {o['logKH']:.5g}, "
                         f"log CMzeta = {o['logCM']:.5g}, cMzeta = {o['cM']:.4g} (sharp log4: {o['cM_sharp']:.4g})")
            e1, b1 = _round1(o["eps"]), _round1(o["beta0"])
            q = inv_chain(c, nu, e1, b1, lean_form=False)
            lines.append(f"      rounded eps = {e1:.0e}, beta0 = {b1:.0e}: log CZetaInv = {q['logCZ']:.5g}, "
                         f"log KHzeta = {q['logKH']:.5g}, log CMzeta = {q['logCM']:.5g}, B = {q['B']:.6g}, "
                         f"KL = {q['KL']:.6g}")
    lines.append("")
    lines.append("Notes: numerics only. Level B changes private lemma statements (not new mathematics). The literature "
                 "constant uses the Hadamard product, not Landau's lemma, and log|t| instead of log(|t|+3).")
    return "\n".join(lines)


if __name__ == "__main__":
    print(run())
