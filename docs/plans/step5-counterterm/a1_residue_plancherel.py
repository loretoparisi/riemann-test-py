"""A1: residue-corrected Plancherel for the counterterm C(alpha) with planted off-line zeros (numerical evidence only).

Model: Lt(w) = L(w, chi_{-4}) * R(w), where R moves genuine zeros of L to planted off-line positions.

  'move'  R(w) = (w - rho0)(w - conj rho0) / ((w - rho1)(w - conj rho1)),      rho1 = 1/2 + i g1, rho0 = b0 + i g1;
  'fe'    R(w) = (w - rho0)(w - conj rho0)(w - (1 - conj rho0))(w - (1 - rho0))
                 / ((w - rho1)(w - conj rho1)(w - rho2)(w - conj rho2)),      rho2 = 1/2 + i g2
          (a functional-equation-symmetric quadruple at height g1; the partner 1 - b0 < 1/2 gives poles of H at
           alpha = 1 - b0/2 < 3/4, outside (3/4, 1)).

Lt is entire, of the same degree at infinity (R -> 1), with exactly one conjugate pair of zeros rho0, conj rho0 in
1/2 < Re w < 1. H(s) = Gamma(s) (1/Lt(1 - 2s) - 1/Lt(1)); C(alpha) = (1/2pi) int |H(1 - alpha + iy)|^2 dy.

Residue-corrected Plancherel (derivation in a1_residue_plancherel.md):
  s0 = (1 - rho0)/2, R0 = Res_{s0} H = -Gamma(s0) / (2 Lt'(rho0)), alpha* = (1 + b0)/2, delta = |alpha - alpha*|,
  P(s) = R0/(s - s0) + conj R0/(s - conj s0)           (principal part),
  Q(alpha) = (1/2pi) int |H - P|^2 dy                  (log-convex across alpha*: Laplace transform of |q|^2),
  E(alpha) = (1/2pi) int |P|^2 dy = |R0|^2/delta + 2 Re(R0^2 / (2 delta + i sgn(alpha* - alpha) g1)),
  X(alpha) = C - Q - E = 2 Re (1/2pi) int (H - P) conj(P) dy   (cross term, no fixed sign).

Run: python docs/plans/step5-counterterm/a1_residue_plancherel.py   (writes a1_results.json next to this file)
"""
from __future__ import annotations

import json
import math
import sys
import time
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import loggamma

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from riemann_lab import t3_pick as T  # noqa: E402

CHI = [0, 1, 0, -1]
Y = 40.0                 # |Gamma(c+iy)|^2 ~ 2 pi |y|^{2c-1} e^{-pi |y|}: tail beyond 40 is < e^{-120} relative
BETAS = (0.55, 0.6, 0.7, 0.8)
_GL = {n: np.polynomial.legendre.leggauss(n) for n in (16, 24, 32)}


@lru_cache(maxsize=None)
def zero(k: int) -> float:
    """Ordinate of the k-th zero (k = 1, 2) of L(s, chi_{-4}) on the critical line, to ~1e-20."""
    guess = {1: 6.0209489, 2: 10.2437703}[k]
    with mp.workdps(30):
        z = mp.findroot(lambda s: mp.dirichlet(s, CHI), mp.mpc(0.5, guess))
        assert abs(z.real - 0.5) < 1e-20
        return float(z.imag)


class Model:
    def __init__(self, beta0: float | None, kind: str = "move"):
        self.beta0, self.kind = beta0, kind
        g1, g2 = zero(1), zero(2)
        self.g1 = g1
        if beta0 is None:
            self.zeros, self.poles = [], []
        else:
            r0, r1, r2 = complex(beta0, g1), complex(0.5, g1), complex(0.5, g2)
            self.zeros = [r0, r0.conjugate()]
            self.poles = [r1, r1.conjugate()]
            if kind == "fe":
                self.zeros += [1 - r0.conjugate(), 1 - r0]
                self.poles += [r2, r2.conjugate()]
        self.name = "grh" if beta0 is None else f"{kind}({beta0:g})"
        self.astar = None if beta0 is None else (1 + beta0) / 2

    def R(self, w):
        w = np.asarray(w, dtype=complex)
        f = np.ones_like(w)
        for z in self.zeros:
            f = f * (w - z)
        for p in self.poles:
            f = f / (w - p)
        return f

    def invLt(self, w):
        """1/Lt(w) = prod (w - pole) / (L(w) prod (w - zero)) (the genuine zeros cancel in the ratio)."""
        w = np.asarray(w, dtype=complex)
        return 1 / (T.L_values("chi4", w) * self.R(w))

    def c1(self) -> complex:
        return T.inv_L1("chi4") / complex(self.R(np.array([1.0 + 0j]))[0])

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        return np.exp(loggamma(s)) * (self.invLt(1 - 2 * s) - self.c1())

    @lru_cache(maxsize=None)
    def residue(self) -> complex:
        """R0 = Res_{s = s0} H(s), s0 = (1 - rho0)/2: -Gamma(s0) / (2 Lt'(rho0)), Lt'(rho0) = L(rho0) R'(rho0)."""
        with mp.workdps(30):
            r0 = mp.mpc(self.beta0, self.g1)
            Rp = mp.mpf(1)
            for z in self.zeros[1:]:
                Rp *= r0 - mp.mpc(z)
            for p in self.poles:
                Rp /= r0 - mp.mpc(p)
            Ltp = mp.dirichlet(r0, CHI) * Rp
            return complex(-mp.gamma((1 - r0) / 2) / (2 * Ltp))

    def s0(self) -> complex:
        return (1 - complex(self.beta0, self.g1)) / 2

    def P(self, s):
        R0, s0 = self.residue(), self.s0()
        return R0 / (s - s0) + R0.conjugate() / (s - s0.conjugate())

    def E(self, alpha: float) -> float:
        """(1/2pi) int_R |P(1 - alpha + iy)|^2 dy, closed form (residue energy)."""
        R0, d = self.residue(), abs(alpha - self.astar)
        sg = 1.0 if alpha < self.astar else -1.0
        return abs(R0) ** 2 / d + 2 * (R0 ** 2 / (2 * d + 1j * sg * self.g1)).real

    def peaks(self, alpha: float):
        out = [(y0, d) for y0, d in T.Model("chi4").peaks(alpha, Y)]
        for z in self.zeros:
            if 0.5 < z.real < 1:
                out.append((-z.imag / 2, abs(alpha - (1 + z.real) / 2)))
        return out


def nodes(model: Model, alpha: float, n_gl: int = 24, width: float = 0.5):
    pts = set(np.arange(-Y, Y + 1e-12, width).round(12).tolist())
    for y0, d in model.peaks(alpha):
        d = max(d, 1e-9)
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        pts.add(y0)
    e = np.array(sorted(pts))
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    wt = ((b - a)[:, None] / 2 * wg[None, :]).ravel()
    return y, wt


def CQ(model: Model, alpha: float, n_gl: int = 24):
    """(C, Q, X, E) at alpha; Q, X, E are None for the GRH model. Q = C - X - E with X from quadrature."""
    y, wt = nodes(model, alpha, n_gl)
    s = (1 - alpha) + 1j * y
    Hs = model.H(s)
    C = float(np.sum(wt * np.abs(Hs) ** 2) / (2 * math.pi))
    if model.beta0 is None:
        return C, None, None, None
    Ps = model.P(s)
    X = float(2 * np.sum(wt * ((Hs - Ps) * np.conj(Ps)).real) / (2 * math.pi))   # H tail beyond Y negligible
    E = model.E(alpha)
    return C, C - X - E, X, E


def E_quad(model: Model, alpha: float, Yp: float = 4000.0) -> float:
    """Check of the closed form E by brute quadrature of |P|^2 on [-Yp, Yp] plus the 1/y^2 tail."""
    import scipy.integrate as si
    c = 1 - alpha
    f = lambda y: abs(model.P(c + 1j * y)) ** 2
    g = model.g1 / 2
    brk = [-Yp, -g - 1, -g, -g + 1, g - 1, g, g + 1, Yp]
    tot = sum(si.quad(f, brk[i], brk[i + 1], limit=400, epsabs=0, epsrel=1e-12)[0] for i in range(len(brk) - 1))
    tail = 2 * abs(2 * model.residue().real) ** 2 / Yp       # |P|^2 ~ |2 Re R0|^2 / y^2 at large |y|
    return (tot + tail) / (2 * math.pi)


# ------------------------------------------------------------------ pair analysis on a uniform grid
H_STEP = 0.004
GRID = 0.7605 + H_STEP * np.arange(0, 58)          # 0.7605 .. 0.9885; no alpha* = 0.775, 0.8, 0.85, 0.9 on the grid


def grid_values(model: Model):
    out = []
    for a in GRID:
        p = CQ(model, float(a), 24)
        q = CQ(model, float(a), 16)   # coarser check: the 16-vs-24 gap over-estimates the 24-point error
        out.append((p, abs(p[0] - q[0]) + 1e-14 * p[0],
                    None if p[1] is None else abs(p[1] - q[1]) + 1e-14 * abs(p[1])))
    return out


def pair_table(vals, model: Model, which: int = 0):
    """All pairs i < j with i + j even; returns list of (a, b, d, err, straddle) with d = 1 - F(m)^2 / (F(a) F(b))."""
    F = np.array([v[0][which] for v in vals])
    Eerr = np.array([v[1] if which == 0 else v[2] for v in vals])
    rel = Eerr / np.abs(F)
    rows = []
    n = len(GRID)
    for i in range(n):
        for j in range(i + 2, n, 2):
            k = (i + j) // 2
            d = 1 - F[k] ** 2 / (F[i] * F[j])
            err = (1 - d) * (2 * rel[k] + rel[i] + rel[j]) + 1e-13
            st = model.astar is not None and GRID[i] < model.astar < GRID[j]
            rows.append((float(GRID[i]), float(GRID[j]), float(d), float(err), bool(st)))
    return rows


def summarize(rows, astar):
    neg = [r for r in rows if r[2] < -r[3]]
    inc = [r for r in rows if abs(r[2]) <= r[3]]
    st = [r for r in rows if r[4]]
    out = {"pairs": len(rows), "straddling": len(st), "neg": len(neg), "inconclusive": len(inc),
           "neg_nonstraddling": sum(1 for r in neg if not r[4]),
           "min_d_nonstraddling": min((r[2] for r in rows if not r[4]), default=None),
           "min_d": min(r[2] for r in rows)}
    if astar is not None and neg:
        ratios = [(r[1] - astar) / (astar - r[0]) for r in neg]
        out["neg_ratio_range"] = [min(ratios), max(ratios)]
        out["neg_max_width"] = max(r[1] - r[0] for r in neg)
        # fraction of straddling pairs with both nodes within 0.02 of alpha* that are negative
        near = [r for r in st if max(astar - r[0], r[1] - astar) < 0.02]
        out["near_straddling"] = len(near)
        out["near_neg"] = sum(1 for r in near if r[2] < -r[3])
        # cone prediction 3 - 2 sqrt 2 < t/s < 3 + 2 sqrt 2 (pure 1/delta model), tested on near pairs
        lo, hi = 3 - 2 * math.sqrt(2), 3 + 2 * math.sqrt(2)
        out["near_cone_agree"] = sum(1 for r in near
                                     if (r[2] < 0) == (lo < (r[1] - astar) / (astar - r[0]) < hi))
    return out


def run(log=print):
    t0 = time.time()
    models = [Model(None)] + [Model(b, "move") for b in BETAS] + [Model(b, "fe") for b in (0.6, 0.8)]
    res = {"Y": Y, "grid": [float(GRID[0]), H_STEP, len(GRID)], "g1": zero(1), "g2": zero(2), "models": {}}
    for m in models:
        vals = grid_values(m)
        rowsC = pair_table(vals, m, 0)
        entry = {"C_max_relerr": max(v[1] / v[0][0] for v in vals), "summary_C": summarize(rowsC, m.astar)}
        if m.beta0 is not None:
            R0 = m.residue()
            rowsQ = pair_table(vals, m, 1)
            entry["R0"] = [R0.real, R0.imag]
            entry["astar"] = m.astar
            entry["summary_Q"] = summarize(rowsQ, None)
            entry["Q_min"] = min(v[0][1] for v in vals)
            entry["Q_max_relerr"] = max(v[2] / abs(v[0][1]) for v in vals)
            # X = cross term: sign pattern and jump across alpha*
            Xs = [v[0][2] for v in vals]
            entry["X_min"], entry["X_max"] = min(Xs), max(Xs)
            # C - E (residue energy removed, cross term kept): pair defects
            CmE = [(v[0][0] - v[0][3],) for v in vals]
            vals2 = [((c[0],), v[1]) for c, v in zip(CmE, vals)]
            entry["summary_CminusE"] = summarize(pair_table(vals2, m, 0), m.astar)
            # blow-up constant: C(alpha) |alpha - alpha*| -> |R0|^2
            ds = (1e-3, 1e-4, 1e-5)
            entry["blowup"] = {f"{d:g}": [CQ(m, m.astar - d)[0] * d / abs(R0) ** 2,
                                          CQ(m, m.astar + d)[0] * d / abs(R0) ** 2] for d in ds}
            # Q continuity across alpha* and E closed form check
            entry["Q_across"] = [CQ(m, m.astar - d)[1] for d in (1e-3, 1e-5)] + \
                                [CQ(m, m.astar + d)[1] for d in (1e-5, 1e-3)]
            entry["X_across"] = [CQ(m, m.astar - d)[2] for d in (1e-3, 1e-5)] + \
                                [CQ(m, m.astar + d)[2] for d in (1e-5, 1e-3)]
            entry["E_jump_pred"] = 4 * (R0 ** 2).imag / m.g1
            entry["E_check"] = [(m.E(a), E_quad(m, a)) for a in (m.astar - 0.01, m.astar + 0.01)]
            entry["C_table"] = {f"{a:.4f}": CQ(m, a)[0] for a in
                                (0.76, m.astar - 0.01, m.astar - 0.001, m.astar + 0.001, m.astar + 0.01, 0.98)}
        res["models"][m.name] = entry
        log(f"{m.name}: {entry['summary_C']}  ({time.time() - t0:.0f} s)")
    (HERE / "a1_results.json").write_text(json.dumps(res, indent=1))
    return res


if __name__ == "__main__":
    run()
