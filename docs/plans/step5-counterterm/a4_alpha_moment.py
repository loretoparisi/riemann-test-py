"""A4: the alpha-direction (moment / Laplace view) of the counterterm C(alpha) (numerical evidence only, no proof).

C(alpha) = (1/2pi) int |H(1 - alpha + iy)|^2 dy,  H(s) = Gamma(s) (1/L(1 - 2s) - 1/L(1)),  alpha in (3/4, 1).

On a pole-free alpha-interval J, C(alpha) = int e^{-2 alpha t} dmu_J(t), dmu_J = |f_J(e^t)|^2 e^{2t} dt with
f_J(x) = (1/2pi) int x^{-(c+iy)} H(c+iy) dy (c = 1 - alpha, any alpha in J). Crossing a pole line alpha* = (1+b0)/2:

  f_L(x) - f_R(x) = Rz(x) := r x^{-s0} + conj(r) x^{-conj s0},   s0 = (1 - rho0)/2,  r = Res_{s0} H,
  (L = strip alpha < alpha*, R = strip alpha > alpha*), so mu_L - mu_R = (2 Re(f_R conj Rz) + |Rz|^2) e^{2t} dt.

  Exact signed relation (contour pinch, real chi): C_L(alpha) = C_R^cont(alpha) + 4 Re[ r H(2 - 2 alpha - s0) ],
  C_R^cont = analytic continuation of the right Laplace transform.  Local form:
  C(alpha) = |r|^2/|alpha - alpha*| + 2 Re(conj(r) h0) sgn(alpha* - alpha) + smooth,   h0 = regular part of H at s0.

Model: Lt = L(., chi_{-4}) (w - rho0)(w - conj rho0)/((w - rho1)(w - conj rho1)),  rho1 = 1/2 + i g1 (genuine zero),
rho0 = b0 + i g1.  Run: python docs/plans/step5-counterterm/a4_alpha_moment.py  (writes a4_results.json).
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.special import loggamma

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from riemann_lab import t3_pick as T  # noqa: E402

G1 = 6.020948904697596654
BETAS = (0.6, 0.7, 0.8)


class Shift(T.Model):
    """chi_{-4} with the genuine zero pair 1/2 +- i g1 moved to b0 +- i g1 (b0 = None: the genuine L)."""

    def __init__(self, b0=None, g1=G1):
        super().__init__("chi4", [] if b0 is None else [(b0, g1)])
        self.b0, self.g1 = b0, g1
        self.name = "chi4" if b0 is None else f"chi4-shift({b0:g},{g1:.6f})"

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        if self.b0 is None:
            return np.ones_like(w)
        r0, r1 = complex(self.b0, self.g1), complex(0.5, self.g1)
        return (w - r0) * (w - r0.conjugate()) / ((w - r1) * (w - r1.conjugate()))

    @property
    def astar(self):
        return (1 + self.b0) / 2

    @property
    def s0(self):
        return (1 - complex(self.b0, self.g1)) / 2


def C(model, alpha, n_gl=24, Y=45.0):
    return T.counterterm(model, float(alpha), Y=Y, n_gl=n_gl)


def circle_mean(fun, z0, rad=1e-3, n=64):
    th = 2 * np.pi * (np.arange(n) + 0.5) / n
    z = z0 + rad * np.exp(1j * th)
    return complex(np.mean(fun(z)))


def laurent(model):
    """(r, h0): residue and regular part of H at s0 (trapezoid on a circle, spectrally accurate)."""
    s0 = model.s0
    r = circle_mean(lambda z: (z - s0) * model.H(z), s0)
    h0 = circle_mean(model.H, s0)          # the pole term has zero circle mean
    return r, h0


def residue_formula(model):
    """r = -Gamma(s0)/(2 Lt'(rho0)), Lt'(rho0) = L(rho0) (rho0 - conj rho0)/((rho0 - rho1)(rho0 - conj rho1))."""
    r0, r1 = complex(model.b0, model.g1), complex(0.5, model.g1)
    Lr = complex(T.L_values("chi4", np.array([r0]))[0])
    dL = Lr * (r0 - r0.conjugate()) / ((r0 - r1) * (r0 - r1.conjugate()))
    return -np.exp(loggamma(model.s0)) / (2 * dL)


def D_jump(model, alpha):
    """4 Re[r H(2 - 2 alpha - s0)]: the exact left-minus-continued-right difference (alpha < alpha*)."""
    r, _ = laurent(model)
    return 4 * (r * complex(model.H(np.array([2 - 2 * alpha - model.s0]))[0])).real


# ------------------------------------------------------------------ inverse Mellin on each side
def f_line(model, c, x, Y=45.0, width=0.25, n_gl=24):
    """f(x) = (1/2pi) int x^{-(c+iy)} H(c+iy) dy for an array x > 0."""
    e = np.arange(-Y, Y + 1e-12, width)
    a, b = e[:-1], e[1:]
    xg, wg = T._GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    wt = ((b - a)[:, None] / 2 * wg[None, :]).ravel()
    h = model.H(c + 1j * y) * wt
    lx = np.log(np.asarray(x, float))[:, None]
    return (np.exp(-(c + 1j * y)[None, :] * lx) @ h) / (2 * math.pi)


def f_arith(x, nmax=200000):
    """Sum_n mu(n) chi(n)/n (e^{-x/n^2} - 1) + C (1 - e^{-x}), C = 1/L(1) = 4/pi (the Lean fM)."""
    n = np.arange(1, nmax + 1)
    mu = np.ones(nmax + 1, dtype=np.int64)
    is_p = np.ones(nmax + 1, bool)
    is_p[:2] = False
    for p in range(2, nmax + 1):
        if is_p[p]:
            is_p[2 * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    chi = np.where(n % 2 == 0, 0, np.where(n % 4 == 1, 1, -1))
    coef = mu[1:] * chi / n
    Cc = 4 / math.pi
    x = np.atleast_1d(np.asarray(x, float))
    return np.array([float(np.sum(coef * np.expm1(-xx / n.astype(float) ** 2))) + Cc * (-math.expm1(-xx)) for xx in x])


def moment_sides(model, dal=0.03, xs=(1e-3, 1e-2, 0.1, 1.0, 10.0, 100.0, 1e3, 1e4)):
    """f_L, f_R on lines alpha* -/+ dal; check f_L - f_R = Rz and the half-line each side sees."""
    a0 = model.astar
    cL, cR = 1 - (a0 - dal), 1 - (a0 + dal)
    x = np.array(xs, float)
    fL, fR = f_line(model, cL, x), f_line(model, cR, x)
    r, _ = laurent(model)
    s0 = model.s0
    Rz = r * x ** (-s0) + np.conj(r) * x ** (-np.conj(s0))
    env = 2 * abs(r) * x ** (-(1 - model.b0) / 2)          # |Rz| <= env
    return {"x": x.tolist(), "fL": np.abs(fL).tolist(), "fR": np.abs(fR).tolist(), "Rz_env": env.tolist(),
            "max_err_fL_minus_fR_minus_Rz": float(np.max(np.abs(fL - fR - Rz))),
            "max_Rz": float(np.max(np.abs(Rz)))}


# ------------------------------------------------------------------ defect structure
def defect_structure(model, ds=(0.002, 0.004, 0.008, 0.016, 0.032)):
    a0 = model.astar
    r, h0 = laurent(model)
    K, J = abs(r) ** 2, 2 * (np.conj(r) * h0).real
    rows = []
    for d in ds:
        cl, cr = C(model, a0 - d), C(model, a0 + d)
        Dl = D_jump(model, a0 - d)
        rows.append({"d": d, "C_left": cl, "C_right": cr, "K_over_d": K / d,
                     "B_left": cl - K / d, "B_right": cr - K / d,
                     # analytic continuation test: C_L - D - (pole of C_R^cont = -K/d) should equal B_R^cont
                     "CLminusD_plus_K_over_d": cl - Dl + K / d})
    # smoothness of the continued right part across alpha*: fit B_R on the right, compare on the left
    dd = np.array(ds)
    BR = np.array([x["B_right"] for x in rows])
    BRc = np.array([x["CLminusD_plus_K_over_d"] for x in rows])
    p = np.polyfit(np.concatenate([dd, -dd]), np.concatenate([BR, BRc]), 3)
    resid = float(np.max(np.abs(np.polyval(p, np.concatenate([dd, -dd])) - np.concatenate([BR, BRc]))))
    jump_fit = float(np.polyval(np.polyfit(dd, [x["B_left"] for x in rows], 2), 0)
                     - np.polyval(np.polyfit(dd, BR, 2), 0))
    return {"r": [r.real, r.imag], "r_formula": [residue_formula(model).real, residue_formula(model).imag],
            "h0": [h0.real, h0.imag], "K": K, "jump_pred_2J": 2 * J, "jump_fit": jump_fit,
            "rows": rows, "continuation_poly_resid": resid, "B_scale": float(np.max(np.abs(BR)))}


# ------------------------------------------------------------------ Pick detection window
def pick_window(model, hs=(0.005, 0.01, 0.025)):
    """For pairs (m - h, m + h), m = alpha* + d: the largest d (both signs) with C(m)^2 > C(a) C(b)."""
    a0 = model.astar
    out = []
    for h in hs:
        if a0 - 1.9 * h < 0.752 or a0 + 1.9 * h > 0.995:
            continue
        row = {"h": h}
        for side in (+1, -1):
            f = lambda d: C(model, a0 + side * d) ** 2 - C(model, a0 + side * d - h) * C(model, a0 + side * d + h)
            lo, hi = 1e-6, 0.9 * h
            if f(hi) > 0:
                row["dmax" + ("+" if side > 0 else "-")] = hi
                continue
            for _ in range(11):
                mid = math.sqrt(lo * hi)
                lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
            row["dmax" + ("+" if side > 0 else "-")] = lo
        out.append(row)
    return out


def one_sided_pick(model, gap=0.004, n=5):
    """Both nodes and every midpoint on one side of alpha* (zero-blind control): scaled lambda_min of the n-node Pick."""
    a0 = model.astar
    res = {}
    for side, (lo, hi) in (("left", (0.752, a0 - gap)), ("right", (a0 + gap, 0.99))):
        nodes = np.linspace(lo, hi, n)
        M = (nodes[:, None] + nodes[None, :]) / 2
        P = np.vectorize(lambda a: C(model, a))(M)
        d = 1 / np.sqrt(np.diag(P))
        res[side] = float(np.linalg.eigvalsh(P * d[:, None] * d[None, :])[0])
    return res


# ------------------------------------------------------------------ distributional log-convexity
def bump(u):
    """phi(u) = (1 - u^2)^4 on [-1, 1] and its second derivative."""
    v = 1 - u * u
    return v ** 4, -8 * v ** 3 + 48 * u * u * v ** 2


def weak_logconv(model, eps, n=48):
    """W(eps) = int log C(alpha) phi''((alpha - alpha*)/eps) d alpha / eps (>= 0 for a log-convex C).
    The singular part log(K/|u|) is integrated exactly (W_sing), the bounded remainder by Gauss-Legendre."""
    a0 = model.astar
    r, _ = laurent(model)
    K = abs(r) ** 2
    xg, wg = np.polynomial.legendre.leggauss(n)
    tot = 0.0
    for sgn in (-1, 1):
        u = (xg + 1) / 2 * sgn                       # u in (0, 1) or (-1, 0)
        a = a0 + eps * u
        rem = np.array([math.log(C(model, al)) for al in a]) - np.log(K / (eps * np.abs(u)))
        tot += float(np.sum(wg / 2 * rem * bump(u)[1])) / eps
    # int_{-1}^{1} log(K/(eps|u|)) phi''(u) du / eps = -(1/eps) int log|u| phi''(u) du  (the constants drop out)
    ug, wq = np.polynomial.legendre.leggauss(200)
    uu = (ug + 1) / 2
    # int_0^1 -log u phi''(u) du = -[log u phi'(u)]_0^1 + int phi'(u)/u du = int_0^1 phi'(u)/u du, phi'(u)/u = -8 v^3
    sing = 2 * float(np.sum(wq / 2 * (-8 * (1 - uu * uu) ** 3))) / eps
    return tot + sing, sing


def weak_threshold(model, eps_grid=(0.002, 0.005, 0.01, 0.02, 0.03, 0.045)):
    a0 = model.astar
    out = []
    for e in eps_grid:
        if a0 - e <= 0.751 or a0 + e >= 0.999:
            continue
        w, s = weak_logconv(model, e)
        out.append({"eps": e, "W": w, "W_sing": s})
    return out


# ------------------------------------------------------------------ genuine L: moment checks
def genuine_checks():
    m = Shift(None)
    xs = np.array([0.5, 2.0, 8.0])
    fa = f_arith(xs)
    fl = f_line(m, 1 - 0.9, xs).real
    al = np.array([0.80, 0.85, 0.90, 0.95])
    h = 0.01
    cm = []
    for a in al:
        v = [C(m, a + k * h) for k in range(4)]
        d1 = (v[1] - v[0]) / h
        d2 = (v[2] - 2 * v[1] + v[0]) / h ** 2
        d3 = (v[3] - 3 * v[2] + 3 * v[1] - v[0]) / h ** 3
        cm.append({"alpha": float(a), "C": v[0], "d1": d1, "d2": d2, "d3": d3})
    # small-x side of mu_R: f ~ (C - 1/L(3)) x, 1/L(3) = 32/pi^3
    x0 = np.array([1e-3, 1e-2])
    small = (f_line(m, 0.1, x0).real / x0).tolist()
    return {"x": xs.tolist(), "f_arith": fa.tolist(), "f_line": fl.tolist(),
            "cm_fd": cm, "f_over_x_small": small, "C_minus_invL3": 4 / math.pi - 32 / math.pi ** 3}


def run(out=HERE / "a4_results.json", log=print):
    t0 = time.time()
    res = {"genuine": genuine_checks()}
    log(f"genuine done {time.time() - t0:.0f}s")
    for b in BETAS:
        m = Shift(b)
        rb = {"astar": m.astar, "moments": moment_sides(m), "defect": defect_structure(m),
              "pick_window": pick_window(m), "one_sided": one_sided_pick(m), "weak": weak_threshold(m)}
        res[f"{b:g}"] = rb
        log(f"b0={b}: {time.time() - t0:.0f}s")
        out.write_text(json.dumps(res, indent=1))
    return res


if __name__ == "__main__":
    run()
