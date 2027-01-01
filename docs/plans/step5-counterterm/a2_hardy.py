"""A2: complex-analytic / Hardy-space renormalisations of the counterterm (numerical evidence, not proof).

Setting. chi = chi_{-4}, s = 1 - alpha + i y, w = 1 - 2s = (2 alpha - 1) - 2 i y, alpha in (3/4, 1).
  H(s) = Gamma(s) (1/D(w) - 1/D(1)),   C(alpha) = (1/2pi) int |H(1 - alpha + i y)|^2 dy.
Planted model (moves the genuine zero rho1 = 1/2 + i g1 off the line, no other change):
  D(w) = L(w) (w - rho0)(w - conj rho0) / ((w - rho1)(w - conj rho1)),  rho0 = beta0 + i g1,
so D has zeros rho0, conj rho0 (beta0 > 1/2) and H has poles on the line alpha* = (1 + beta0)/2 at y = -+ g1/2.

Candidates (all computed from one y-quadrature per alpha):
  orig      |H|^2                                           (the counterterm itself)
  G         |G|^2, G = H D(w) = Gamma(s)(1 - D(w)/D(1))     (entire: Hardy/Doetsch convexity)
  Lq(q)     |G|^2 |D(w)|^q, q in (-2, 0)                    (interpolates orig (q = -2) and G (q = 0))
  Lp(p)     |H|^p, p != 2                                   (L^p energies)
  ratio     |Gamma(s)(D(w + delta)/D(w) - D(1 + delta)/D(1))|^2, delta = 1/2
  outer     |Gamma(s)(1/D_out(w) - 1/D_out(1))|^2, D_out = D / B (B = Blaschke product of the off-line zeros in
            Re w > 1/2); D_out is the outer part, determined by |D| on Re w = 1/2 alone (checked by `jensen_defect`)
  logmean   K(alpha) = int log|H(1 - alpha + i y)| exp(-(y/6)^2) dy   (Littlewood / Jensen type; test convexity of K)

Midpoint test: defect(a, b) = 2 log E(m) - log E(a) - log E(b) (for logmean: 2K(m) - K(a) - K(b)); a positive defect
beyond the quadrature error is a violation of midpoint log-convexity (resp. convexity).

Run: PYTHONPATH=<repo> python docs/plans/step5-counterterm/a2_hardy.py   (writes a2_results.json next to this file)
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.special import loggamma

from riemann_lab import t3_pick as T
from riemann_lab.s33_gram import L4

HERE = Path(__file__).resolve().parent
G1 = 6.0209489046975966549          # first zero ordinate of L(s, chi_-4)
BETAS = (0.6, 0.7, 0.8)
QS = (-1.5, -1.0, -0.5, -0.25)
PS = (0.5, 1.0, 1.5, 3.0)
DELTA = 0.5
Y = 20.0                             # |Gamma|^2 ~ e^{-pi |y|}: truncation ~1e-27 relative
KW = 6.0                             # logmean weight width


def Lchi4(w):
    """L(w, chi_-4), with the exact value pi/4 at w = 1 (the Hurwitz sum has a removable 0/0 there)."""
    w = np.asarray(w, dtype=complex)
    one = np.abs(w - 1) < 1e-12
    out = L4(np.where(one, 2.0 + 0j, w))
    return np.where(one, math.pi / 4, out)


class PModel:
    """D = L(chi_-4) (beta0 None) or L with rho1 = 1/2 + i g1 moved to rho0 = beta0 + i g1."""

    def __init__(self, beta0: float | None = None):
        self.beta0 = beta0
        self.name = "genuine" if beta0 is None else f"planted({beta0:g})"
        self.astar = None if beta0 is None else (1 + beta0) / 2

    def _rat(self, w, num_re):
        r1 = complex(0.5, G1)
        r0 = complex(num_re, G1)
        return (w - r0) * (w - r0.conjugate()) / ((w - r1) * (w - r1.conjugate()))

    def D(self, w):
        w = np.asarray(w, dtype=complex)
        if self.beta0 is None:
            return Lchi4(w)
        return Lchi4(w) * self._rat(w, self.beta0)

    def B(self, w):
        """Blaschke product of the off-line zeros of D in the half-plane Re w > 1/2 (1 for genuine)."""
        w = np.asarray(w, dtype=complex)
        if self.beta0 is None:
            return np.ones_like(w)
        r0 = complex(self.beta0, G1)
        out = np.ones_like(w)
        for r in (r0, r0.conjugate()):
            out = out * (w - r) / (w - (1 - r.conjugate()))
        return out

    def D_out(self, w):
        """D / B: the rho0 pair reflected to 1 - conj(rho0) (zero-free in Re w > 1/2)."""
        w = np.asarray(w, dtype=complex)
        if self.beta0 is None:
            return Lchi4(w)
        return Lchi4(w) * self._rat(w, 1 - self.beta0)

    def tmodel(self):
        return T.Model("chi4") if self.beta0 is None else T.Model("chi4", planted=[(self.beta0, G1)])


def energies(model: PModel, alpha: float, n_gl: int = 24) -> dict:
    """All candidate energies at alpha (same graded panels as t3_pick, poles at y = -+ g1/2 on the planted line)."""
    e = T._panels(alpha, model.tmodel(), Y, 0.5)
    a, b = e[:-1], e[1:]
    xg, wg = T._GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    wt = ((b - a)[:, None] / 2 * wg[None, :]).ravel() / (2 * math.pi)
    s = (1 - alpha) + 1j * y
    w = 1 - 2 * s
    gam = np.exp(loggamma(s))
    Dw = model.D(w)
    D1 = complex(model.D(np.array([1.0 + 0j]))[0])
    H = gam * (1 / Dw - 1 / D1)
    G = gam * (1 - Dw / D1)
    aH2 = np.abs(H) ** 2
    out = {"orig": float(wt @ aH2), "G": float(wt @ np.abs(G) ** 2)}
    aD = np.abs(Dw)
    for q in QS:
        out[f"Lq({q:g})"] = float(wt @ (np.abs(G) ** 2 * aD ** q))
    for p in PS:
        out[f"Lp({p:g})"] = float(wt @ np.abs(H) ** p)
    Dd = model.D(w + DELTA)
    Dd1 = complex(model.D(np.array([1.0 + DELTA + 0j]))[0])
    out["ratio"] = float(wt @ np.abs(gam * (Dd / Dw - Dd1 / D1)) ** 2)
    Do = model.D_out(w)
    Do1 = complex(model.D_out(np.array([1.0 + 0j]))[0])
    out["outer"] = float(wt @ np.abs(gam * (1 / Do - 1 / Do1)) ** 2)
    out["logmean"] = float(2 * math.pi * wt @ (np.log(np.abs(H)) * np.exp(-(y / KW) ** 2)))
    return out


def energies_err(model, alpha):
    e1, e2 = energies(model, alpha, 24), energies(model, alpha, 32)
    return e1, {k: abs(e1[k] - e2[k]) + 1e-13 * abs(e1[k]) for k in e1}


def defect(E, Err, a, m, b, key):
    """(defect, error): positive defect beyond error = midpoint (log-)convexity violated."""
    if key == "logmean":
        d = 2 * E[m][key] - E[a][key] - E[b][key]
        err = 2 * Err[m][key] + Err[a][key] + Err[b][key]
    else:
        d = 2 * math.log(E[m][key]) - math.log(E[a][key]) - math.log(E[b][key])
        err = 2 * Err[m][key] / E[m][key] + Err[a][key] / E[a][key] + Err[b][key] / E[b][key]
    return d, err


GRID = tuple(round(0.7625 + 0.01 * k, 6) for k in range(22))       # 0.7625 .. 0.9725, avoids 0.80, 0.85, 0.90
STRADDLE_EPS = (-3e-3, -1e-3, 1e-3, 3e-3)
STRADDLE_H = (0.005, 0.01, 0.02)


def triples(model: PModel):
    """Global equally spaced triples on GRID, plus straddling triples m = alpha* + eps, (m - h, m + h)."""
    tr = []
    n = len(GRID)
    for j in range(n):
        for k in range(1, min(j, n - 1 - j) + 1):
            tr.append(("grid", GRID[j - k], GRID[j], GRID[j + k]))
    if model.astar is not None:
        for eps in STRADDLE_EPS:
            for h in STRADDLE_H:
                m = round(model.astar + eps, 10)
                tr.append(("straddle", round(m - h, 10), m, round(m + h, 10)))
    return tr


def analyse(model: PModel, log=print):
    tr = triples(model)
    alphas = sorted({x for t in tr for x in t[1:]})
    E, Err = {}, {}
    for a in alphas:
        E[a], Err[a] = energies_err(model, a)
    keys = list(E[alphas[0]].keys())
    res = {}
    for key in keys:
        worst = {"grid": (-math.inf, 0.0, None), "straddle": (-math.inf, 0.0, None)}
        nviol = {"grid": 0, "straddle": 0}
        for kind, a, m, b in tr:
            d, err = defect(E, Err, a, m, b, key)
            if d > err:
                nviol[kind] += 1
            if d > worst[kind][0]:
                worst[kind] = (d, err, (a, m, b))
        res[key] = {k: {"max_defect": worst[k][0], "err": worst[k][1], "at": worst[k][2], "violations": nviol[k]}
                    for k in worst if worst[k][2] is not None}
        res[key]["finite_near_astar"] = (None if model.astar is None else
                                         E[round(model.astar + 1e-3, 10)][key])
    log(f"{model.name}: {len(alphas)} alphas, {len(tr)} triples")
    return res, {repr(a): E[a] for a in alphas}


def jensen_defect(model: PModel, sigma0: float, T_line: float = 100.0, h: float = 0.05) -> dict:
    """Poisson-Jensen in Re w > 1/2 for F(w) = D(w)/(w + 1) (bounded there; trivial singular inner factor):
    J(sigma0) = log|F(sigma0)| - (1/pi) int P(sigma0, t) log|F(1/2 + i t)| dt = sum_{Re rho > 1/2} log|B_rho(sigma0)| <= 0,
    P(sigma0, t) = (sigma0 - 1/2)/((sigma0 - 1/2)^2 + t^2). The |t| > T tail is estimated with mean-zero log|L|
    (tail = -(2 x / pi)(log T + 1)/T, x = sigma0 - 1/2). Returns J, the Blaschke prediction, and the residual."""
    x = sigma0 - 0.5
    nodes, wts = np.polynomial.legendre.leggauss(16)
    edges = np.arange(-T_line, T_line + 1e-9, h)
    a, b = edges[:-1], edges[1:]
    t = (((b - a)[:, None] / 2) * nodes[None, :] + ((b + a)[:, None] / 2)).ravel()
    wt = ((b - a)[:, None] / 2 * wts[None, :]).ravel()
    wl = 0.5 + 1j * t
    logF = np.log(np.abs(model.D(wl))) - np.log(np.abs(wl + 1))
    P = x / (x * x + t * t) / math.pi
    poisson = float(wt @ (P * logF)) - (2 * x / math.pi) * (math.log(T_line) + 1) / T_line
    lhs = math.log(abs(complex(model.D(np.array([sigma0 + 0j]))[0]))) - math.log(sigma0 + 1)
    J = lhs - poisson
    pred = float(np.log(np.abs(model.B(np.array([sigma0 + 0j]))[0])))
    return {"sigma0": sigma0, "J": J, "blaschke": pred, "residual": J - pred}


def fe_gamma_check(ws=(0.7 - 5j, 0.6 + 13j, 0.9 - 21j)) -> float:
    """Functional-equation partner: |L(w)| / |L(1 - conj w)| equals the explicit gamma ratio |g(1 - w)/g(w)|,
    g(w) = (pi/4)^{-(w+1)/2} Gamma((w+1)/2) (chi_-4 odd, root number 1). Returns the max relative error."""
    worst = 0.0
    for w in ws:
        w = complex(w)
        lhs = abs(complex(L4(np.array([w]))[0])) / abs(complex(L4(np.array([1 - w.conjugate()]))[0]))
        lg = lambda z: -(z + 1) / 2 * math.log(math.pi / 4) + complex(loggamma(np.array([(z + 1) / 2]))[0])
        rhs = abs(np.exp(lg(1 - w) - lg(w)))
        worst = max(worst, abs(lhs / rhs - 1))
    return worst


def main():
    t0 = time.time()
    out = {"analyse": {}, "values": {}, "jensen": {}, "fe_gamma_relerr": fe_gamma_check()}
    for m in [PModel()] + [PModel(b) for b in BETAS]:
        res, vals = analyse(m)
        out["analyse"][m.name] = res
        out["values"][m.name] = vals
        out["jensen"][m.name] = [jensen_defect(m, s0) for s0 in (1.5, 2.0, 3.0)]
    out["runtime_s"] = time.time() - t0
    (HERE / "a2_results.json").write_text(json.dumps(out, indent=1))
    keys = list(out["analyse"]["genuine"].keys())
    print(f"{'candidate':12s}" + "".join(f"{n:>34s}" for n in out["analyse"]))
    for k in keys:
        row = f"{k:12s}"
        for n, r in out["analyse"].items():
            g = r[k]["grid"]
            st = r[k].get("straddle")
            cell = f"g{g['violations']}:{g['max_defect']:+.1e}"
            if st:
                cell += f" s{st['violations']}:{st['max_defect']:+.1e}"
            row += f"{cell:>34s}"
        print(row)
    for n, js in out["jensen"].items():
        print(n, [(j["sigma0"], round(j["J"], 5), round(j["blaschke"], 5), f"{j['residual']:+.1e}") for j in js])
    print("FE gamma ratio rel err", out["fe_gamma_relerr"], "runtime", round(out["runtime_s"], 1))


if __name__ == "__main__":
    sys.exit(main())
