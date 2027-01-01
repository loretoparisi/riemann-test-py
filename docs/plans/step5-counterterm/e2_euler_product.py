"""E2 (Step 5 counterterm positivity): Euler-product approximants of 1/L(w, chi_-4). Numerical evidence only.

Setting (as in riemann_lab.t3_pick): H(s) = Gamma(s)(1/L(1-2s) - 1/L(1)), w = 1 - 2s, Re w = 2 alpha - 1,
C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy. Approximants replace 1/L by an entire (or Re w > 1/2 holomorphic),
zero-free-of-poles function E and 1/L(1) by E(1):

  'sharp'  E = 1/L_P(w)   = prod_{p<=P} (1 - chi(p) p^-w)                       (entire, zeros on Re w = 0)
  'smooth' E = prod_p (1 - chi(p) p^-w)^{exp(-p/P)}   (primes p <= 20P)         (holomorphic on Re w > 0)
  'ppow'   E = exp(-sum_{n<=X} chi(n) Lambda(n) / (n^w log n))                 (prime-power truncation =
           1/L_X * exp(+sum_{sqrt X < p <= X} p^-2w / 2 + ...): Conrad's sign/sqrt2 correction of the square terms;
           entire and zero-free)
  'gonek'  E = exp(-sum_{p^k <= X^2} v_X(p^k) chi(p)^k p^-kw / k),  v_X = 1 on n <= X, 2 - log n/log X on (X, X^2]
           (Selberg/Gonek-weighted hybrid, entire and zero-free)

For every variant H_E(s) = Gamma(s)(E(1-2s) - E(1)) is holomorphic on the strip 0 < Re s < 1/4 (and around s = 0,
where the subtraction kills the Gamma pole), with Gamma decay, so by Mellin-Plancherel C_E(alpha) = int_0^inf
|f_E(x)|^2 x^{1-2 alpha} dx with ONE f_E for all alpha: a Laplace transform of a positive measure, hence log-convex.
For 'sharp' f_P(x) = sum_{n | prod p} (mu chi)(n)/n (e^{-x/n^2} - e^{-x}) and C_P has a closed form (`exact_CP`).

Planted control: D = L(w)(1 - c 2^-w), c = 2^beta0 (a FAKE local factor at 2 with |c| > 1, zeros on Re w = beta0),
and the entire approximants E_K = G_K(w)/L(w), G_K = sum_{k<=K} (c 2^-w)^k (truncated local factor of 1/D).

Run: PYTHONPATH=<worktree> python docs/plans/step5-counterterm/e2_euler_product.py   (writes e2_results.json)
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.special import loggamma
from sympy import primerange

from riemann_lab import t3_pick as T

HERE = Path(__file__).resolve().parent
ALPHAS = (0.76, 0.8, 0.85, 0.9, 0.95)
PS = (10, 100, 1000, 10000, 100000)
SMOOTH_PS = (100, 1000, 10000)
PPOW_XS = (100, 1000, 10000, 100000)
GONEK_XS = (10, 30, 100, 300)
PMAX = 200_000

_PR = np.array(list(primerange(3, PMAX + 1)), float)
_CHI = np.where(_PR % 4 == 1, 1.0, -1.0)


def primes_chi(P):
    m = _PR <= P
    return _PR[m], _CHI[m]


def grid(Y=36.0, h=0.125, n=16):
    xg, wg = np.polynomial.legendre.leggauss(n)
    e = np.arange(-Y, Y + 1e-9, h)
    a, b = e[:-1], e[1:]
    y = ((b - a)[:, None] / 2 * xg + (b + a)[:, None] / 2).ravel()
    W = (np.repeat((b - a) / 2, n) * np.tile(wg, len(a)))
    return y, W


def _norm(alpha, y, W, logE, logE1):
    s = (1 - alpha) + 1j * y
    g = np.abs(np.exp(loggamma(s)) * (np.exp(logE) - np.exp(logE1))) ** 2
    return float(g @ W / (2 * math.pi))


# ------------------------------------------------------------------ closed form for small P (sharp)
def exact_CP(alpha, P):
    """C_P(alpha) = sum_{m,n} a_m a_n/(mn) Gamma(2-2a)[(m^-2+n^-2)^{2a-2} - (m^-2+1)^{2a-2} - (1+n^-2)^{2a-2} + 2^{2a-2}]."""
    p, c = primes_chi(P)
    n = np.array([1.0]); a = np.array([1.0])
    for q, cq in zip(p, c):
        n = np.concatenate([n, n * q]); a = np.concatenate([a, -cq * a])
    e = 2 * alpha - 2
    u = n ** -2.0
    K = (u[:, None] + u[None, :]) ** e - ((u + 1) ** e)[:, None] - ((u + 1) ** e)[None, :] + 2.0 ** e
    v = a / n
    return float(math.gamma(2 - 2 * alpha) * (v @ K @ v))


def CP_single(alpha, P, y=None, W=None):
    """Sharp C_P(alpha) by line quadrature (used for the log-convexity / Pick checks)."""
    if y is None:
        y, W = grid()
    w = np.concatenate([1 - 2 * ((1 - alpha) + 1j * y), [1.0 + 0j]])
    p, c = primes_chi(P)
    lg = np.zeros(len(w), complex)
    for i in range(0, len(p), 256):
        lg += np.log1p(-c[i:i + 256] * np.exp(-np.outer(w, np.log(p[i:i + 256])))).sum(1)
    return _norm(alpha, y, W, lg[:-1], lg[-1])


def ppow_single(alpha, X, y=None, W=None):
    """C for the prime-power truncation E_X = exp(-sum_{n<=X} chi(n) Lambda(n)/(n^w log n))."""
    if y is None:
        y, W = grid()
    w = np.concatenate([1 - 2 * ((1 - alpha) + 1j * y), [1.0 + 0j]])
    p, c = primes_chi(X)
    lg = np.zeros(len(w), complex)
    for i in range(0, len(p), 256):
        lg -= (c[i:i + 256] * np.exp(-np.outer(w, np.log(p[i:i + 256])))).sum(1)
    for k in range(2, 40):
        m = p ** k <= X
        if not m.any():
            break
        lg -= (np.exp(-k * np.outer(w, np.log(p[m]))) * (c[m] ** k / k)).sum(1)
    return _norm(alpha, y, W, lg[:-1], lg[-1])


# ------------------------------------------------------------------ one pass over primes: all variants, all P
def all_variants(alpha, y, W):
    w = np.concatenate([1 - 2 * ((1 - alpha) + 1j * y), [1.0 + 0j]])
    nP, nS, nG = len(PS), len(SMOOTH_PS), len(GONEK_XS)
    sharp = np.zeros((len(w), nP), complex)
    smooth = np.zeros((len(w), nS), complex)
    gon = np.zeros((len(w), nG), complex)
    ppw = np.zeros((len(w), len(PPOW_XS)), complex)
    for i in range(0, len(_PR), 256):
        p, c = _PR[i:i + 256], _CHI[i:i + 256]
        Z = np.exp(-np.outer(w, np.log(p)))
        A = np.log1p(-c * Z)
        Ws = (p[:, None] <= np.array(PS)[None, :]).astype(float)
        sharp += A @ Ws
        Pm = np.array(SMOOTH_PS, float)[None, :]
        Wsm = np.where(p[:, None] <= 20 * Pm, np.exp(-p[:, None] / Pm), 0.0)
        smooth += A @ Wsm
        X = np.array(GONEK_XS, float)[None, :]
        lp = np.log(p)[:, None]
        Wg = np.where(p[:, None] <= X, 1.0, np.where(p[:, None] <= X ** 2, 2 - lp / np.log(X), 0.0))
        gon -= (c * Z) @ Wg
        ppw -= (c * Z) @ (p[:, None] <= np.array(PPOW_XS)[None, :]).astype(float)
    # Gonek: prime powers k >= 2 (p <= X)
    for j, Xv in enumerate(GONEK_XS):
        p, c = primes_chi(Xv)
        for k in range(2, 40):
            n = p ** k
            m = n <= Xv ** 2
            if not m.any():
                break
            v = np.where(n[m] <= Xv, 1.0, 2 - np.log(n[m]) / math.log(Xv))
            gon[:, j] -= (np.exp(-k * np.outer(w, np.log(p[m]))) * (c[m] ** k * v / k)).sum(1)
    # prime powers p^k <= X, k >= 2
    for j, Xv in enumerate(PPOW_XS):
        p, c = primes_chi(math.isqrt(Xv))
        for k in range(2, 40):
            m = p ** k <= Xv
            if not m.any():
                break
            ppw[:, j] -= (np.exp(-k * np.outer(w, np.log(p[m]))) * (c[m] ** k / k)).sum(1)
    out = {}
    for nm, M, keys in (("sharp", sharp, PS), ("smooth", smooth, SMOOTH_PS), ("ppow", ppw, PPOW_XS),
                        ("gonek", gon, GONEK_XS)):
        out[nm] = {str(k): _norm(alpha, y, W, M[:-1, j], M[-1, j]) for j, k in enumerate(keys)}
    return out


# ------------------------------------------------------------------ planted control (fake local factor at 2)
class FakeFactor(T.Model):
    """D = L (1 - c 2^-w), c = 2^beta0: 1/D has poles at w = beta0 + 2 pi i k / log 2 (alpha* = (1+beta0)/2)."""

    def __init__(self, beta0=0.8):
        super().__init__("chi4")
        self.b0 = beta0
        self.name = f"chi4*(1-2^({beta0}-w))"

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        return 1 - 2.0 ** (self.b0 - w)

    def peaks(self, alpha, Y):
        out = super().peaks(alpha, Y)
        d = abs(alpha - (1 + self.b0) / 2)
        step = math.pi / math.log(2)
        return out + [(k * step, d) for k in range(-int(Y / step), int(Y / step) + 1)]


class GeomTrunc(T.Model):
    """E_K = G_K(w)/L(w), G_K = sum_{k<=K} (2^{beta0 - w})^k: entire in the strip, so C_K is log-convex."""

    def __init__(self, beta0=0.8, K=8):
        super().__init__("chi4")
        self.b0, self.K = beta0, K
        self.name = f"geom(K={K})"

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        z = 2.0 ** (self.b0 - w)
        G = np.ones_like(w)
        t = np.ones_like(w)
        for _ in range(self.K):
            t = t * z
            G = G + t
        return 1 / G


def planted(beta0=0.8):
    D = FakeFactor(beta0)
    Ks = (0, 4, 16, 32, 64, 128)
    al = (0.8, 0.85, 0.88, 0.92, 0.95)
    CD = {str(a): T.counterterm(D, a) for a in al}
    CK = {str(K): {str(a): T.counterterm(GeomTrunc(beta0, K), a) for a in al} for K in Ks}
    # growth rate of log C_K on the left vs prediction 2 (beta0 - sigma) log 2 per unit K
    rates = {}
    for a in al:
        s = 2 * a - 1
        lo, hi = CK["64"][str(a)], CK["128"][str(a)]
        rates[str(a)] = {"obs_dlogC_dK": math.log(hi / lo) / 64, "pred": 2 * (beta0 - s) * math.log(2) if s < beta0
                         else 0.0, "rel_err_K128": abs(hi - CD[str(a)]) / CD[str(a)]}
    astar = (1 + beta0) / 2
    a_, b_ = astar - 0.0301, astar + 0.0299          # midpoint astar - 1e-4, straddles the pole line
    dD = T.pair_defect(lambda x: T.counterterm(D, x), a_, b_)
    dK = {str(K): T.pair_defect(lambda x: T.counterterm(GeomTrunc(beta0, K), x), a_, b_) for K in (16, 64, 128)}
    return {"beta0": beta0, "alpha_star": astar, "C_D": CD, "C_K": CK, "rates": rates,
            "pair": {"a": a_, "b": b_, "defect_C_D": dD, "defect_C_K": dK}}


# ------------------------------------------------------------------ driver
def main():
    t0 = time.time()
    res = {"alphas": ALPHAS, "Ps": PS}
    y, W = grid()
    y2, W2 = grid(Y=30.0, h=0.0625)
    # quadrature sanity: closed form vs line quadrature; grid refinement
    res["exact_check"] = {f"P={P},a={a}": {"exact": exact_CP(a, P), "quad": CP_single(a, P, y, W)}
                          for P in (10, 30) for a in (0.76, 0.9)}
    res["grid_check"] = {f"P={P},a={a}": [CP_single(a, P, y, W), CP_single(a, P, y2, W2)]
                         for P in (10000,) for a in (0.76, 0.95)}
    Mt = T.Model("chi4")
    res["C_true"] = {str(a): T.counterterm(Mt, a) for a in ALPHAS}
    res["C_true_check"] = {str(a): [T.counterterm(Mt, a), T.counterterm(Mt, a, Y=40.0, width=0.25, n_gl=32)]
                           for a in (0.76,)}
    var = {}
    for a in ALPHAS:
        var[str(a)] = all_variants(a, y, W)
        print(f"alpha={a}: done ({time.time() - t0:.0f}s)", flush=True)
    res["variants"] = var
    # relative errors and empirical rates (sharp, fit on P = 1e3..1e5)
    rel, fit = {}, {}
    for a in ALPHAS:
        C = res["C_true"][str(a)]
        rel[str(a)] = {nm: {k: v / C - 1 for k, v in d.items()} for nm, d in var[str(a)].items()}
        e = np.array([abs(rel[str(a)]["sharp"][str(P)]) for P in (1000, 10000, 100000)])
        slope = np.polyfit(np.log([1e3, 1e4, 1e5]), np.log(e), 1)[0]
        s = 2 * a - 1
        pq = _PR[(_PR > math.sqrt(1e5)) & (_PR <= 1e5)]
        # Conrad bias: 1/L_P = E_P^ppow * exp(+sum_{sqrt P < p <= P} p^-2w / 2 + ...); |.|^2 factor at y = 0
        fit[str(a)] = {"slope_sharp": float(slope), "pred_exponent": 0.5 - s,
                       "conrad_bias_factor_y0_P1e5": float(np.exp(np.sum(pq ** (-2 * s)))),
                       "sharp_over_ppow_P1e5": var[str(a)]["sharp"]["100000"] / var[str(a)]["ppow"]["100000"]}
    res["rel_err"] = rel
    res["rates"] = fit
    # log-convexity / Pick of C_P (sharp) on nodes spanning (3/4, 1)
    nodes = T.u_nodes(0.752, 0.99, 7)
    pk = {}
    for P in (100, 10000):
        Pm = T.pick(lambda a: CP_single(a, P, y, W), nodes)
        ev = T.scaled_eigs(Pm)
        d = [1 - Pm[i, j] ** 2 / (Pm[i, i] * Pm[j, j]) for i in range(len(nodes)) for j in range(i + 1, len(nodes))]
        pk[str(P)] = {"min_scaled_eig": float(ev[0]), "min_pair_defect": float(min(d))}
    res["pick_CP"] = {"nodes": nodes.tolist(), **pk}
    print(f"pick done ({time.time() - t0:.0f}s)", flush=True)
    res["planted"] = planted(0.8)
    res["runtime_s"] = time.time() - t0
    (HERE / "e2_results.json").write_text(json.dumps(res, indent=1))
    print(json.dumps({k: res[k] for k in ("exact_check", "grid_check", "C_true", "C_true_check", "rates", "pick_CP")},
                     indent=1))
    for a in ALPHAS:
        print(a, {nm: {k: round(v, 4) for k, v in d.items()} for nm, d in rel[str(a)].items()})
    print(json.dumps(res["planted"], indent=1))
    print(f"runtime {res['runtime_s']:.0f}s")


if __name__ == "__main__":
    main()
