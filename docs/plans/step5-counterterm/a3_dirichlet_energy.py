"""A3: arithmetic / Dirichlet-series energies for the counterterm C^E(alpha) of L(s, chi_{-4}) (numerical evidence only).

Setting (Lean: Counterterm.lean, CountertermConverse.lean, CountertermPickF.lean, GRHToNorm.lean):

    f(x)  = sum_n mu chi(n)/n (e^{-x/n^2} - 1) + C (1 - e^{-x})   (fM = Mt - C g,  C = 1/L(1, chi)),
    H(s)  = Gamma(s) (1/L(1-2s) - C)  (Mellin transform of f on -1 < Re s < min_rho (1-beta)/2),
    C^E(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy,  w = 1 - 2s,  Re w = 2 alpha - 1.

Candidates tested here:

(i)  smoothed Dirichlet series D_X(w) = sum mu chi(n) n^{-w} e^{-n/X} (entire in w),
     H_X(s) = Gamma(s) (D_X(1-2s) - D_X(1)),   C_X(alpha) = (1/2pi) int |H_X|^2 dy.
     C_X is the weighted x-norm of an explicit function f_X, hence log-convex in alpha for every X (any zeros).
(ii) Montgomery-Vaughan diagonal S(sigma) = sum |mu chi(n)|^2 n^{-2 sigma} = zeta(2s)/(zeta(4s)(1 + 2^{-2s})), ratio C/S.
(iii) sign of f(x) as x -> infinity (the zero-sensitive end in the Lean normalisation).
(iv) planted zero: the genuine pair rho1 = 1/2 +- i gamma1 of L is MOVED to rho0 = beta0 +- i gamma1:
     1/L_pl(w) = (1/L(w)) (w - rho1)(w - rho1bar) / ((w - rho0)(w - rho0bar)).
     Its smoothed series D^pl_X(w) = (1/2 pi i) int_(kappa) Gamma(z) X^z / L_pl(w+z) dz is computed as
     D_X(w) + G(w) + sum of the residue terms of G = 1/L_pl - 1/L (exact up to the far zeros / Gamma-pole tail).
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from riemann_lab import t3_pick as T

LABEL = "chi4"
GAMMA1 = 6.020948904697596
C1 = complex(T.inv_L1(LABEL))                     # 1/L(1, chi_{-4}) = 4/pi


def L(w):
    w = np.asarray(w, dtype=complex)
    at1 = np.abs(w - 1) < 1e-9                        # Hurwitz formula divides by w - 1; L(1, chi_{-4}) = pi/4
    with np.errstate(all="ignore"):
        v = T.L_values(LABEL, np.where(at1, 2.0 + 0j, w))
    return np.where(at1, 1 / C1, v)


def Lprime(w, h: float = 1e-5):
    w = np.asarray(w, dtype=complex)
    return (L(w + h) - L(w - h)) / (2 * h)


@lru_cache(maxsize=None)
def zeros(Tmax: float = 60.0) -> tuple:
    """Signed ordinates of the nontrivial zeros 1/2 + i gamma, |gamma| <= Tmax."""
    return tuple(g for g in T.true_zeros(LABEL) if abs(g) <= Tmax)


# ------------------------------------------------------------------ planted (moved) zero
class Moved:
    """1/L_pl = (1/L) F,  F(w) = (w - rho1)(w - rho1bar)/((w - rho0)(w - rho0bar)); beta0 = None gives L itself."""

    def __init__(self, beta0=None):
        self.beta0 = beta0
        self.rho1 = complex(0.5, GAMMA1)
        self.rho0 = None if beta0 is None else complex(beta0, GAMMA1)
        self.alpha_star = None if beta0 is None else (1 + beta0) / 2

    def F(self, w):
        w = np.asarray(w, dtype=complex)
        if self.rho0 is None:
            return np.ones_like(w)
        r1, r0 = self.rho1, self.rho0
        return (w - r1) * (w - r1.conjugate()) / ((w - r0) * (w - r0.conjugate()))

    def invL(self, w):
        return self.F(w) / L(w)

    def C(self):
        return complex(self.invL(np.array([1.0 + 0j]))[0])

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        return np.exp(loggamma(s)) * (self.invL(1 - 2 * s) - self.C())

    def peaks(self, alpha):
        out = [(-g / 2, abs(alpha - 0.75)) for g in zeros(60.0)]
        if self.rho0 is not None:
            d = abs(alpha - self.alpha_star)
            out += [(-GAMMA1 / 2, d), (GAMMA1 / 2, d)]
        return out

    # residues of G = 1/L_pl - 1/L = (F - 1)/L at its poles (for the smoothed-series correction)
    def G_poles(self):
        if self.rho0 is None:
            return []
        out = []
        r1, r0 = self.rho1, self.rho0
        for r0s in (r0, r0.conjugate()):
            other = r0.conjugate() if r0s == r0 else r0
            res = (r0s - r1) * (r0s - r1.conjugate()) / (r0s - other) / complex(L(np.array([r0s]))[0])
            out.append((r0s, res))                                   # new poles of 1/L_pl
        for g in zeros(60.0):
            rho = complex(0.5, g)
            lp = complex(Lprime(np.array([rho]))[0])
            Fr = complex(self.F(np.array([rho]))[0])
            out.append((rho, (Fr - 1) / lp))                          # = -1/L'(rho1) at rho1 (F(rho1) = 0)
        return out


# ------------------------------------------------------------------ smoothed Dirichlet series
@lru_cache(maxsize=None)
def mu_chi(nmax: int) -> np.ndarray:
    """mu(n) chi_{-4}(n) for 0 <= n <= nmax (index 0 unused)."""
    mu = np.ones(nmax + 1, dtype=np.int64)
    mu[0] = 0
    sieve = np.ones(nmax + 1, dtype=bool)
    for p in range(2, nmax + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    n = np.arange(nmax + 1)
    chi = np.where(n % 4 == 1, 1, np.where(n % 4 == 3, -1, 0))
    return mu * chi


def D_X(w, X: float, cut: float = 32.0, block: int = 4000) -> np.ndarray:
    """sum_{n <= cut X} mu chi(n) n^{-w} e^{-n/X} (e^{-cut} ~ 1e-14 tail)."""
    w = np.asarray(w, dtype=complex).ravel()
    nmax = int(cut * X) + 1
    a = mu_chi(nmax).astype(float)
    n = np.arange(nmax + 1, dtype=float)
    idx = np.nonzero(a)[0]
    coef = a[idx] * np.exp(-n[idx] / X)
    logn = np.log(n[idx])
    out = np.zeros(w.shape, dtype=complex)
    for k in range(0, len(idx), block):
        ln = logn[k:k + block]
        out += np.exp(-np.outer(w, ln)) @ coef[k:k + block]
    return out


def residue_tail(w, X: float, poles, f_shift, kmax: int = 1) -> np.ndarray:
    """sum_poles res * Gamma(rho - w) X^{rho - w} + sum_{k=1..kmax} (-1)^k/k! X^{-k} f_shift(w - k).
    kmax = 1: the k = 2 Gamma pole meets the trivial zero w = -1 of L(., chi_{-4}) (a double pole); it and the trivial
    zeros contribute O(X^{-1-Re w}) and are dropped."""
    w = np.asarray(w, dtype=complex)
    out = np.zeros_like(w)
    lx = math.log(X)
    for rho, res in poles:
        z = rho - w
        out += res * np.exp(loggamma(z) + z * lx)
    for k in range(1, kmax + 1):
        out += (-1) ** k / math.factorial(k) * X ** (-k) * f_shift(w - k)
    return out


def D_X_model(model: Moved, w, X: float) -> np.ndarray:
    """Smoothed series of 1/L_pl: D_X + G + residue terms of G (exact Mellin-Barnes shift, far tail dropped)."""
    w = np.asarray(w, dtype=complex)
    base = D_X(w, X).reshape(w.shape)
    if model.rho0 is None:
        return base
    G = lambda u: model.invL(u) - 1 / L(u)
    return base + G(w) + residue_tail(w, X, model.G_poles(), G)


def D_X_explicit(w, X: float) -> np.ndarray:
    """Explicit formula for the genuine D_X: 1/L(w) + sum_rho Gamma(rho - w) X^{rho - w}/L'(rho) + Gamma-pole terms."""
    w = np.asarray(w, dtype=complex)
    poles = [(complex(0.5, g), 1 / complex(Lprime(np.array([complex(0.5, g)]))[0])) for g in zeros(60.0)]
    return 1 / L(w) + residue_tail(w, X, poles, lambda u: 1 / L(u))


# ------------------------------------------------------------------ energies
_XG, _WG = np.polynomial.legendre.leggauss(24)


def _grid(alpha, peaks, Y=14.0, width=0.5):
    pts = set(np.arange(-Y, Y + 1e-12, width).round(12).tolist())
    for y0, d in peaks:
        d = max(d, 1e-9)
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        if -Y < y0 < Y:
            pts.add(y0)
    e = np.array(sorted(pts))
    a, b = e[:-1], e[1:]
    y = ((b - a)[:, None] / 2) * _XG[None, :] + ((b + a)[:, None] / 2)
    wts = ((b - a)[:, None] / 2) * _WG[None, :]
    return y.ravel(), wts.ravel()


def energy(Hfun, alpha, peaks) -> float:
    """(1/2pi) int_{-14}^{14} |Hfun(1 - alpha + iy)|^2 dy (Gamma decay: tail < 1e-15 relative)."""
    y, wt = _grid(alpha, peaks)
    return float(np.sum(wt * np.abs(Hfun((1 - alpha) + 1j * y)) ** 2) / (2 * math.pi))


def CE(model: Moved, alpha) -> float:
    return energy(model.H, alpha, model.peaks(alpha))


def common_peaks(alpha, betas=(0.6, 0.7, 0.8)):
    """Grid refinement points for all planted models at once (lets D_X be cached across models)."""
    out = Moved().peaks(alpha)
    for b in betas:
        d = abs(alpha - (1 + b) / 2)
        out += [(-GAMMA1 / 2, d), (GAMMA1 / 2, d)]
    return out


_DX_CACHE: dict = {}


def D_X_cached(w, X):
    key = (float(X), w.tobytes())
    if key not in _DX_CACHE:
        _DX_CACHE.clear() if len(_DX_CACHE) > 64 else None
        _DX_CACHE[key] = D_X(w, X).reshape(w.shape)
    return _DX_CACHE[key]


def D_X_model_c(model: Moved, w, X):
    base = D_X_cached(w, X)
    if model.rho0 is None:
        return base
    G = lambda u: model.invL(u) - 1 / L(u)
    return base + G(w) + residue_tail(w, X, model.G_poles(), G)


def CX(model: Moved, alpha, X: float, peaks=None) -> float:
    """Truncated energy C_X(alpha) of the smoothed series (genuine or planted)."""
    cX = complex(D_X_model(model, np.array([1.0 + 0j]), X)[0])
    Hf = lambda s: np.exp(loggamma(s)) * (D_X_model_c(model, 1 - 2 * s, X) - cX)
    return energy(Hf, alpha, common_peaks(alpha) if peaks is None else peaks)


def growth_energy(model: Moved, alpha, X: float) -> float:
    """(1/2pi) int |Gamma(s)|^2 |T_X(w)|^2 dy, T_X = residue terms of the planted pair rho0, rho0bar only
    (the part of D^pl_X - 1/L_pl of size X^{beta0 - Re w}, growing iff Re w < beta0)."""
    poles = model.G_poles()[:2]
    Hf = lambda s: np.exp(loggamma(s)) * residue_tail(1 - 2 * s, X, poles, lambda u: 0 * u, kmax=0)
    return energy(Hf, alpha, common_peaks(alpha))


def pick_ratio(Cf, a, b) -> float:
    """C(m)^2 / (C(a) C(b)), m = (a+b)/2; Pick (midpoint log-convexity) holds iff <= 1."""
    m = (a + b) / 2
    return Cf(m) ** 2 / (Cf(a) * Cf(b))


# ------------------------------------------------------------------ (ii) Montgomery-Vaughan diagonal
def S_diag(sigma) -> float:
    """sum_{n odd squarefree} n^{-2 sigma} = zeta(2 sigma) / (zeta(4 sigma) (1 + 2^{-2 sigma}))."""
    return float(mp.zeta(2 * sigma) / (mp.zeta(4 * sigma) * (1 + mp.mpf(2) ** (-2 * sigma))))


# ------------------------------------------------------------------ (iii) f(x) at large x
def f_x(x, cut: float = 40.0) -> np.ndarray:
    """f(x) = sum_{n <= N} mu chi(n)/n (e^{-x/n^2} - 1) + C (1 - e^{-x}), N = cut sqrt(max x)."""
    x = np.atleast_1d(np.asarray(x, dtype=float))
    N = int(cut * math.sqrt(x.max())) + 10
    a = mu_chi(N).astype(float)
    idx = np.nonzero(a)[0]
    n = idx.astype(float)
    c = a[idx] / n
    out = np.empty_like(x)
    for i, xv in enumerate(x):
        out[i] = np.dot(c, np.expm1(-xv / n ** 2)) + C1.real * (-math.expm1(-xv))
    return out


def f_x_zero_expansion(x, Tmax: float = 60.0) -> np.ndarray:
    """Leading large-x expansion f(x) ~ sum_rho Gamma(s_rho) x^{-s_rho} / (2 L'(rho)), s_rho = (1 - rho)/2."""
    x = np.atleast_1d(np.asarray(x, dtype=float))
    out = np.zeros(x.shape, dtype=complex)
    for g in zeros(Tmax):
        rho = complex(0.5, g)
        s = (1 - rho) / 2
        lp = complex(Lprime(np.array([rho]))[0])
        out += np.exp(loggamma(s) - s * np.log(x)) / (2 * lp)
    return out.real


def sign_changes(v) -> int:
    s = np.sign(v)
    s = s[s != 0]
    return int(np.sum(s[1:] != s[:-1]))


# ------------------------------------------------------------------ driver
def run(Xs=(30, 300, 3000), betas=(0.6, 0.7, 0.8), Xs_left=(300, 3000, 30000)) -> dict:
    res = {}
    g = Moved()
    # (iv)+(i): C^E and C_X Pick ratios at nodes straddling alpha*, planted and genuine
    for b0 in betas:
        m = Moved(b0)
        s = m.alpha_star
        a, b = s - 0.02, s + 0.03                         # midpoint alpha* + 0.005
        row = {"alpha_star": s, "nodes": [a, b],
               "CE_pl": [CE(m, a), CE(m, (a + b) / 2), CE(m, b)],
               "pick_CE_pl": pick_ratio(lambda t: CE(m, t), a, b),
               "pick_CE_genuine": pick_ratio(lambda t: CE(g, t), a, b)}
        for X in Xs:
            row[f"X={X}"] = {"pick_CX_pl": pick_ratio(lambda t: CX(m, t, X), a, b),
                             "pick_CX_genuine": pick_ratio(lambda t: CX(g, t, X), a, b),
                             "CX_pl": [CX(m, a, X), CX(m, (a + b) / 2, X), CX(m, b, X)]}
        res[f"beta0={b0}"] = row
    # (i) divergence of C_X left of the pole: node alpha = 0.76 (Re w = 0.52 < beta0)
    lo = 0.76
    res["left_node_0.76"] = {}
    for b0 in betas:
        m = Moved(b0)
        ce = CE(m, lo)
        res["left_node_0.76"][f"beta0={b0}"] = {
            "CE_pl": ce, "exponent_2(beta0-sigma)": 2 * (b0 - (2 * lo - 1)),
            **{f"X={X}": {"CX_pl": CX(m, lo, X), "excess": CX(m, lo, X) - ce,
                          "growth_energy": growth_energy(m, lo, X)} for X in Xs_left}}
    # (i) genuine convergence C_X -> C^E
    res["genuine_CX"] = {f"alpha={al}": {"CE": CE(g, al), **{f"X={X}": CX(g, al, X) for X in Xs}}
                         for al in (0.8, 0.9)}
    # (ii) ratio C/S
    al = np.linspace(0.76, 0.98, 12)
    res["ratio_C_over_S_genuine"] = [CE(g, t) / S_diag(2 * t - 1) for t in al]
    m7 = Moved(0.7)
    res["ratio_C_over_S_planted_0.7"] = {f"{t:.4f}": CE(m7, t) / S_diag(2 * t - 1)
                                         for t in (0.80, 0.84, 0.849, 0.8499, 0.86, 0.90)}
    # (iii) sign of f at large x
    x = np.exp(np.linspace(math.log(10.0), math.log(1e8), 400))
    fx = f_x(x)
    fz = f_x_zero_expansion(x)
    big = x > 1e3
    res["f_sign"] = {"sign_changes": sign_changes(fx), "frac_positive": float(np.mean(fx > 0)),
                     "predicted_changes_from_gamma1": (math.log(1e8) - math.log(10.0)) * GAMMA1 / (2 * math.pi),
                     "max_rel_err_zero_expansion_x>1e3": float(np.max(np.abs(fx[big] - fz[big])) /
                                                               np.max(np.abs(fx[big])))}
    return res


if __name__ == "__main__":
    import json
    import pathlib
    import time
    t0 = time.time()
    out = run()
    out["seconds"] = time.time() - t0
    p = pathlib.Path(__file__).with_name("a3_results.json")
    p.write_text(json.dumps(out, indent=1, default=float))
    print(json.dumps(out, indent=1, default=float))
