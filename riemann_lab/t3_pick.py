"""Step 4 Track 3: Pick / complete-monotonicity diagnostics of the counterterm C(alpha) (numerical evidence, not proof).

For a Dirichlet L-function D(w) (one of the 12 S3.4 labels, optionally with planted off-line zeros),

    H(s) = Gamma(s) (1/D(1-2s) - 1/D(1)),     C(alpha) = (1/2pi) int_R |H(1-alpha+iy)|^2 dy,  alpha in (3/4, 1).

Under GRH, C is a two-sided Laplace transform of a positive density (Lean: `normF_eq_counterterm`), so the Pick matrix
P_jk = C((a_j+a_k)/2) is PSD on every finite node set (Lean: `counterterm_pick_psd_of_grh`) and C is completely
monotone in the variable alpha: (-1)^k C^(k)(alpha) >= 0.

Structural fact used throughout (proved in the Track 3 report, Plancherel on each line): whatever the zeros, on any
open alpha-interval J whose lines Re w = 2 alpha - 1 meet no zero of D, C restricted to J is again the Laplace transform
of a positive density (the norm of f minus the residues of the zeros crossed). So every Pick / CM test with all nodes
and midpoints inside one zero-free J passes, even if GRH fails. A zero at beta0 > 1/2 is visible only to node sets that
straddle alpha* = (1 + beta0)/2, where C has a 1/|alpha - alpha*| singularity.

Planted zeros (`Model(label, planted=[(beta0, gamma), ...])`): D(w) = L(w) prod (w - rho)(w - conj rho) /
((w - a)(w - conj a)), a = 3 + i gamma, a rational factor tending to 1 at infinity with zeros exactly at rho, conj rho
(a single factor (w - beta0)/(w - 3) when gamma = 0) and poles far to the right (zeros of 1/D at Re w = 3, i.e. Re s = -1, away from every line used here). For complex
characters only the zero at rho is required; we plant the conjugate pair anyway (a harder, symmetric control).

Nodes near 3/4 use the log-barrier coordinate u = -log(alpha - 3/4).
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from . import s34_decay as D34
from .s33_gram import hurwitz

LABELS = D34.LABELS


# ------------------------------------------------------------------ L(w, chi), vectorised
def L_values(label: str, w: np.ndarray) -> np.ndarray:
    """L(w, chi) = q^-w sum_{a=1}^{q} chi(a) zeta(w, a/q) (zeta(w) for label 'zeta'); |Im w| <= ~100."""
    w = np.asarray(w, dtype=complex)
    chi = D34.character(label)
    if chi is None:
        return hurwitz(w, 1.0)
    q = chi.q
    tot = np.zeros_like(w)
    for a in range(1, q):
        v = chi.values[a]
        if abs(v) > 1e-14:
            tot = tot + v * hurwitz(w, a / q)
    return np.exp(-w * math.log(q)) * tot


@lru_cache(maxsize=None)
def inv_L1(label: str) -> complex:
    from . import hlr
    with mp.workdps(30):
        return complex(hlr.inv_L1(D34.character(label)))


@lru_cache(maxsize=None)
def true_zeros(label: str, T: float = 120.0) -> tuple:
    """Ordinates gamma (signed) of the zeros 1/2 + i gamma with |gamma| <= T."""
    pos, neg = D34.zeros(label, T)
    return tuple(sorted([g for g in pos] + [-g for g in neg]))


class Model:
    """H(s) for label, with optional planted zeros [(beta0, gamma), ...] (beta0 in (1/2, 1), gamma >= 0)."""

    def __init__(self, label: str = "chi4", planted=()):
        self.label = label
        self.planted = tuple((float(b), float(g)) for b, g in planted)
        self.name = label + "".join(f"+planted({b:g},{g:g})" for b, g in self.planted)

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        f = np.ones_like(w)
        for b, g in self.planted:
            if g == 0:                                   # a single real zero
                f = f * (w - b) / (w - 3.0)
            else:
                rho, a = complex(b, g), complex(3.0, g)
                f = f * (w - rho) * (w - rho.conjugate()) / ((w - a) * (w - a.conjugate()))
        return f

    def D(self, w):
        return L_values(self.label, w) * self.factor(w)

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        inv1 = 0j if self.label == "zeta" else inv_L1(self.label) / complex(self.factor(np.array([1.0 + 0j]))[0])
        return np.exp(loggamma(s)) * (1 / self.D(1 - 2 * s) - inv1)

    def peaks(self, alpha: float, Y: float):
        """(y0, distance) of poles of H near the line Re s = 1 - alpha: zero rho = beta + i gamma of D gives a pole at
        s = (1 - rho)/2, i.e. y0 = -gamma/2 at distance |alpha - (1+beta)/2|."""
        out = [(-g / 2, abs(alpha - 0.75)) for g in true_zeros(self.label) if abs(g) / 2 < Y]
        for b, g in self.planted:
            d = abs(alpha - (1 + b) / 2)
            out += [(-g / 2, d), (g / 2, d)] if g else [(0.0, d)]
        return out


_GL = {n: np.polynomial.legendre.leggauss(n) for n in (16, 24, 32)}


def _panels(alpha: float, model: Model, Y: float, width: float) -> np.ndarray:
    pts = set(np.arange(-Y, Y + 1e-12, width).round(12).tolist())
    for y0, d in model.peaks(alpha, Y):
        d = max(d, 1e-9)
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        if -Y < y0 < Y:
            pts.add(y0)
    return np.array(sorted(pts))


def counterterm(model: Model, alpha: float, Y: float = 45.0, width: float = 0.5, n_gl: int = 24) -> float:
    """C(alpha) = (1/2pi) int_{-Y}^{Y} |H(1-alpha+iy)|^2 dy by composite Gauss-Legendre with panels graded towards the
    pole ordinates. Truncation |y| > Y costs ~ e^{-pi Y} relative (Gamma decay); quadrature ~1e-13 relative."""
    e = _panels(alpha, model, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    g = np.abs(model.H((1 - alpha) + 1j * y)) ** 2
    return float(np.sum((b - a) / 2 * (g @ wg)) / (2 * math.pi))


def counterterm_mp(model: Model, alpha, dps: int = 30, Y: float = 40.0) -> mp.mpf:
    """High-precision C(alpha) with mpmath (slow): used to cross-check double-precision values at selected nodes."""
    chi = D34.character(model.label)
    with mp.workdps(dps):
        alpha = mp.mpf(alpha)
        if chi is None:
            Lf = mp.zeta
            inv1 = mp.mpf(0)
        else:
            vals = [mp.mpc(v) for v in chi.values]
            Lf = lambda w: mp.dirichlet(w, vals)
            from . import hlr
            inv1 = hlr.inv_L1(chi)

        def fac(w):
            f = mp.mpf(1)
            for b, g in model.planted:
                if g == 0:
                    f *= (w - b) / (w - 3)
                else:
                    rho, a = mp.mpc(b, g), mp.mpc(3, g)
                    f *= (w - rho) * (w - mp.conj(rho)) / ((w - a) * (w - mp.conj(a)))
            return f
        inv1 = inv1 / fac(mp.mpf(1)) if chi is not None else inv1

        def integrand(y):
            s = (1 - alpha) + 1j * y
            w = 1 - 2 * s
            return abs(mp.gamma(s) * (1 / (Lf(w) * fac(w)) - inv1)) ** 2
        brk = sorted({float(y0) for y0, _ in model.peaks(float(alpha), Y)} | {-Y, 0.0, Y})
        brk = [mp.mpf(x) for x in brk if -Y <= x <= Y]
        return mp.quad(integrand, brk) / (2 * mp.pi)


# ------------------------------------------------------------------ nodes
def u_nodes(alpha_lo: float, alpha_hi: float, n: int) -> np.ndarray:
    """n nodes equally spaced in u = -log(alpha - 3/4) between alpha_lo and alpha_hi (dense near 3/4)."""
    u = np.linspace(-math.log(alpha_hi - 0.75), -math.log(alpha_lo - 0.75), n)
    return np.sort(0.75 + np.exp(-u))


# ------------------------------------------------------------------ Pick matrices and CM signs
def pick(Cf, nodes) -> np.ndarray:
    nodes = np.asarray(nodes, dtype=float)
    M = (nodes[:, None] + nodes[None, :]) / 2
    vals: dict = {}
    out = np.empty_like(M)
    for i in range(len(nodes)):
        for j in range(len(nodes)):
            key = float(M[i, j])  # exact key: rounding midpoints shifts alpha by up to 5e-14 (~1e-12 rel. in C)
            if key not in vals:
                vals[key] = Cf(key)
            out[i, j] = vals[key]
    return out


def scaled_eigs(P: np.ndarray) -> np.ndarray:
    """Eigenvalues of D^-1/2 P D^-1/2, D = diag P (PSD-ness unchanged)."""
    d = 1 / np.sqrt(np.diag(P))
    return np.linalg.eigvalsh(P * d[:, None] * d[None, :])


def pair_defect(Cf, a: float, b: float) -> float:
    """1 - C((a+b)/2)^2 / (C(a) C(b)): >= 0 for log-convex C (two-node Pick)."""
    return 1 - Cf((a + b) / 2) ** 2 / (Cf(a) * Cf(b))


def cm_signs(Cf, alpha: float, h: float = 2e-3, kmax: int = 3) -> list:
    """Finite-difference values of (-1)^k Delta_h^k C / h^k at alpha (forward differences, k = 1..kmax): >= 0 for a
    completely monotone C. Forward differences of a CM function are exactly >= 0 (no truncation sign error)."""
    v = [Cf(alpha + i * h) for i in range(kmax + 1)]
    out = []
    for k in range(1, kmax + 1):
        dk = sum((-1) ** (k - i) * math.comb(k, i) * v[i] for i in range(k + 1))
        out.append((-1) ** k * dk / h ** k)
    return out


def lambda_min(model: Model, nodes) -> float:
    return float(scaled_eigs(pick(lambda a: counterterm(model, a), nodes))[0])
