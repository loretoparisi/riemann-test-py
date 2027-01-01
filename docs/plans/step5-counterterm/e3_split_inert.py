"""E3: split / inert decomposition of the counterterm energy for chi = chi_{-4} (numerical evidence, not proof).

Exact identities (Euler products, Re w > 1; see e3_split_inert.md section 1):

    1/L(w) = A(w) B(w),   A(w) = prod_{p = 1 (4)} (1 - p^-w)   (split, signed mu(n_s)),
                          B(w) = prod_{p = 3 (4)} (1 + p^-w)   (inert, coefficients |mu(n_i)| >= 0),
    E3(u) = prod_{p = 3 (4)} (1 - p^-u)   (holomorphic, zero-free on Re u > 1),
    A(w)^2 = 1 / ((1 - 2^-w) zeta(w) L(w) E3(2w)) = 1 / ((1 - 2^-w) zeta_K(w) E3(2w)),
    B(w)^2 = (1 - 2^-w) zeta(w) E3(2w) / L(w),
    E3(2w)^2 = R(2w) E3(4w),  R(u) = L(u) / ((1 - 2^-u) zeta(u)).

A and B themselves have a square-root branch point at w = 1 (A ~ (w-1)^(1/2), B ~ (w-1)^(-1/2)) and at every odd-order
zero of zeta_K (A) or of zeta, L (B) in 1/2 < Re w < 1; only |A|^2, |B|^2 are single-valued there. Factor energies

    E_X(alpha) = (1/2pi) int |Gamma(1-alpha+iy)|^2 |X(2alpha-1-2iy)|^2 dy,   X in {A, B},

are computed from the moduli formulas. Models: true chi4 / zeta, planted zeros in L (as riemann_lab.t3_pick.Model) or in
zeta (same rational factor applied to zeta).
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.special import loggamma

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from riemann_lab import t3_pick as T  # noqa: E402
from riemann_lab.s33_gram import hurwitz, L4  # noqa: E402

LOG2 = math.log(2.0)


def _primes(n: int) -> np.ndarray:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = _primes(200_000)
P1 = PR[PR % 4 == 1].astype(float)
P3 = PR[PR % 4 == 3].astype(float)
P3_E3 = P3[P3 < 10_000]      # for |E3(4w)|, Re 4w >= 2: truncation error < 1e-5 relative, smooth in w


def planted_factor(w, planted):
    w = np.asarray(w, dtype=complex)
    f = np.ones_like(w)
    for b, g in planted:
        if g == 0:
            f = f * (w - b) / (w - 3.0)
        else:
            rho, a = complex(b, g), complex(3.0, g)
            f = f * (w - rho) * (w - rho.conjugate()) / ((w - a) * (w - a.conjugate()))
    return f


class SIModel:
    """zeta and L(chi_-4) with optional planted zeros (pL in L, pZ in zeta); moduli of the split / inert factors."""

    def __init__(self, pL=(), pZ=()):
        self.pL = tuple((float(b), float(g)) for b, g in pL)
        self.pZ = tuple((float(b), float(g)) for b, g in pZ)
        self.tm = T.Model("chi4", planted=self.pL)   # counterterm C(alpha) of the (planted) L
        self.name = "chi4" + "".join(f"+L({b:g},{g:g})" for b, g in self.pL) + "".join(
            f"+zeta({b:g},{g:g})" for b, g in self.pZ)

    def Lw(self, w):
        return L4(w) * planted_factor(w, self.pL)

    def Zw(self, w):
        return hurwitz(np.asarray(w, dtype=complex), 1.0) * planted_factor(w, self.pZ)

    @staticmethod
    def absE3(u, primes=P3_E3):
        """|E3(u)| by direct product (used for Re u >= 2; truncation error ~ sum_{p > 1e4} p^-Re u < 1e-5)."""
        u = np.asarray(u, dtype=complex)
        lp = np.log(primes)
        out = np.zeros(u.shape)
        for chunk in np.array_split(lp, max(1, len(lp) // 2000)):
            out += np.log(np.abs(1 - np.exp(-u[..., None] * chunk))).sum(axis=-1)
        return np.exp(out)

    def absE3_2w(self, w):
        """|E3(2w)| = |R(2w)|^(1/2) |E3(4w)|^(1/2), R(u) = L(u)/((1-2^-u) zeta(u)) for the TRUE L, zeta
        (E3 is an Euler factor, untouched by the planted zeros)."""
        w = np.asarray(w, dtype=complex)
        u = 2 * w
        R = L4(u) / ((1 - np.exp(-u * LOG2)) * hurwitz(u, 1.0))
        return np.sqrt(np.abs(R) * self.absE3(2 * u))

    def A2(self, w):
        w = np.asarray(w, dtype=complex)
        return 1.0 / (np.abs(1 - np.exp(-w * LOG2)) * np.abs(self.Zw(w)) * np.abs(self.Lw(w)) * self.absE3_2w(w))

    def B2(self, w):
        w = np.asarray(w, dtype=complex)
        return np.abs(1 - np.exp(-w * LOG2)) * np.abs(self.Zw(w)) * self.absE3_2w(w) / np.abs(self.Lw(w))

    def peaks(self, alpha):
        out = [(-g / 2, abs(alpha - 0.75)) for g in T.true_zeros("chi4") if abs(g) < 44]
        out += [(-g / 2, abs(alpha - 0.75)) for g in T.true_zeros("zeta") if abs(g) < 44]
        out += [(0.0, abs(alpha - 1.0))]
        for b, g in self.pL + self.pZ:
            d = abs(alpha - (1 + b) / 2)
            out += [(-g / 2, d), (g / 2, d)] if g else [(0.0, d)]
        return out


_GL = np.polynomial.legendre.leggauss(16)


def _panels(peaks, Y=20.0, width=0.5):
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
    return np.array(sorted(pts))


def energy(model: SIModel, which: str, alpha: float, Y: float = 20.0) -> float:
    """E_A, E_B, or E_AB (= unsubtracted |1/L|^2 energy) at alpha; tail |y| > Y is ~ e^{-pi Y} relative."""
    e = _panels(model.peaks(alpha), Y)
    a, b = e[:-1], e[1:]
    xg, wg = _GL
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    s = (1 - alpha) + 1j * y
    w = 1 - 2 * s
    g2 = np.abs(np.exp(loggamma(s))) ** 2
    if which == "A":
        v = model.A2(w)
    elif which == "B":
        v = model.B2(w)
    elif which == "AB":
        v = 1.0 / np.abs(model.Lw(w)) ** 2
    else:
        raise ValueError(which)
    return float(np.sum((b - a) / 2 * ((g2 * v) @ wg)) / (2 * math.pi))


def counterterm(model: SIModel, alpha: float) -> float:
    return T.counterterm(model.tm, alpha)


# ------------------------------------------------------------------ direct Euler products (Re w > 1)
def A_prod(w):
    w = np.asarray(w, dtype=complex)
    return np.exp(np.log(1 - np.exp(-w[..., None] * np.log(P1))).sum(axis=-1))


def B_prod(w):
    w = np.asarray(w, dtype=complex)
    return np.exp(np.log(1 + np.exp(-w[..., None] * np.log(P3))).sum(axis=-1))


def B_real(sig: float) -> float:
    """Inert Dirichlet series B(sig) = sum |mu(n_i)| n_i^-sig for real sig > 1 via the modulus formula."""
    return float(np.sqrt(SIModel().B2(np.array([sig + 0j]))[0]))


# ------------------------------------------------------------------ experiments
def log_convexity_scan(f, nodes):
    """min over node pairs (a<b, both in nodes, midpoint computed) of log f(a) + log f(b) - 2 log f(mid)
    (>= 0 for midpoint log-convex f). Returns (min defect, a, b)."""
    nodes = list(nodes)
    cache = {}

    def F(x):
        if x not in cache:
            cache[x] = f(x)
        return cache[x]

    best = (math.inf, None, None)
    for i in range(len(nodes)):
        for j in range(i + 1, len(nodes)):
            a, b = nodes[i], nodes[j]
            m = (a + b) / 2
            d = math.log(F(a)) + math.log(F(b)) - 2 * math.log(F(m))
            if d < best[0]:
                best = (d, a, b)
    return best


def close_pair(models, h=5e-3, eps=2e-6, astar=0.9225):
    """Two-node test straddling alpha*: a = alpha* - h, b = alpha* + h + eps (midpoint at distance eps/2 from alpha*).
    Returns log f(a) + log f(b) - 2 log f(mid) (< 0 = violation of midpoint log-convexity)."""
    a, b = astar - h, astar + h + eps
    out = {}
    for nm, m in models.items():
        row = {}
        for which in ("A", "B"):
            fa, fb, fm = (energy(m, which, x) for x in (a, b, (a + b) / 2))
            row[f"E_{which}"] = math.log(fa) + math.log(fb) - 2 * math.log(fm)
        out[nm] = row
    return out


def run(out_json: Path | None = None) -> dict:
    res = {}
    m0 = SIModel()
    # 1. identities at Re w > 1
    w = np.array([2.5 + 0j, 2.5 + 3.7j, 2.0 - 11.3j, 1.6 + 25.0j])
    res["identity_A2_prod_vs_formula_relerr"] = float(np.max(np.abs(np.abs(A_prod(w)) ** 2 / m0.A2(w) - 1)))
    res["identity_B2_prod_vs_formula_relerr"] = float(np.max(np.abs(np.abs(B_prod(w)) ** 2 / m0.B2(w) - 1)))
    wl = np.array([0.6 + 3.1j, 0.8 - 7.7j, 0.95 + 0.4j, 0.55 + 30.0j])
    res["identity_A2B2_eq_invL2_relerr_strip"] = float(np.max(np.abs(m0.A2(wl) * m0.B2(wl) * np.abs(L4(wl)) ** 2 - 1)))

    # 2. behaviour at alpha = 1 (w = 1): C finite, E_A ~ log, E_B ~ (1-alpha)^-2
    edge = {}
    for d in (1e-2, 1e-3, 1e-4):
        for sgn, lab in ((-1, "left"), (1, "right")):
            a = 1 + sgn * d
            edge[f"{lab}_{d:g}"] = {"C": counterterm(m0, a) if a < 1 else None,
                                    "E_A": energy(m0, "A", a), "E_B": energy(m0, "B", a)}
    res["edge_alpha1"] = edge

    # 3. Minkowski bound from inert positivity, alpha in (1, 2): sqrt(E_AB) <= B(2alpha-1) sqrt(E_A)
    mk = []
    for a in (1.02, 1.1, 1.3, 1.6):
        lhs, EA, Bv = energy(m0, "AB", a), energy(m0, "A", a), B_real(2 * a - 1)
        mk.append({"alpha": a, "E_AB": lhs, "E_A": EA, "B(2a-1)": Bv, "ratio_sqrt": math.sqrt(lhs / EA) / Bv})
    res["minkowski_alpha_gt_1"] = mk

    # 4. log-convexity on (3/4, 1) for several models
    nodes = [0.77, 0.81, 0.85, 0.89, 0.91, 0.95, 0.97, 0.985]
    models = {"true": SIModel(), "planted_L(0.845,1)": SIModel(pL=[(0.845, 1.0)]),
              "planted_zeta(0.845,1)": SIModel(pZ=[(0.845, 1.0)])}
    scans = {}
    for nm, m in models.items():
        row = {}
        for which in ("A", "B"):
            d, a, b = log_convexity_scan(lambda x, m=m, which=which: energy(m, which, x), nodes)
            row[f"E_{which}"] = {"min_defect": d, "a": a, "b": b}
        d, a, b = log_convexity_scan(lambda x, m=m: counterterm(m, x), nodes)
        row["C"] = {"min_defect": d, "a": a, "b": b}
        scans[nm] = row
    res["log_convexity_scan"] = scans
    res["alpha_star_planted"] = (1 + 0.845) / 2

    # 5. blow-up profile at alpha* = 0.9225 for the planted models
    prof = {}
    for nm in ("planted_L(0.845,1)", "planted_zeta(0.845,1)"):
        m = models[nm]
        prof[nm] = {f"{d:g}": {"E_A": energy(m, "A", 0.9225 + d), "E_B": energy(m, "B", 0.9225 + d)}
                    for d in (-1e-2, -1e-3, -1e-4, 1e-4, 1e-3, 1e-2)}
    res["profile_alpha_star"] = prof
    both = dict(models, **{"planted_L_and_zeta(0.845,1)": SIModel(pL=[(0.845, 1.0)], pZ=[(0.845, 1.0)])})
    res["close_pair_alpha_star"] = close_pair(both)
    res["close_pair_alpha_star_C"] = {nm: math.log(counterterm(m, 0.9175)) + math.log(counterterm(m, 0.927502))
                                      - 2 * math.log(counterterm(m, 0.922501)) for nm, m in both.items()}
    if out_json is not None:
        out_json.write_text(json.dumps(res, indent=1))
    return res


if __name__ == "__main__":
    r = run(Path(__file__).with_name("e3_results.json"))
    print(json.dumps(r, indent=1))
