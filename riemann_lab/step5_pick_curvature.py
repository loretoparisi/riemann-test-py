"""Step 5 (Gram cutoff): curvature probe of the counterterm metric (numerical evidence only, no proof).

C(alpha) = (1/2pi) int_R |H(1 - alpha + iy)|^2 dy,  H(s) = Gamma(s) (1/D(1 - 2s) - 1/D(1))   (D = L(., chi_-4), planted
variants from `t3_pick.Model`; for zeta H(s) = Gamma(s)/zeta(1 - 2s), i.e. Lean `Hzeta` / `countertermZeta`).

Metric  g(alpha) = (log C)''(alpha)   (smooth local PickHypF <=> g >= 0), viewed as the y-invariant conformal metric
g(alpha) (d alpha^2 + dy^2) on the strip; Gaussian curvature  K(alpha) = -(log g)''(alpha) / (2 g(alpha)).

Hyperbolic reference (exact): the half-plane Pick kernel 1/(a + b), i.e. C(alpha) = c / (alpha - a0), gives
g = 1/(alpha - a0)^2 (Poincare metric) and K = -1 exactly; more generally C = c (alpha - a0)^-p gives K = -1/p
(Bergman kernel 1/(a+b)^2: K = -1/2).  With the Kahler normalisation h = d d-bar log C = g/4 one gets 4K instead.

Derivatives are exact (no finite differences in alpha): with sigma = 1 - alpha, F_k(sigma) = int |H^(k)(sigma+iy)|^2 dy,
  d/dsigma F_0 = 2 int Re(H' conj H),   F_0'' = 4 F_1,   F_0''' = 8 int Re(H'' conj H'),   F_0'''' = 16 F_2
(Cauchy-Riemann: (d_sigma^2 + d_y^2)|f|^2 = 4|f'|^2 and int d_y^2 = 0).  H', H'' come from a Cauchy trapezoid rule on
circles of radius r = min(0.2, dist(s, poles)/4) with 24 points (error ~ 4^-24 relative).
"""
from __future__ import annotations

import math

import numpy as np

from . import t3_pick as T

_GL = {n: np.polynomial.legendre.leggauss(n) for n in (12, 16, 24)}
M_CAUCHY = 24


class Probe:
    """Wraps a `t3_pick.Model` (label, planted zeros) with the pole list of H."""

    def __init__(self, label: str = "chi4", planted=(), mirror: bool = True):
        pl = list(planted)
        if mirror:                                   # functional-equation mirror 1 - conj(rho)
            pl += [(1 - b, g) for b, g in planted]
        self.model = T.Model(label, pl)
        self.label, self.planted = label, tuple(planted)
        self.name = label + "".join(f"+planted({b:g},{g:g})" for b, g in planted) + ("+FE" if mirror and planted else "")
        poles = [0.25 - 0.5j * g for g in T.true_zeros(label)]
        for b, g in pl:
            poles += [(1 - b) / 2 - 0.5j * g, (1 - b) / 2 + 0.5j * g]
        poles += [-1.0 + 0j, -2.0 + 0j]               # Gamma poles (s = 0 is removable)
        self.poles = np.array(poles, dtype=complex)
        self.H = self.model.H

    def singular_alphas(self):
        return sorted({0.75} | {(1 + b) / 2 for b, _ in self.planted})


def _nodes(probe: Probe, alpha: float, Y: float, width: float, n_gl: int):
    e = T._panels(alpha, probe.model, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    w = ((b - a)[:, None] / 2 * wg[None, :]).ravel()
    return y, w


def H_derivs(probe: Probe, s: np.ndarray, chunk: int = 1500):
    """(H, H', H'') at the points s by the Cauchy trapezoid rule."""
    s = np.asarray(s, dtype=complex)
    out = np.empty((3, s.size), dtype=complex)
    th = 2 * np.pi * np.arange(M_CAUCHY) / M_CAUCHY
    e = np.exp(1j * th)
    for i in range(0, s.size, chunk):
        sc = s[i:i + chunk]
        R = np.min(np.abs(sc[:, None] - probe.poles[None, :]), axis=1)
        r = np.minimum(0.2, R / 4)
        pts = sc[:, None] + r[:, None] * e[None, :]
        f = probe.H(pts.ravel()).reshape(pts.shape)
        for k in range(3):
            out[k, i:i + chunk] = math.factorial(k) * (f * e[None, :] ** (-k)).mean(axis=1) / r ** k
    return out


def moments(probe: Probe, alpha: float, Y: float = 20.0, width: float = 0.5, n_gl: int = 16) -> dict:
    """C^(k)(alpha), k = 0..4, plus the consistency check int Re(H'' conj H) = int |H'|^2."""
    y, w = _nodes(probe, alpha, Y, width, n_gl)
    H0, H1, H2 = H_derivs(probe, (1 - alpha) + 1j * y)
    I = lambda v: float(np.sum(w * v) / (2 * math.pi))
    F0, F1, F2 = I(np.abs(H0) ** 2), I(np.abs(H1) ** 2), I(np.abs(H2) ** 2)
    G01, G12, G02 = I((H1 * H0.conj()).real), I((H2 * H1.conj()).real), I((H2 * H0.conj()).real)
    # d/dalpha = -d/dsigma
    C = [F0, -2 * G01, 4 * F1, -8 * G12, 16 * F2]
    return {"C": C, "ibp_defect": (G02 - F1) / F1}


def curvature_from_C(C) -> dict:
    """g = (log C)'', K = -(log g)''/(2g) from C^(0..4) via cumulants."""
    c0 = C[0]
    m1, m2, m3, m4 = (C[k] / c0 for k in range(1, 5))
    l2 = m2 - m1 ** 2
    l3 = m3 - 3 * m2 * m1 + 2 * m1 ** 3
    l4 = m4 - 4 * m3 * m1 - 3 * m2 ** 2 + 12 * m2 * m1 ** 2 - 6 * m1 ** 4
    logg2 = l4 / l2 - (l3 / l2) ** 2
    return {"C": c0, "g": l2, "K": -logg2 / (2 * l2), "p_eff": l2 ** 2 / (l4 / 6) if l4 else float("nan")}


def probe_alpha(probe: Probe, alpha: float, **kw) -> dict:
    m = moments(probe, alpha, **kw)
    d = curvature_from_C(m["C"])
    d.update(alpha=alpha, ibp_defect=m["ibp_defect"], dist=min(abs(alpha - a) for a in probe.singular_alphas()))
    return d


def reference_K(p: float = 1.0) -> float:
    """K for C = (alpha - a0)^-p, via the same cumulant formula at alpha - a0 = 1 (exact value -1/p)."""
    C = [1.0, -p, p * (p + 1), -p * (p + 1) * (p + 2), p * (p + 1) * (p + 2) * (p + 3)]
    return curvature_from_C(C)["K"]


def models(gamma: float = 8.0) -> dict:
    return {
        "chi4": Probe("chi4"),
        "chi4_b0.8": Probe("chi4", [(0.8, gamma)]),
        "chi4_b0.7": Probe("chi4", [(0.7, gamma)]),
        "zeta": Probe("zeta"),
    }


def grid(probe: Probe, n: int = 40, eps: float = 2e-3):
    """alpha grid on (3/4, 1) avoiding eps-neighbourhoods of the singular lines, denser near them."""
    sing = probe.singular_alphas() + [1.0]
    pts = []
    for lo, hi in zip(sing[:-1], sing[1:]):
        k = max(6, int(n * (hi - lo) / 0.25))
        u = np.linspace(0, 1, k)
        mid = lo + (hi - lo) * (0.5 - 0.5 * np.cos(np.pi * u))    # Chebyshev-like clustering at both ends
        pts += [a for a in mid if lo + eps <= a <= min(hi - eps, 0.999)]
    for a0 in probe.singular_alphas():                           # approach to the singular lines (K -> -1?)
        for d in (1e-5, 1e-4, 1e-3):
            pts += [a for a in (a0 - d, a0 + d) if 0.75 < a < 1]
    return sorted(set(pts))


def run(n: int = 40, log=print) -> dict:
    res = {}
    for name, pr in models().items():
        rows = [probe_alpha(pr, a) for a in grid(pr, n)]
        res[name] = rows
        for r in rows:
            log(f"{name:10s} a={r['alpha']:.5f} dist={r['dist']:.4f} C={r['C']:.6e} g={r['g']:.6e} "
                f"K={r['K']:+.6f} ibp={r['ibp_defect']:.1e}")
    return res


if __name__ == "__main__":
    import json
    import sys
    out = run(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as fh:
            json.dump(out, fh, indent=1)
