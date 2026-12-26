"""Step 4 Track 3: numerical support for the Lean lemma `countertermE_blowup` (numerical evidence, not proof).

Lean (`lean/RiemannLab/CountertermBlowup.lean`): if L(rho, chi) = 0 with Re rho = 2 alpha0 - 1, alpha0 < 1, then
C(alpha) >= c / |alpha - alpha0| for alpha near alpha0, where

    H(s) = Gamma(s) (1/D(1 - 2s) - 1/D(1)),    C(alpha) = (1/2pi) int_R |H(1 - alpha + iy)|^2 dy.

True L-functions have no known off-line zero, so we plant one with a rational factor (the zero is added, no zero of L
is removed):

    D(w) = L(w, chi) R(w),
    R(w) = (w - rho)(w - conj rho)(w - 1 + rho)(w - 1 + conj rho) / ((w - 1/2 - i gamma)^2 (w - 1/2 + i gamma)^2),

rho = beta0 + i gamma. R is real on the real axis and invariant under w -> 1 - w, R -> 1 as |w| -> oo, and its poles on
Re w = 1/2 only add zeros to 1/D (harmless for H). Only rho and conj rho lie on the line Re w = 2 alpha0 - 1 with
alpha0 = (1 + beta0)/2 in (3/4, 1); the reflections 1 - rho, 1 - conj rho give poles of H at alpha = 1 - beta0/2,
outside (3/4, 1).

Predicted constant. With 1 - 2s - rho = 2(alpha - alpha0) - 2i(y - y0), y0 = -gamma/2, near the peak
|1/D(1-2s)|^2 ~ 1 / (4 |D'(rho)|^2 (delta^2 + (y - y0)^2)), delta = alpha - alpha0, and int dy/(delta^2 + u^2) = pi/|delta|:

    C(alpha) |alpha - alpha0|  ->  K_rho = |Gamma(s0)|^2 / (8 |D'(rho)|^2),   s0 = (1 - alpha0) - i gamma/2,

which is the heuristic constant of the task (with L' replaced by D' = L(rho) R'(rho), since the planted zero is a zero of
D). The conjugate zero conj rho (always present here: R has real coefficients) gives a second peak at y = +gamma/2 with
constant K_conj = |Gamma(conj s0)|^2 / (8 |D'(conj rho)|^2); for a real character K_conj = K_rho, so the total constant
is K = K_rho + K_conj = 2 K_rho. The relative correction is O(|delta|) (the regular part of C is bounded), so
C |delta| = K + O(delta); the O(1) term jumps across alpha0, so `sym_richardson` averages both sides first.
When K is tiny compared with the regular part (chi_-4, gamma = 5: |Gamma(s0)|^2 ~ e^(-pi gamma/2)), C |delta| / K
approaches 1 only for |delta| <~ 1e-5, which is why k runs up to 6.

Quadrature: `s4_track3_pick.pair_integral` (composite Gauss-Legendre on panels graded geometrically towards each pole
ordinate down to |delta|/4, two independent discretisations "a" and "b"); an independent scipy.integrate.quad check (`scipy_C`), and an mpmath spot check (`counterterm_mp`, dps 16, ~30 s per
value: run with the `mp` argument).

Run: python -m riemann_lab.t3_blowup [mp]
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np

from . import s4_track3_pick as P

PLANTS = (("chi4", 0.8, 5.0), ("chi3_1", 0.7, 2.0), ("zeta", 0.7, 2.0))
KS = (2, 3, 4, 5, 6)


class PlantedZero(P.Model):
    """D = L(w, chi) R(w) with a planted zero pair beta0 +- i gamma (and the reflections 1 - beta0 +- i gamma)."""

    def __init__(self, label: str, beta0: float, gamma: float, T: float = 60.0):
        assert 0.5 < beta0 < 1 and gamma > 0
        self.beta0, self.gamma = float(beta0), float(gamma)  # set first: the parent __init__ calls inv_D_mp(1)
        super().__init__(label, "true", None, T)        # true zeros, poles of H on alpha = 3/4, mpmath L
        self.kind, self.param = "plant", (self.beta0, self.gamma)
        self.alpha_star = (1 + beta0) / 2
        b, g = self.beta0, self.gamma
        self.poles = list(self.poles) + [((1 - b) / 2, -g / 2), ((1 - b) / 2, g / 2), (b / 2, -g / 2), (b / 2, g / 2)]
        self.pole_lines = sorted(set(self.pole_lines) | {round((1 - b) / 2, 12), round(b / 2, 12)})

    def name(self) -> str:
        return f"{self.label} plant beta0={self.beta0} gamma={self.gamma}"

    # ---- the rational factor
    def _zeros_poles(self, lib):
        b, g = self.beta0, self.gamma
        c = lib.mpc if lib is mp else complex
        zs = (c(b, g), c(b, -g), c(1 - b, g), c(1 - b, -g))
        ps = (c(0.5, g), c(0.5, g), c(0.5, -g), c(0.5, -g))
        return zs, ps

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        zs, ps = self._zeros_poles(np)
        num = np.ones_like(w)
        for z, p in zip(zs, ps):
            num = num * (w - z) / (w - p)
        return num

    def factor_mp(self, w):
        zs, ps = self._zeros_poles(mp)
        v = mp.mpf(1)
        for z, p in zip(zs, ps):
            v *= (w - z) / (w - p)
        return v

    def L_mp(self, w):
        save = self.kind
        self.kind = "true"
        try:
            return P.Model.D_mp(self, w)
        finally:
            self.kind = save

    def D_mp(self, w):
        return self.L_mp(w) * self.factor_mp(w)

    def inv_D_mp(self, w):
        if self.chi is None and w == 1:
            return mp.mpf(0)                              # zeta: 1/D(1) = 0
        if w == 1:
            from . import hlr
            return 1 / (hlr.L_of(self.chi)(mp.mpf(1)) * self.factor_mp(mp.mpf(1)))
        return 1 / self.D_mp(w)

    # ---- predicted constant
    def Dprime(self, w0, dps: int = 30):
        """D'(w0) at a planted zero w0: L(w0) R'(w0), R'(w0) = prod_(other zeros z) (w0 - z) / prod_(poles p) (w0 - p)."""
        with mp.workdps(dps):
            zs, ps = self._zeros_poles(mp)
            w0 = mp.mpc(w0)
            i0 = min(range(4), key=lambda j: abs(zs[j] - w0))
            rp = mp.mpf(1)
            for j in range(4):
                if j != i0:
                    rp *= w0 - zs[j]
                rp /= w0 - ps[j]
            return complex(self.L_mp(w0) * rp)

    def constants(self, dps: int = 30) -> dict:
        """K_rho, K_conj (one peak each) and the total K = K_rho + K_conj."""
        a0 = self.alpha_star
        out = {}
        with mp.workdps(dps):
            for nm, sgn in (("K_rho", 1), ("K_conj", -1)):
                rho = mp.mpc(self.beta0, sgn * self.gamma)
                s0 = mp.mpc(1 - a0, -sgn * self.gamma / 2)
                assert abs(1 - 2 * s0 - rho) < mp.mpf(10) ** (-dps + 5)
                out[nm] = float(abs(mp.gamma(s0)) ** 2 / (8 * abs(mp.mpc(self.Dprime(rho, dps))) ** 2))
        out["K"] = out["K_rho"] + out["K_conj"]
        return out


@lru_cache(maxsize=None)
def plant(label: str, beta0: float, gamma: float) -> PlantedZero:
    return PlantedZero(label, beta0, gamma)


def C(m: PlantedZero, alpha: float, disc: str = "a") -> float:
    return P.counterterm(m, alpha, disc)


def blowup_table(m: PlantedZero, ks=KS, discs=("a", "b")) -> list[dict]:
    """Rows (k, side, delta, C, C |delta|, ratio to K, disc error) for alpha = alpha0 +- 10^-k."""
    K = m.constants()["K"]
    rows = []
    for side in (+1, -1):
        for k in ks:
            d = 10.0 ** (-k)
            a = m.alpha_star + side * d
            vals = [C(m, a, disc) for disc in discs]
            rows.append({"k": k, "side": side, "delta": d, "alpha": a, "C": vals[0], "Cd": vals[0] * d,
                         "ratio": vals[0] * d / K, "disc_err": max(abs(v - vals[0]) for v in vals) / vals[0]})
    return rows


def sym_richardson(m: PlantedZero, d: float, disc: str = "a") -> float:
    """K estimate 2 S(d/2) - S(d), S(d) = d (C(alpha0 + d) + C(alpha0 - d))/2.

    C = K/|delta| + c_(sign delta) + O(delta): the O(1) term jumps across alpha0 (c_+ != c_-, from the cross term of the
    pole part with the regular part), so a one-sided estimate C |delta| has an O(delta) error; S(d) = K + (c_+ + c_-) d/2
    + O(d^2) and the Richardson step removes the linear term."""
    a0 = m.alpha_star

    def S(h):
        return h * (C(m, a0 + h, disc) + C(m, a0 - h, disc)) / 2
    return 2 * S(d / 2) - S(d)


def scipy_C(m: PlantedZero, alpha: float, Y: float = 20.0) -> float:
    """Independent quadrature: scipy.integrate.quad on [0, Y] (real coefficients: |H(conj s)| = |H(s)|) with the pole
    ordinates as breakpoints. Same double-precision L as `C`, different quadrature rule and subdivision."""
    from scipy.integrate import quad
    c = 1 - alpha
    pts = sorted({abs(p[1]) for p in m.poles if 0 < abs(p[1]) < Y})
    edges = [0.0] + pts + [Y]
    f = lambda y: float(abs(m.H(np.array([c + 1j * y]))[0]) ** 2)
    tot = 0.0
    for a, b in zip(edges[:-1], edges[1:]):
        # split each subinterval at its pole ordinate (endpoint) so quad adapts to the Lorentzian of width |delta|
        v, _ = quad(f, a, b, limit=400, epsabs=0, epsrel=1e-11)
        tot += v
    return tot / math.pi


def report(plants=PLANTS, mp_check: bool = False) -> str:
    lines = ["Track 3, countertermE_blowup: C(alpha) |alpha - alpha0| vs K = K_rho + K_conj (planted zero pair)", ""]
    for lab, b, g in plants:
        m = plant(lab, b, g)
        cs = m.constants()
        lines.append(f"{m.name()}: alpha0 = {m.alpha_star}, K_rho = {cs['K_rho']:.10g}, K_conj = {cs['K_conj']:.10g}, "
                     f"K = {cs['K']:.10g}")
        lines.append(f"  {'k':>2} {'side':>4} {'C(alpha)':>16} {'C|d|':>14} {'C|d|/K':>10} {'C - K/|d|':>12} "
                     f"{'disc err':>9}")
        for r in blowup_table(m):
            lines.append(f"  {r['k']:>2} {'+' if r['side'] > 0 else '-':>4} {r['C']:16.8e} {r['Cd']:14.8e} "
                         f"{r['ratio']:10.6f} {r['C'] - cs['K'] / r['delta']:12.8f} {r['disc_err']:9.1e}")
        for d in (2e-2, 2e-3, 2e-4):
            R = sym_richardson(m, d)
            lines.append(f"  symmetric Richardson d = {d:g}: K_est = {R:.10g}, K_est/K = {R / cs['K']:.10f}")
        if mp_check:
            a = m.alpha_star + 1e-2
            lines.append(f"  mpmath (dps 16) C(alpha0 + 1e-2) = {float(P.counterterm_mp(m, a, dps=16)):.15g} "
                         f"vs double {C(m, a):.15g}")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    import sys
    print(report(mp_check="mp" in sys.argv[1:]))
