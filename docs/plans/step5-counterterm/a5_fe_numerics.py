"""A5 (Step 5 counterterm positivity): functional equation, Gamma factors and reflection. Numerical evidence only.

Setting: C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy, H(s) = Gamma(s)(1/D(1-2s) - 1/D(1)), w = 1 - 2s,
Re w = 2 alpha - 1. D is L(w, chi_-4) or a planted model that KEEPS the functional equation:

  D(w) = L(w) f(w),  f(1 - w) = f(w),  f -> 1 at infinity,
  'sym2': f = N(w) / ((w - rho1)^2 (w - conj rho1)^2)                       (the brief's model)
  'move': f = N(w) / ((w - rho1)(w - conj rho1) Q(w)),  Q(w) = (w - 1/2)^2 - 9   (moves rho1 off the line)
  N(w) = (w - rho0)(w - conj rho0)(w - (1 - rho0))(w - (1 - conj rho0)),  rho0 = beta0 + i gamma1.

So Lambda_D(w) = (4/pi)^((w+1)/2) Gamma((w+1)/2) D(w) = Lambda_D(1 - w) exactly (checked in `fe_check`), and the zero
quadruple {rho0, conj rho0, 1 - rho0, 1 - conj rho0} is FE-symmetric. 1/D has poles at Re w = beta0 (alpha* = (1+beta0)/2,
inside (3/4, 1)) and at Re w = 1 - beta0 (alpha' = 1 - beta0/2 = 3/2 - alpha*, inside (1/2, 3/4)).

Run: PYTHONPATH=<worktree> python docs/plans/step5-counterterm/a5_fe_numerics.py  (writes a5_results.json next to it)
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from riemann_lab import t3_pick as T

GAMMA1 = 6.020948904697597
RHO1 = complex(0.5, GAMMA1)
C_INV1_TRUE = T.inv_L1("chi4")          # 1/L(1, chi_-4) = 4/pi
HERE = Path(__file__).resolve().parent


class FEModel:
    """D = L(chi_-4) * f with an FE-symmetric rational f (variant 'sym2' or 'move'); beta0 = None: the true L."""

    def __init__(self, beta0=None, variant="sym2"):
        self.beta0 = beta0
        self.variant = variant
        self.name = "chi4" if beta0 is None else f"chi4-{variant}({beta0:g})"

    def zeros_planted(self):
        b = self.beta0
        r = complex(b, GAMMA1)
        return [r, r.conjugate(), 1 - r, 1 - r.conjugate()]

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        if self.beta0 is None:
            return np.ones_like(w)
        num = np.ones_like(w)
        for z in self.zeros_planted():
            num = num * (w - z)
        if self.variant == "sym2":
            den = ((w - RHO1) * (w - RHO1.conjugate())) ** 2
        else:
            den = (w - RHO1) * (w - RHO1.conjugate()) * ((w - 0.5) ** 2 - 9.0)
        return num / den

    def D(self, w):
        return T.L_values("chi4", w) * self.factor(w)

    def inv1(self):
        return C_INV1_TRUE / complex(self.factor(np.array([1.0 + 0j]))[0])

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        return np.exp(loggamma(s)) * (1 / self.D(1 - 2 * s) - self.inv1())

    def peaks(self, alpha, Y):
        out = [(-g / 2, abs(alpha - 0.75)) for g in T.true_zeros("chi4") if abs(g) / 2 < Y]
        if self.beta0 is not None:
            for z in self.zeros_planted():
                out.append((-z.imag / 2, abs(alpha - (1 + z.real) / 2)))
        return out

    def astar(self):
        return (1 + self.beta0) / 2

    def aprime(self):
        return 1 - self.beta0 / 2


def C(model, alpha, Y=45.0, n_gl=24, width=0.5):
    e = T._panels(alpha, model, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = T._GL[n_gl]
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    g = np.abs(model.H((1 - alpha) + 1j * y)) ** 2
    return float(np.sum((b - a) / 2 * (g @ wg)) / (2 * math.pi))


def C_err(model, alpha, fast=False):
    """(value, error estimate) from two resolutions."""
    if fast:
        v1, v2 = C(model, alpha, Y=30.0, n_gl=16), C(model, alpha, Y=30.0, n_gl=24)
    else:
        v1, v2 = C(model, alpha, n_gl=24), C(model, alpha, n_gl=32)
    return v2, abs(v1 - v2) + 1e-13 * abs(v2)


# ------------------------------------------------------------------ (o) functional-equation check
def fe_check(model, pts=(0.3 + 2j, 0.62 + 7.5j, 0.9 - 11j)):
    """max |Lambda_D(w) / Lambda_D(1 - w) - 1| with mpmath (FE kept by the planting)."""
    out = 0.0
    with mp.workdps(25):
        for w in pts:
            w = mp.mpc(w)

            def Lam(u):
                f = complex(model.factor(np.array([complex(u)]))[0])
                return (4 / mp.pi) ** ((u + 1) / 2) * mp.gamma((u + 1) / 2) * mp.dirichlet(u, [0, 1, 0, -1]) * f
            out = max(out, float(abs(Lam(w) / Lam(1 - w) - 1)))
    return out


# ------------------------------------------------------------------ (iii) residue amplitude of the spike
def spike_amplitude(model):
    """A = lim |alpha - alpha*| C(alpha) = sum over the two poles w = rho0, conj rho0 of |Gamma(s_rho) / D'(rho)|^2 / 8,
    s_rho = (1 - rho)/2 (the line integral of 1/|w - rho|^2 is pi/(4|delta|) in y). Always > 0: fixed sign."""
    with mp.workdps(25):
        tot = mp.mpf(0)
        r0 = model.zeros_planted()[0]
        for rho in (r0, r0.conjugate()):
            zs = model.zeros_planted()
            fprime = complex(np.prod([rho - z for z in zs if abs(z - rho) > 1e-12]))
            if model.variant == "sym2":
                fprime /= ((rho - RHO1) * (rho - RHO1.conjugate())) ** 2
            else:
                fprime /= (rho - RHO1) * (rho - RHO1.conjugate()) * ((rho - 0.5) ** 2 - 9.0)
            Dp = mp.dirichlet(mp.mpc(rho), [0, 1, 0, -1]) * fprime
            tot += abs(mp.gamma((1 - mp.mpc(rho)) / 2) / Dp) ** 2 / 8
        return float(tot)


# ------------------------------------------------------------------ midpoint (two-node Pick) tests
def midpoint(model, a, b, fast=False):
    """ratio r = C(m)^2 / (C(a) C(b)) - 1 (PickHypF needs r <= 0) with an error bar."""
    (ca, ea), (cb, eb), (cm, em) = (C_err(model, x, fast) for x in (a, b, (a + b) / 2))
    r = cm * cm / (ca * cb) - 1
    err = (r + 1) * (2 * em / cm + ea / ca + eb / cb)
    return {"a": a, "b": b, "r": r, "err": err,
            "verdict": "FAIL" if r > err else ("PASS" if r < -err else "inconclusive")}


def sym_midpoint(model, a, b, fast=False, how="sum"):
    """Same test for the reflected symmetric energies S(alpha) = C(alpha) + C(3/2 - alpha) or C(alpha) C(3/2 - alpha)."""
    def S(x):
        (c1, e1), (c2, e2) = C_err(model, x, fast), C_err(model, 1.5 - x, fast)
        return (c1 + c2, e1 + e2) if how == "sum" else (c1 * c2, c1 * c2 * (e1 / c1 + e2 / c2))
    (sa, ea), (sb, eb), (sm, em) = S(a), S(b), S((a + b) / 2)
    r = sm * sm / (sa * sb) - 1
    err = (r + 1) * (2 * em / sm + ea / sa + eb / sb)
    return {"a": a, "b": b, "how": how, "r": r, "err": err,
            "verdict": "FAIL" if r > err else ("PASS" if r < -err else "inconclusive")}


# ------------------------------------------------------------------ (ii) Gamma part and cross terms
def gamma_energy(alpha):
    """E0(alpha) = (1/2pi) int |Gamma(1-alpha+iy)|^2 dy = Gamma(2c) 4^-c, c = 1 - alpha (Mellin-Parseval of e^-x)."""
    c = 1 - alpha
    return math.gamma(2 * c) * 4.0 ** (-c)


def gamma_energy_quad(alpha, Y=45.0):
    xs, ws = np.polynomial.legendre.leggauss(32)
    e = np.arange(-Y, Y + 1e-12, 0.25)
    a, b = e[:-1], e[1:]
    y = ((b - a)[:, None] / 2) * xs[None, :] + ((b + a)[:, None] / 2)
    g = np.exp(2 * loggamma((1 - alpha) + 1j * y).real)
    return float(np.sum((b - a) / 2 * (g @ ws)) / (2 * math.pi))


def decomposition(model, alpha):
    """C = |c|^2 E0 + R: returns (C, |c|^2 E0, R = C - |c|^2 E0). R carries both the alpha -> 1 cancellation
    (E0 ~ 1/(2(1-alpha))) and the whole off-line spike."""
    c = C(model, alpha)
    p = abs(model.inv1()) ** 2 * gamma_energy(alpha)
    return c, p, c - p


def gamma_pointwise_logconvex(sig=(0.02, 0.1, 0.2, 0.24), ys=(0.5, 1.0, 2.0, 5.0, 10.0, 20.0)):
    """d^2/dsigma^2 log|Gamma(sigma+iy)|^2 = 2 Re psi'(sigma+iy): sign table (negative = pointwise log-concave).
    Positive only for |y| < ~sigma (the n = 0 term of 2 sum_n ((n+sigma)^2 - y^2)/((n+sigma)^2 + y^2)^2), negative for
    every y in the default table (y >= 0.5 > sigma)."""
    return {f"{s:g},{y:g}": float(2 * mp.re(mp.psi(1, mp.mpc(s, y)))) for s in sig for y in ys}


def H_pointwise_logconvex_fraction(model, alpha, Y=20.0, h=1e-3, n=801):
    """Fraction of y in [-Y, Y] where alpha -> log|H(1-alpha+iy)|^2 has negative second difference (pointwise
    log-concave). Pointwise log-convexity for every y would give log-convexity of C (Artin); it fails already for the
    true L."""
    y = np.linspace(-Y, Y, n)
    f = [np.log(np.abs(model.H((1 - x) + 1j * y)) ** 2) for x in (alpha - h, alpha, alpha + h)]
    d2 = (f[0] - 2 * f[1] + f[2]) / h ** 2
    return float(np.mean(d2 < 0))


# ------------------------------------------------------------------ (iii) Hadamard pair factors
def pair_factor_d2(sigma, t, beta, gamma):
    """d^2/dsigma^2 of log(|w - rho|^-2 |w - (1 - conj rho)|^-2), w = sigma + i t, rho = beta + i gamma (closed form):
    each factor contributes -2((t-gamma)^2 - (sigma-b)^2)/((sigma-b)^2 + (t-gamma)^2)^2, b in {beta, 1-beta}; > 0 iff
    |sigma - b| > |t - gamma|."""
    tot = 0.0
    for b in (beta, 1 - beta):
        u, v = sigma - b, t - gamma
        tot += -2 * (v * v - u * u) / (u * u + v * v) ** 2
    return tot


def pair_energy_flat(sigma, beta):
    """int_R dt / (|w - rho|^2 |w - (1 - conj rho)|^2) = pi / (a b (a + b)), a = |sigma - beta|, b = |sigma - 1 + beta|."""
    a, b = abs(sigma - beta), abs(sigma - 1 + beta)
    return math.pi / (a * b * (a + b))


def pair_energy_flat_quad(sigma, beta, T_=4000.0):
    f = lambda t: 1 / (((sigma - beta) ** 2 + t * t) * ((sigma - 1 + beta) ** 2 + t * t))
    return float(mp.quad(f, [-mp.inf, -1, 0, 1, mp.inf]))


def spike_vs_background(model, deltas=(1e-2, 3e-3, 1e-3)):
    """delta * C(alpha* +- delta) -> A; and the background B = C - A/|delta| (smooth part incl. Gamma/exponential
    factors). The midpoint inequality across alpha* fails once A/eps dominates B (eps = distance of the midpoint)."""
    A = spike_amplitude(model)
    rows = []
    for d in deltas:
        for sgn in (-1, 1):
            c = C(model, model.astar() + sgn * d)
            rows.append({"delta": sgn * d, "delta*C": d * c, "A": A, "background": c - A / d})
    return rows


# ------------------------------------------------------------------ driver
def run(log=print):
    t0 = time.time()
    res = {"fe_check": {}, "spike": {}, "midpoint": {}, "sym": {}, "decomp": {}, "pointwise_H": {}}
    true = FEModel()
    models = [FEModel(b, v) for v in ("sym2", "move") for b in (0.6, 0.7, 0.8)]
    for m in models:
        res["fe_check"][m.name] = fe_check(m)
    log(f"FE check done {time.time() - t0:.0f}s")
    for m in models:
        res["spike"][m.name] = spike_vs_background(m)
    log(f"spike done {time.time() - t0:.0f}s")
    # straddling and one-sided midpoint tests (C itself)
    for m in [true] + models:
        rows = []
        if m.beta0 is None:
            pairs = [(0.78, 0.82), (0.8, 0.9), (0.76, 0.98), (0.84, 0.86)]
        else:
            s = m.astar()
            pairs = [(s - 0.02, s + 0.021), (s - 0.01, s + 0.0102), (s - 0.03, s + 0.04),   # straddling
                     (s + 0.003, s + 0.03), (max(0.752, s - 0.04), s - 0.003)]              # one-sided
        for a, b in pairs:
            rows.append(midpoint(m, a, b))
        res["midpoint"][m.name] = rows
    log(f"midpoint done {time.time() - t0:.0f}s")
    # reflected symmetric energies
    for m in [true] + [x for x in models if x.variant == "sym2"]:
        rows = []
        s = 0.85 if m.beta0 is None else m.astar()
        pairs = [(s - 0.02, s + 0.021)] + ([] if m.beta0 is None else [(s + 0.003, s + 0.03)])
        for a, b in pairs:
            for how in ("sum", "prod"):
                rows.append(sym_midpoint(m, a, b, how=how))
        res["sym"][m.name] = rows
    # C near 3/4 from below and above (the unconditional singular line)
    res["near_3/4_true"] = {f"{x:g}": C(true, x) for x in (0.70, 0.74, 0.749, 0.751, 0.76, 0.8)}
    log(f"sym done {time.time() - t0:.0f}s")
    # Gamma part
    res["gamma_energy_check"] = {f"{x:g}": [gamma_energy(x), gamma_energy_quad(x)] for x in (0.76, 0.9, 0.99)}
    res["gamma_pointwise_d2"] = gamma_pointwise_logconvex()
    for m in (true, FEModel(0.7, "sym2")):
        res["decomp"][m.name] = {f"{x:g}": decomposition(m, x) for x in (0.76, 0.84, 0.849, 0.851, 0.9, 0.99, 0.999)}
    for m in (true, FEModel(0.7, "sym2")):
        res["pointwise_H"][m.name] = {f"{x:g}": H_pointwise_logconvex_fraction(m, x) for x in (0.78, 0.9, 0.97)}
    # Hadamard pair factors
    res["pair_energy_check"] = {f"{s:g},{b:g}": [pair_energy_flat(s, b), pair_energy_flat_quad(s, b)]
                                for s, b in ((0.7, 0.5), (0.9, 0.6), (0.55, 0.8))}
    tab = {}
    for beta in (0.5, 0.7):
        for sig in (0.55, 0.65, 0.95):
            tab[f"beta={beta:g},sigma={sig:g}"] = {f"t-g={v:g}": pair_factor_d2(sig, GAMMA1 + v, beta, GAMMA1)
                                                   for v in (0.0, 0.02, 0.1, 0.5, 2.0)}
    res["pair_d2_table"] = tab
    # log-convexity of the flat pair energy on each side (second difference of log)
    lc = {}
    for beta in (0.5, 0.6, 0.8):
        sig = np.linspace(0.51, 0.99, 97)
        sig = sig[np.abs(sig - beta) > 0.011]
        h = 1e-3
        d2 = [(math.log(pair_energy_flat(x - h, beta)) - 2 * math.log(pair_energy_flat(x, beta))
               + math.log(pair_energy_flat(x + h, beta))) / h ** 2 for x in sig]
        lc[f"{beta:g}"] = float(min(d2))
    res["pair_flat_min_d2log"] = lc
    res["seconds"] = time.time() - t0
    return res


if __name__ == "__main__":
    r = run()
    (HERE / "a5_results.json").write_text(json.dumps(r, indent=1))
    print(json.dumps(r, indent=1)[:20000])
    sys.exit(0)
