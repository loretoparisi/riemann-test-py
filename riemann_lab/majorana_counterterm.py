"""A Mellin-side counterterm for the fixed-cutoff norm (numerical evidence, not proof).

f_chi(x) = M_chi(x) - e^(-x)/L(1, chi), and at a fixed finite cutoff T

    N_T(alpha) = int_0^T |f_chi|^2 x^(1-2alpha) dx,
    C(alpha)   = (1/2pi) int |H(1-alpha+iy)|^2 dy,   H(s) = Gamma(s) (1/L(1-2s) - 1/L(1)),
    Delta_T    = N_T(alpha) - C(alpha).

C is the boost-side expectation in D+_(1-alpha), read off L on Re w = 2alpha - 1; it does not depend on T. Under GRH
C = N_oo, so Delta_T <= 0 for every T (Lean: `grh_iff_counterterm`). An off-line zero beta > 2alpha - 1 leaves C finite
but makes N_T grow like T^(beta+1-2alpha), so Delta_T turns positive at a finite T and diverges.

The Majorana tower version replaces N_T by sum_(m<n) |c_m|^2, c_m the coefficients of f_chi in the Laguerre basis of
D+_alpha (Lean: `tower_bessel_le_counterterm`, Bessel under GRH).
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import combined as C, hlr, majorana_reg as R

_XG, _WG = np.polynomial.legendre.leggauss(20)


def counterterm(chi, alpha: float, terms=(), dps: int = 20, y_max: float = 40.0, step: float = 1.0) -> float:
    """C(alpha) = (1/2pi) int |H(1-alpha+iy) - sum_j d_j Gamma(1-alpha+iy - s_j)|^2 dy. `terms` = model residue terms
    (s_j, d_j) of x^(-s_j) (1 - e^-x) added on the x side; empty for the true L."""
    Lf = hlr.L_of(chi)
    with mp.workdps(dps):
        c = mp.mpf(1) - mp.mpf(alpha)
        Cm = mp.mpc(hlr.inv_L1(chi))
        tm = [(mp.mpc(s), mp.mpc(d)) for s, d in terms]

        def f(y):
            z = mp.mpc(c, y)
            v = mp.gamma(z) * (1 / Lf(1 - 2 * z) - Cm)
            for s, d in tm:
                v -= d * mp.gamma(z - s)
            return abs(v) ** 2
        pts = [mp.mpf(p) for p in np.arange(-y_max, y_max + 1e-9, step).round(6).tolist()]
        return float(mp.quad(f, pts) / (2 * mp.pi))


class FSide:
    """f_chi(x) (+ model terms) on the x side, from the Moebius sum with tails (no zeros used)."""

    def __init__(self, chi, N: int = 100000, terms=()):
        self.ms = hlr.MobiusSum(N, chi)
        self.C = complex(hlr.inv_L1(chi))
        self.terms = list(terms)

    def __call__(self, xs: np.ndarray) -> np.ndarray:
        v = np.array([self.ms(float(x))[0] for x in xs]) - self.C * np.exp(-xs)
        for s, d in self.terms:
            v = v + d * (1 - np.exp(-xs)) * np.exp(-s * np.log(xs))
        return v


def truncated_norms(F: FSide, alpha: float, Ts, x0: float = 1e-6, h: float = 0.25) -> list:
    """N_T(alpha) at each T in Ts (increasing), Gauss-Legendre panels of width h in u = log x from x0 (the part below
    x0 is O(x0^(4-2alpha)), f_chi ~ x there)."""
    out, tot, u = [], 0.0, math.log(x0)
    for T in Ts:
        uT = math.log(T)
        while u < uT - 1e-12:
            b = min(u + h, uT)
            xs = np.exp((b - u) / 2 * _XG + (b + u) / 2)
            tot += (b - u) / 2 * float(np.sum(_WG * np.abs(F(xs)) ** 2 * xs ** (2 - 2 * alpha)))
            u = b
        out.append(tot)
    return out


def zero_tail(zexp: hlr.ZeroExpansion, alpha: float, X0: float) -> float:
    """int_X0^oo |sum_k c_k x^(-s_k)|^2 x^(1-2alpha) dx (e^-x terms negligible at X0 >> 1)."""
    s, cc = C._terms(zexp, X0)
    S = s[:, None] + np.conj(s)[None, :] - 2 * (1 - alpha)
    return float(np.sum(cc[:, None] * np.conj(cc)[None, :] * np.exp(-S * math.log(X0)) / S).real)


def tower_coeffs_f(chi, alpha: float, nmax: int, K: int, N: int = 3000) -> np.ndarray:
    """Coefficients of f_chi in Majorana's basis: generating function (1-r)^(-2alpha) Laplace(f)((1+r)/(1-r)),
    Laplace(e^-x/L(1))(p) = 1/(L(1)(p+1))."""
    rho, r = R.circle(K)
    p = (1 + r) / (1 - r)
    G = (1 - r) ** (-2 * alpha) * (R.laplace_M(C.Holo(chi, N), p) - complex(hlr.inv_L1(chi)) / (p + 1))
    return R.coeffs_from_values(G, rho, nmax, alpha)


def tower_coeffs_model(terms, alpha: float, nmax: int, K: int) -> np.ndarray:
    rho, r = R.circle(K)
    return R.coeffs_from_values(R.model_G(terms, alpha, r), rho, nmax, alpha)


def first_crossing(Ts, deltas):
    """First T with Delta_T > 0, or None."""
    for T, d in zip(Ts, deltas):
        if d > 0:
            return T
    return None
