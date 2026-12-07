"""The cutoff law of Majorana's tower (numerical evidence, not proof).

S_n(alpha) = sum_(m<n) |c_m(alpha)|^2, c_m the coefficients of f_chi = M_chi - e^(-x)/L(1, chi) in the basis
psi_m(t) = N_m t^(2alpha-1) e^(-t) L_m^(2alpha-1)(2t) of L^2(t^(1-2alpha) dt). Lean: GRH <=> S_n <= C(alpha) for all
alpha in (3/4, 1), n (`grh_iff_tower`); under GRH S_n -> C(alpha) (`tower_hasSum_counterterm`) and
(alpha - 3/4) C(alpha) -> B_chi (`tower_blowup`).

Cutoff law, with h = alpha - 3/4: under GRH |f_chi|^2 has mean 2 B_chi x^(-1/2) for large x and psi_m lives on
t <~ 2m, so

    C(alpha) - S_n(alpha) ~ int_(2n)^oo 2 B_chi t^(-1/2) t^(1-2alpha) dt = (B_chi/h) (2n)^(-2h).
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import hlr


def tail_law(B: float, alpha: float, ns) -> np.ndarray:
    """(B/h) (2n)^(-2h), h = alpha - 3/4: what the levels m >= n carry under GRH."""
    h = alpha - 0.75
    return B / h * (2.0 * np.asarray(ns, dtype=float)) ** (-2 * h)


def residual(S, C: float, B: float, alpha: float, ns) -> np.ndarray:
    """r_n = (S_n + tail - C)/tail: 0 when the cutoff law holds exactly."""
    t = tail_law(B, alpha, ns)
    return (np.asarray(S) + t - C) / t


def scale_fit(S, C: float, B: float, alpha: float, ns) -> float:
    """kappa with C - S_n = (B/h)(kappa n)^(-2h) on average over ns (mean of h (C - S_n) n^(2h) / B = kappa^(-2h))."""
    h = alpha - 0.75
    q = h * (C - np.asarray(S)) * np.asarray(ns, dtype=float) ** (2 * h) / B
    return float(np.mean(q) ** (-1 / (2 * h)))


def richardson(S, alpha: float) -> np.ndarray:
    """E_n = S_n + (S_n - S_(n/2)) 2^(-2h)/(1 - 2^(-2h)) on a doubling grid (entries 1, 2, ...): B-free extrapolation
    with the known rate 2h."""
    h = alpha - 0.75
    S = np.asarray(S)
    f = 2 ** (-2 * h) / (1 - 2 ** (-2 * h))
    return S[1:] + (S[1:] - S[:-1]) * f


def first_n(ns, values, level=0.0):
    """First n with value > level (level may be an array), or None."""
    lv = np.broadcast_to(np.asarray(level, dtype=float), np.shape(values))
    for n, v, l in zip(ns, values, lv):
        if v > l:
            return int(n)
    return None


def counterterm_peaks(chi, h, zeros_t, t_max: float = 24.0, dps: int = 20) -> float:
    """C(3/4 + h) = (1/2pi) int |Gamma(c+iy)(1/L(1-2c-2iy) - 1/L(1))|^2 dy, c = 1/4 - h formed at working precision,
    with breakpoints at the peaks y = -gamma/2 (zeros_t, mpf/str) refined geometrically down to the half-width h."""
    Lf = hlr.L_of(chi)
    with mp.workdps(dps):
        h = mp.mpf(h)
        c = mp.mpf(1) / 4 - h
        Cm = mp.mpc(hlr.inv_L1(chi))
        f = lambda t: abs(mp.gamma(mp.mpc(c, t)) * (1 / Lf(mp.mpc(1 - 2 * c, -2 * t)) - Cm)) ** 2
        pts = {mp.mpf(p) for p in np.arange(-t_max, t_max + 1e-9, 2.0).round(6).tolist()}
        for t0 in zeros_t:
            t0 = mp.mpf(t0)
            if abs(t0) < t_max - 1:
                pts.add(t0)
                k = h
                while k < 0.5:
                    pts.update((t0 - k, t0 + k))
                    k *= 4
        pts = sorted(p for p in pts if -t_max <= p <= t_max)
        return float(mp.quad(f, pts) / (2 * mp.pi))
