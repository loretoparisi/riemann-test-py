"""Numerical companion of ``lean/RiemannLab/ZeroSumHadamard.lean`` (evidence, not proof).

Lean: for Re s = sigma > 1, u -> m(u) Re 1/(s - u) is summable over the strip 1/4 <= Re u <= 1
(each term >= 0 and <= C_s/|u|^2 with C_s = (sigma - 1/4)(1 + |s|/(sigma - 1))^2), and
u -> m(u) (1/(s - u) + 1/u) is absolutely summable, |1/(s - u) + 1/u| <= |s|(1 + |s|/delta)/|u|^2
when |s - u| >= delta.

Classically (Hadamard product of xi), with B = -gamma_E/2 - 1 + log(4 pi)/2,
  zeta'/zeta(s) = B - 1/(s-1) + log(pi)/2 - psi(s/2 + 1)/2 + sum_rho (1/(s-rho) + 1/rho),
and Re B = -sum_rho Re 1/rho, so
  sum_rho Re 1/(s-rho) = Re zeta'/zeta(s) + Re 1/(s-1) + Re psi(s/2+1)/2 - log(pi)/2.
"""

from __future__ import annotations

import math

import mpmath as mp
import numpy as np

EULER_GAMMA = 0.57721566490153286
HADAMARD_B = -EULER_GAMMA / 2 - 1 + math.log(4 * math.pi) / 2


def positive_sum_exact(s: complex) -> float:
    """sum_rho Re 1/(s - rho) over all nontrivial zeros, from the Hadamard product."""
    s = mp.mpc(s)
    val = mp.zeta(s, derivative=1) / mp.zeta(s) + 1 / (s - 1) + mp.digamma(s / 2 + 1) / 2
    return float(mp.re(val) - mp.log(mp.pi) / 2)


def hadamard_sum_exact(s: complex) -> float:
    """Re sum_rho (1/(s - rho) + 1/rho) over all nontrivial zeros (real for real s)."""
    return positive_sum_exact(s) - HADAMARD_B


def zero_terms(gammas, s: complex = 2.0):
    """Arrays over rho = 1/2 + i gamma and its conjugate: Re 1/(s - rho), 1/(s-rho) + 1/rho, rho."""
    g = np.asarray(gammas, dtype=float)
    rho = np.concatenate([0.5 + 1j * g, 0.5 - 1j * g])
    re_inv = (1.0 / (s - rho)).real
    had = 1.0 / (s - rho) + 1.0 / rho
    return re_inv, had, rho


def positive_partial(gammas, s: complex = 2.0) -> float:
    return float(np.sum(zero_terms(gammas, s)[0]))


def hadamard_partial(gammas, s: complex = 2.0) -> complex:
    return complex(np.sum(zero_terms(gammas, s)[1]))


def tail_estimate(T: float, weight: float) -> float:
    """Riemann-von Mangoldt tail int_T^inf (log(t/2pi)/2pi) weight/t^2 dt for pair terms weight/t^2."""
    return weight * (math.log(T / (2 * math.pi)) + 1) / (2 * math.pi * T)


def lean_re_constant(s: complex) -> float:
    """C_s of ``re_inv_sub_le``: (sigma - 1/4)(1 + |s|/(sigma - 1))^2."""
    sig = s.real
    return (sig - 0.25) * (1 + abs(s) / (sig - 1)) ** 2


def lean_hadamard_constant(s: complex, delta: float) -> float:
    """Constant of ``norm_inv_sub_add_inv_le``: |s|(1 + |s|/delta)."""
    return abs(s) * (1 + abs(s) / delta)
