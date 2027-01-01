"""Numerical companion of ``lean/RiemannLab/ZeroSumSummable.lean`` (evidence, not proof).

Lean (``riemannZeta_summable_order_div_norm_sq``, via ``riemannZeta_sum_order_norm_rpow_bdd`` at
eps = 1): sum m(rho)/|rho|^2 over the zeros of zeta with 1/4 <= Re rho <= 1, |gamma| >= 9 is
summable, with every finite partial sum at most 5^2 * sum_k 4 (1 + |k|)^(-2) B(k).

Classically (Hadamard product of xi), sum over all nontrivial zeros of 1/(rho (1 - rho)) equals
2 + gamma_E - log(4 pi) = 0.0461914..., and on the critical line 1/(rho(1-rho)) = 1/|rho|^2.
"""

from __future__ import annotations

import math

import numpy as np

from riemann_lab.step5_zero_sum_rpow import rpow_constant

EULER_GAMMA = 0.57721566490153286
HADAMARD_SUM = 2 + EULER_GAMMA - math.log(4 * math.pi)


def hadamard_partial(gammas) -> float:
    """sum over rho = 1/2 + i gamma and its conjugate of 1/|rho|^2."""
    g = np.abs(np.asarray(gammas, dtype=float))
    return float(2 * np.sum(1.0 / (0.25 + g ** 2)))


def hadamard_tail_estimate(T: float) -> float:
    """Riemann-von Mangoldt tail: int_T^inf (log(t/2pi)/2pi) 2/t^2 dt = (log(T/2pi)+1)/(pi T)."""
    return (math.log(T / (2 * math.pi)) + 1) / (math.pi * T)


def lean_constant_sq() -> float:
    """Lean bound for the |rho|^(-2) finite sums of zeta: 5^2 times the eps = 1 window constant."""
    return 25 * rpow_constant(1.0)
