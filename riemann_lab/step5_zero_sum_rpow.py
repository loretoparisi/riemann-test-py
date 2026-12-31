"""Numerical companion of ``lean/RiemannLab/ZeroSumRpow.lean`` (evidence, not proof).

Lean bound (``riemannZeta_sum_order_rpow_bdd``): for every eps > 0 and every finite set of zeros of
zeta with 1/4 <= Re rho <= 1, |gamma| >= 9,

    sum m(rho) (1 + |gamma|)^(-1-eps) <= sum_k 2^(1+eps) (1 + |k|)^(-1-eps) B(k),

with B(k) = max(log(A (|k + 1/2| + 8)) / log(78/77), 0) and A = 11 Z(3/2) = 11 zeta(4).
The ``|rho|`` form costs a further factor 5^(1+eps).
"""

from __future__ import annotations

import math

import numpy as np

from riemann_lab.step5_zero_count_rect import LOG_RATIO, Z32


def window_B(A: float, k: np.ndarray) -> np.ndarray:
    return np.maximum(np.log(A * (np.abs(k + 0.5) + 8)) / LOG_RATIO, 0.0)


def rpow_constant(eps: float, A: float = 11 * Z32, K: int = 2_000_000) -> float:
    """Truncation over |k| <= K of the Lean constant sum_k 2^(1+eps) (1+|k|)^(-1-eps) B(k)."""
    if eps <= 0:
        raise ValueError("needs eps > 0")
    k = np.arange(-K, K + 1, dtype=float)
    return float(np.sum(2 ** (1 + eps) * (1 + np.abs(k)) ** (-1 - eps) * window_B(A, k)))


def zero_sum(gammas, eps: float, norm: bool = False) -> float:
    """sum over rho = 1/2 + i gamma and its conjugate of (1+|gamma|)^(-1-eps) (or |rho|^(-1-eps))."""
    g = np.abs(np.asarray(gammas, dtype=float))
    w = np.hypot(0.5, g) if norm else 1 + g
    return float(2 * np.sum(w ** (-1 - eps)))
