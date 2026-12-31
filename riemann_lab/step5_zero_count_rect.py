"""Numerical companion of ``lean/RiemannLab/ZeroCountRect.lean`` (evidence, not proof).

The Lean bounds (``Z(3/2) = sum n^{-4} = zeta(4)``):

* ``L(s, chi)``, ``chi != 1`` mod ``N``: zeros in ``1/4 <= Re s <= 1``, ``T <= Im s <= T + 1``, with
  multiplicity, are at most ``log(10 N (|T + 1/2| + 8) zeta(4)) / log(78/77)``;
* ``zeta``: same rectangle, ``|T + 1/2| >= 8``, at most ``log(11 (|T + 1/2| + 8) zeta(4)) / log(78/77)``;
* ``sum m(rho) / (1 + gamma^2)`` is bounded by ``sum_k 3 B(k) / (1 + k^2)`` with
  ``B(k) = max(log(A (|k + 1/2| + 8)) / log(78/77), 0)``.
"""

from __future__ import annotations

import math

import mpmath as mp
import numpy as np

Z32 = math.pi ** 4 / 90  # Z(3/2) = sum_{n>=1} n^{-4}
LOG_RATIO = math.log(78 / 77)


def rect_bound_L(N: int, T: float) -> float:
    return math.log(10 * N * (abs(T + 0.5) + 8) * Z32) / LOG_RATIO


def rect_bound_zeta(T: float) -> float:
    if abs(T + 0.5) < 8:
        raise ValueError("the Lean zeta bound needs |T + 1/2| >= 8")
    return math.log(11 * (abs(T + 0.5) + 8) * Z32) / LOG_RATIO


def window_counts(gammas, kmin: int, kmax: int) -> dict[int, int]:
    """Number of ordinates in each closed window [k, k+1] (a zero on an integer is counted twice)."""
    g = np.asarray(gammas, dtype=float)
    return {k: int(np.count_nonzero((g >= k) & (g <= k + 1))) for k in range(kmin, kmax + 1)}


def weight_constant(A: float, K: int = 200000) -> float:
    """Truncation of the Lean constant sum_k 3 B(k) / (1 + k^2) over |k| <= K (a lower estimate)."""
    k = np.arange(-K, K + 1, dtype=float)
    B = np.maximum(np.log(A * (np.abs(k + 0.5) + 8)) / LOG_RATIO, 0.0)
    return float(np.sum(3 * B / (1 + k ** 2)))


def zeta_gammas(n: int) -> list[float]:
    return [float(mp.zetazero(j).imag) for j in range(1, n + 1)]
