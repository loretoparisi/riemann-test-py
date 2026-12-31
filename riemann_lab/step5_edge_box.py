"""Numerical companion of ``lean/RiemannLab/EdgeBoxCount.lean`` (evidence, not proof).

Lean bound (``LFunction_edgeBox_card_le``): for chi mod N, 1/2 <= |T|, 0 < r <= 1/18, the zeros with
Re >= 1 - r and |Im - T| <= r number at most
5 + 5 r + (640/7) r (log(11 N + 1) + log 2 + log(|T| + 3) + log(1 + 1/r) + 1).
"""

from __future__ import annotations

import math

import mpmath as mp


def edge_box_bound(N: int, T: float, r: float) -> float:
    if not (0 < r <= 1 / 18) or abs(T) < 0.5:
        raise ValueError("needs 0 < r <= 1/18 and |T| >= 1/2")
    M = math.log(11 * N + 1) + math.log(2) + math.log(abs(T) + 3) + math.log(1 + 1 / r)
    return 5 + 5 * r + 640 / 7 * r * (M + 1)


def natural_r(T: float) -> float:
    return min(1 / 18, 1 / math.log(abs(T) + 3))


def zeta_logderiv_centre(T: float, r: float) -> float:
    """|zeta'/zeta(1 + r + iT)| (the Lean centre bound is <= 1/r + 1)."""
    z = mp.mpc(1 + r, T)
    return float(abs(mp.zeta(z, derivative=1) / mp.zeta(z)))
