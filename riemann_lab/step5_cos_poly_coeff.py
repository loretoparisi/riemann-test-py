"""Numerical companion of ``lean/RiemannLab/CosPolyCoeff.lean`` (evidence, not proof).

Lean: if P(t) = sum_{k<=n} a_k cos(k t) >= 0 for all real t, then a_0 >= 0 and |a_j| <= 2 a_0 for
1 <= j <= n (integrate P(t)(1 +- cos jt) >= 0 over [0, 2 pi]); hence, when a_0 <= a_1, the width
numerator of the de la Vallee Poussin lemma obeys (sqrt a_1 - sqrt a_0)^2 <= (sqrt 2 - 1)^2 a_0.

Here: Fourier coefficients by quadrature, the Fejer kernel (a_1/a_0 = 2n/(n+1) -> 2, so the
constant 2 is sharp as n -> infinity), and a linear program on a grid for max a_1/a_0 at fixed
degree, compared with the classical Fejer-Egervary-Szasz value 2 cos(pi/(n+2)) (not in Lean).
Classical and elementary; not progress on RH/GRH or PickHypF.
"""

from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linprog


def cos_poly(coeffs, theta):
    theta = np.asarray(theta, dtype=float)
    return sum(c * np.cos(k * theta) for k, c in enumerate(coeffs))


def fourier_coeffs(f, n: int, m: int = 4096):
    """a_0 = (1/2pi) int f, a_j = (1/pi) int f cos(j t), by the (exact for trig polys) midpoint rule."""
    t = (np.arange(m) + 0.5) * 2 * math.pi / m
    y = f(t)
    a = [float(np.mean(y))]
    a += [float(2 * np.mean(y * np.cos(j * t))) for j in range(1, n + 1)]
    return a


def fejer_coeffs(n: int):
    """Fejer kernel K_n(t) = 1 + 2 sum_{k<=n} (1 - k/(n+1)) cos(k t) >= 0."""
    return [1.0] + [2.0 * (1 - k / (n + 1)) for k in range(1, n + 1)]


def fes_bound(n: int) -> float:
    """Sharp Fejer-Egervary-Szasz ratio max a_1/a_0 = 2 cos(pi/(n+2)) at degree n."""
    return 2 * math.cos(math.pi / (n + 2))


def lp_max_ratio(n: int, grid: int = 2000) -> float:
    """max a_1 subject to a_0 = 1 and P(t_i) >= 0 on a grid of [0, pi] (an upper approximation)."""
    t = np.linspace(0, math.pi, grid)
    A = -np.cos(np.outer(t, np.arange(n + 1)))
    c = np.zeros(n + 1)
    c[1] = -1.0
    A_eq = np.zeros((1, n + 1))
    A_eq[0, 0] = 1.0
    bounds = [(None, None)] * (n + 1)
    res = linprog(c, A_ub=A, b_ub=np.zeros(grid), A_eq=A_eq, b_eq=[1.0], bounds=bounds)
    assert res.success
    return float(res.x[1])


def width_num(a0: float, a1: float) -> float:
    return (math.sqrt(a1) - math.sqrt(a0)) ** 2


def width_num_lean_bound(a0: float) -> float:
    return (math.sqrt(2) - 1) ** 2 * a0
