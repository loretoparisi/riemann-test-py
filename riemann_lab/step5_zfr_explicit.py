"""Numerical companion of the effective de la Vallee Poussin region (Step 5, target (5)).

Lean: ``RiemannLab.LFunction_zeroFree_explicit`` (``ZFRExplicitDirichlet.lean``): for every
Dirichlet character chi mod N, every zero rho of L(s, chi) with |Im rho| >= 1/2 has

    Re rho <= 1 - 13 / (87 D_N log(|Im rho| + 3)),   D_N = 400 (log(11 N + 1) + 10),

and ``RiemannLab.LFunction_chi4_ne_zero_of_explicit_region`` (``Chi4ZFRExplicit.lean``):
L(s, chi_{-4}) != 0 whenever Re s > 1 - 1 / (40000 log(|Im s| + 3)), at every height.

Honesty label: numerics are evidence, NOT proof. They check the explicit inputs used by the Lean
proof (the strip bound |L(s, psi)| <= (11 N + 1)(|t| + 3), 2^omega(N) <= N, and the final
arithmetic inequality with slack) on finite samples. The region is classical and does not give a
zero-free half-plane, so it is not progress toward PickHypF, ZeroFreeRe or GRH.
"""

from __future__ import annotations

import cmath
import math

import mpmath
import sympy


def dvp_D(N: int) -> float:
    """D_N = 400 (log(11 N + 1) + 10)."""
    return 400.0 * (math.log(11 * N + 1) + 10.0)


def dvp_c(N: int) -> float:
    """The region constant c_N = 13 / (87 D_N)."""
    return 13.0 / (87.0 * dvp_D(N))


def region_slack(N: int, ell: float) -> float:
    """RHS - LHS of the arithmetic step ``hW`` of the Lean proof:

    0.48 D ell - [3 + (640/7)(log Cm + log 2 + ell + log(1 + D ell) + 1)],  Cm = 11 N + 1.
    """
    D = dvp_D(N)
    Cm = 11 * N + 1
    lhs = 3 + 640 / 7 * (math.log(Cm) + math.log(2) + ell + math.log1p(D * ell) + 1)
    return D * ell * 12 / 25 - lhs


def characters_mod_prime(p: int) -> list[list[complex]]:
    """All p - 1 Dirichlet characters mod a prime p, as value tables of length p."""
    g = sympy.primitive_root(p)
    log = {pow(g, j, p): j for j in range(p - 1)}
    chars = []
    for k in range(p - 1):
        tab = [0j] * p
        for a, j in log.items():
            tab[a] = cmath.exp(2j * math.pi * j * k / (p - 1))
        chars.append(tab)
    return chars


def principal_mod(N: int) -> list[complex]:
    return [1.0 + 0j if math.gcd(a, N) == 1 else 0j for a in range(N)]


CHI4 = [0j, 1 + 0j, 0j, -1 + 0j]


def L_value(chi: list[complex], s: complex, dps: int = 20) -> complex:
    """L(s, chi) via mpmath (analytic continuation of the periodic Dirichlet series)."""
    with mpmath.workdps(dps):
        return complex(mpmath.dirichlet(s, [mpmath.mpc(c) for c in chi]))


def strip_ratio(chi: list[complex], N: int, s: complex) -> float:
    """|L(s, chi)| / ((11 N + 1)(|Im s| + 3)); the Lean strip bound says this is <= 1."""
    return abs(L_value(chi, s)) / ((11 * N + 1) * (abs(s.imag) + 3))


def omega(N: int) -> int:
    return len(sympy.primefactors(N))


def chi4_region_sigma(t: float) -> float:
    """The boundary 1 - 1 / (40000 log(|t| + 3)) of the explicit chi_{-4} region."""
    return 1.0 - 1.0 / (40000.0 * math.log(abs(t) + 3))
