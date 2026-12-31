"""Numerical companion of the Step 5 Schmidt theorem psi(n) - n = Omega_pm(sqrt n) with the
explicit constant C = 1/15 < 1/|rho_1| (and the same for the split chi_{-4} sum).

Honesty label: numerics are evidence, NOT proof. Finite-range witnesses n <= 10^6 of
S(n) > n + C sqrt n and S(n) < n - C sqrt n are consistent with "infinitely often"; the proof is
the Lean theorem (Landau / Schmidt with the zero rho_1 = 1/2 + 14.1347... i of zeta). The Landau
limit h |zeta'/zeta(rho_1 + h)| / |rho_1 + h| -> 1/|rho_1| is an illustration of the constant.

Measured on 2026-12-31 (N = 10^6, C = 1/15), see the constants below; N = 10^7 values are in
the docstring of riemann_lab/step5_omega_half.py (reproduced by its ``report()``).
"""

import math
from fractions import Fraction

import mpmath as mp
import numpy as np
import pytest
import sympy

from riemann_lab.step5_mellin import von_mangoldt_sieve
from riemann_lab.step5_omega_half import (
    C_LEAN,
    count_lower,
    count_upper,
    extremes,
    first_lower,
    first_upper,
    inv_abs_rho1,
    landau_quantity,
    last_lower,
    last_upper,
    psi_and_split,
    rho1,
    sqrt_ratio,
)

N = 10**6
C = float(C_LEAN)
NAMES = ("psi", "split")

# Measured 2026-12-31, N = 10^6, C = 1/15:
#   (S(n) - n)/sqrt(n) over 100 <= n <= N: max (value, argmax), min (value, argmin)
EXT = {
    "psi": (0.710161, 24137, -0.776999, 1422),
    "split": (1.733458, 617537, -1.469262, 1596),
}
FIRST_UPPER = {"psi": 31, "split": 17}  # smallest n with S(n) > n + sqrt(n)/15
FIRST_LOWER_GE2 = {"psi": 2, "split": 2}  # smallest n >= 2 with S(n) < n - sqrt(n)/15 (n = 1 trivial)
FIRST_LOWER_GE1E5 = {"psi": 100897, "split": 105033}
COUNT_UPPER = {"psi": 405401, "split": 381809}
COUNT_LOWER = {"psi": 354997, "split": 487304}
LAST_UPPER = {"psi": 976744, "split": 933445}
INV_ABS_RHO1 = 0.0707035277318122
LANDAU = {0.1: 0.0678633164437, 0.03: 0.0698424654591, 0.01: 0.0704156474142}


@pytest.fixture(scope="module")
def sums():
    psi, split = psi_and_split(N, von_mangoldt_sieve(N))
    return {"psi": psi, "split": split}


def _psi_direct(n):
    """Independent psi(n) and psi(n, chi_{-4}) via sympy primes (prime powers p^k <= n)."""
    psi = psic = 0.0
    for p in sympy.primerange(2, n + 1):
        q, k = p, 1
        chi = (0, 1, 0, -1)[p % 4]
        while q <= n:
            psi += math.log(p)
            psic += math.log(p) * chi**k
            q *= p
            k += 1
    return psi, psic


def test_sums_against_sympy(sums):
    for n in (1, 2, 16, 17, 30, 31, 1422, 1596, 24137):
        psi, psic = _psi_direct(n)
        assert abs(sums["psi"][n] - psi) < 1e-8
        assert abs(sums["split"][n] - (psi + psic)) < 1e-8


@pytest.mark.parametrize("name", NAMES)
def test_extremes(sums, name):
    """The normalised error (S(n) - n)/sqrt(n) oscillates well beyond +-1/15 on both sides."""
    S = sums[name]
    e = extremes(S, 100)
    mx, amx, mn, amn = EXT[name]
    assert abs(e["max"] - mx) < 1e-5 and e["argmax"] == amx
    assert abs(e["min"] - mn) < 1e-5 and e["argmin"] == amn
    assert e["max"] > 10 * C and e["min"] < -10 * C
    # over n >= 1: psi's min is the trivial n = 1 value -1 (S(1) = 0); split's min stays at 1596
    assert extremes(S, 1)["min"] == (-1.0 if name == "psi" else e["min"])


@pytest.mark.parametrize("name", NAMES)
def test_witnesses_both_signs(sums, name):
    """Witnesses of S(n) > n + C sqrt n and S(n) < n - C sqrt n, C = 1/15, keep appearing up to
    N (consistent with Omega_pm, NOT a proof)."""
    S = sums[name]
    w = first_upper(S, C)
    assert w == FIRST_UPPER[name]
    assert S[w] > w + C * math.sqrt(w)
    assert all(S[k] <= k + C * math.sqrt(k) for k in range(1, w))
    assert first_lower(S, C) == 1
    assert first_lower(S, C, 2) == FIRST_LOWER_GE2[name]
    assert first_lower(S, C, 10**5) == FIRST_LOWER_GE1E5[name]
    assert first_upper(S, C, 10**5) == 10**5  # n = 10^5 itself is an upper witness
    assert count_upper(S, C) == COUNT_UPPER[name]
    assert count_lower(S, C) == COUNT_LOWER[name]
    assert last_upper(S, C) == LAST_UPPER[name]
    assert last_lower(S, C) == N
    r = sqrt_ratio(S)
    top = np.arange(1, N + 1) > 9 * N // 10
    assert np.any(top & (r > C)) and np.any(top & (r < -C))
    # witnesses on both sides in every decade 10^3..10^6
    for k in range(3, 7):
        dec = (np.arange(1, N + 1) > 10 ** (k - 1)) & (np.arange(1, N + 1) <= 10**k)
        assert np.any(dec & (r > C)) and np.any(dec & (r < -C))


def test_psi_witness_exact_sympy():
    """psi(31) > 31 + sqrt(31)/15 and psi(n) <= n + sqrt(n)/15 for n < 31, independently."""
    psi31, _ = _psi_direct(31)
    assert psi31 > 31 + math.sqrt(31) / 15
    assert abs(psi31 - math.log(math.lcm(*range(1, 32)))) < 1e-9
    for n in range(1, 31):
        assert _psi_direct(n)[0] <= n + math.sqrt(n) / 15


def test_first_zero_and_constant():
    """zeta(rho_1) = 0, 1/|rho_1| = 0.07070... > 1/15, |rho_1| < 15."""
    with mp.workdps(30):
        r = rho1()
        g = mp.im(r)
        assert mp.re(r) == mp.mpf(1) / 2
        assert abs(g - mp.mpf("14.134725141734693790457251983562")) < 1e-25
        assert abs(mp.zeta(r)) < 1e-25
        # a sign change of the Hardy Z function brackets gamma_1 independently of zetazero
        assert mp.siegelz(14.134) * mp.siegelz(14.135) < 0
        a = abs(r)
        assert a < 15 and 1 / a > mp.mpf(1) / 15
        assert abs(inv_abs_rho1() - INV_ABS_RHO1) < 1e-13
    # exact rational version from the bracket gamma_1 < 14.135: |rho_1|^2 < 1/4 + 14.135^2 < 225
    assert Fraction(1, 4) + Fraction(14135, 1000) ** 2 < 225
    assert Fraction(1, 15) < 1 / 14.1436 and float(INV_ABS_RHO1) > C


def test_landau_limit():
    """h |zeta'/zeta(rho_1 + h)| / |rho_1 + h| -> 1/|rho_1| from below as h -> 0+."""
    inv = float(inv_abs_rho1())
    vals = []
    for h in (0.1, 0.03, 0.01):
        v = float(landau_quantity(h))
        assert abs(v - LANDAU[h]) < 1e-10
        vals.append(v)
    errs = [inv - v for v in vals]
    assert all(e > 0 for e in errs) and errs[0] > errs[1] > errs[2]
    assert errs[2] < 5e-4  # 2.88e-4 at h = 0.01
    # O(h) convergence: err/h roughly constant (0.0284, 0.0289, 0.0288)
    for h, e in zip((0.1, 0.03, 0.01), errs):
        assert 0.02 < e / h < 0.035
    assert vals[2] > C  # already above 1/15 at h = 0.01
