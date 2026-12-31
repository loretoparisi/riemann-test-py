"""Numerical companion of Landau's theorem with poles (Step 5, non-split sum).

Lean: lean/RiemannLab/LandauMellinPoles.lean, LandauMellinNonsplit.lean. Item 1 is numerical
evidence only (finite range). Items 2-3 check the mechanisms used in the proof (sign lemma,
real zeros forcing growth) on planted/synthetic data. Item 4 checks that the zeros of zeta and
L(s, chi_{-4}) on Re s = 1/2 differ, so the hypothesis must fail for every beta < 1/2.
"""

import mpmath as mp
import numpy as np
import pytest

from riemann_lab.step5_mellin import von_mangoldt_sieve
from riemann_lab.step5_poles import (
    CHARACTERS,
    DISCRIMINANTS,
    L_chi,
    char_values,
    first_zero_L,
    first_zero_zeta,
    nonsplit_sums,
    planted_siegel_sup,
    sign_lemma_limit,
    sup_nonsplit_ratio,
    window_sup_nonsplit_ratio,
)

N = 10**6
BETAS = (0.5, 0.6, 0.75)


@pytest.fixture(scope="module")
def lam():
    return von_mangoldt_sieve(N)


@pytest.fixture(scope="module")
def sums(lam):
    return {name: nonsplit_sums(N, name, lam) for name in CHARACTERS}


# 0. Characters are the real primitive characters (Kronecker symbols) and S is the non-split sum.


@pytest.mark.parametrize("name", list(CHARACTERS))
def test_characters_are_kronecker(name):
    D = DISCRIMINANTS[name]
    n = np.arange(1, 200)
    vals = char_values(name, n)
    ref = np.array([0 if np.gcd(int(k), abs(D)) > 1 else _kronecker(D, int(k)) for k in n])
    assert np.array_equal(vals, ref)
    # complete multiplicativity
    a, b = np.meshgrid(np.arange(1, 40), np.arange(1, 40))
    assert np.array_equal(char_values(name, a * b), char_values(name, a) * char_values(name, b))


def _kronecker(D, k):
    """Kronecker symbol (D/k) for k >= 1 via Jacobi symbol and the (D/2) rule."""
    res = 1
    while k % 2 == 0:
        k //= 2
        if D % 2 == 0:
            return 0
        res *= 1 if D % 8 in (1, 7) else -1
    return res * _jacobi(D, k)


def _jacobi(a, n):
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def test_nonsplit_sum_direct(lam, sums):
    M = 2000
    for name in CHARACTERS:
        S = nonsplit_sums(M, name, lam)
        direct = sum(lam[k] * (1 - int(char_values(name, k))) for k in range(1, M + 1))
        assert abs(S[M] - direct) < 1e-8
    # S(n) ~ n (prime number theorem in progressions)
    for S in sums.values():
        assert abs(S[N] / N - 1) < 5e-3


# 1. Numerical evidence only (NOT proof): one-sided bound on n <= 10^6.
#    Measured 2026-12-31 (module docstring); bounds = measured * 1.01, rounded up.

SUP_MEASURED = {
    "chi_-4": (1.5788, 0.7873, 0.4058),
    "chi_3": (1.2800, 0.5978, 0.3286),
    "chi_5": (1.5267, 0.9342, 0.5195),
    "chi_8": (1.8072, 1.1868, 0.6458),
    "chi_-8": (1.7832, 0.8291, 0.3867),
}


@pytest.mark.parametrize("name", list(CHARACTERS))
def test_sup_ratio_table(sums, name):
    vals = [sup_nonsplit_ratio(N, b, name, sums[name]) for b in BETAS]
    for v, m in zip(vals, SUP_MEASURED[name]):
        assert np.isfinite(v)
        assert 0 < v < m * 1.01 + 1e-4
        assert abs(v - m) < 1e-4
    # larger beta gives a smaller normalised sup
    assert vals[0] > vals[1] > vals[2]


def test_growth_beta_half(sums):
    """beta = 1/2: the sup is non-decreasing in N, no visible growth up to 10^6 (finite data)."""
    for name, S in sums.items():
        full = [sup_nonsplit_ratio(M, 0.5, name, S) for M in (10**4, 10**5, 10**6)]
        assert full[0] <= full[1] <= full[2] < 2.0
        win = [window_sup_nonsplit_ratio(S, 0.5, M) for M in (10**4, 10**5, 10**6)]
        assert all(1.0 < w < 2.0 for w in win)
        assert full[2] >= max(win) - 1e-12


# 2. Sign lemma (not_eventually_nonneg_sub_logDeriv): (x - x0)(K - E'/E) -> -m as x -> x0+.


@pytest.mark.parametrize(
    "x0,m,h,K",
    [
        (0.8, 1, lambda s: mp.exp(s) + 1, lambda s: mp.cos(s)),
        (0.8, 2, lambda s: mp.exp(s) + 1, lambda s: mp.cos(s)),
        (0.65, 3, lambda s: mp.zeta(s + 1), lambda s: 1 / (s + 2)),
        (0.9, 1, lambda s: 2 + mp.sin(5 * s), lambda s: mp.mpf(100)),
    ],
)
def test_sign_lemma_planted(x0, m, h, K):
    vals = [sign_lemma_limit(x0, m, h, K, eps) for eps in (1e-2, 1e-4, 1e-6, 1e-8)]
    errs = [abs(v + m) for v in vals]
    assert errs[-1] < 1e-5
    # error is O(eps): decreases monotonically to 0
    assert all(a > b for a, b in zip(errs, errs[1:]))
    # K - E'/E is negative (real part) just to the right of x0: not eventually >= 0
    for eps in (1e-6, 1e-8):
        v = sign_lemma_limit(x0, m, h, K, eps)
        assert v / mp.mpf(eps) < 0


# 3. Siegel-zero mechanism (synthetic): a real zero x0 > beta adds n^{x0}/x0 to S(n) - n,
#    so the normalised sup grows like N^{x0 - beta}/x0.


@pytest.mark.parametrize("x0", [0.8, 0.9, 0.95])
def test_planted_siegel_growth(sums, x0):
    beta = 0.6
    Ns = [10**3, 10**4, 10**5, 10**6]
    sup = planted_siegel_sup(sums["chi_-4"], x0, beta, Ns)
    assert all(a < b for a, b in zip(sup, sup[1:]))
    # log-log slope over the last two decades close to x0 - beta
    slope = np.log10(sup[-1] / sup[-3]) / 2
    assert abs(slope - (x0 - beta)) < 0.03
    # and dominated by the planted term N^{x0 - beta}/x0
    assert sup[-1] == pytest.approx(N ** (x0 - beta) / x0, rel=0.1)
    # without the planted zero the sup stays bounded (evidence)
    assert sup_nonsplit_ratio(N, beta, "chi_-4", sums["chi_-4"]) < 1.0


# 4. First zeros differ: the conclusion (shared zero orders on Re s > beta) is false for
#    beta < 1/2, so the hypothesis fails for every C there.


def test_first_zeros_differ():
    gz = first_zero_zeta()
    gL = first_zero_L("chi_-4", 6.02)
    gL3 = first_zero_L("chi_3", 8.04)
    assert abs(gz - mp.mpf("14.1347251417346937904572519836")) < 1e-10
    assert abs(gL - mp.mpf("6.0209489046975966549")) < 1e-10
    assert abs(gL3 - mp.mpf("8.0397371557")) < 1e-8
    with mp.workdps(20):
        rho = mp.mpf(0.5) + 1j * gL
        assert abs(L_chi(rho, "chi_-4")) < 1e-12
        # zeta has no zero there: (s - 1) zeta(s) and L(s, chi_{-4}) have different orders at rho
        assert abs((rho - 1) * mp.zeta(rho)) > 0.1
        rz = mp.mpf(0.5) + 1j * gz
        assert abs(mp.zeta(rz)) < 1e-12
        assert abs(L_chi(rz, "chi_-4")) > 0.1
    # mpmath.dirichlet agrees with the Euler-product value at s = 2: L(2, chi_{-4}) = Catalan
    assert abs(L_chi(2, "chi_-4") - mp.catalan) < 1e-15
