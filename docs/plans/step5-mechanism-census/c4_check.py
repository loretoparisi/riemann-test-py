"""Strand c4 numerical checks (light, deterministic, < 30 s).

Checks the elementary facts behind the growth/mean-value verdict:
1. O-FE transfers every upper growth bound of L(s, chi_-4):
   |G/L| <= (1 + p^(b0-sigma)) (1 + p^(1-b0-sigma)) and >= the matching lower product off the zero lines.
2. O-FE has ~ T log p / pi zeros on Re s = b0 with |gamma| <= T (so N_G(b0, T) >> T, violating
   any density bound with exponent < 1), while its unit-window count is O(1) = o(log T),
   consistent with Backlund's local form of Lindelof.
3. The Dirichlet polynomial mean square int_T^{2T} |sum_{n<=N} chi(n) n^{-s}|^2 dt / T matches
   sum_{n<=N} |chi(n)|^2 n^{-2 sigma} (Montgomery-Vaughan diagonal), i.e. mean values see only the diagonal.
"""
import math

import mpmath as mp
import numpy as np

mp.mp.dps = 20
P, B0 = 3, 0.8


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def L(s):
    return mp.power(4, -s) * (mp.zeta(s, 0.25) - mp.zeta(s, 0.75))


def factor(s):
    return (1 + mp.power(P, B0 - s)) * (1 + mp.power(P, 1 - B0 - s))


def check_growth_transfer():
    rng = np.random.default_rng(0)
    for _ in range(12):
        sigma = float(rng.uniform(0.3, 1.5))
        t = float(rng.uniform(10, 500))
        s = mp.mpc(sigma, t)
        ratio = abs(L(s) * factor(s)) / abs(L(s))
        up = (1 + P ** (B0 - sigma)) * (1 + P ** (1 - B0 - sigma))
        lo = abs(1 - P ** (B0 - sigma)) * abs(1 - P ** (1 - B0 - sigma))
        assert lo - 1e-12 <= ratio <= up + 1e-12
    return True


def zeros_of_factor(T):
    # zeros of 1 + p^(b0 - s): s = b0 + i (2k+1) pi / log p; same ordinates on Re s = 1 - b0
    step = 2 * math.pi / math.log(P)
    k = np.arange(-int(T / step) - 2, int(T / step) + 2)
    g = (2 * k + 1) * math.pi / math.log(P)
    return g[np.abs(g) <= T]


def check_zero_counts():
    for T in (1e2, 1e3, 1e4):
        n = len(zeros_of_factor(T))
        assert abs(n - T * math.log(P) / math.pi) <= 2
        for s in (B0 + 1j * zeros_of_factor(T)[:3]):
            assert abs(complex(factor(mp.mpc(s.real, s.imag)))) < 1e-10
    g = zeros_of_factor(1e4)
    per_unit = max(np.sum((g >= a) & (g < a + 1)) for a in range(9000, 9990, 7))
    assert per_unit <= 1  # O(1) per unit window: compatible with Backlund o(log T)
    return True


def check_mean_square_diagonal():
    N, sigma, T = 60, 0.75, 2000.0
    n = np.arange(1, N + 1)
    a = np.array([chi4(k) for k in n], float) * n ** (-sigma)
    t = np.linspace(T, 2 * T, 40001)
    D = (a[None, :] * np.exp(-1j * np.outer(t, np.log(n)))).sum(1)
    ms = np.trapezoid(np.abs(D) ** 2, t) / T
    diag = float((a ** 2).sum())
    # Montgomery-Vaughan: |ms - diag| <= sum |a_n|^2 * O(n) / T
    assert abs(ms - diag) <= 3 * math.pi * float((a ** 2 * n).sum()) / T
    return True


def test_growth_transfer():
    assert check_growth_transfer()


def test_zero_counts():
    assert check_zero_counts()


def test_mean_square_diagonal():
    assert check_mean_square_diagonal()


if __name__ == "__main__":
    print(check_growth_transfer(), check_zero_counts(), check_mean_square_diagonal())
