"""Numerical companion of the one-sided Mellin form of Landau's theorem (Step 5).

Lean: lean/RiemannLab/MellinKernels.lean, LandauMellin.lean, LandauMellinPrimes.lean,
ZetaRealNeg.lean. Items 1-4 check identities and bounds that are proved in Lean. Item 5 is
numerical evidence only (finite range); it does not prove any one-sided bound.
"""

import math

import mpmath as mp
import numpy as np
import pytest

from riemann_lab.step5_mellin import (
    chi4,
    detection_scale,
    g_kernel,
    psi_sums,
    sup_normalised_excess,
    von_mangoldt_sieve,
    w_kernel,
    zeta_real_negative_grid,
)

N = 10**6


@pytest.fixture(scope="module")
def lam():
    return von_mangoldt_sieve(N)


@pytest.fixture(scope="module")
def sums(lam):
    return np.cumsum(lam), np.cumsum(lam * chi4(np.arange(N + 1)))


# 1. zeta(sigma) < 0 on (0, 1), eta(sigma) > 0 (ZetaRealNeg.lean).


def test_zeta_real_negative_and_eta_positive():
    sig, z, e = zeta_real_negative_grid(num=40, lo=0.001, hi=0.999, dps=25)
    assert len(sig) == 40
    assert abs(sig[0] - mp.mpf("0.001")) < 1e-15 and abs(sig[-1] - mp.mpf("0.999")) < 1e-15
    with mp.workdps(25):
        for x, zx, ex in zip(sig, z, e):
            assert zx < 0
            assert ex > 0
            assert abs(ex - mp.altzeta(x)) < mp.mpf("1e-18")


def test_eta_limits():
    with mp.workdps(25):
        assert abs(mp.altzeta(mp.mpf("1e-12")) - mp.mpf(1) / 2) < 1e-11
        assert abs(mp.altzeta(1) - mp.log(2)) < 1e-20


# 2. Kernel bounds (norm_w_le, norm_g_le).


def test_kernel_bounds_random():
    rng = np.random.default_rng(20261231)
    M = 20000
    s = rng.uniform(1e-3, 3.0, M) + 1j * rng.uniform(-30.0, 30.0, M)
    n = rng.integers(1, 10**4 + 1, M).astype(np.float64)
    n[:100] = 1.0
    sig = s.real
    assert np.all(np.abs(w_kernel(n, s)) <= np.abs(s) * n ** (-sig - 1) * (1 + 1e-12))
    assert np.all(np.abs(g_kernel(n, s)) <= np.abs(s + 1) * n ** (-sig - 2) * (1 + 1e-12))


def test_kernels_match_mpmath():
    with mp.workdps(30):
        for n, s in [(1, 0.5 + 2j), (7, 2.5 + 3j), (1000, 0.1 - 25j)]:
            S = mp.mpc(s)
            w = mp.power(n, -S) - mp.power(n + 1, -S)
            g = mp.power(n, -(S + 1)) - w / S
            assert abs(complex(w) - complex(w_kernel(n, s))) < 1e-13 * max(1, abs(complex(w)))
            assert abs(complex(g) - complex(g_kernel(n, s))) < 1e-12 * abs(complex(g)) + 1e-18


# 3. Abel identity and split identity at s = 2.5 + 3i (LSeries_eq_tsum_S_mul_w, tsum_S_mul_cpow_eq).

S0 = 2.5 + 3j


def _reference(b_name):
    with mp.workdps(25):
        s = mp.mpc(S0)
        if b_name == "lambda":
            return complex(-mp.zeta(s, derivative=1) / mp.zeta(s))
        return complex(mp.zeta(s))


@pytest.mark.parametrize("b_name", ["lambda", "one"])
def test_abel_and_split_identity(lam, b_name):
    b = lam if b_name == "lambda" else np.ones(N + 1)
    b = b.copy()
    b[0] = 0.0
    S = np.cumsum(b)[1:]
    n = np.arange(1, N + 1, dtype=np.float64)
    ns = np.exp(-S0 * np.log(n))
    L_trunc = np.sum(b[1:] * ns)
    abel = np.sum(S * w_kernel(n, S0))
    # finite summation by parts: sum_{n<=N} S(n) w_n = sum_{n<=N} b_n n^{-s} - S(N) (N+1)^{-s}
    assert abs(abel + S[-1] * (N + 1.0) ** (-S0) - L_trunc) < 1e-12
    ref = _reference(b_name)
    # tails are O(N^{-3/2}) since S(n) <= 1.1 n
    assert abs(L_trunc - ref) < 1e-6
    assert abs(abel - ref) < 1e-6
    lhs = np.sum(S * ns / n)
    rhs = ref / S0 + np.sum(S * g_kernel(n, S0))
    assert abs(lhs - rhs) < 1e-6


# 4. Key formula of LandauMellin.lean at real sigma = 2, a = Lambda, beta = 0.6, C = 2:
#    D(sigma) = zeta(sigma) + C zeta(sigma+1-beta) - (-zeta'/zeta)(sigma)/sigma - sum psi(n) g_n(sigma).


def test_defect_series_identity(sums):
    sigma, beta, C = 2.0, 0.6, 2.0
    psi = sums[0][1:]
    n = np.arange(1, N + 1, dtype=np.float64)
    T = n + C * n**beta - psi
    D = np.sum(T * n ** (-1 - sigma))
    # tail of D: sum_{n>N} (n + C n^beta - psi(n)) n^{-3}, dominated by C N^{beta-sigma}/(sigma-beta)
    D += C * N ** (beta - sigma) / (sigma - beta)
    R = np.sum(psi * g_kernel(n, sigma).real)
    with mp.workdps(25):
        z = mp.zeta(sigma)
        rhs = z + C * mp.zeta(sigma + 1 - beta) - (-mp.zeta(sigma, derivative=1) / z) / sigma
    assert abs(D - (float(rhs) - R)) < 1e-6


# 5. Numerical evidence only (NOT proof): one-sided excess on n <= 10^6.
#    Measured on 2026-12-31: psi: 0.7102 (beta 0.5), 0.2984 (0.6), 0.1349 (0.75);
#    psi + psi_chi4: 1.7335 (0.5), 0.6698 (0.6), 0.2669 (0.75). Bounds = measured * 1.01, rounded up.

SUP_BOUNDS = {
    (0.5, False): 0.72,
    (0.6, False): 0.31,
    (0.75, False): 0.14,
    (0.5, True): 1.76,
    (0.6, True): 0.68,
    (0.75, True): 0.27,
}


@pytest.mark.parametrize("beta,twisted", list(SUP_BOUNDS), ids=lambda v: str(v))
def test_sup_normalised_excess_evidence(sums, beta, twisted):
    v = sup_normalised_excess(N, beta, twisted=twisted, sums=sums)
    assert np.isfinite(v)
    assert 0 < v < SUP_BOUNDS[(beta, twisted)]


def test_psi_sanity(sums):
    psi, psi_chi = sums
    # psi(n) = log lcm(1, ..., n)
    assert abs(psi[100] - float(mp.log(math.lcm(*range(1, 101))))) < 1e-9
    assert abs(psi[N] / N - 1) < 1e-3
    assert abs(psi_chi[N]) < 2 * np.sqrt(N) * np.log(N)
    p, q = psi_sums(1000)
    assert np.allclose(p, psi[:1001]) and np.allclose(q, psi_chi[:1001])


def test_detection_scale():
    rho = 0.8 + 14.134725j
    xs = [detection_scale(C, rho, 0.6) for C in (0.5, 1.0, 2.0, 5.0, 10.0)]
    assert all(a < b for a, b in zip(xs, xs[1:]))
    assert abs(detection_scale(2.0, rho, 0.6) - abs(rho) ** 5) < 1e-6 * abs(rho) ** 5
    with pytest.raises(ValueError):
        detection_scale(1.0, 0.5 + 14j, 0.6)
