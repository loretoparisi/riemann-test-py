"""Fast checks for the Step 5 Moebius / Liouville scout, strand M5 (control numerics).

Numbers are uncertified floats; all comparisons are tolerance-based."""
import math
import os
import sys

import numpy as np
import pytest

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-mobius-liouville"))

import m5_controls as C  # noqa: E402

N_SMALL = 2 * 10 ** 4
N_MID = 10 ** 6


@pytest.fixture(scope="module")
def mid():
    Mc, Lc = C.mertens_chi4(N_MID)
    return Mc, Lc


def test_sieve_against_sympy():
    from sympy import factorint
    from sympy.functions.combinatorial.numbers import mobius

    mu, lam = C.sieve_mu_lambda(1000)
    for n in range(1, 1001):
        assert mu[n] == int(mobius(n))
        assert lam[n] == (-1) ** sum(factorint(n).values())


def test_mertens_chi4_small_values():
    Mc, Lc = C.mertens_chi4(200)
    mu, lam = C.sieve_mu_lambda(200)
    ch = C.chi4(200)
    for x in (1, 3, 5, 17, 99, 200):
        assert Mc[x] == sum(int(mu[n]) * int(ch[n]) for n in range(1, x + 1))
        assert Lc[x] == sum(int(lam[n]) * int(ch[n]) for n in range(1, x + 1))
    assert Mc[3] == 2  # mu(3) chi(3) = (-1)(-1)


def test_true_object_sqrt_size(mid):
    Mc, Lc = mid
    x = np.arange(10 ** 3, N_MID + 1)
    assert (np.abs(Mc[x]) / np.sqrt(x)).max() < 1.0
    assert (np.abs(Lc[x]) / np.sqrt(x)).max() < 2.0
    assert 0.4 < C.loglog_slope(Mc, 1e3, N_MID) < 0.6


def test_ofe_h_series_and_growth():
    A, B = 5 ** 0.8, 5 ** 0.2
    h = C.ofe_h(12)
    # (1 + A u)(1 + B u) * sum h_k u^k = 1
    prod = np.convolve([1.0, A + B, A * B], h)[:13]
    assert abs(prod[0] - 1) < 1e-12
    assert np.max(np.abs(prod[1:]) / (1 + np.abs(h[1:]) * A)) < 1e-10
    ratio = np.abs(h) / A ** np.arange(13)
    assert abs(ratio[-1] - A / (A - B)) < 1e-3  # |h(p^k)| ~ p^{k b} A/(A-B): unbounded


def test_twist_summatory_equals_convolution():
    mu, _ = C.sieve_mu_lambda(N_SMALL)
    muchi = (mu * C.chi4(N_SMALL)).astype(np.int64)
    Mc = np.cumsum(muchi)
    h = C.ofe_h(10)
    coeff = C.coeffs_twisted(muchi, 5, h)
    assert np.allclose(np.cumsum(coeff), C.twist_by_prime_power(Mc, 5, h), rtol=1e-12, atol=1e-6)


def test_ofe_coeffs_multiplicative_and_series():
    from flint import acb, dirichlet_char

    mu, _ = C.sieve_mu_lambda(N_SMALL)
    muchi = (mu * C.chi4(N_SMALL)).astype(np.int64)
    c = C.coeffs_twisted(muchi, 5, C.ofe_h(10))
    for m in range(2, 60):
        for n in range(m + 1, 60):
            if math.gcd(m, n) == 1 and m * n <= N_SMALL:
                assert abs(c[m * n] - c[m] * c[n]) < 1e-8 * (1 + abs(c[m * n]))
    s = 3.0
    n = np.arange(1, N_SMALL + 1, dtype=float)
    ser = float(np.sum(c[1:] * n ** -s))
    L = complex(acb.dirichlet_l(acb(s), dirichlet_char(4, 3))).real
    G = L * (1 + 5 ** (0.8 - s)) * (1 + 5 ** (0.2 - s))
    assert abs(ser - 1 / G) < 1e-6


def test_ofe_growth_is_x_to_beta0(mid):
    Mc, _ = mid
    MG = C.twist_by_prime_power(Mc, 5, C.ofe_h(10))
    slope = C.loglog_slope(MG, 1e3, N_MID)
    assert 0.74 < slope < 0.88
    # vertical line of zeros at Re s = 0.8 with spacing 2 pi / log 5
    assert abs(C.ofe_scaling_ratio(MG, 10 ** 4, N_MID // 5) + 5 ** 0.8) < 0.15
    # the classical bounds o(x) still hold for the control (b < 1)
    x = np.arange(N_MID // 10, N_MID + 1)
    assert (np.abs(MG[x]) / x).max() < 0.2
    assert (np.abs(MG[x]) / np.sqrt(x)).max() > 20  # far above sqrt size


@pytest.mark.parametrize("a", [1.0, -1.0, 0.9, 1j, complex(0.6, -0.8), 0.5])
def test_bounded_local_factor_stays_sqrt_size(mid, a):
    Mc, _ = mid
    assert C.local_zero_real_part_bounded(a) <= 1e-12
    Mb = np.abs(C.twist_by_prime_power(Mc, 5, C.bounded_h(10, a)))
    x = np.arange(10 ** 3, N_MID + 1)
    assert (Mb[x] / np.sqrt(x)).max() < 1.5


def test_dh_coefficient_convention():
    from flint import dirichlet_char

    chi, chib = dirichlet_char(5, 2), dirichlet_char(5, 3)
    assert abs(complex(chi(2)) - 1j) < 1e-12
    a = C.dh_coeffs(40)
    for n in range(1, 41):
        v = 0.5 * (1 - 1j * C.KAPPA) * complex(chi(n)) + 0.5 * (1 + 1j * C.KAPPA) * complex(chib(n))
        assert abs(v - a[n]) < 1e-12


def test_dh_inverse_and_nonmultiplicative():
    a = C.dh_coeffs(N_SMALL)
    b = C.dirichlet_inverse(a)
    c = C.dirichlet_convolve(a[:3001], b[:3001])
    assert abs(c[1] - 1) < 1e-12 and np.abs(c[2:]).max() < 1e-10
    n = np.arange(1, N_SMALL + 1, dtype=float)
    assert abs(np.sum(b[1:] * n ** -2.0) - (1 / C.dh_value(2.0)).real) < 1e-5
    assert abs(b[6] - b[2] * b[3]) > 0.5  # -1.1614 vs -0.0807
    assert len(C.multiplicativity_defects(b, 30)) > 50


def test_dh_offline_zero_seen_in_partial_sums():
    a = C.dh_coeffs(2 * 10 ** 5)
    B = np.cumsum(C.dirichlet_inverse(a))
    cfit, cpred, _ = C.dh_zero_projection(B, 2e4, 2e5)
    assert abs(cfit - cpred) < 0.1 * abs(cpred)
    assert abs(C.dh_value(C.DH_ZERO)) < 1e-4
