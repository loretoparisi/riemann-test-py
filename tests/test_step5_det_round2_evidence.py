"""Evidence checks for ``docs/plans/step5-determinant/round2/`` (numerics only, not proof).

Honesty label: these check the numerical claims behind NEGATIVE round-2 research findings about
simplifying the arithmetic determinant balance of a published GRH proof. Nothing here is progress
on PickHypF, ZeroFreeRe or GRH.

* function-field.md: Stepanov-Bombieri parameters on y^2 = x^3 - x over F_{p^2} (m-independent loss
  per lift, (bound - q - 1)/sqrt q -> 3); the Bhargava factorial identity over Z[i]; the global
  Artin symbol at an inert prime is complex conjugation (degree 1, obstruction O3); no Frobenius
  lift at 2 on Z[i] (obstruction O4).
* sieve.md: the true psi_chi4 stays at the sqrt(x) scale while Brun-Titchmarsh loses a constant
  factor on the main term.
* level-prime.md: von Staudt-Hurwitz denominators of the Hurwitz numbers H_{4k} (elementary per-lift
  cost) versus their numerator.
* explicit-formula.md: the archimedean weight Omega(r) of L(s, chi_-4) is negative at r = 0 and
  increasing in |r|; the crude Cauchy-Schwarz bound only proves small-support positivity for
  F-support up to about 0.454 < log 3.
"""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np
import pytest
import sympy
from scipy.special import digamma


# --------------------------------------------------------------------------- function field
def _points_E(p: int) -> int:
    """#E(F_{p^2}) for E: y^2 = x^3 - x, p = 3 mod 4, F_{p^2} = F_p[i]."""
    els = [(a, b) for a in range(p) for b in range(p)]

    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    sq: dict = {}
    for y in els:
        s = mul(y, y)
        sq[s] = sq.get(s, 0) + 1
    n = 1
    for x in els:
        r = mul(mul(x, x), x)
        n += sq.get(((r[0] - x[0]) % p, (r[1] - x[1]) % p), 0)
    return n


def _bombieri(q0: int, g: int = 1):
    m = q0 - 1
    n = 2 * g - 1
    while (m + 1 - g) * (n + 1 - g) <= q0 * m + n + 1 - g:
        n += 1
    return m, n, 1 + m + q0 * n


@pytest.mark.parametrize("p", [3, 7, 11, 19, 23])
def test_stepanov_bombieri_cm_curve(p):
    q = p * p
    N = _points_E(p)
    assert N == (p + 1) ** 2  # supersingular, maximal over F_{p^2}
    m, n, bound = _bombieri(p)
    assert N <= bound
    assert p * (N - 1) <= p * m + q * n  # gain <= cost (product formula on the curve)
    assert bound - q - 1 <= 3 * p + 5  # loss per lift O(2g+1) = 3 (+ O(1/q0)), independent of q0


def test_stepanov_loss_tends_to_three():
    _, _, b = _bombieri(43)
    assert abs((b - 43 * 43 - 1) / 43 - 3) < 0.1


def _prime_ideal_norms(X):
    out = []
    for p in sympy.primerange(2, X + 1):
        if p == 2:
            out.append((2, 1))
        elif p % 4 == 1:
            out.append((p, 2))
        elif p * p <= X:
            out.append((p * p, 1))
    return out


def _psi_K(t):
    s = 0.0
    for Nm, c in _prime_ideal_norms(int(t)):
        t2 = Nm
        while t2 <= t:
            s += c * math.log(Nm)
            t2 *= Nm
    return s


@pytest.mark.parametrize("n", [50, 300])
def test_bhargava_factorial_identity(n):
    lhs = 0.0
    for Nm, c in _prime_ideal_norms(n):
        e, t = 0, Nm
        while t <= n:
            e += n // t
            t *= Nm
        assert e <= n / (Nm - 1)  # multiplicity costs degree linearly, no free multiplicity
        lhs += c * e * math.log(Nm)
    rhs = sum(_psi_K(n / k) for k in range(1, n + 1))
    assert abs(lhs - rhs) < 1e-8 * lhs


@pytest.mark.parametrize("p", [3, 7, 11])
def test_inert_artin_symbol_is_conjugation(p):
    for a in range(p):
        for b in range(p):
            za, zb = 1, 0
            for _ in range(p):
                za, zb = (za * a - zb * b) % p, (za * b + zb * a) % p
            assert (za, zb) == (a, (-b) % p)


def test_no_frobenius_lift_at_two():
    # psi(i) must be = i^2 = -1 mod 2Z[i]; id gives i - (-1) = 1 + i, conj gives -i + 1.
    for psi_i in [(0, 1), (0, -1)]:
        diff = (psi_i[0] + 1, psi_i[1])
        assert not (diff[0] % 2 == 0 and diff[1] % 2 == 0)


# --------------------------------------------------------------------------- sieve
@pytest.fixture(scope="module")
def chebyshev_1e5():
    X = 10**5
    sieve = np.ones(X + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(X**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    lam = np.zeros(X + 1)
    for p in np.nonzero(sieve)[0]:
        q = int(p)
        while q <= X:
            lam[q] = math.log(p)
            q *= int(p)
    n = np.arange(X + 1)
    chi = np.zeros(X + 1)
    chi[n % 4 == 1] = 1
    chi[n % 4 == 3] = -1
    return X, np.cumsum(lam * chi), np.cumsum(lam) + np.cumsum(lam * chi)


def test_psi_chi4_at_sqrt_scale(chebyshev_1e5):
    X, psichi, psiK = chebyshev_1e5
    xs = np.arange(100, X + 1)
    r = psichi[xs] / np.sqrt(xs)
    assert abs(r.min() - (-1.3269)) < 1e-3 and int(xs[np.argmin(r)]) == 1583
    assert np.max((psiK[xs] - xs) / np.sqrt(xs)) < 1.74


def test_brun_titchmarsh_loses_main_term():
    # 2 log x * BT bound for theta_1 divided by x: constant factor > 2, so the gap is linear in x.
    for x in [10**4, 10**5, 10**6]:
        bt = 2 * x / (2 * math.log(x / 4))
        assert 2 * math.log(x) * bt / x > 2.0


# --------------------------------------------------------------------------- level prime
def _hurwitz(K):
    c = {}
    for k in range(1, K + 1):
        s = sum(c[i] * c[k - i] for i in range(1, k))
        c[k] = Fraction(6 * s - (2 if k == 1 else 0)) / ((4 * k - 2) * (4 * k - 3) - 12)
    return {4 * k: c[k] * 4 * k * math.factorial(4 * k - 2) / Fraction(2) ** (4 * k) for k in c}


def test_hurwitz_numbers_and_von_staudt():
    H = _hurwitz(16)
    assert H[4] == Fraction(1, 10) and H[8] == Fraction(3, 10) and H[12] == Fraction(567, 130)
    worst = 0.0
    for n, h in H.items():
        pred = sum(math.log(p) for p in sympy.primerange(3, n + 2) if p % 4 == 1 and n % (p - 1) == 0)
        worst = max(worst, abs(math.log(h.denominator) - pred))
    assert worst <= math.log(2) + 1e-12  # elementary denominator cost, exact up to log 2


def test_hurwitz_numerator_has_free_part():
    H = _hurwitz(16)
    num = H[64].numerator
    cof = num
    for p in list(sympy.primerange(2, 256)):
        while cof % p == 0:
            cof //= p
    assert cof > 1  # unpredicted large primes: what the Selmer control must bound


# --------------------------------------------------------------------------- explicit formula
def _omega(r):
    return np.log(4 / np.pi) + np.real(digamma(0.75 + 0.5j * r))


def test_omega_negative_at_zero_and_increasing():
    r = np.linspace(0, 200, 20001)
    om = _omega(r)
    assert abs(om[0] - (-0.844296)) < 1e-5
    assert np.all(np.diff(om) > 0)
    r0 = r[np.argmax(om > 0)]
    assert 1.55 < r0 < 1.58


def test_crude_small_support_bound_below_log3():
    r = np.linspace(0, 200, 200001)
    om = _omega(r)
    R = r[om > 0]
    omR = om[om > 0]
    c = np.pi * omR / (2 * R * (omR - om[0]))
    cmax = float(c.max())
    assert abs(cmax - 0.22692) < 1e-4
    assert 2 * cmax < math.log(3)
