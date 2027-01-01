"""Evidence checks for ``docs/plans/step5-determinant/`` (numerics only, not proof).

Honesty label: these check the numerical claims behind NEGATIVE research findings about
replacing the arithmetic determinant balance of a published GRH proof by a simpler construction.
Nothing here is progress on PickHypF, ZeroFreeRe or GRH.

* CM by the orders Z[f i]: the class average of log(|eta|^4 Im tau) equals
  -log f + sum_{p|f} (1 - chi(p))/(p - chi(p)) log p (chi = chi_{-4}); an exact identity, so it
  gives no inequality (amplification.md, candidate "orders").
* det Sym^m of a 2x2 Gram matrix is det(G)^{m(m+1)/2}: symmetric powers only give powers of one
  number (obstruction O1).
* The one-sided Gaussian Chebyshev ratio (psi_K(n) - n)/sqrt(n), psi_K = sum Lambda (1 + chi_{-4}),
  stays below 1.74 up to n = 10^6 (interface.md; evidence only).
"""

from __future__ import annotations

import math
from itertools import combinations_with_replacement

import mpmath as mp
import numpy as np
import pytest
import sympy

mp.mp.dps = 30


def chi4(n: int) -> int:
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def log_eta4_im(a: int, b: int, c: int):
    D = b * b - 4 * a * c
    tau = (-b + mp.sqrt(D)) / (2 * a)
    q = mp.exp(2j * mp.pi * tau)
    e = mp.exp(2j * mp.pi * tau / 24) * mp.qp(q)
    return mp.log(abs(e) ** 4 * tau.imag)


def reduced_forms(D: int):
    out = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1:
                continue
            out.append((a, b, c))
        a += 1
    return out


@pytest.mark.parametrize("f", [3, 5, 7, 11, 13, 15, 21, 33])
def test_orders_class_average_identity(f):
    F = reduced_forms(-4 * f * f)
    lhs = sum(log_eta4_im(*Q) for Q in F) / len(F) - log_eta4_im(1, 0, 1)
    rhs = -math.log(f) + sum(
        (1 - chi4(p)) / (p - chi4(p)) * math.log(p) for p in sympy.factorint(f)
    )
    assert abs(float(lhs) - rhs) < 1e-12


def sym_power_gram(G: np.ndarray, m: int) -> np.ndarray:
    # Gram matrix of Sym^m on the monomial basis with the induced (multinomial-weighted) form
    basis = list(combinations_with_replacement(range(2), m))
    M = sympy.Matrix(G)
    x, y = sympy.symbols("x y")
    v = [x, y]
    polys = []
    for idx in basis:
        polys.append(sympy.prod(v[i] for i in idx))
    # represent Sym^m via the action: <u1..um, w1..wm> = perm(<ui, wj>) / m!, restricted to basis
    def inner(i1, i2):
        from itertools import permutations
        s = 0
        for perm in permutations(range(m)):
            s += sympy.prod(M[i1[k], i2[perm[k]]] for k in range(m))
        return s / sympy.factorial(m)
    return sympy.Matrix([[inner(a, b) for b in basis] for a in basis])


@pytest.mark.parametrize("m", [1, 2, 3, 4])
def test_sym_power_det_is_power(m):
    G = sympy.Matrix([[2, 1], [1, 3]])
    S = sym_power_gram(G, m)
    # with the normalised symmetric-tensor form, det Sym^m G = det(G)^{m(m+1)/2} * c_m,
    # c_m = prod_k binom(m, k)^{-1}, a constant independent of G
    c = sympy.prod(sympy.Rational(1, sympy.binomial(m, k)) for k in range(m + 1))
    assert sympy.simplify(S.det() - G.det() ** (m * (m + 1) // 2) * c) == 0


def test_gaussian_chebyshev_ratio():
    N = 10**6
    lam = np.zeros(N + 1)
    for p in sympy.primerange(2, N + 1):
        pk = p
        while pk <= N:
            lam[pk] = math.log(p)
            pk *= p
    w = np.array([1 + chi4(n) for n in range(N + 1)], dtype=float)
    psi = np.cumsum(lam * w)
    n = np.arange(1, N + 1)
    r = (psi[1:] - n) / np.sqrt(n)
    assert r.max() < 1.74
    assert r.max() > 1.70  # the reported maximum 1.7335 at n = 617537
    assert int(np.argmax(r)) + 1 == 617537
