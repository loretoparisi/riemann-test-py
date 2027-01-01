"""Companion of ``lean/RiemannLab/PolyaVinogradov.lean`` (evidence, not proof).

CLASSICAL batch; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks, for primitive Dirichlet characters chi mod N (all nontrivial characters mod primes up to
199, primitive characters mod 4, 8, 9, 15, 16, 25, 27, 35, 45 built from primitive roots / CRT):

* the Gauss-sum representation chi(m) tau(chi^-1) = sum_a chi^-1(a) e(am/N) and |tau| = sqrt N;
* the Polya-Vinogradov bound max_{M,H} |sum_{M<=n<M+H} chi(n)| <= sqrt N H_N <= sqrt N (1 + log N)
  (the maximum over all intervals is computed exactly from one period of partial sums);
* the chord bound 2/|1 - e(k/N)| <= (N/2)(1/k + 1/(N-k)) and sum_{0<k<N}(1/k + 1/(N-k)) <= 2 H_N;
* static checks on the Lean file (imported, audited, no forbidden tokens, honesty label).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
from sympy import factorint, isprime, primerange, primitive_root

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "PolyaVinogradov.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.PolyaVinogradov"

THEOREMS = [
    "pv_geom_norm_le",
    "pv_inv_chord_le",
    "pv_harmonic_sum_le",
    "pv_interval_exp_sum_le",
    "polyaVinogradov_harmonic",
    "polyaVinogradov",
    "polyaVinogradov_prime",
]


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def harmonic(n: int) -> float:
    return math.fsum(1.0 / k for k in range(1, n + 1))


# ---------------------------------------------------------------- characters


def _char_prime_power(p: int, e: int, j: int) -> np.ndarray:
    """chi(g^k) = exp(2 pi i j k / phi(p^e)) mod p^e (p odd), values on 0..p^e-1."""
    q = p**e
    phi = q - q // p
    g = primitive_root(q)
    vals = np.zeros(q, dtype=complex)
    x = 1
    for k in range(phi):
        vals[x] = np.exp(2j * np.pi * j * k / phi)
        x = x * g % q
    return vals


def _is_primitive_prime_power(p: int, e: int, j: int) -> bool:
    # characters mod p^e factoring through p^(e-1) are those with j divisible by p
    # (they are trivial on the kernel 1 + p^(e-1) Z, which has index phi(p^(e-1)))
    q = p**e
    phi = q - q // p
    if e == 1:
        return j % phi != 0
    return j % p != 0


def _chars_mod_2power(e: int) -> list[np.ndarray]:
    """All primitive characters mod 2^e (e = 2, 3, 4)."""
    q = 2**e
    out = []
    if e == 2:
        v = np.zeros(4, dtype=complex)
        v[1], v[3] = 1, -1
        return [v]
    # (Z/2^e)^* = <-1> x <5>, 5 of order 2^(e-2)
    order5 = 2 ** (e - 2)
    for s in (0, 1):
        for j in range(order5):
            v = np.zeros(q, dtype=complex)
            for a in (0, 1):
                x = (-1) ** a % q
                for k in range(order5):
                    y = x * pow(5, k, q) % q
                    v[y] = ((-1) ** (s * a)) * np.exp(2j * np.pi * j * k / order5)
            # primitive iff not factoring through 2^(e-1): the character on 5 must have full order
            if j % 2 == 1:
                out.append(v)
    return out


def _crt_product(v1: np.ndarray, v2: np.ndarray) -> np.ndarray:
    n1, n2 = len(v1), len(v2)
    n = n1 * n2
    idx = np.arange(n)
    return v1[idx % n1] * v2[idx % n2]


def primitive_characters(N: int) -> list[np.ndarray]:
    fac = factorint(N)
    pieces: list[list[np.ndarray]] = []
    for p, e in fac.items():
        if p == 2:
            if e == 1:
                return []  # no primitive characters mod 2 * odd
            pieces.append(_chars_mod_2power(e))
        else:
            q = p**e
            phi = q - q // p
            pieces.append(
                [_char_prime_power(p, e, j) for j in range(phi) if _is_primitive_prime_power(p, e, j)]
            )
    chars = [np.ones(1, dtype=complex)]
    for plist in pieces:
        chars = [_crt_product(c, v) if len(c) > 1 else v for c in chars for v in plist]
    return chars


def conductor(v: np.ndarray) -> int:
    N = len(v)
    for d in sorted(d for d in range(1, N + 1) if N % d == 0):
        ok = True
        for a in range(N):
            for b in range(a + d, N, d):
                if math.gcd(a, N) == 1 and math.gcd(b, N) == 1 and abs(v[a] - v[b]) > 1e-9:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return d
    return N


def max_interval_sum(v: np.ndarray) -> float:
    """max over all M, H >= 0 of |sum_{M<=n<M+H} chi(n)|; the full-period sum is 0, so intervals
    reduce to differences of partial sums S(b) - S(a) with 0 <= a, b < N."""
    S = np.concatenate([[0], np.cumsum(v)])[:-1]
    assert abs(np.sum(v)) < 1e-9
    return float(np.max(np.abs(S[:, None] - S[None, :])))


COMPOSITE = [4, 8, 9, 15, 16, 25, 27, 35, 45]
PRIMES = list(primerange(3, 200))


# ---------------------------------------------------------------- static Lean checks


def test_lean_file_exists_and_imported():
    assert LEAN.is_file()
    assert "import RiemannLab.PolyaVinogradov" in INDEX.read_text().splitlines()
    audit = AUDIT.read_text()
    for name in THEOREMS:
        assert f"#print axioms {NS}.{name}" in audit, name


def test_lean_no_forbidden_tokens():
    code = _strip_comments(LEAN.read_text())
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None


def test_lean_declares_theorems_and_honesty_label():
    src = LEAN.read_text()
    for name in THEOREMS:
        assert re.search(rf"(theorem|lemma) {re.escape(name)}(\s|$)", src), name
    assert "CLASSICAL batch; unconditional; not progress on PickHypF, ZeroFreeRe or GRH" in src


# ---------------------------------------------------------------- numerics


@pytest.mark.parametrize("N", COMPOSITE + [5, 7, 11, 13])
def test_constructed_characters_are_primitive(N):
    chars = primitive_characters(N)
    assert chars
    for v in chars:
        # multiplicative, |v| = 1 on units, conductor N
        for a in range(N):
            for b in range(N):
                assert abs(v[a * b % N] - v[a] * v[b]) < 1e-9
        assert conductor(v) == N


@pytest.mark.parametrize("N", COMPOSITE + [3, 7, 31, 97])
def test_gauss_sum_representation(N):
    e = np.exp(2j * np.pi * np.outer(np.arange(N), np.arange(N)) / N)  # e[a, m] = e(am/N)
    for v in primitive_characters(N):
        vinv = np.conj(v)
        tau = vinv @ e[:, 1]
        assert abs(abs(tau) - math.sqrt(N)) < 1e-9 * N
        assert np.allclose(v * tau, vinv @ e, atol=1e-9 * N)


@pytest.mark.parametrize("N", COMPOSITE + PRIMES)
def test_polya_vinogradov_bound(N):
    bound_h = math.sqrt(N) * harmonic(N)
    bound_log = math.sqrt(N) * (1 + math.log(N))
    assert bound_h <= bound_log + 1e-12
    for v in primitive_characters(N):
        m = max_interval_sum(v)
        assert m <= bound_h + 1e-9, (N, m, bound_h)


def test_polya_vinogradov_ratio_table():
    """Record how far the worst interval sum is from the proved bound (ratio < 1, typically ~0.2-0.6)."""
    worst = 0.0
    for N in COMPOSITE + PRIMES:
        for v in primitive_characters(N):
            worst = max(worst, max_interval_sum(v) / (math.sqrt(N) * harmonic(N)))
    assert 0.1 < worst < 1.0


@pytest.mark.parametrize("N", [2, 3, 10, 57, 200, 1001])
def test_chord_and_harmonic_bounds(N):
    total = 0.0
    for k in range(1, N):
        lhs = 2 / abs(1 - np.exp(2j * np.pi * k / N))
        rhs = (N / 2) * (1 / k + 1 / (N - k))
        assert lhs <= rhs * (1 + 1e-12)
        total += 1 / k + 1 / (N - k)
    assert total <= 2 * harmonic(N) + 1e-12
    assert harmonic(N) <= 1 + math.log(N) + 1e-12


@pytest.mark.parametrize("H", [0, 1, 2, 7, 50])
def test_geometric_bound(H):
    for t in np.linspace(0.01, 2 * math.pi - 0.01, 97):
        z = np.exp(1j * t)
        assert abs(np.sum(z ** np.arange(H))) <= 2 / abs(1 - z) + 1e-12


def test_gauss_sum_norm_mpmath():
    mp.mp.dps = 40
    N = 101
    assert isprime(N)
    g = primitive_root(N)
    # quadratic character via index parity
    ind = {}
    x = 1
    for k in range(N - 1):
        ind[x] = k
        x = x * g % N
    tau = mp.fsum((-1) ** ind[a] * mp.expjpi(2 * mp.mpf(a) / N) for a in range(1, N))
    assert abs(abs(tau) - mp.sqrt(N)) < mp.mpf(10) ** -30
