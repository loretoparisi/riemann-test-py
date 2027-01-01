"""Companion of ``lean/RiemannLab/LOneBound.lean`` (evidence, not proof).

CLASSICAL item 14; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks, for every nontrivial Dirichlet character chi mod N (all characters induced from the
primitive characters of every conductor d | N, d > 1), N <= 60:

* ``|L(1, chi)| <= H_N + 1 <= 2 + log N``, with ``L(1, chi) = -(1/N) sum_a chi(a) psi(a/N)``;
* for real sigma > 1, ``|L(sigma, chi)| <= H_N + 1`` (Hurwitz zeta, mpmath);
* the block bound ``|sum_{r<N} chi(kN+r)(kN+r)^{-sigma}| <= N((kN)^{-sigma} - ((k+1)N)^{-sigma})``
  and the partial-sum bound of ``norm_partial_le``;
* static checks on the Lean file.
"""

from __future__ import annotations

import math
import re
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
from sympy import divisors

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
from test_step5_polya_vinogradov import primitive_characters  # noqa: E402

LEAN = ROOT / "lean" / "RiemannLab" / "LOneBound.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.LOneBound"
THEOREMS = [
    "rpow_neg_le_inv",
    "term_eq_lterm",
    "sum_block_char_eq_zero",
    "norm_block_le",
    "norm_partial_le",
    "norm_LFunction_real_le_harmonic_add_one",
    "norm_LFunction_one_le_harmonic_add_one",
    "norm_LFunction_one_le_two_add_log",
]
MODULI = list(range(3, 61))


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def harmonic(n: int) -> float:
    return math.fsum(1.0 / k for k in range(1, n + 1))


def nontrivial_characters(N: int) -> list[np.ndarray]:
    out = []
    for d in divisors(N):
        if d == 1:
            continue
        for v in primitive_characters(d):
            w = np.array([v[n % d] if math.gcd(n, N) == 1 else 0 for n in range(N)], dtype=complex)
            out.append(w)
    return out


def L_at(v: np.ndarray, s) -> complex:
    N = len(v)
    return complex(sum(complex(v[a]) * mp.zeta(s, mp.mpf(a) / N) for a in range(1, N) if v[a] != 0)
                   / mp.power(N, s))


def L_one(v: np.ndarray) -> complex:
    N = len(v)
    return complex(-sum(complex(v[a]) * mp.digamma(mp.mpf(a) / N) for a in range(1, N)) / N)


def test_lean_file_clean_imported_audited():
    assert LEAN.is_file()
    assert "import RiemannLab.LOneBound" in INDEX.read_text().splitlines()
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None
    audit = AUDIT.read_text()
    for name in THEOREMS:
        assert re.search(rf"^(theorem|lemma) {re.escape(name)}\b", src, flags=re.M), name
        assert f"#print axioms {NS}.{name}" in audit, name
    assert "CLASSICAL" in src and "not** `PickHypF`" in src and "not** GRH" in src


def test_character_count():
    # every nontrivial character is induced from a unique primitive one: phi(N) - 1 of them
    from sympy import totient
    for N in MODULI:
        assert len(nontrivial_characters(N)) == int(totient(N)) - 1, N


@pytest.mark.parametrize("N", MODULI)
def test_L_one_bound(N):
    bound = harmonic(N) + 1
    assert bound <= 2 + math.log(N) + 1e-12
    for v in nontrivial_characters(N):
        assert abs(v.sum()) < 1e-9
        L1 = L_one(v)
        assert abs(L1) <= bound
        # cross-check the digamma formula against the Hurwitz-zeta limit
        assert abs(L_at(v, mp.mpf("1.000001")) - L1) < 1e-4


@pytest.mark.parametrize("N", [3, 4, 5, 7, 8, 12, 15, 24, 30])
@pytest.mark.parametrize("sigma", [1.01, 1.2, 2.0])
def test_L_sigma_bound(N, sigma):
    for v in nontrivial_characters(N):
        assert abs(L_at(v, mp.mpf(sigma))) <= harmonic(N) + 1


@pytest.mark.parametrize("N", [3, 5, 8, 12, 21])
def test_block_and_partial_bounds(N):
    sigma = 1.05
    w = lambda n: n ** (-sigma) if n > 0 else 0.0  # noqa: E731
    for v in nontrivial_characters(N):
        chi = lambda n: v[n % N]  # noqa: E731
        for k in range(1, 30):
            blk = abs(sum(chi(k * N + r) * w(k * N + r) for r in range(N)))
            assert blk <= N * (w(k * N) - w((k + 1) * N)) + 1e-14
        S = 0j
        for K in range(0, 40):
            S = sum(chi(n) * w(n) for n in range(N * (K + 1)))
            assert abs(S) <= harmonic(N) + N * (w(N) - w((K + 1) * N)) + 1e-12
        assert N * w(N) <= 1


def test_ratio_table():
    worst = max(abs(L_one(v)) / (harmonic(N) + 1) for N in MODULI for v in nontrivial_characters(N))
    assert 0 < worst < 1
