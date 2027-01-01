"""Companion of ``lean/RiemannLab/MertensThird.lean`` (evidence, not proof).

CLASSICAL batch (2 Jan); unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks:

* Mertens' third theorem with the Lean constants:
  L <= log prod_{p<=n} (1 - 1/p)^{-1} - loglog n <= U + 1 for every 2 <= n <= 10^6, with
  L = 1 - loglog 2 - (3 + 1/log 2)/log 2 and U = 1 - loglog 2 + (log 4 + 4)/log 2,
  -10 <= L and U + 1 <= 11; and the multiplicative and inverse forms;
* the per-prime inequality 0 <= -log(1 - 1/p) - 1/p <= 1/(p-1) - 1/p (mpmath, high precision)
  and the telescoping bound sum_{p<=n} (1/(p-1) - 1/p) <= 1 - 1/n;
* the classical limit prod_{p<=n} (1 - 1/p) log n -> e^{-gamma} (evidence only);
* static checks on the Lean file (imported, audited, registered, no forbidden tokens, label).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
import sympy

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "MertensThird.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensThird"

THEOREMS = [
    "neg_log_one_sub_inv_mem",
    "eulerCorrSum_le",
    "primeLogEulerSum_sub_primeRecipSum_mem",
    "mertensProd_pos",
    "log_mertensProd",
    "primeLogEulerSum_sub_loglog_mem",
    "log_mertensProd_sub_loglog_mem",
    "mertensProd_mem",
    "mertensProd_inv_mem",
    "mertensThird_consts_le",
    "abs_log_mertensProd_sub_loglog_le",
    "log_mertensProd_sub_loglog_isBigO",
]

L2 = math.log(2)
LL2 = math.log(L2)
LOWER = 1 - LL2 - (3 + 1 / L2) / L2
UPPER = 2 - LL2 + (math.log(4) + 4) / L2  # U + 1
N_MAX = 10**6


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


@pytest.fixture(scope="module")
def sums():
    sieve = np.ones(N_MAX + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N_MAX**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    d = np.arange(N_MAX + 1, dtype=float)
    d[0] = d[1] = 2.0  # masked out by the sieve
    log_euler = np.cumsum(np.where(sieve, -np.log1p(-1.0 / d), 0.0))
    recip = np.cumsum(np.where(sieve, 1.0 / d, 0.0))
    corr = np.cumsum(np.where(sieve, 1.0 / (d - 1) - 1.0 / d, 0.0))
    return sieve, log_euler, recip, corr


def test_constants():
    assert abs(LOWER - (-5.0426)) < 1e-3
    assert abs(UPPER - 10.1374) < 1e-3
    assert -10 <= LOWER and UPPER <= 11


def test_mertens_third_all_n(sums):
    _, log_euler, _, _ = sums
    n = np.arange(2, N_MAX + 1, dtype=float)
    diff = log_euler[2:] - np.log(np.log(n))
    assert diff.min() >= LOWER and diff.max() <= UPPER
    assert np.abs(diff).max() <= 11
    # the true range is much tighter: record it
    assert 0.5 < diff.min() and diff.max() < 1.1
    # Mertens' third theorem: the difference tends to Euler's gamma
    assert abs(diff[-1] - float(mp.euler)) < 0.01


def test_multiplicative_and_inverse_forms(sums):
    _, log_euler, _, _ = sums
    n = np.arange(2, N_MAX + 1, dtype=float)
    ln = np.log(n)
    prod = np.exp(log_euler[2:])
    assert np.all(math.exp(LOWER) * ln <= prod) and np.all(prod <= math.exp(UPPER) * ln)
    inv = 1.0 / prod
    assert np.all(math.exp(-UPPER) / ln <= inv) and np.all(inv <= math.exp(-LOWER) / ln)


def test_direct_product_small_n():
    """High-precision (50-digit mpmath) products for small n (sympy primes), against the Lean bounds."""
    mp.mp.dps = 50
    prod = mp.mpf(1)
    for n in range(2, 3000):
        if sympy.isprime(n):
            prod *= 1 / (1 - mp.mpf(1) / n)
        v = mp.log(prod) - mp.log(mp.log(n))
        assert LOWER <= v <= UPPER


def test_per_prime_inequality():
    mp.mp.dps = 40
    for p in list(sympy.primerange(2, 5000)) + [10**6 + 3, 10**9 + 7, 10**12 + 39]:
        p = mp.mpf(p)
        e = -mp.log(1 - 1 / p) - 1 / p
        assert 0 <= e <= 1 / (p - 1) - 1 / p
    for x in [2 + mp.mpf(k) / 37 for k in range(0, 2000)]:
        e = -mp.log(1 - 1 / x) - 1 / x
        assert 0 <= e <= 1 / (x - 1) - 1 / x


def test_sandwich_and_telescoping(sums):
    _, log_euler, recip, corr = sums
    n = np.arange(1, N_MAX + 1, dtype=float)
    gap = log_euler[1:] - recip[1:]
    assert np.all(gap >= -1e-12) and np.all(gap <= corr[1:] + 1e-12)
    assert np.all(corr[1:] <= 1 - 1 / n + 1e-12)
    # sum over all primes of 1/(p(p-1)) = 0.7731566690497...
    assert abs(corr[-1] - 0.7731566690497452) < 1e-5


def test_mertens_limit(sums):
    """Evidence only: prod_{p<=n} (1 - 1/p) log n -> e^{-gamma} (the Lean file proves O(1) bounds)."""
    _, log_euler, _, _ = sums
    target = math.exp(-float(mp.euler))
    vals = [math.exp(-log_euler[x]) * math.log(x) for x in (10**4, 10**5, 10**6)]
    errs = [abs(v - target) for v in vals]
    assert errs[-1] < 0.005
    assert errs[-1] < errs[0]


def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensThird" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
