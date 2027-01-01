"""Companion of ``lean/RiemannLab/MertensFirst.lean`` (evidence, not proof).

CLASSICAL batch (2 Jan); unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks:

* Legendre's identity log n! = sum_{d<=n} Lambda(d) floor(n/d), for n <= 400 (mpmath log n!, float64 Lambda; tolerance 1e-9 n);
* the factorial bounds n log n - n <= log n! <= n log n;
* Mertens' first theorem with the Lean constants: -1 <= S(n) - log n <= log 4 + 4 for every
  n <= 10^6, where S(n) = sum_{d<=n} Lambda(d)/d, and the real-x form with -1 - log 2;
* the classical limit S(x) - log x -> -gamma (evidence only; not claimed in Lean);
* static checks on the Lean file (imported, audited, registered, no forbidden tokens, label).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "MertensFirst.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensFirst"

THEOREMS = [
    "log_factorial_eq_sum_vonMangoldt",
    "mertensSum_sub_log_mem",
    "abs_mertensSum_sub_log_le",
    "mertensSum_floor_sub_log_mem",
    "mertensSum_sub_log_isBigO",
    "primeMertensSum_sub_log_mem",
    "primeMertensSum_sub_log_isBigO",
]
TAIL = ROOT / "lean" / "RiemannLab" / "MertensPrimeTail.lean"
TAIL_NS = "RiemannLab.MertensPrimeTail"
TAIL_THEOREMS = ["sum_vonMangoldt_div_sub_primes_le", "sum_vonMangoldt_div_sub_primes_nonneg"]

UPPER = math.log(4) + 4
N_MAX = 10**6


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def von_mangoldt_table(n: int) -> np.ndarray:
    """Lambda(d) for 0 <= d <= n (float64)."""
    lam = np.zeros(n + 1)
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    for p in np.nonzero(sieve)[0]:
        lp = math.log(p)
        q = int(p)
        while q <= n:
            lam[q] = lp
            q *= int(p)
    return lam


@pytest.fixture(scope="module")
def lam() -> np.ndarray:
    return von_mangoldt_table(N_MAX)


@pytest.fixture(scope="module")
def mertens(lam: np.ndarray) -> np.ndarray:
    d = np.arange(N_MAX + 1, dtype=float)
    d[0] = 1.0
    terms = lam / d
    terms[0] = 0.0
    return np.cumsum(terms)


def test_legendre_identity_exact():
    mp.mp.dps = 50
    lam = von_mangoldt_table(400)
    for n in range(1, 401):
        lhs = mp.log(mp.factorial(n))
        rhs = mp.fsum(mp.mpf(lam[d]) for d in range(1, n + 1) if lam[d] for _ in range(n // d))
        # lam[d] is a float64 log p; compare at float precision scaled by the number of terms.
        assert abs(lhs - rhs) < 1e-9 * (n + 1), n


def test_factorial_bounds():
    for n in range(1, 5000):
        lf = math.lgamma(n + 1)
        assert n * math.log(n) - n - 1e-9 <= lf <= n * math.log(n) + 1e-9


def test_mertens_bounds_all_n(mertens: np.ndarray):
    n = np.arange(1, N_MAX + 1, dtype=float)
    diff = mertens[1:] - np.log(n)
    assert diff.min() >= -1.0
    assert diff.max() <= UPPER
    # the actual range is much tighter: record it
    assert -1.0 < diff.min() < 0.0
    assert diff.max() < 0.5


def test_mertens_real_x(mertens: np.ndarray):
    rng = np.random.default_rng(20270102)
    xs = np.concatenate([rng.uniform(1.0, 1000.0, 2000), rng.uniform(1.0, N_MAX, 2000)])
    xs = np.concatenate([xs, [1.0, 2.0 - 1e-12, 2.0, 3.0 - 1e-12, 4.0 - 1e-12]])
    for x in xs:
        v = mertens[int(math.floor(x))] - math.log(x)
        assert -1.0 - math.log(2) <= v <= UPPER


def test_mertens_limit_minus_gamma(mertens: np.ndarray):
    """Evidence only: S(x) - log x -> -gamma (the Lean file proves O(1), not this limit)."""
    g = float(mp.euler)
    vals = [mertens[x] - math.log(x) for x in (10**4, 10**5, 10**6)]
    assert abs(vals[-1] + g) < 0.01


def test_prime_form_and_tail(lam: np.ndarray, mertens: np.ndarray):
    """-3 <= sum_{p<=n} log p/p - log n <= log 4 + 4 and 0 <= tail <= 2, for every n <= 10^6."""
    sieve = np.ones(N_MAX + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N_MAX**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    d = np.arange(N_MAX + 1, dtype=float)
    d[0] = 1.0
    pterms = np.where(sieve, np.log(d) / d, 0.0)
    prime_sum = np.cumsum(pterms)
    n = np.arange(1, N_MAX + 1, dtype=float)
    diff = prime_sum[1:] - np.log(n)
    assert diff.min() >= -3.0 and diff.max() <= UPPER
    tail = mertens - prime_sum
    assert tail.min() >= -1e-12 and tail.max() <= 2.0
    # the tail converges to sum_p log p/(p(p-1)) ~ 0.7554 (evidence only)
    assert abs(tail[-1] - 0.7554) < 0.01
    # telescoping step used in the Lean proof: sum_{m=2}^n log m/(m(m-1)) + (log n + 2)/n <= 2
    m = np.arange(2, 10**5 + 1, dtype=float)
    partial = np.cumsum(np.log(m) / (m * (m - 1)))
    assert np.all(partial + (np.log(m) + 2) / m <= 2.0 + 1e-12)


def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensFirst" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
    tail = _strip_comments(TAIL.read_text())
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in tail
    assert not re.search(r"^\s*axiom\s", tail, flags=re.M)
    assert "import RiemannLab.MertensPrimeTail" in INDEX.read_text()
    for t in TAIL_THEOREMS:
        assert re.search(rf"theorem {t}\b", tail), t
        assert f"#print axioms {TAIL_NS}.{t}" in audit, t
        assert f"{TAIL_NS}.{t}" in lean_bridge.PROVED, t
