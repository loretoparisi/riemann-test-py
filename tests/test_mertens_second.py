"""Companion of ``lean/RiemannLab/MertensSecond.lean`` (evidence, not proof).

CLASSICAL batch (2 Jan); unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks:

* Mertens' second theorem with the Lean constants:
  L <= sum_{p<=n} 1/p - loglog n <= U for every 2 <= n <= 10^6, with
  L = 1 - loglog 2 - (3 + 1/log 2)/log 2 and U = 1 - loglog 2 + (log 4 + 4)/log 2,
  both in [-10, 10]; and the real-x form with L - log 2;
* the Abel-remainder invariant `abelRem_mem` for every 2 <= n <= 10^6;
* the intermediate inequalities x/(1+x) <= log(1+x) <= x, the step error bound
  (b/a - 1) - (1 - a/b) = (b-a)^2/(ab) <= 2 (1/n - 1/(n+1))/log^2 2, and the telescoping weight
  sum (1/log 2 - 1/log n) = sum_k (1/log k - 1/log(k+1));
* the classical limit sum 1/p - loglog n -> M = 0.2614972128... (Meissel-Mertens; evidence only);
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
LEAN = ROOT / "lean" / "RiemannLab" / "MertensSecond.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensSecond"

THEOREMS = [
    "abelRem_mem",
    "primeRecipSum_sub_loglog_mem",
    "mertensSecond_consts_le",
    "abs_primeRecipSum_sub_loglog_le",
    "primeRecipSum_sub_loglog_isBigO",
    "primeRecipSum_floor_sub_loglog_mem",
]

L2 = math.log(2)
LL2 = math.log(L2)
C = math.log(4) + 4
LOWER = 1 - LL2 - (3 + 1 / L2) / L2
UPPER = 1 - LL2 + C / L2
MEISSEL_MERTENS = 0.2614972128476427837554268386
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
    d[0] = 1.0
    recip = np.cumsum(np.where(sieve, 1.0 / d, 0.0))
    logs = np.cumsum(np.where(sieve, np.log(d) / d, 0.0))
    return recip, logs


def test_constants():
    assert abs(LOWER - (-5.0426)) < 1e-3
    assert abs(UPPER - 9.1374) < 1e-3
    assert -10 <= LOWER and UPPER <= 10


def test_mertens_second_all_n(sums):
    recip, _ = sums
    n = np.arange(2, N_MAX + 1, dtype=float)
    diff = recip[2:] - np.log(np.log(n))
    assert diff.min() >= LOWER and diff.max() <= UPPER
    assert np.abs(diff).max() <= 10
    # the true range is much tighter: record it
    assert 0.26 < diff.min() and diff.max() < 0.87


def test_mertens_second_real_x(sums):
    recip, _ = sums
    rng = np.random.default_rng(20270102)
    xs = np.concatenate([rng.uniform(2.0, 1000.0, 2000), rng.uniform(2.0, N_MAX, 2000)])
    xs = np.concatenate([xs, [2.0, 3.0 - 1e-12, 3.0, 4.0 - 1e-12, 5.0 - 1e-12]])
    for x in xs:
        v = recip[int(math.floor(x))] - math.log(math.log(x))
        assert LOWER - L2 <= v <= UPPER


def test_abel_remainder_invariant(sums):
    recip, logs = sums
    n = np.arange(2, N_MAX + 1, dtype=float)
    ln = np.log(n)
    g = recip[2:] - logs[2:] / ln
    lo = np.log(ln) - LL2 - 3 * (1 / L2 - 1 / ln) - (1 - 2 / n) / L2**2
    hi = np.log(ln) - LL2 + C * (1 / L2 - 1 / ln)
    assert abs(g[0]) < 1e-15  # G(2) = 0
    assert np.all(lo <= g + 1e-12) and np.all(g <= hi + 1e-12)


def test_log_inequalities():
    mp.mp.dps = 40
    for x in [mp.mpf(k) / 97 for k in range(-96, 2000)]:
        assert x / (1 + x) <= mp.log1p(x) <= x


def test_step_error_bound():
    mp.mp.dps = 40
    l2 = mp.log(2)
    for n in list(range(2, 3000)) + [10**5, 10**7, 10**12]:
        a, b = mp.log(n), mp.log(n + 1)
        lo = 1 - a / b
        step = mp.log(b) - mp.log(a)
        gap = (b / a - 1) - (1 - a / b)
        assert abs(gap - (b - a) ** 2 / (a * b)) < mp.mpf(10) ** -30
        assert lo <= step and step - lo <= gap
        assert b - a <= mp.mpf(1) / n
        assert gap <= 2 * (mp.mpf(1) / n - mp.mpf(1) / (n + 1)) / l2**2


def test_telescoping_weights():
    k = np.arange(2, 10**5, dtype=float)
    w = 1 / np.log(k) - 1 / np.log(k + 1)
    assert np.all(w > 0)
    partial = np.cumsum(w)
    assert np.allclose(partial, 1 / L2 - 1 / np.log(k + 1), atol=1e-12)
    assert partial[-1] < 1 / L2


def test_meissel_mertens_limit(sums):
    """Evidence only: sum_{p<=n} 1/p - loglog n -> M (the Lean file proves O(1), not this limit)."""
    recip, _ = sums
    vals = [recip[x] - math.log(math.log(x)) for x in (10**4, 10**5, 10**6)]
    errs = [abs(v - MEISSEL_MERTENS) for v in vals]
    assert errs[-1] < 0.005
    assert errs[-1] < errs[0]


def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensSecond" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
