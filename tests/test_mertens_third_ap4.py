"""Companion of ``lean/RiemannLab/MertensThirdAP4.lean`` (evidence, not proof).

CLASSICAL; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks, with the constants proved in Lean, for 2 <= n <= 10^6 (floats, uncertified):

* -19 <= sum_{p<=n, p = a (4)} -log(1-1/p) - (1/2) loglog n <= 20 (a = 1, 3);
* the Euler correction 0 <= sum_{p<=n, p = a (4)} (-log(1-1/p) - 1/p) <= 1;
* exp(-19) sqrt(log n) <= prod_{p<=n, p = a (4)} (1-1/p)^{-1} <= exp(20) sqrt(log n);
* the true error is O(1) and far below the explicit constants;
* static checks on the Lean file (imported, audited, registered, no forbidden tokens, label).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "MertensThirdAP4.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensThirdAP4"

THEOREMS = [
    "one_sub_inv_prime_pos",
    "prodAP_pos",
    "log_prodAP",
    "prodAP_eq_exp",
    "logEulerAP_sub_R_mem",
    "logEulerAP_sub_half_loglog_mem_of",
    "logEulerAP1_sub_half_loglog_mem",
    "logEulerAP3_sub_half_loglog_mem",
    "abs_log_prodAP1_sub_half_loglog_le",
    "abs_log_prodAP3_sub_half_loglog_le",
    "sqrt_eq_exp_half_log",
    "prodAP_mem_of",
    "prodAP1_mem",
    "prodAP3_mem",
    "tendsto_prodAP_of",
    "tendsto_prodAP1_atTop",
    "tendsto_prodAP3_atTop",
    "tendsto_inv_prodAP1_zero",
    "tendsto_inv_prodAP3_zero",
    "log_prodAP1_sub_half_loglog_isBigO",
    "log_prodAP3_sub_half_loglog_isBigO",
]

NMAX = 10**6
TOL = 1e-9


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


@pytest.fixture(scope="module")
def tables():
    n = NMAX
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    idx = np.arange(n + 1)
    m = idx.astype(float)
    m[0] = 1.0
    out = {}
    for a in (1, 3):
        sel = sieve & (idx % 4 == a)
        out[f"R{a}"] = np.cumsum(np.where(sel, 1.0 / m, 0.0))
        mm = np.maximum(m, 2.0)  # avoid log1p(-1) at m = 1 (entry discarded)
        out[f"E{a}"] = np.cumsum(np.where(sel, -np.log1p(-1.0 / mm), 0.0))
    return out


@pytest.mark.parametrize("a", [1, 3])
def test_euler_correction(tables, a):
    c = tables[f"E{a}"][1:] - tables[f"R{a}"][1:]
    assert np.all(c >= -TOL) and np.all(c <= 1 + TOL)
    # the full correction over all primes is about 0.3157; each class gets part of it
    assert 0 < c[-1] < 0.32


@pytest.mark.parametrize("a", [1, 3])
def test_mertens_third_mod4_log(tables, a):
    n = np.arange(2, NMAX + 1)
    err = tables[f"E{a}"][2:] - np.log(np.log(n)) / 2
    assert np.all(err >= -19 - TOL) and np.all(err <= 20 + TOL)
    # the true error is O(1) and far below the explicit constants
    assert np.max(np.abs(err[1000:])) < 1.5


@pytest.mark.parametrize("a", [1, 3])
def test_mertens_third_mod4_product(tables, a):
    n = np.arange(2, NMAX + 1)
    logprod = tables[f"E{a}"][2:]
    # compare in log space: log(exp(c) sqrt(log n)) = c + (1/2) loglog n
    half = np.log(np.log(n)) / 2
    assert np.all(logprod >= -19 + half - TOL) and np.all(logprod <= 20 + half + TOL)
    # direct product on a small range agrees with exp of the log sum
    primes = [p for p in range(2, 2000) if all(p % q for q in range(2, int(p**0.5) + 1))]
    prod = 1.0
    for p in primes:
        if p % 4 == a:
            prod /= 1 - 1 / p
    assert math.isclose(prod, math.exp(tables[f"E{a}"][1999]), rel_tol=1e-10)
    lo = math.exp(-19) * math.sqrt(math.log(1999))
    hi = math.exp(20) * math.sqrt(math.log(1999))
    assert lo <= prod <= hi


def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensThirdAP4" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
