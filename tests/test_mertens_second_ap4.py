"""Companion of ``lean/RiemannLab/MertensSecondAP4.lean`` (evidence, not proof).

CLASSICAL; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks, with the constants proved in Lean:

* |sum_{p<=n, p = a (4)} 1/p - (1/2) loglog n| <= 19 (a = 1, 3) for 2 <= n <= 10^6,
  and the sharper general bounds of ``R_sub_half_loglog_mem_of`` with K = 12;
* the Abel recursion G(n+1) = G(n) + P(n)(1/log n - 1/log(n+1)) and G(2) = 0;
* the two constants for K = 12 evaluated with mpmath lie in [-19, 19];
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
LEAN = ROOT / "lean" / "RiemannLab" / "MertensSecondAP4.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensSecondAP4"

THEOREMS = [
    "P_two_eq",
    "G_mem_of",
    "R_sub_half_loglog_mem_of",
    "consts_twelve_le",
    "abs_R1_sub_half_loglog_le",
    "abs_R3_sub_half_loglog_le",
    "tendsto_R1_atTop",
    "tendsto_R3_atTop",
    "R1_sub_half_loglog_isBigO",
    "R3_sub_half_loglog_isBigO",
]

K = 12.0
L2 = math.log(2)
LOWER = 0.5 - math.log(L2) / 2 - K / L2 - 1 / (2 * L2**2)
UPPER = 0.5 - math.log(L2) / 2 + K / L2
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
        out[f"P{a}"] = np.cumsum(np.where(sel, np.log(m) / m, 0.0))
    return out


def test_constants():
    with mp.workdps(40):
        l2 = mp.log(2)
        lo = mp.mpf(1) / 2 - mp.log(l2) / 2 - 12 / l2 - 1 / (2 * l2**2)
        up = mp.mpf(1) / 2 - mp.log(l2) / 2 + 12 / l2
    assert abs(float(lo) - LOWER) < 1e-12 and abs(float(up) - UPPER) < 1e-12
    assert -19 <= LOWER and UPPER <= 19
    # the upper constant is about 17.996, the lower about -17.67
    assert 17.9 < UPPER < 18.0 and -17.7 < LOWER < -17.6


@pytest.mark.parametrize("a", [1, 3])
def test_mertens_second_mod4_all_n(tables, a):
    n = np.arange(2, NMAX + 1)
    err = tables[f"R{a}"][2:] - np.log(np.log(n)) / 2
    assert np.all(err >= LOWER - TOL) and np.all(err <= UPPER + TOL)
    assert np.max(np.abs(err)) <= 19
    # the hypothesis K = 12 used in Lean holds on this range (from MertensAP4)
    e = np.abs(tables[f"P{a}"][1:] - np.log(np.arange(1, NMAX + 1)) / 2)
    assert np.max(e) <= K
    # the true error is O(1) and far below the explicit constant
    assert np.max(np.abs(err[1000:])) < 1.5


@pytest.mark.parametrize("a", [1, 3])
def test_abel_recursion(tables, a):
    R, P = tables[f"R{a}"], tables[f"P{a}"]
    n = np.arange(2, 20001)
    G = R[n] - P[n] / np.log(n)
    assert abs(G[0]) < 1e-15  # G(2) = 0
    step = P[n[:-1]] * (1 / np.log(n[:-1]) - 1 / np.log(n[:-1] + 1.0))
    assert np.max(np.abs(G[1:] - (G[:-1] + step))) < 1e-10
    # Lean bounds on G with K = 12
    ll = (np.log(np.log(n)) - math.log(L2)) / 2
    w = K * (1 / L2 - 1 / np.log(n))
    assert np.all(G >= ll - w - (1 - 2 / n) / (2 * L2**2) - TOL)
    assert np.all(G <= ll + w + TOL)


def test_divergence_growth(tables):
    # both sums grow like (1/2) loglog n; at n = 10^6 the difference R1 - R3 is small
    n = NMAX
    half = math.log(math.log(n)) / 2
    assert tables["R1"][n] > half - 1 and tables["R3"][n] > half - 1
    assert abs(tables["R1"][n] - tables["R3"][n]) < 0.5


def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensSecondAP4" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
