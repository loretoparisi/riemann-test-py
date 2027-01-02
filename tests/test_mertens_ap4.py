"""Companion of ``lean/RiemannLab/MertensAP4.lean`` (evidence, not proof).

CLASSICAL; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.

Checks, with the constants proved in Lean:

* Leibniz remainder |S(n) - pi/4| <= 1/n and -log 3/3 <= A(n) <= 0 for n <= 2*10^5;
* the convolution identity A(n) = sum_{d<=n} chi(d) Lambda(d)/d * S(n // d) for n <= 3000;
* |B(n)| <= C_B, |B_p(n)| <= C_B + 2 and
  |sum_{p<=n, p = a (4)} log p/p - (1/2) log n| <= C_1 <= 12 (a = 1, 3) for n <= 10^6;
* the constant C_1 evaluated with mpmath;
* static checks on the Lean files (imported, audited, registered, no forbidden tokens, label).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean" / "RiemannLab"
LEAN = LEAN_DIR / "MertensAP4.lean"
PARTS = [LEAN_DIR / "MertensAP4" / f"{m}.lean" for m in ("Defs", "Leibniz", "Alt", "Conv")]
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"
NS = "RiemannLab.MertensAP4"

THEOREMS = [
    "abs_S_sub_pi_div_four_le",
    "A_mem",
    "A_eq_sum",
    "abs_B_le",
    "abs_Bp_le",
    "abs_P1_sub_half_log_le",
    "abs_P3_sub_half_log_le",
    "C1_le_twelve",
    "abs_P1_sub_half_log_le_twelve",
    "abs_P3_sub_half_log_le_twelve",
]

CB = 4 / math.pi * (math.log(3) / 3 + 2 * (math.log(4) + 4))
C1 = (math.log(4) + 4) / 2 + math.log(2) / 4 + (CB + 2) / 2
TOL = 1e-9
NMAX = 10**6


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def _chi(m: np.ndarray) -> np.ndarray:
    r = m % 4
    return np.where(r == 1, 1.0, np.where(r == 3, -1.0, 0.0))


@pytest.fixture(scope="module")
def tables():
    n = NMAX
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    primes = np.nonzero(sieve)[0]
    lam = np.zeros(n + 1)
    for p in primes:
        lp = math.log(p)
        q = int(p)
        while q <= n:
            lam[q] = lp
            q *= int(p)
    m = np.arange(n + 1, dtype=float)
    m[0] = 1.0
    chi = _chi(np.arange(n + 1))
    chi[0] = 0.0
    B = np.cumsum(chi * lam / m)
    isp = sieve.astype(float)
    lpp = np.where(sieve, np.log(m) / m, 0.0)
    idx = np.arange(n + 1)
    P1 = np.cumsum(lpp * (idx % 4 == 1))
    P3 = np.cumsum(lpp * (idx % 4 == 3))
    Bp = np.cumsum(chi * lpp * isp)
    S = np.cumsum(chi / m)
    A = np.cumsum(chi * np.log(m) / m)
    return dict(lam=lam, chi=chi, B=B, Bp=Bp, P1=P1, P3=P3, S=S, A=A)


def test_constants():
    with mp.workdps(40):
        cb = 4 / mp.pi * (mp.log(3) / 3 + 2 * (mp.log(4) + 4))
        c1 = (mp.log(4) + 4) / 2 + mp.log(2) / 4 + (cb + 2) / 2
    assert abs(float(cb) - CB) < 1e-12 and abs(float(c1) - C1) < 1e-12
    assert 14.1 < CB < 14.3
    assert C1 < 12


def test_leibniz_and_alternating(tables):
    n = np.arange(1, 2 * 10**5 + 1)
    S = tables["S"][1 : 2 * 10**5 + 1]
    A = tables["A"][1 : 2 * 10**5 + 1]
    assert np.all(np.abs(S - math.pi / 4) <= 1 / n + TOL)
    assert np.all(A <= TOL)
    assert np.all(A >= -math.log(3) / 3 - TOL)
    # the bound -log 3/3 is attained at n = 3, 4
    assert abs(tables["A"][3] + math.log(3) / 3) < 1e-12


def test_convolution_identity(tables):
    lam, chi, S, A = tables["lam"], tables["chi"], tables["S"], tables["A"]
    for n in list(range(1, 200)) + [997, 1000, 2048, 3000]:
        rhs = sum(chi[d] * lam[d] / d * S[n // d] for d in range(1, n + 1))
        assert abs(A[n] - rhs) < 1e-9, n


def test_mertens_mod4_all_n(tables):
    n = np.arange(1, NMAX + 1)
    half = np.log(n) / 2
    B = tables["B"][1:]
    Bp = tables["Bp"][1:]
    e1 = np.abs(tables["P1"][1:] - half)
    e3 = np.abs(tables["P3"][1:] - half)
    assert np.max(np.abs(B)) <= CB
    assert np.max(np.abs(Bp)) <= CB + 2
    assert np.max(np.abs(B - Bp)) <= 2
    assert np.max(e1) <= C1 and np.max(e3) <= C1
    # the true errors are O(1) and far below the explicit constant
    assert np.max(e1) < 2 and np.max(e3) < 2


def test_identity_two_P(tables):
    # independent prime sum from the sieve: sum_{p<=n} log p / p at every n
    lam = tables["lam"]
    m = np.arange(len(lam), dtype=float)
    m[0] = 1.0
    isprime = np.zeros(len(lam), dtype=bool)
    nz = np.nonzero(lam)[0]
    isprime[nz] = np.abs(np.log(m[nz]) - lam[nz]) < 1e-12  # Lambda(n) = log n iff n is prime
    prime_sum = np.cumsum(np.where(isprime, np.log(m) / m, 0.0))
    e2 = np.where(np.arange(len(lam)) >= 2, math.log(2) / 2, 0.0)
    assert np.max(np.abs(2 * tables["P1"] - (prime_sum - e2 + tables["Bp"]))) < 1e-8
    assert np.max(np.abs(2 * tables["P3"] - (prime_sum - e2 - tables["Bp"]))) < 1e-8

def test_lean_static():
    src = LEAN.read_text()
    code = _strip_comments(src) + "".join(_strip_comments(p.read_text()) for p in PARTS)
    for tok in ("sorry", "admit", "native_decide"):
        assert tok not in code
    assert not re.search(r"^\s*axiom\s", code, flags=re.M)
    assert "CLASSICAL" in src and "not RH, GRH or `PickHypF`" in src
    assert "import RiemannLab.MertensAP4" in INDEX.read_text()
    audit = AUDIT.read_text()
    from riemann_lab import lean_bridge

    for t in THEOREMS:
        assert re.search(rf"theorem {t}\b", code), t
        assert f"#print axioms {NS}.{t}" in audit, t
        assert f"{NS}.{t}" in lean_bridge.PROVED, t
