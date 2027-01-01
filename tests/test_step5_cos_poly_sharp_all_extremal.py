"""Companion of ``lean/RiemannLab/CosPolySharpAllExtremal.lean`` (evidence, not proof).

CLASSICAL batch; unconditional; not progress on PickHypF or GRH.

Checks: the squared-modulus identity (sum c_k cos k t)^2 + (sum c_k sin k t)^2 = sum_m w_m D_m cos m t
for random c, the path-eigenvector identity sum_{k<n} c_k c_{k+1} = cos h sum_{k<=n} c_k^2 for
c_k = sin((k+1) h), h = pi/(n+2), and the extremal witness: nonnegative, a_0 > 0 and
a_1 = 2 cos h a_0 for n = 1..60 (float64 and mpmath at 50 digits), plus static checks on the Lean file.
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "CosPolySharpAllExtremal.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"

THEOREMS = [
    "cosPolySharpAll_sq_add_sq",
    "cosPolySharpAll_eigen_sum",
    "cosPolySharpAll_wit_nonneg",
    "cosPolySharpAll_wit_zero_pos",
    "cosPolySharpAll_wit_one",
    "cosPolySharpAll_sharp",
    "cosPolySharpAll_isLeast",
]


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def sq_coeffs(c) -> np.ndarray:
    c = np.asarray(c, dtype=float)
    N = len(c)
    a = np.array([np.dot(c[: N - m], c[m:]) for m in range(N)])
    a[1:] *= 2
    return a


def cos_poly(a, t):
    t = np.asarray(t, dtype=float)
    return sum(ak * np.cos(k * t) for k, ak in enumerate(a))


def test_lean_file_exists_and_imported():
    assert LEAN.is_file()
    assert "import RiemannLab.CosPolySharpAllExtremal" in INDEX.read_text().splitlines()
    audit = AUDIT.read_text()
    for name in THEOREMS:
        assert f"#print axioms RiemannLab.{name}" in audit, name


def test_lean_no_forbidden_tokens():
    code = _strip_comments(LEAN.read_text())
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None


def test_lean_declares_theorems_and_honesty_label():
    src = LEAN.read_text()
    for name in THEOREMS:
        assert re.search(rf"(theorem|lemma) {re.escape(name)}(\s|$)", src), name
    assert "CLASSICAL batch; unconditional; not progress on PickHypF or GRH" in src


@pytest.mark.parametrize("N", [1, 2, 3, 5, 8, 13, 21])
def test_squared_modulus_identity(N):
    rng = np.random.default_rng(N)
    c = rng.normal(size=N)
    t = np.linspace(-7, 7, 301)
    k = np.arange(N)[:, None]
    lhs = (c @ np.cos(k * t)) ** 2 + (c @ np.sin(k * t)) ** 2
    assert np.allclose(lhs, cos_poly(sq_coeffs(c), t), atol=1e-10)


@pytest.mark.parametrize("n", range(1, 61))
def test_extremal_witness(n):
    h = math.pi / (n + 2)
    c = np.sin((np.arange(n + 1) + 1) * h)
    assert abs(np.dot(c[:-1], c[1:]) - math.cos(h) * np.dot(c, c)) < 1e-12 * (n + 2)
    a = sq_coeffs(c)
    assert a[0] > 0
    assert abs(a[1] - 2 * math.cos(h) * a[0]) < 1e-11 * (n + 2)
    t = np.linspace(0, 2 * math.pi, 4001)
    assert cos_poly(a, t).min() >= -1e-9


@pytest.mark.parametrize("n", [1, 4, 17, 40])
def test_eigen_identity_mpmath(n):
    mp.mp.dps = 50
    h = mp.pi / (n + 2)
    c = [mp.sin((k + 1) * h) for k in range(n + 1)]
    lhs = mp.fsum(c[k] * c[k + 1] for k in range(n))
    rhs = mp.cos(h) * mp.fsum(x * x for x in c)
    assert abs(lhs - rhs) < mp.mpf(10) ** -45
