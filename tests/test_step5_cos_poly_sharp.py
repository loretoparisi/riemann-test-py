"""Companion of ``lean/RiemannLab/CosPolySharp.lean`` (evidence, not proof).

Static checks on the Lean file, a scipy LP confirming the Fejer-Egervary-Szasz constant
``max a_1 / a_0 = 2 cos(pi / (n + 2))`` for nonnegative cosine polynomials of degree ``n = 1..4``,
the quadrature identities used in the Lean proofs, and nonnegativity of the extremal witnesses.
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "CosPolySharp.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"

THEOREMS = [
    "cosPolySharp_deg1",
    "cosPolySharp_deg2",
    "cosPolySharp_deg3",
    "cosPolySharp_deg4",
    "cosPolySharp_abs_coeff_one_le",
    "cosPolySharp_abs_coeff_one_le_sqrt3",
    "cosPolySharp_sharp",
    "cosPolySharp_width_of_ratio",
    "cosPolySharp_width_num_le",
    "cosPolySharp_width_num_le_sqrt3",
    "cosPolySharp_width_const_le",
]

S2, S3, S5 = math.sqrt(2), math.sqrt(3), math.sqrt(5)
WITNESSES = {
    1: [1.0, 1.0],
    2: [1.0, S2, 0.5],
    3: [5 + S5, 5 + 3 * S5, 2 + 2 * S5, 2.0],
    4: [6.0, 6 * S3, 7.0, 2 * S3, 1.0],
}


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def cos_poly(a, t):
    t = np.asarray(t, dtype=float)
    return sum(ak * np.cos(k * t) for k, ak in enumerate(a))


def fes(n: int) -> float:
    return 2 * math.cos(math.pi / (n + 2))


def lp_max_ratio(n: int, m: int = 4000) -> float:
    """max a_1 s.t. a_0 = 1 and sum_k a_k cos(k t_i) >= 0 on a grid of [0, pi]."""
    t = np.linspace(0.0, math.pi, m)
    A = np.cos(np.outer(t, np.arange(n + 1)))
    c = np.zeros(n + 1)
    c[1] = -1.0
    res = linprog(c, A_ub=-A, b_ub=np.zeros(m), A_eq=np.eye(1, n + 1), b_eq=[1.0],
                  bounds=[(None, None)] * (n + 1), method="highs")
    assert res.status == 0
    return -res.fun


def test_lean_file_exists_and_imported():
    assert LEAN.is_file()
    lines = INDEX.read_text().splitlines()
    assert "import RiemannLab.CosPolySharp" in lines
    assert "import RiemannLab.CosPolyCoeff" in lines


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


def test_constants_closed_forms():
    assert fes(1) == pytest.approx(1.0, abs=1e-15)
    assert fes(2) == pytest.approx(S2, abs=1e-15)
    assert fes(3) == pytest.approx((1 + S5) / 2, abs=1e-15)
    assert fes(4) == pytest.approx(S3, abs=1e-15)
    assert all(fes(n) <= S3 + 1e-15 for n in range(1, 5))


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_lp_max_ratio_matches_fes(n):
    r = lp_max_ratio(n)
    # grid relaxation can only overshoot slightly
    assert abs(r - fes(n)) < 1e-5, (n, r, fes(n))


@pytest.mark.parametrize("n", [1, 2, 3, 4])
def test_witnesses_nonnegative_and_extremal(n):
    a = WITNESSES[n]
    assert len(a) == n + 1
    t = np.linspace(0.0, 2 * math.pi, 200001)
    assert cos_poly(a, t).min() >= -1e-12
    assert a[0] > 0
    assert a[1] == pytest.approx(fes(n) * a[0], rel=1e-14)


def test_witness_factorisations():
    t = np.linspace(0.0, 2 * math.pi, 1001)
    c = np.cos(t)
    assert np.allclose(cos_poly(WITNESSES[1], t), 1 + c)
    assert np.allclose(cos_poly(WITNESSES[2], t), (c + S2 / 2) ** 2)
    assert np.allclose(cos_poly(WITNESSES[3], t), (c + 1) * (4 * c - 1 + S5) ** 2 / 2)
    assert np.allclose(cos_poly(WITNESSES[4], t), 2 * c ** 2 * (2 * c + S3) ** 2)


def test_quadrature_identities_random():
    """The positive node combinations used in the Lean proofs (a_2.. cancel exactly)."""
    rng = np.random.default_rng(1)
    pi = math.pi
    phi = (1 + S5) / 2
    for _ in range(50):
        a = rng.normal(size=5)
        P2, P3, P4 = (lambda t, n=n: float(cos_poly(a[: n + 1], t)) for n in (2, 3, 4))
        assert P2(3 * pi / 4) == pytest.approx(a[0] - a[1] / S2)
        assert P2(pi / 4) == pytest.approx(a[0] + a[1] / S2)
        assert P3(3 * pi / 5) + phi / 2 * P3(pi) == pytest.approx(S5 / 2 * (phi * a[0] - a[1]))
        assert P3(2 * pi / 5) + phi / 2 * P3(0) == pytest.approx(S5 / 2 * (phi * a[0] + a[1]))
        assert P4(pi / 2) + 2 * P4(5 * pi / 6) == pytest.approx(3 * a[0] - S3 * a[1])
        assert P4(pi / 2) + 2 * P4(pi / 6) == pytest.approx(3 * a[0] + S3 * a[1])


@pytest.mark.parametrize("n", [2, 3, 4])
def test_width_numerator_bound(n):
    a0, a1 = WITNESSES[n][0], WITNESSES[n][1]
    num = (math.sqrt(a1) - math.sqrt(a0)) ** 2
    bound = (math.sqrt(fes(n)) - 1) ** 2 * a0
    assert num == pytest.approx(bound, rel=1e-12)  # attained by the witness
    assert bound <= (math.sqrt(S3) - 1) ** 2 * a0 + 1e-12
    assert bound < (S2 - 1) ** 2 * a0  # strictly sharper than CosPolyCoeff
