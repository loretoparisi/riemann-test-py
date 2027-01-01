"""Companion of ``lean/RiemannLab/CosPolySharpAll.lean`` (evidence, not proof).

CLASSICAL batch; unconditional; not progress on PickHypF or GRH.

Checks: the discrete orthogonality sum_{j<N} cos(m (2j+1) pi / N) = 0 for 0 < m < N, the positive
quadrature identity sum_j (cos h - cos t_j) P(t_j) = N (a_0 cos h - a_1 / 2) (N = n + 2,
h = pi / N) for random coefficients and n = 1..30, nonnegativity of the weights, the bound
|a_1| <= 2 cos(pi/(n+2)) a_0 on random nonnegative cosine polynomials |q(e^{i t})|^2, equality on
the extremal q_k = sin((k+1) h), and static checks on the Lean file.
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "CosPolySharpAll.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"

THEOREMS = [
    "cosPolySharpAll_sum_cos_node",
    "cosPolySharpAll_quadrature",
    "cosPolySharpAll_weight_nonneg",
    "cosPolySharpAll_coeff_one_le",
    "cosPolySharpAll_abs_coeff_one_le",
    "cosPolySharpAll_width_num_le",
    "cosPolySharpAll_width_const_le",
]

NS = list(range(1, 31))


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def cos_poly(a, t):
    t = np.asarray(t, dtype=float)
    return sum(ak * np.cos(k * t) for k, ak in enumerate(a))


def nodes(n: int) -> np.ndarray:
    N = n + 2
    return (2 * np.arange(N) + 1) * math.pi / N


def fes(n: int) -> float:
    return 2 * math.cos(math.pi / (n + 2))


def square_coeffs(q) -> np.ndarray:
    """Cosine coefficients of |sum_k q_k e^{ik t}|^2 (real q): a_0 = sum q^2, a_j = 2 sum q_k q_{k+j}."""
    q = np.asarray(q, dtype=float)
    n = len(q) - 1
    a = np.array([np.dot(q[: n + 1 - j], q[j:]) for j in range(n + 1)])
    a[1:] *= 2
    return a


def test_lean_file_exists_and_imported():
    assert LEAN.is_file()
    assert "import RiemannLab.CosPolySharpAll" in INDEX.read_text().splitlines()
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


@pytest.mark.parametrize("n", NS)
def test_discrete_orthogonality(n):
    N = n + 2
    t = nodes(n)
    assert np.sum(np.cos(0 * t)) == pytest.approx(N)
    for m in range(1, N):
        assert abs(np.sum(np.cos(m * t))) < 1e-12, (n, m)
    # fails at m = N (sum = -N), so the range 0 < m < N is needed
    assert np.sum(np.cos(N * t)) == pytest.approx(-N)


def test_discrete_orthogonality_mpmath():
    mp.mp.dps = 40
    for n in (1, 5, 17, 30):
        N = n + 2
        for m in range(1, N):
            s = mp.fsum(mp.cos(m * (2 * j + 1) * mp.pi / N) for j in range(N))
            assert abs(s) < mp.mpf(10) ** -35


@pytest.mark.parametrize("n", NS)
def test_weights_nonnegative(n):
    h = math.pi / (n + 2)
    w = math.cos(h) - np.cos(nodes(n))
    assert w.min() >= -1e-15
    # the two extreme nodes have weight exactly 0
    assert abs(w[0]) < 1e-15 and abs(w[-1]) < 1e-14


@pytest.mark.parametrize("n", NS)
def test_quadrature_identity_random(n):
    rng = np.random.default_rng(100 + n)
    N, h = n + 2, math.pi / (n + 2)
    t = nodes(n)
    w = math.cos(h) - np.cos(t)
    for _ in range(20):
        a = rng.normal(size=n + 1)
        lhs = float(np.dot(w, cos_poly(a, t)))
        rhs = N * (a[0] * math.cos(h) - a[1] / 2)
        assert lhs == pytest.approx(rhs, abs=1e-10 * (1 + np.abs(a).sum())), (n, lhs, rhs)


@pytest.mark.parametrize("n", NS)
def test_bound_on_random_squares(n):
    rng = np.random.default_rng(7 * n)
    t = np.linspace(0, 2 * math.pi, 4001)
    for _ in range(50):
        a = square_coeffs(rng.normal(size=n + 1))
        assert cos_poly(a, t).min() >= -1e-9 * a[0]
        assert abs(a[1]) <= fes(n) * a[0] * (1 + 1e-12)


@pytest.mark.parametrize("n", NS)
def test_extremal_attains_bound(n):
    h = math.pi / (n + 2)
    q = np.sin((np.arange(n + 1) + 1) * h)
    a = square_coeffs(q)
    assert a[1] / a[0] == pytest.approx(fes(n), rel=1e-13)
    # the extremal vanishes at every node with positive weight
    t = nodes(n)[1:-1]
    assert np.abs(cos_poly(a, t)).max() < 1e-12 * a[0]


@pytest.mark.parametrize("n", [5, 6, 8])
def test_lp_confirms_constant(n, m=4000):
    t = np.linspace(0.0, math.pi, m)
    A = np.cos(np.outer(t, np.arange(n + 1)))
    c = np.zeros(n + 1)
    c[1] = -1.0
    res = linprog(c, A_ub=-A, b_ub=np.zeros(m), A_eq=np.eye(1, n + 1), b_eq=[1.0],
                  bounds=[(None, None)] * (n + 1), method="highs")
    assert res.status == 0
    assert abs(-res.fun - fes(n)) < 1e-4


def test_width_numerator_bound():
    rng = np.random.default_rng(3)
    for n in NS:
        rho = fes(n)
        for _ in range(20):
            a0 = rng.uniform(0.1, 2)
            a1 = rng.uniform(a0, rho * a0) if rho >= 1 else a0
            lhs = (math.sqrt(a1) - math.sqrt(a0)) ** 2
            assert lhs <= (math.sqrt(rho) - 1) ** 2 * a0 + 1e-14
