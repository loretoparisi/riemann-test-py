"""Companion of ``lean/RiemannLab/DirichletPickTruncAllHeights.lean`` (evidence, not proof).

Static checks on the Lean file plus mpmath sanity checks of the modulus-uniform explicit
threshold ``1 - 13 / (87 D_N log(T + 3))``, ``D_N = 400 (log(11 N + 1) + 10)``, of the conjugate
symmetry used for real characters, and of the low zero-free box near ``s = 1``.
"""

from __future__ import annotations

import re
from pathlib import Path

import mpmath
import pytest

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "DirichletPickTruncAllHeights.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"

THEOREMS = [
    "dirichlet_countertermTrunc_pick_ge_all_heights",
    "dirichlet_countertermTrunc_pick_ge_real_all_heights",
    "dirichlet_countertermTrunc_pick_ge_real_all_heights'",
    "dirichlet_exists_lowBox_all_heights",
    "dirichlet_LFunction_ne_zero_box_all_heights",
    "dirichlet_explicit_threshold_gt_quarter_all_heights",
]


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def test_lean_file_exists_and_imported():
    assert LEAN.is_file()
    assert "import RiemannLab.DirichletPickTruncAllHeights" in INDEX.read_text().splitlines()


def test_lean_no_forbidden_tokens():
    code = _strip_comments(LEAN.read_text())
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None


def test_lean_declares_theorems_and_honesty_label():
    src = LEAN.read_text()
    for name in THEOREMS:
        assert re.search(rf"(theorem|lemma) {re.escape(name)}(\s|$)", src), name
    assert "not PickHypF, not ZeroFreeRe, not GRH" in src
    assert "ineffective" in src.lower()


def D(N: int) -> mpmath.mpf:
    return 400 * (mpmath.log(11 * N + 1) + 10)


def threshold(N: int, T) -> mpmath.mpf:
    return 1 - mpmath.mpf(13) / (87 * D(N)) / mpmath.log(T + 3)


MODULI = [3, 4, 5, 7, 8, 11, 100, 10**6]


@pytest.mark.parametrize("N", MODULI)
def test_threshold_above_quarter_and_below_one(N):
    # dirichlet_explicit_threshold_gt_quarter_all_heights
    for T in [0, 0.5, 1, 10, 1e3, 1e8]:
        t = threshold(N, T)
        assert mpmath.mpf(1) / 4 < t < 1


@pytest.mark.parametrize("N", MODULI)
def test_window_shrinks_to_one(N):
    ws = [1 - threshold(N, 2 * Y) for Y in [0.25, 1, 10, 100, 1e4, 1e8]]
    assert all(x > y > 0 for x, y in zip(ws, ws[1:]))
    # monotone in N as well: larger modulus, narrower window
    assert 1 - threshold(N + 1, 10) < 1 - threshold(N, 10)


def test_chi4_constant_consistent():
    # D_4 <= 5600, so 13/(87 D_4) >= 1/40000 (the chi_{-4} file's constant)
    assert D(4) <= 5600
    assert mpmath.mpf(13) / (87 * D(4)) >= mpmath.mpf(1) / 40000


def _L(s, chi):
    return mpmath.dirichlet(s, chi)


CHI3 = [0, 1, -1]
CHI5_REAL = [0, 1, -1, -1, 1]
CHI5_CPLX = [0, 1, 1j, -1j, -1]  # generator 2 -> i


@pytest.mark.parametrize("chi", [CHI3, CHI5_REAL])
def test_conj_symmetry_real_characters(chi):
    mpmath.mp.dps = 20
    for s in [mpmath.mpc(0.6, 7.3), mpmath.mpc(0.9, 21.0), mpmath.mpc(2.0, 3.0)]:
        a = _L(mpmath.conj(s), chi)
        b = mpmath.conj(_L(s, chi))
        assert abs(a - b) < 1e-12 * (1 + abs(b))


def test_complex_character_lower_edge_is_inverse_character():
    # L(conj s, chi^{-1}) = conj L(s, chi); for complex chi, |L(conj s, chi)| differs from |L(s, chi)|
    mpmath.mp.dps = 20
    chibar = [complex(mpmath.conj(c)) for c in CHI5_CPLX]
    s = mpmath.mpc(0.75, 10.0)
    assert abs(_L(mpmath.conj(s), chibar) - mpmath.conj(_L(s, CHI5_CPLX))) < 1e-12
    assert abs(abs(_L(mpmath.conj(s), CHI5_CPLX)) - abs(_L(s, CHI5_CPLX))) > 1e-3


@pytest.mark.parametrize("chi", [CHI3, CHI5_REAL, CHI5_CPLX])
def test_low_box_nonvanishing(chi):
    # dirichlet_exists_lowBox_all_heights: L(w, chi) != 0 near 1 - delta <= Re w, |Im w| <= 1/2
    mpmath.mp.dps = 15
    vals = [
        abs(_L(mpmath.mpc(1 - d, t), chi))
        for d in [0.0, 0.05, 0.1]
        for t in [-0.5, -0.25, 0.0, 0.25, 0.5]
    ]
    assert min(vals) > 0.1
