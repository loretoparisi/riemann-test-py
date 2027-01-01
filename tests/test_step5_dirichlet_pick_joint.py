"""Companion of ``lean/RiemannLab/ZeroCountJoint.lean`` and
``lean/RiemannLab/DirichletPickTruncJoint.lean`` (evidence, not proof).

Static checks on the Lean files plus an mpmath sanity check of the joint good-height lemma
``joint_exists_good_height``: for the complex character mod 5 (``chi(2) = i``) there is, near
each ``tau0``, a height ``tau`` at which both ``L(sigma + i tau, chi)`` and
``L(sigma + i tau, conj chi)`` stay away from 0 on ``1/4 <= sigma <= 3``, and
``1/|L|`` is far below the explicit bound ``exp(joint_goodExp2 chi tau0)``.
"""

from __future__ import annotations

import re
from pathlib import Path

import mpmath
import pytest

ROOT = Path(__file__).resolve().parents[1]
ZCJ = ROOT / "lean" / "RiemannLab" / "ZeroCountJoint.lean"
PICK = ROOT / "lean" / "RiemannLab" / "DirichletPickTruncJoint.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"

NAMES = {
    ZCJ: [
        "joint_goodExp2",
        "joint_goodExp2_inv",
        "joint_K_nonneg",
        "joint_zero_finset",
        "joint_bound_of_sep",
        "joint_exists_good_height",
    ],
    PICK: [
        "joint_LFunction_eq_conj_inv",
        "joint_edge_bound_of_good_height",
        "joint_dirichlet_countertermTrunc_pick_ge_all_heights",
        "joint_dirichlet_countertermTrunc_pick_ge_all_heights'",
    ],
}


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


@pytest.mark.parametrize("path", [ZCJ, PICK])
def test_lean_file_exists_and_imported(path):
    assert path.is_file()
    mod = "RiemannLab." + path.stem
    assert f"import {mod}" in INDEX.read_text().splitlines()


@pytest.mark.parametrize("path", [ZCJ, PICK])
def test_lean_no_forbidden_tokens(path):
    code = _strip_comments(path.read_text())
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None


@pytest.mark.parametrize("path", [ZCJ, PICK])
def test_lean_declares_names_and_honesty_label(path):
    src = path.read_text()
    for name in NAMES[path]:
        assert re.search(rf"(theorem|lemma|def) {re.escape(name)}(\s|$)", src), name
    assert "CLASSICAL batch" in src
    assert "not pickhypf" in src.lower()


def test_no_duplicate_joint_names_in_lean_tree():
    decl = re.compile(r"^(?:theorem|lemma|def)\s+(joint_\S+)", re.M)
    seen: dict[str, Path] = {}
    for p in (ROOT / "lean" / "RiemannLab").rglob("*.lean"):
        for m in decl.finditer(p.read_text()):
            assert m.group(1) not in seen, (m.group(1), p, seen.get(m.group(1)))
            seen[m.group(1)] = p
    for names in NAMES.values():
        for n in names:
            assert n in seen, n


CHI5 = [0, 1, 1j, -1j, -1]  # generator 2 -> i, complex
CHI5BAR = [0, 1, -1j, 1j, -1]


def joint_goodExp2(N: int, tau0) -> mpmath.mpf:
    # Z(3/2) = sum n^{-4} = zeta(4)
    Zp = mpmath.zeta(4)
    B = 10 * N * (abs(tau0) + 8)
    K = mpmath.log(B * Zp) / mpmath.log(mpmath.mpf(78) / 77)
    return 2000 * (mpmath.log(B) + abs(mpmath.log(Zp)) + 5 + (K + 1) * mpmath.log(400 * (2 * K + 1)))


def _min_abs_on_segment(chi, tau, sigmas):
    return min(abs(mpmath.dirichlet(mpmath.mpc(s, tau), chi)) for s in sigmas)


@pytest.mark.parametrize("tau0", [0.0, 3.0, 6.5, 10.0, 14.2, -8.0])
def test_joint_good_height_complex_chi_mod5(tau0):
    mpmath.mp.dps = 15
    sigmas = [0.25 + 0.125 * k for k in range(23)]  # 1/4 .. 3
    taus = [tau0 - 0.5 + 0.05 * k for k in range(21)]
    best_tau, best = None, mpmath.mpf(0)
    for t in taus:
        m = min(_min_abs_on_segment(CHI5, t, sigmas), _min_abs_on_segment(CHI5BAR, t, sigmas))
        if m > best:
            best_tau, best = t, m
    assert best_tau is not None and abs(best_tau - tau0) <= 0.5
    # both L(., chi) and L(., conj chi) are bounded away from 0 on the segment
    assert best > 0.05
    # the explicit Lean bound is (very) generous
    assert 1 / best < mpmath.exp(joint_goodExp2(5, tau0))
    # the character is genuinely complex: L(s, chi) != L(s, conj chi) at the chosen height
    s = mpmath.mpc(0.75, best_tau)
    assert abs(mpmath.dirichlet(s, CHI5) - mpmath.dirichlet(s, CHI5BAR)) > 1e-3


def test_joint_exponent_dominates_single_exponent():
    # joint_goodExp2 replaces K by 2K inside the log: it is >= goodExp and O(log^2)
    Zp = mpmath.zeta(4)
    for tau in [0, 10, 1e3, 1e6]:
        B = 10 * 5 * (tau + 8)
        K = mpmath.log(B * Zp) / mpmath.log(mpmath.mpf(78) / 77)
        single = 2000 * (mpmath.log(B) + abs(mpmath.log(Zp)) + 5 + (K + 1) * mpmath.log(400 * (K + 1)))
        assert joint_goodExp2(5, tau) >= single
        assert joint_goodExp2(5, tau) <= 2 * single
