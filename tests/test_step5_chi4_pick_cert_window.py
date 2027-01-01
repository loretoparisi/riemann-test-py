"""Companion of ``lean/RiemannLab/Chi4PickTruncCertWindow.lean`` (evidence, not proof).

CLASSICAL item 11: at a good height ``Y`` with ``2Y <= 91`` the truncated Pick inequality for
``L(s, chi_{-4})`` holds on the full node window ``(3/4, 1)`` (certificate ``Cert/M22``), not only
on ``a > 1 - 1/(80000 log(2Y + 3))`` as in ``Chi4PickTruncAllHeights.lean``. The checks:

* static checks on the Lean file (imports, forbidden tokens, declarations, honesty label);
* the enlarged window strictly contains the old one for ``2Y <= 91`` and equals it above;
* sampled ``|L(s, chi_{-4})|`` stays away from 0 on ``Re s in [0.55, 1]``, ``|Im s| <= 91``,
  away from the certified zeros on ``Re s = 1/2``;
* the truncated Pick matrix on nodes spread over ``(3/4, 1)`` (far outside the old window) has
  ``lambda_min >= -edge_bound`` at ``Y in {2, 4}``.
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import numpy as np
import pytest

from riemann_lab.step5_omega import L_chi4_fp, edge_M, edge_bound
from riemann_lab.step5_pick_all_heights import node_window, pick_matrix, zfr_threshold

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "RiemannLab" / "Chi4PickTruncCertWindow.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"

NAMES = [
    "LFunction_chi4_ne_zero_box_cert_or_explicit",
    "countertermTrunc_pick_ge_chi4_cert_window",
    "chi4_cert_window_contains_explicit",
    "countertermTrunc_pick_ge_chi4_cert_full_window",
]


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def test_lean_file_imported_and_clean():
    assert LEAN.is_file()
    assert "import RiemannLab.Chi4PickTruncCertWindow" in INDEX.read_text().splitlines()
    code = _strip_comments(LEAN.read_text())
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None


def test_lean_declarations_audit_and_label():
    src = LEAN.read_text()
    audit = AUDIT.read_text()
    for name in NAMES:
        assert re.search(rf"^(theorem|lemma) {re.escape(name)}\b", src, flags=re.M), name
        assert f"#print axioms RiemannLab.{name}" in audit, name
    assert "CLASSICAL" in src and "not** `PickHypF`" in src and "not** GRH" in src
    assert "import RiemannLab.Chi4BoxZeroFree" in src


def old_lo_min(Y: float) -> float:
    return zfr_threshold(2 * Y)


def new_lo_min(Y: float) -> float:
    return 0.5 if 2 * Y <= 91 else max(0.5, zfr_threshold(2 * Y))


@pytest.mark.parametrize("Y", [0.0, 0.25, 1.0, 10.0, 45.0, 45.5, 45.6, 100.0, 1e6])
def test_window_contains_old_and_strictly_larger_on_cert_range(Y):
    assert new_lo_min(Y) <= old_lo_min(Y)
    assert zfr_threshold(2 * Y) > 0.5  # chi4_cert_window_contains_explicit
    if 2 * Y <= 91:
        assert new_lo_min(Y) == 0.5
        # old node window a > 1 - w(Y) is tiny; new one is all of (3/4, 1)
        assert node_window(Y) < 2e-5
    else:
        assert new_lo_min(Y) == old_lo_min(Y)


def test_full_window_range_of_Y0():
    # Y in [Y0 - 1/4, Y0 + 1/4] and Y0 <= 45 give 2Y <= 90.5 <= 91
    assert 2 * (45 + 0.25) <= 91


def test_no_zero_right_of_half_up_to_91():
    # sampled evidence for Cert/M22: |L| bounded below on Re s in [0.55, 1], |Im s| <= 91
    sig = np.linspace(0.55, 1.0, 10)
    ts = np.linspace(0.0, 91.0, 911)
    m = min(abs(L_chi4_fp(complex(s, t))) for s in sig for t in ts)
    assert m > 1e-3


@pytest.mark.parametrize("Y", [2.0, 4.0])
def test_pick_full_window_nodes(Y):
    nodes = [0.78, 0.85, 0.92, 0.97]
    assert min(nodes) < 1 - node_window(Y)  # outside the PR #127 window
    assert all(2 * a - 1 > 0.5 for a in nodes)
    P = pick_matrix(nodes, Y, dps=15)
    lam = float(np.linalg.eigvalsh(P).min())
    eb = edge_bound(nodes, Y, edge_M(nodes, Y))
    assert math.isfinite(lam) and math.isfinite(eb)
    assert lam >= -eb
