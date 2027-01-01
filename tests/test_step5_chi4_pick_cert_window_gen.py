"""Companion of ``Chi4PickTruncCertWindowGen.lean`` and ``Chi4PickTruncCertWindow153.lean``.

Evidence, not proof. CLASSICAL item 15: the full-node-window truncated Pick inequality for
``L(s, chi_{-4})`` stated for any certified zero-free box height ``T0`` (built locally), and its
instantiation at the certified height ``153`` (``Cert/M41``; checked by the CI ``lean`` job, since
the certificate oleans are not built on the box). Not PickHypF, not ZeroFreeRe, not GRH.

Checks:
* static checks on both Lean files (imports, forbidden tokens, declarations, audit, label);
* the instantiation is a pure term application of the generic theorem to
  ``LFunction_chi4_ne_zero_box_153``;
* the arithmetic of the ``Y0`` range: ``Y0 <= 76`` gives ``2Y <= 152.5 <= 153``;
* sampled ``|L(s, chi_{-4})|`` stays away from 0 on ``Re s in [0.55, 1]``, ``91 <= |Im s| <= 153``;
* the truncated Pick matrix on nodes spread over ``(3/4, 1)`` has ``lambda_min >= -edge_bound`` at
  ``Y = 47`` (inside the new range, outside the height-91 range).
"""

from __future__ import annotations

import math
import re
from pathlib import Path

import numpy as np
import pytest

from riemann_lab.step5_omega import L_chi4_fp, edge_M, edge_bound
from riemann_lab.step5_pick_all_heights import node_window, pick_matrix

ROOT = Path(__file__).resolve().parents[1]
GEN = ROOT / "lean" / "RiemannLab" / "Chi4PickTruncCertWindowGen.lean"
C153 = ROOT / "lean" / "RiemannLab" / "Chi4PickTruncCertWindow153.lean"
INDEX = ROOT / "lean" / "RiemannLab.lean"
AUDIT = ROOT / "lean" / "Audit.lean"

GEN_NAMES = [
    "LFunction_chi4_ne_zero_box_gen_or_explicit",
    "countertermTrunc_pick_ge_chi4_gen_window",
    "countertermTrunc_pick_ge_chi4_gen_full_window",
]
C153_NAMES = [
    "countertermTrunc_pick_ge_chi4_cert153_window",
    "countertermTrunc_pick_ge_chi4_cert153_full_window",
]


def _strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


@pytest.mark.parametrize("path,names", [(GEN, GEN_NAMES), (C153, C153_NAMES)])
def test_lean_files_clean_imported_audited(path, names):
    assert path.is_file()
    assert f"import RiemannLab.{path.stem}" in INDEX.read_text().splitlines()
    src = path.read_text()
    code = _strip_comments(src)
    for tok in ["sorry", "admit", "native_decide"]:
        assert re.search(rf"\b{tok}\b", code) is None, tok
    assert re.search(r"^\s*axiom\b", code, flags=re.M) is None
    audit = AUDIT.read_text()
    for name in names:
        assert re.search(rf"^(theorem|lemma) {re.escape(name)}\b", src, flags=re.M), name
        assert f"#print axioms RiemannLab.{name}" in audit, name
    assert "CLASSICAL" in src and "not** `PickHypF`" in src and "not** GRH" in src


def test_gen_file_does_not_import_certificates():
    src = GEN.read_text()
    assert "Cert" not in "".join(l for l in src.splitlines() if l.startswith("import"))


def test_153_is_instantiation():
    code = _strip_comments(C153.read_text())
    assert "import RiemannLab.Chi4BoxZeroFree153" in code
    assert code.count("countertermTrunc_pick_ge_chi4_gen_window LFunction_chi4_ne_zero_box_153") == 1
    assert code.count("countertermTrunc_pick_ge_chi4_gen_full_window LFunction_chi4_ne_zero_box_153") == 1
    assert " by\n" not in code.split(":=", 1)[1].split("theorem")[0]  # first proof is a term


def test_full_window_range_of_Y0():
    assert 2 * (76 + 0.25) <= 153
    assert 76 <= 153 / 2 - 0.25
    assert 2 * (45 + 0.25) <= 91 < 2 * (76 - 0.25)  # strictly extends the height-91 range


def test_no_zero_right_of_half_91_to_153():
    sig = np.linspace(0.55, 1.0, 6)
    ts = np.linspace(91.0, 153.0, 621)
    m = min(abs(L_chi4_fp(complex(s, t))) for s in sig for t in ts)
    assert m > 1e-3


def test_pick_full_window_nodes_Y47():
    Y = 47.0
    nodes = [0.78, 0.85, 0.92, 0.97]
    assert 2 * Y <= 153 and 2 * Y > 91
    assert min(nodes) < 1 - node_window(Y)  # outside the PR #127 window
    P = pick_matrix(nodes, Y, dps=15)
    lam = float(np.linalg.eigvalsh(P).min())
    eb = edge_bound(nodes, Y, edge_M(nodes, Y))
    assert math.isfinite(lam) and math.isfinite(eb)
    assert lam >= -eb
