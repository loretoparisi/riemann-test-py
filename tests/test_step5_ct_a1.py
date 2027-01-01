"""Fast checks for A1 (residue-corrected Plancherel of the Step 5 counterterm). Numerical evidence only.

C = Q + E + X with P the principal part of H at the planted pole: Q = energy of H - P (holomorphic in the strip, so
log-convex for ANY zero configuration: zero-blind), E = closed-form residue energy (carries the 1/delta blow-up),
X = cross term. The expensive grid statistics are read from docs/plans/step5-counterterm/a1_results.json.
"""
import importlib.util
import json
import math
from pathlib import Path

import numpy as np
import pytest

D = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"
spec = importlib.util.spec_from_file_location("a1_residue_plancherel", D / "a1_residue_plancherel.py")
A1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A1)
RES = json.loads((D / "a1_results.json").read_text())


@pytest.fixture(scope="module")
def m7():
    return A1.Model(0.7, "move")


def test_residue_matches_circle_mean(m7):
    s0 = m7.s0()
    th = 2 * np.pi * (np.arange(64) + 0.5) / 64
    z = s0 + 1e-3 * np.exp(1j * th)
    r = np.mean((z - s0) * m7.H(z))
    assert abs(r - m7.residue()) < 1e-10 * abs(r)


@pytest.mark.parametrize("off", [-0.01, 0.01, -0.03, 0.05])
def test_residue_energy_closed_form(m7, off):
    # E = |R0|^2/delta + 2 Re(R0^2/(2 delta + i sgn(alpha* - alpha) g1)), against brute quadrature of |P|^2
    a = m7.astar + off
    assert m7.E(a) == pytest.approx(A1.E_quad(m7, a), rel=1e-9)
    # and against an independent direct evaluation (plain trapezoid on a long line, analytic 1/y^2 tail)
    y = np.linspace(-3000, 3000, 3_000_001)
    p2 = np.abs(m7.P((1 - a) + 1j * y)) ** 2
    direct = (np.trapezoid(p2, y) + 2 * abs(2 * m7.residue().real) ** 2 / 3000) / (2 * math.pi)
    assert m7.E(a) == pytest.approx(direct, rel=1e-5)


def test_C_fails_Q_passes_across_pole(m7):
    a0 = m7.astar
    a, m, b = a0 - 0.01, a0 + 0.002, a0 + 0.014
    va, vm, vb = (A1.CQ(m7, x, 16) for x in (a, m, b))
    assert vm[0] ** 2 > va[0] * vb[0] * 1.2          # C: midpoint log-convexity violated (zero-sensitive)
    assert vm[1] ** 2 < va[1] * vb[1]                # Q = C - X - E: log-convex across alpha* (zero-blind)
    for v in (va, vm, vb):                           # decomposition is exact: C = Q + X + E
        assert v[0] == pytest.approx(v[1] + v[2] + v[3], rel=1e-12)


def test_json_grid_summary():
    ms = RES["models"]
    assert ms["grh"]["summary_C"]["neg"] == 0
    for name, e in ms.items():
        if name == "grh":
            continue
        sc, sq = e["summary_C"], e["summary_Q"]
        assert sc["neg"] > 0 and sc["neg_nonstraddling"] == 0      # only straddling pairs fail
        assert sq["neg"] == 0 and e["Q_min"] > 0                   # Q log-convex on every pair, every model
        assert e["C_max_relerr"] < 1e-12 and e["Q_max_relerr"] < 1e-11
        # C |alpha - alpha*| -> |R0|^2 (normalised blow-up constant -> 1)
        assert abs(e["blowup"]["1e-05"][0] - 1) < 0.03 and abs(e["blowup"]["1e-05"][1] - 1) < 0.03
        # Q continuous across alpha*
        qa = e["Q_across"]
        assert abs(qa[1] - qa[2]) < 1e-4 * abs(qa[1])
        # closed form of E agrees with quadrature
        for ex, eq in e["E_check"]:
            assert ex == pytest.approx(eq, rel=1e-9)
