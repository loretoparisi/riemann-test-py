"""Fast checks for A2 (Hardy / outer / L^p renormalisations of the Step 5 counterterm). Numerical evidence only.

Key claims: the entire renormalisation G = H D and the outer renormalisation (planted zero reflected out of
Re w > 1/2) stay log-convex under a planted off-line zero because they cannot see it (zero-blind); |H|^2 (orig),
L^p, ratio and logmean, which do see it, fail. Full triple statistics are read from a2_results.json.
"""
import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest

D = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"
spec = importlib.util.spec_from_file_location("a2_hardy", D / "a2_hardy.py")
A2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A2)
RES = json.loads((D / "a2_results.json").read_text())
PLANTED = ("planted(0.6)", "planted(0.7)", "planted(0.8)")


def test_outer_part_has_same_modulus_on_line_and_no_offline_zero():
    m = A2.PModel(0.7)
    w = 0.5 + 1j * np.linspace(-30, 30, 301)
    assert np.allclose(np.abs(m.D_out(w)), np.abs(m.D(w)), rtol=1e-12)   # |B| = 1 on Re w = 1/2
    r0 = np.array([complex(0.7, A2.G1)])
    assert abs(m.D(r0)[0]) < 1e-12 and abs(m.D_out(r0)[0]) > 1e-3
    assert abs(m.B(np.array([2.0 + 0j]))[0]) < 1                       # Blaschke factor: |B| < 1 inside


def test_straddling_triple_live():
    m = A2.PModel(0.7)
    a0 = m.astar
    tri = (a0 - 0.01, a0 + 0.002, a0 + 0.014)
    E = [A2.energies(m, a, 16) for a in tri]

    def defect(k):
        return 2 * np.log(E[1][k]) - np.log(E[0][k]) - np.log(E[2][k])
    assert defect("orig") > 0.1                          # sees the zero, fails
    assert defect("Lp(1)") > 0 and defect("ratio") > 0
    assert defect("G") < 0 and defect("outer") < 0      # zero-blind, pass


def test_json_table_outcome():
    an = RES["analyse"]
    for k, v in an["genuine"].items():
        assert v["grid"]["violations"] == 0, k         # genuine L: every candidate log-convex on the grid
    fails = ("orig", "Lq(-1.5)", "Lq(-1)", "Lp(0.5)", "Lp(1)", "Lp(1.5)", "Lp(3)", "ratio", "logmean")
    for n in PLANTED:
        for k in fails:
            assert an[n][k]["straddle"]["violations"] > 0, (n, k)
            assert an[n][k]["grid"]["violations"] > 0, (n, k)
        for k in ("G", "outer", "Lq(-0.25)"):
            assert an[n][k]["grid"]["violations"] == 0 and an[n][k]["straddle"]["violations"] == 0, (n, k)
        # Lq(-0.5): marginal straddling violation (defect ~5e-5, far above the ~4e-13 quadrature error)
        s = an[n]["Lq(-0.5)"]["straddle"]
        assert s["violations"] == 2 and 1e-5 < s["max_defect"] < 1e-4 and s["err"] < 1e-10


def test_jensen_blaschke_defect():
    # Poisson-Jensen defect J = sum log|B_rho(sigma0)| <= 0: zero for the genuine L (up to the ~5e-5 tail error),
    # equal to the Blaschke prediction for the planted model. J = 0 <=> no zeros in Re w > 1/2 (a restatement of GRH).
    for j in RES["jensen"]["genuine"]:
        assert abs(j["J"]) < 1e-4 and j["blaschke"] == 0
    for n in PLANTED:
        for j in RES["jensen"][n]:
            assert j["blaschke"] < -0.01 and abs(j["residual"]) < 1e-4
    assert RES["fe_gamma_relerr"] < 1e-10
