"""Fast checks for A5 (functional equation / Gamma factors / Hadamard pairs) of the Step 5 counterterm study.

Numerical evidence only; see docs/plans/step5-counterterm/a5_functional_equation.md.
"""
import importlib.util
import math
from pathlib import Path

import numpy as np
import pytest

P = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm" / "a5_fe_numerics.py"
spec = importlib.util.spec_from_file_location("a5_fe_numerics", P)
A5 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A5)


@pytest.mark.parametrize("variant", ["sym2", "move"])
def test_planting_keeps_functional_equation(variant):
    m = A5.FEModel(0.7, variant)
    assert A5.fe_check(m) < 1e-10
    w = np.array([0.3 + 2j, 0.8 - 5j])
    assert np.allclose(m.factor(w), m.factor(1 - w), rtol=1e-12)


def test_gamma_energy_closed_form():
    for a in (0.76, 0.9):
        assert A5.gamma_energy_quad(a) == pytest.approx(A5.gamma_energy(a), rel=1e-9)


def test_gamma_not_pointwise_logconvex():
    d2 = A5.gamma_pointwise_logconvex(sig=(0.1,), ys=(0.5, 10.0))
    assert d2["0.1,0.5"] > 0 and d2["0.1,10"] < 0


def test_pair_energy_closed_form_and_sign_rule():
    for s, b in ((0.7, 0.5), (0.9, 0.6)):
        assert A5.pair_energy_flat_quad(s, b) == pytest.approx(A5.pair_energy_flat(s, b), rel=1e-10)
    g = A5.GAMMA1
    assert A5.pair_factor_d2(0.65, g, 0.5, g) > 0          # |sigma - beta| > |t - gamma|: log-convex
    assert A5.pair_factor_d2(0.65, g + 2.0, 0.5, g) < 0    # far in t: log-concave


def test_true_L_pointwise_H_not_logconvex():
    assert A5.H_pointwise_logconvex_fraction(A5.FEModel(), 0.9, n=201) > 0.05


def test_spike_amplitude_positive_and_matches():
    m = A5.FEModel(0.7, "sym2")
    A = A5.spike_amplitude(m)
    assert A > 0
    d = 1e-3
    c = A5.C(m, m.astar() + d, Y=30.0, n_gl=16)
    assert d * c == pytest.approx(A, rel=0.05)


def test_straddle_fails_one_sided_passes():
    m = A5.FEModel(0.7, "sym2")
    s = m.astar()
    assert A5.midpoint(m, s - 0.02, s + 0.021, fast=True)["verdict"] == "FAIL"
    assert A5.midpoint(m, s + 0.003, s + 0.03, fast=True)["verdict"] == "PASS"
    assert A5.sym_midpoint(m, s - 0.02, s + 0.021, fast=True)["verdict"] == "FAIL"
