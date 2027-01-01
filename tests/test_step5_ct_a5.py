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
    # d^2/dsigma^2 log|Gamma(sigma+iy)|^2 = 2 Re psi'(sigma+iy) = 2 sum_n ((n+sigma)^2 - y^2)/((n+sigma)^2 + y^2)^2:
    # positive only in a thin band |y| < ~sigma around y = 0 (the n = 0 term), negative already at y = 0.5 > sigma.
    # (The earlier expectation d2(0.1, 0.5) > 0 was wrong: the value is -5.08.)
    d2 = A5.gamma_pointwise_logconvex(sig=(0.1,), ys=(0.05, 0.5, 10.0))
    assert d2["0.1,0.05"] > 0
    assert d2["0.1,0.5"] < 0 and d2["0.1,10"] < 0
    # independent check of the closed form against the partial-fraction series
    n = np.arange(200000) + 0.1
    series = 2 * np.sum((n * n - 0.25) / (n * n + 0.25) ** 2)
    assert d2["0.1,0.5"] == pytest.approx(series, rel=1e-4)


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
    # C(alpha* +- d) = A/d + B0(+-) + O(d) with a regular part B0 ~ 0.1 >> A ~ 1e-5, so d*C(alpha* + d) is NOT close
    # to A at d = 1e-3 (it is ~1e-4). Eliminate B0 with two distances on the same side: (C(d2) - C(d1))/(1/d2 - 1/d1)
    # = A + O(B1 d1 d2).
    a0 = m.astar()
    d1, d2 = 2e-4, 1e-4
    B = {}
    for sgn in (1, -1):
        c1, c2 = (A5.C(m, a0 + sgn * d, Y=30.0, n_gl=16) for d in (d1, d2))
        assert (c2 - c1) / (1 / d2 - 1 / d1) == pytest.approx(A, rel=2e-3)
        assert d1 * c1 > 2 * A                              # even at d = 2e-4 the naive d*C is ~3A, not A
        B[sgn] = 2 * (c2 - A / d2) - (c1 - A / d1)          # regular part extrapolated to alpha*
    assert 0.05 < B[1] < 0.2 and 0.05 < B[-1] < 0.2
    # the regular part jumps across alpha* by 4 Re(conj(r) h0) (A4 local form; r, h0 from a circle around s0)
    s0 = (1 - complex(m.beta0, A5.GAMMA1)) / 2
    th = 2 * np.pi * (np.arange(64) + 0.5) / 64
    z = s0 + 1e-3 * np.exp(1j * th)
    r, h0 = np.mean((z - s0) * m.H(z)), np.mean(m.H(z))
    assert abs(r) ** 2 == pytest.approx(A, rel=1e-9)
    assert B[-1] - B[1] == pytest.approx(4 * (np.conj(r) * h0).real, rel=1e-3)


def test_straddle_fails_one_sided_passes():
    m = A5.FEModel(0.7, "sym2")
    s = m.astar()
    assert A5.midpoint(m, s - 0.02, s + 0.021, fast=True)["verdict"] == "FAIL"
    assert A5.midpoint(m, s + 0.003, s + 0.03, fast=True)["verdict"] == "PASS"
    assert A5.sym_midpoint(m, s - 0.02, s + 0.021, fast=True)["verdict"] == "FAIL"
