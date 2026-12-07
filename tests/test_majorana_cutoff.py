"""Fast tests for the Majorana tower cutoff law (riemann_lab.majorana_cutoff).

Under GRH, C(alpha) - S_n(alpha) ~ (B_chi/h)(2n)^(-2h), h = alpha - 3/4.
"""
import math

import numpy as np
import pytest

from riemann_lab import hecke, majorana_counterterm as K, majorana_cutoff as Q, majorana_reg as R

NS = [2 ** k for k in range(3, 12)]


def test_residual_zero_on_exact_law():
    B, a, C = 3e-5, 0.8, 0.1
    S = C - Q.tail_law(B, a, NS)
    assert np.max(np.abs(Q.residual(S, C, B, a, NS))) < 1e-12
    assert abs(Q.scale_fit(S, C, B, a, NS) - 2) < 1e-9


def test_richardson_exact_on_power_law():
    a, C = 0.85, 0.2
    S = C - 0.7 * np.array(NS, dtype=float) ** (-2 * (a - 0.75))
    assert np.max(np.abs(Q.richardson(S, a) - C)) < 1e-12


def test_first_n():
    assert Q.first_n([1, 2, 4], [-1.0, 0.5, 2.0], 1.0) == 4
    assert Q.first_n([1, 2], [-1.0, -2.0]) is None


@pytest.fixture(scope="module")
def chi4():
    return hecke.primitive_characters(4)[0]


def test_tower_tail_follows_law_chi4(chi4):
    # zeros of L(s, chi4) with |gamma| < 40 give B; the tail at n = 2048 is within 10% of (B/h)(2n)^(-2h)
    from riemann_lab import combined as Cb, hlr
    from riemann_lab.hlr_checks import zero_table
    _, zp, zn = zero_table(40.0, (4,))["chi4"]
    B = Cb.B_from_zeros(hlr.ZeroExpansion(chi4, zp, zn))
    a = 0.85
    c = K.tower_coeffs_f(chi4, a, 2048, 2 ** 15)
    S = R.partial_norms(c, [1024, 2048])
    C0 = K.counterterm(chi4, a, y_max=30.0)
    r = Q.residual(S, C0, B, a, [1024, 2048])
    assert np.max(np.abs(r)) < 0.1
