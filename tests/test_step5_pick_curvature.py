"""Fast checks for riemann_lab.step5_pick_curvature (curvature of the counterterm metric g = (log C)'')."""
import math

import pytest

from riemann_lab import step5_pick_curvature as P
from riemann_lab import t3_pick as T

FAST = dict(Y=12.0, width=0.5, n_gl=12)


@pytest.mark.parametrize("p", [0.5, 1.0, 2.0, 3.0])
def test_reference_power_law(p):
    # C = t^-p: g = p/t^2, K = -1/p; p = 1 is the half-plane Pick kernel 1/(a+b) (Poincare metric, K = -1)
    assert P.reference_K(p) == pytest.approx(-1 / p, rel=1e-12)


@pytest.mark.parametrize("u", [1e-3, 0.1, 1.0, 10.0, 1e3])
def test_pole_plus_constant_negative_curvature(u):
    # C = 1/t + B at t = 1, u = B: closed form K = -(2 + 2u^2/(1+u)^2 - 4u^2/(1+2u)^2)(1+u)^2 / (2(1+2u)) < 0
    C = [1 + u, -1.0, 2.0, -6.0, 24.0]
    K = P.curvature_from_C(C)["K"]
    closed = -(2 + 2 * u**2 / (1 + u) ** 2 - 4 * u**2 / (1 + 2 * u) ** 2) * (1 + u) ** 2 / (2 * (1 + 2 * u))
    assert K == pytest.approx(closed, rel=1e-9) and K < 0


def test_chi4_true_exact_derivatives():
    pr = P.Probe("chi4")
    a = 0.95
    m = P.moments(pr, a, **FAST)
    assert m["C"][0] == pytest.approx(T.counterterm(pr.model, a), rel=1e-8)
    assert abs(m["ibp_defect"]) < 1e-9          # int Re(H'' conj H) = int |H'|^2
    h = 1e-3
    cp, cm = (P.moments(pr, a + s * h, **FAST)["C"][0] for s in (1, -1))
    assert m["C"][1] == pytest.approx((cp - cm) / (2 * h), rel=1e-4)
    d = P.curvature_from_C(m["C"])
    assert d["g"] > 0 and d["K"] < 0


def test_planted_cusp_is_hyperbolic():
    # next to the planted pole line alpha* = (1 + 0.8)/2 = 0.9 the metric is a hyperbolic cusp: K -> -1, g > 0
    pr = P.Probe("chi4", [(0.8, 8.0)])
    d = P.probe_alpha(pr, 0.9 + 1e-5, **FAST)
    assert d["g"] > 0 and d["K"] == pytest.approx(-1.0, abs=0.01)


def test_zeta_metric_positive():
    d = P.probe_alpha(P.Probe("zeta"), 0.9, **FAST)
    assert d["g"] > 0 and d["K"] < 0 and math.isfinite(d["K"])
