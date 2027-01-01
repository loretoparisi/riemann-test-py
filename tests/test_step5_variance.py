"""FDG Direction 2: the local variance form g = (log C)'' cannot see an off-line zero; the midpoint form can."""
import pytest

from riemann_lab import step5_variance as V
from riemann_lab.step5_pick_curvature import Probe

TRUE, PLANT = Probe("chi4"), Probe("chi4", [(0.8, 8.0)])   # planted zero beta0 = 0.8: alpha* = 0.9


@pytest.mark.parametrize("a", [0.85, 0.8999, 0.9001, 0.95])
def test_variance_positive_true_and_planted(a):
    # g > 0 on both sides of alpha* even with the planted zero: the variance form carries no GRH information
    assert V.variance(TRUE, a) > 0 and V.variance(PLANT, a) > 0


def test_true_midpoint_defect_is_local_variance():
    # true L: defect ~ -g h^2 / 2 (Taylor), negative, so PickHypF holds on these nodes
    m, h = 0.9, 0.01
    d = V.midpoint_defect(TRUE, m, h)
    assert d < 0 and d == pytest.approx(-V.variance(TRUE, m) * h * h / 2, rel=2e-2)


def test_planted_detected_only_by_straddling_nodes():
    assert V.midpoint_defect(PLANT, 0.9002, 0.002) > 0.4     # nodes 0.8982, 0.9022 straddle alpha* = 0.9
    assert V.midpoint_defect(PLANT, 0.901, 0.01) > 0.1
    assert V.midpoint_defect(PLANT, 0.905, 0.002) < 0        # nodes 0.903, 0.907: same window, PickHypF holds
    assert V.midpoint_defect(PLANT, 0.905, 0.01) > 0         # nodes 0.895, 0.915 straddle
