"""Fast checks for E3 (split / inert decomposition of the counterterm energy, chi_-4), numerical evidence only."""
import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"))
import e3_split_inert as E  # noqa: E402

ASTAR = 0.9225          # planted zero beta0 = 0.845 at height 1: alpha* = (1 + beta0)/2


@pytest.fixture(scope="module")
def m0():
    return E.SIModel()


def test_euler_product_identities(m0):
    # |A|^2 = 1/|(1-2^-w) zeta L E3(2w)|, |B|^2 = |(1-2^-w) zeta E3(2w) / L| agree with the Euler products (Re w > 1)
    w = np.array([2.5 + 0j, 2.0 - 11.3j, 1.6 + 25.0j])
    assert np.max(np.abs(np.abs(E.A_prod(w)) ** 2 / m0.A2(w) - 1)) < 5e-6
    assert np.max(np.abs(np.abs(E.B_prod(w)) ** 2 / m0.B2(w) - 1)) < 5e-6
    # and |A|^2 |B|^2 = |1/L|^2 identically, also inside the strip
    wl = np.array([0.6 + 3.1j, 0.95 + 0.4j, 0.55 + 30.0j])
    assert np.max(np.abs(m0.A2(wl) * m0.B2(wl) * np.abs(E.L4(wl)) ** 2 - 1)) < 1e-12


def test_branch_point_at_w_equal_1(m0):
    # B(sigma)^2 (sigma - 1) -> (1/2) E3(2) / L(1) = (2/pi) E3(2): square-root singularity of the inert factor at w = 1
    e3_2 = float(np.prod(1 - E.P3 ** -2.0))
    for d in (1e-4, 1e-5):
        v = m0.B2(np.array([1 + d + 0j]))[0] * d
        assert abs(v / (2 / math.pi * e3_2) - 1) < 5 * d + 1e-5


def test_factor_energies_blow_up_at_alpha_1(m0):
    # C is finite at alpha -> 1-, but E_A ~ log and E_B ~ (1-alpha)^-2: the normalisation 1/L(1) = A(1) B(1) = 0 * inf
    c2, c3 = E.counterterm(m0, 0.99), E.counterterm(m0, 0.999)
    assert abs(c2 - c3) < 0.01
    b2, b3 = E.energy(m0, "B", 0.99), E.energy(m0, "B", 0.999)
    assert 80 < b3 / b2 < 120
    a2, a3 = E.energy(m0, "A", 0.99), E.energy(m0, "A", 0.999)
    assert 3.5 < a3 - a2 < 5.0


def test_minkowski_bound_alpha_gt_1(m0):
    # inert positivity gives only sqrt(E_AB) <= B(2alpha-1) sqrt(E_A), and only for alpha > 1
    for a in (1.05, 1.3):
        r = math.sqrt(E.energy(m0, "AB", a) / E.energy(m0, "A", a)) / E.B_real(2 * a - 1)
        assert 0.5 < r < 1.0


def test_close_pair_planted():
    models = {"true": E.SIModel(), "L": E.SIModel(pL=[(0.845, 1.0)]), "zeta": E.SIModel(pZ=[(0.845, 1.0)])}
    d = E.close_pair(models, h=5e-3, eps=2e-6, astar=ASTAR)
    assert d["true"]["E_A"] > 0 and d["true"]["E_B"] > 0        # log-convex with no zero in the strip
    assert d["L"]["E_A"] < -0.5 and d["L"]["E_B"] < -0.2        # an off-line zero of L: both factor energies fail
    assert d["zeta"]["E_A"] < -0.5                              # E_A also sees zeros of zeta (it is |zeta_K|^-1)
    assert d["zeta"]["E_B"] > 0                                 # E_B does not see zeros of zeta
