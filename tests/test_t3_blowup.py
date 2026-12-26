"""Numerical support for the Lean lemma `countertermE_blowup` (lean/RiemannLab/CountertermBlowup.lean).

Planted zero pair rho = beta0 +- i gamma (rational factor, `riemann_lab.t3_blowup.PlantedZero`):
C(alpha) |alpha - alpha0| -> K = |Gamma(s0)|^2/(8|D'(rho)|^2) + (same for conj rho), s0 = (1 - alpha0) - i gamma/2.
"""
import math

import mpmath as mp
import pytest

from riemann_lab import t3_blowup as B

PLANTS = [("chi4", 0.8, 5.0), ("chi3_1", 0.7, 2.0), ("zeta", 0.7, 2.0)]
# smallest k at which the one-sided ratio C|d|/K is within 6% of 1 (K is tiny for chi4, gamma = 5: ~e^(-pi gamma/2))
K_GOOD = {"chi4": 6, "chi3_1": 4, "zeta": 4}


@pytest.fixture(scope="module", params=PLANTS, ids=lambda p: p[0])
def plant(request):
    lab, b, g = request.param
    m = B.plant(lab, b, g)
    return m, m.constants(), B.blowup_table(m)


def test_plant_model(plant):
    m, _, _ = plant
    rho = mp.mpc(m.beta0, m.gamma)
    with mp.workdps(30):
        assert abs(m.D_mp(rho)) < 1e-25 and abs(m.D_mp(mp.conj(rho))) < 1e-25
        # analytic D'(rho) = L(rho) R'(rho) against numerical differentiation
        assert abs(m.Dprime(rho) - complex(mp.diff(m.D_mp, rho))) < 1e-10 * abs(m.Dprime(rho))
        # the planted factor does not move anything else: R(w) -> 1, R(1 - w) = R(w), real on the real axis
        w = mp.mpc(0.3, 1.7)
        assert abs(m.factor_mp(w) - m.factor_mp(1 - w)) < 1e-25
        assert abs(mp.im(m.factor_mp(mp.mpf(0.37)))) < 1e-25
        assert abs(m.factor_mp(mp.mpc(0.6, 1e8)) - 1) < 1e-6
    # double-precision factor matches the mpmath one
    import numpy as np
    assert abs(m.factor(np.array([0.3 + 1.7j]))[0] - complex(m.factor_mp(mp.mpc(0.3, 1.7)))) < 1e-13
    assert m.alpha_star == pytest.approx((1 + m.beta0) / 2)
    assert 0.75 < m.alpha_star < 1


def test_constant_formula(plant):
    m, cs, _ = plant
    # real character: the conjugate peak has the same constant, total K = 2 K_rho
    assert cs["K_conj"] == pytest.approx(cs["K_rho"], rel=1e-12)
    s0 = complex(1 - m.alpha_star, -m.gamma / 2)
    Kr = abs(complex(mp.gamma(s0))) ** 2 / (8 * abs(m.Dprime(complex(m.beta0, m.gamma))) ** 2)
    assert cs["K_rho"] == pytest.approx(Kr, rel=1e-12)


def test_discretisations_agree(plant):
    _, _, rows = plant
    assert max(r["disc_err"] for r in rows) < 1e-12


def test_monotone_blowup(plant):
    """C increases as alpha -> alpha0 from either side (k = 2..6), and C |delta| stays bounded below by ~K."""
    _, cs, rows = plant
    for side in (+1, -1):
        cs_side = [r["C"] for r in sorted((r for r in rows if r["side"] == side), key=lambda r: r["k"])]
        assert all(a < b for a, b in zip(cs_side, cs_side[1:]))
        for r in rows:
            assert r["Cd"] >= 0.999 * cs["K"]         # the Lean lower bound C >= c/|delta| with c ~ K


def test_ratio_converges(plant):
    """C |delta| / K -> 1: the error decreases with k and is < 6% from K_GOOD on, < 0.1% at k = 6 for chi3/zeta."""
    m, cs, rows = plant
    for side in (+1, -1):
        ratio = {r["k"]: r["ratio"] for r in rows if r["side"] == side}
        errs = [abs(ratio[k] - 1) for k in sorted(ratio)]
        assert all(a > b for a, b in zip(errs, errs[1:]))
        for k in sorted(ratio):
            if k >= K_GOOD[m.label]:
                assert abs(ratio[k] - 1) < 0.06
        assert abs(ratio[6] - 1) < (0.02 if m.label == "chi4" else 1e-3)
        # O(delta) correction: (C - K/|delta|) converges (bounded regular part)
        reg = [r["C"] - cs["K"] / r["delta"] for r in rows if r["side"] == side and r["k"] >= 4]
        assert max(reg) - min(reg) < 1e-3 * max(abs(x) for x in reg) + 1e-12


def test_richardson_constant(plant):
    m, cs, _ = plant
    assert B.sym_richardson(m, 2e-3) / cs["K"] == pytest.approx(1, abs=1e-3)
    assert B.sym_richardson(m, 2e-4) / cs["K"] == pytest.approx(1, abs=1e-5)


@pytest.mark.parametrize("lab,b,g,k", [("chi4", 0.8, 5.0, 2), ("chi3_1", 0.7, 2.0, 4)])
def test_independent_quadrature(lab, b, g, k):
    """scipy.integrate.quad (adaptive) against the graded Gauss-Legendre counterterm."""
    m = B.plant(lab, b, g)
    a = m.alpha_star - 10.0 ** (-k)
    assert B.scipy_C(m, a) == pytest.approx(B.C(m, a), rel=1e-9)


def test_mpmath_spot_value():
    """Recorded mpmath value (counterterm_mp, dps 16, ~30 s; `python -m riemann_lab.t3_blowup mp`)."""
    m = B.plant("chi3_1", 0.7, 2.0)
    assert B.C(m, m.alpha_star + 1e-2) == pytest.approx(0.376641899019709, rel=1e-13)
    assert math.isfinite(B.C(m, 0.8))
