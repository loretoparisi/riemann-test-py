"""Step 5 local-(S5) scout: fast numerical regression checks (uncertified floats, evidence only).

These checks support the NEGATIVE scout in docs/plans/step5-local-s5/. They are not certified
computations and prove nothing about GRH or PickHypF.
"""
import importlib.util
import math
from pathlib import Path

import mpmath as mp

_DIR = Path(__file__).resolve().parents[1] / "docs/plans/step5-local-s5"


def _load(name):
    spec = importlib.util.spec_from_file_location(name, _DIR / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


l1 = _load("l1_check")
l3 = _load("l3_check")
l4 = _load("l4_check")


def test_l1_one_bad_prime_excess_matches_pole_ratio():
    # Turán-type excess of the single bad prime of O-FE, relative to the zeta majorant,
    # is ((sigma-1)/(sigma-beta0))^(nu+1) up to lower-order terms (l1 §2).
    sigma, nu = mp.mpf("1.1"), 5
    Z = l1.z_nu(sigma, nu)
    lp = mp.log(l1.P)
    E = mp.mpf(0)
    for m in range(1, 400):
        term = (abs(l1.lam_G_pm(m)) - lp) * (m * lp) ** nu * mp.mpf(l1.P) ** (-m * sigma)
        if term > 0:
            E += term
    ref = ((sigma - 1) / (sigma - l1.BETA0)) ** (nu + 1)
    assert abs(E / Z[nu] / ref - 1) < 1e-2


def test_l1_jensen_mean_of_local_factor():
    # Jensen: the mean of log|P(p^-s)| over one period is sum max(0, log|root| - sigma log p).
    sigma = mp.mpf("0.7")
    per = 2 * mp.pi / mp.log(l1.P)
    f = lambda t: mp.log(abs((1 - l1.ALPHA * mp.mpf(l1.P) ** (-(sigma + 1j * t))) *
                             (1 - l1.BETA * mp.mpf(l1.P) ** (-(sigma + 1j * t)))))
    mean = mp.quad(f, [0, per / 2, per]) / per
    assert abs(mean - (l1.BETA0 - sigma) * mp.log(l1.P)) < 1e-8


def test_l3_ofe_planted_zero_and_dvp_failure():
    s0 = l3.b0 + 1j * l3.t0
    X = mp.mpf(l3.p) ** (-s0)
    assert abs((1 - l3.alpha * X) * (1 - l3.beta * X)) < 1e-25
    # per-prime-power dVP bracket is negative for O-FE at the powers of p (unitary would give >= 0)
    for m in (1, 2, 3):
        c = l3.c_ofe(m)
        w = 3 + 4 * mp.re(c * mp.expj(-m * l3.t0 * mp.log(l3.p))) + mp.cos(2 * m * l3.t0 * mp.log(l3.p))
        assert w < 0
    # ... but near sigma = 1 the total dVP combination stays large and positive (class (a) survives)
    assert l3.total_dvp(mp.mpf("1.01"), l3.t0, True) > 200
    assert l3.total_dvp(mp.mpf("1.01"), l3.t0, False) > 200


def test_l4_local_explicit_formula_identity():
    zs, rhs = l4.section_a()
    assert abs(zs - rhs) < 1e-10


def test_l4_unitary_worst_case_weil_threshold():
    # Adversarial unitary signs at each prime power (A1): positive below a* ~ 0.4645, negative above.
    assert l4.section_b(0.45)["A1"] > 0
    assert l4.section_b(0.50)["A1"] < 0
    # Without the p = 2 freedom (A3): positive at 0.55 (above log3/2), negative at 0.60.
    assert l4.section_b(0.55)["A3"] > 0
    assert l4.section_b(0.60)["A3"] < 0


def test_l4_large_support_worst_case_grows():
    arch, worst, true = l4.section_c(3.0)
    assert arch - worst < -100 and 0 < true < 1
    assert worst > math.exp(3.0)
