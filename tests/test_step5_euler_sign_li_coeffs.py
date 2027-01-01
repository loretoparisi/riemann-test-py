"""Fast checks for riemann_lab.step5_euler_sign_li_coeffs (numbers quoted in docs/plans/step5-euler-sign/li_coeffs.md)."""
import math

import mpmath as mp
import numpy as np
import pytest

pytest.importorskip("flint")

from riemann_lab import step5_euler_sign_li_coeffs as M


def test_chi4_li_small_n_certified_positive():
    lam = M.li_total("chi4", 60)
    assert all(v.lower() > 0 for v in lam)
    assert all(float(v.rad()) < 1e-8 for v in lam)
    assert abs(float(lam[0].mid()) - 0.0777839900) < 1e-9
    assert abs(float(lam[59].mid()) - 98.05509925) < 1e-6


def test_split_and_prime_part_has_no_sign():
    tot, gam, cond, fin = M.split(60)
    with mp.workdps(30):
        L = lambda s: mp.dirichlet(s, [0, 1, 0, -1])
        lp = float(mp.diff(L, 1) / L(1))
    assert abs(fin[0] - lp) < 1e-10                       # lambda_1^fin = L'/L(1, chi_{-4}) = 0.2456
    neg = [n + 1 for n in range(60) if fin[n] < 0]
    assert neg == list(range(4, 13)) + list(range(27, 45))  # prime-power part changes sign
    assert gam[0] < 0 and gam[1] < 0 and np.all(gam[2:] > 0)
    # truncated prime sum (conditionally convergent) agrees at n = 1
    assert abs(M.li_fin_prime_sum(1, 10 ** 5) - fin[0]) < 0.01


def test_zero_side_cross_check():
    g = M.chi4_zeros(40.0)
    assert abs(g[0] - 6.0209489) < 1e-6
    tot, *_ = M.split(5)
    for n in (1, 2, 5):
        assert abs(M.li_from_zeros(n, g, 40.0) - tot[n - 1]) < 2e-3 * max(1, n)


def test_planted_first_negative():
    lam = np.array([float(v.mid()) for v in M.li_total("chi4", 800)])
    assert lam.min() > 0
    nn = np.arange(10, 801)
    assert np.max(np.abs(lam[9:] - M.asymptotic(nn)) / (np.sqrt(nn) * np.log(nn))) < 0.08
    assert M.first_negative(0.8, 5, lam) == 568
    assert M.first_negative(0.6, 8, lam) is None
    # beyond the certified range: GRH main term (error O(sqrt(n) log n), << planted amplitude there)
    assert M.first_negative_asym(0.8, 8, 1000, 20000) == 1712       # = value from the Arb array to n = 3000
    assert M.first_negative_asym(0.6, 8, 1000, 20000) == 6040
    assert M.first_negative_asym(0.8, 20, 1000, 50000) == 13823
    assert M.first_negative_asym(0.6, 20, 1000, 100000) == 46754
    assert abs(M.growth_rate(0.8, 8) - 0.0046628) < 1e-6


def test_dh_control_blind():
    d = M.li_total("dh", 200)
    assert all(v.lower() > 0 for v in d)
    assert abs(float(d[0].mid()) - 0.0976361468) < 1e-8
    r = M.growth_rate(0.808517182456637, 85.699348485377592)
    assert abs(r - 4.2005e-5) < 1e-8
    n = np.arange(1000, 400001)
    bad = np.nonzero(M.asymptotic(n, 5) + M.planted_term(n, 0.808517182456637, 85.699348485377592) < 0)[0]
    assert n[bad[0]] == 328997
