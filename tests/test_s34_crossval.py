"""Fast checks of the Wave 2 exact route (towerCoeff_eq_alt) against the FFT route at small K."""
import mpmath as mp
import numpy as np
import pytest

from riemann_lab import hlr, s34_crossval as X, s34_decay as D
from riemann_lab.criteria import mobius_array


@pytest.mark.parametrize("label,alpha", [("chi4", 0.9), ("zeta", 0.8), ("chi13_1", 1.0)])
def test_exact_matches_fft_small_m(label, alpha):
    ms = [1, 2, 5, 10, 30, 60]
    gt = X.gt_table(label, 60, dps=30, N0=300, J=30)
    e = X.exact_coeffs(gt, alpha, ms, dps=30)
    c = D.tower(label, alpha, 61, 2 ** 16)
    for m in ms:
        ce = complex(e[m][0])
        assert abs(ce - c[m]) <= 1e-7 * abs(ce), (m, ce, c[m])


def test_gt1_direct_sum():
    """Gt(1) = C - sum_n coef(n) 2/(n^2+1), summed directly to n = 20000 (tail < 1e-8)."""
    gre, gim, P, _ = X.gt_table("chi4", 3, dps=30, N0=200, J=20)
    chi = D.character("chi4")
    mu = mobius_array(20000)
    v = [complex(z) for z in hlr.exact_values(chi)]
    s = sum(mu[n] * v[n % 4] / n * (-2.0 / (n * n + 1)) for n in range(1, 20001) if mu[n])
    direct = s + complex(hlr.inv_L1(chi))
    g1 = complex(gre[1] / 2 ** P, gim[1] / 2 ** P)
    assert abs(g1 - direct) < 1e-8


def test_tail_parameters_and_precision_agree():
    """Different (N0, J, dps) give the same Gt to far below the comparison tolerance."""
    a = X.gt_table("chi7_2", 200, dps=30, N0=300, J=30)
    b = X.gt_table("chi7_2", 200, dps=50, N0=500, J=36)
    ga = (np.array([int(x) for x in a[0]], dtype=object) << (b[2] - a[2])).astype(float) / 2.0 ** b[2]
    gb = np.array([int(x) for x in b[0]], dtype=object).astype(float) / 2.0 ** b[2]
    assert np.max(np.abs(ga - gb)) < 1e-14


def test_alpha_one_reduces_to_single_term():
    """At alpha = 1, bb(1, i) = 1 so every dd vanishes and c_m = pref (-1)^m Gt(m+1)."""
    gt = X.gt_table("chi3_1", 12, dps=30, N0=200, J=20)
    e = X.exact_coeffs(gt, 1.0, [4, 7], dps=30)
    gre, gim, P, _ = gt
    for m in (4, 7):
        with mp.workdps(30):
            pref = mp.sqrt(4 * mp.factorial(m) / mp.gamma(m + 2)) / 2
            g = mp.mpc(int(gre[m + 1]), int(gim[m + 1])) / mp.mpf(2) ** P
            assert abs(e[m][0] - pref * (-1) ** m * g) < mp.mpf(10) ** -25
