"""Companion of lean/RiemannLab/Chi4RealPos.lean. Fast numerical checks: L(sigma, chi_{-4}) > 0 for real sigma in (0, 3]."""
import mpmath as mp
import pytest

CHI = [0, 1, 0, -1]
mp.mp.dps = 30


def L(s):
    return mp.dirichlet(s, CHI)


def L_hurwitz(s):
    return mp.mpf(4) ** (-s) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))


SIGMAS = [mp.mpf(k) / 20 for k in range(1, 21)] + [mp.mpf(1) + mp.mpf(k) / 10 for k in range(1, 21)]


@pytest.mark.parametrize("s", SIGMAS[::2], ids=lambda s: mp.nstr(s, 3))
def test_positive(s):
    v = L(s)
    assert v > mp.mpf("0.5")  # in fact 1/2 < L(sigma) < 1 on (0, infinity)
    assert v < 1


def test_monotone_on_grid():
    vals = [L(s) for s in SIGMAS]
    assert all(a < b for a, b in zip(vals, vals[1:]))


def test_hurwitz_cross_check():
    for s in [mp.mpf("0.05"), mp.mpf("0.5"), mp.mpf("0.95"), mp.mpf("2.5")]:
        assert abs(L(s) - L_hurwitz(s)) < mp.mpf("1e-20")


def test_limit_at_zero():
    assert abs(L(mp.mpf(0)) - mp.mpf(1) / 2) < mp.mpf("1e-25")
    for e in ["1e-4", "1e-8"]:
        s = mp.mpf(e)
        assert L(s) > mp.mpf(1) / 2
        assert abs(L(s) - mp.mpf(1) / 2) < s  # L'(0) ~ 0.3916 < 1
    lp0 = mp.log(mp.gamma(mp.mpf(1) / 4) ** 2 / (2 * mp.pi * mp.sqrt(2)))
    assert abs(mp.diff(L, 0) - lp0) < mp.mpf("1e-10")


def test_special_values():
    assert abs(L(1) - mp.pi / 4) < mp.mpf("1e-25")
    assert abs(L(2) - mp.catalan) < mp.mpf("1e-25")


def test_alternating_partial_sums_bracket():
    # Leibniz bracket at sigma = 1/2: S_{2N} < L < S_{2N+1}
    s = mp.mpf("0.5")
    def S(n):
        return mp.fsum((-1) ** k / mp.mpf(2 * k + 1) ** s for k in range(n))
    for n in [100, 400]:
        assert S(2 * n) < L(s) < S(2 * n + 1)
