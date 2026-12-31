"""Numerical checks for the low-height Landau-Page type region (Step 5, classical side result).

See lean/RiemannLab/LandauPageExplicit.lean. With D_N = 400 (log(11 N + 1) + 10):
  (a) chi^2 != 1: no zero with |Im rho| < 1/2 and Re rho > 1 - 13 / (87 D_N);
  (b) chi real non-principal: at most one zero in the box 1 - 1/(4 D_N) <= Re, |Im| <= 1/(4 D_N),
      and it is real and simple;
  (c) chi real non-principal, 1/(4 D_N) <= |Im rho| < 1/2: Re rho <= 1 - 3/(68 D_N); combined, the
      zeros with |Im| < 1/2 and Re >= 1 - 1/(25 D_N) are real, simple, and at most one.
These tests check the constants used in the Lean proof and evaluate L(s, chi) for a few
characters on the stated regions. They illustrate; they do not prove anything.
"""

import math

import mpmath
import pytest


def dvpD(N):
    return 400 * (math.log(11 * N + 1) + 10)


def lpxM(N):
    D = dvpD(N)
    return math.log(11 * N + 1) + math.log(2) + 1 + math.log(1 + D)


def char_table(N, gen, image):
    """Character mod N (prime N with primitive root gen) sending gen to `image`."""
    table = [0j] * N
    x = 1
    for k in range(N - 1):
        table[x] = image**k
        x = x * gen % N
    return table


CHARS = {
    # non-real characters (chi^2 != 1)
    "mod5_order4": (5, char_table(5, 2, 1j), False),
    "mod7_order3": (7, char_table(7, 3, complex(mpmath.exp(2j * mpmath.pi / 3))), False),
    "mod7_order6": (7, char_table(7, 3, complex(mpmath.exp(2j * mpmath.pi / 6))), False),
    # real non-principal characters
    "mod4_real": (4, [0, 1, 0, -1], True),
    "mod5_real": (5, char_table(5, 2, -1), True),
    "mod7_real": (7, char_table(7, 3, -1), True),
}


@pytest.fixture(scope="module", autouse=True)
def _prec():
    old = mpmath.mp.dps
    mpmath.mp.dps = 20
    yield
    mpmath.mp.dps = old


@pytest.mark.parametrize("N", [1, 2, 3, 4, 5, 10, 100, 10**4, 10**8, 10**20])
def test_lpx_W(N):
    # 3 + 5 (128/7) (M_N + 1) <= (12/25) D_N, and log(1 + D_N) <= 10 + log(11N+1)/10
    D = dvpD(N)
    assert 3 + 5 * 128 / 7 * (lpxM(N) + 1) <= D * 12 / 25
    assert math.log(1 + D) <= 10 + math.log(11 * N + 1) / 10
    assert D >= 4000


def test_box_constants():
    # each box zero contributes >= (8/13) D; two would exceed (1 + 1/10) D
    for a_over_d in [1.0, 1.1, 1.25]:
        for b_over_d in [0.0, 0.1, 0.25]:
            val = a_over_d / (a_over_d**2 + b_over_d**2)
            assert val >= 8 / 13
    assert 2 * 8 / 13 > 1.1
    # 1 + (128/7)(M+1) <= D/10 for D >= 4000 follows from lpx_W
    for N in [1, 4, 10**6]:
        assert 1 + 128 / 7 * (lpxM(N) + 1) <= dvpD(N) / 10
    # the (a) arithmetic: 4/e <= (87/25)/d  =>  e >= 100 d / 87
    assert 3 + 12 / 25 == 87 / 25


def test_char_tables():
    for name, (N, chi, real) in CHARS.items():
        for m in range(N):
            for n in range(N):
                assert abs(chi[m * n % N] - chi[m] * chi[n]) < 1e-12, name
        is_real = all(abs(c.imag) < 1e-12 for c in chi)
        assert is_real == real, name


@pytest.mark.parametrize("name", sorted(CHARS))
def test_no_zero_low_region(name):
    # |L(s, chi)| is bounded below on the region 1 - c/D <= Re s <= 1, |Im s| < 1/2
    N, chi, real = CHARS[name]
    D = dvpD(N)
    c = 13 / 87 if not real else 1 / 4
    sigmas = [1 - c / D, 1 - c / (2 * D), 1.0]
    ts = [k / 10 for k in range(-4, 5)] if not real else [0.0, 1 / (8 * D), 1 / (4 * D)]
    for s0 in sigmas:
        for t in ts:
            v = mpmath.dirichlet(mpmath.mpc(s0, t), chi)
            assert abs(v) > 0.1, (name, s0, t, v)


@pytest.mark.parametrize("name", ["mod4_real", "mod5_real", "mod7_real"])
def test_real_char_positive_on_segment(name):
    # for these small moduli there is no real zero near 1: L(sigma, chi) > 0 on [1 - 1/(4D), 1]
    N, chi, _ = CHARS[name]
    D = dvpD(N)
    for k in range(6):
        sigma = 1 - k / (20 * D)
        v = mpmath.dirichlet(sigma, chi)
        assert abs(mpmath.im(v)) < 1e-12
        assert mpmath.re(v) > 0.3


def test_lean_file_registered():
    import pathlib

    root = pathlib.Path(__file__).resolve().parents[1] / "lean"
    src = (root / "RiemannLab" / "LandauPageExplicit.lean").read_text()
    for token in ("sorry", "admit", "native_decide"):
        assert token not in src
    assert "import RiemannLab.LandauPageExplicit" in (root / "RiemannLab.lean").read_text()
    audit = (root / "Audit.lean").read_text()
    for thm in (
        "LFunction_zeroFree_low_of_sq_ne_one",
        "LFunction_zeroFree_explicit_of_sq_ne_one",
        "LFunction_real_lowBox_card_le_one",
        "LFunction_real_lowBox_zero_real",
        "LFunction_real_lowBox_deriv_ne_zero",
        "LFunction_real_midHeight_zeroFree",
        "LFunction_real_lowHeight_zeroFree",
    ):
        assert f"#print axioms RiemannLab.{thm}" in audit


@pytest.mark.parametrize("N", [1, 2, 4, 5, 100, 10**6, 10**12, 10**30])
def test_lpx_W2(N):
    # 3 + 4 X + Y <= (4/5) D_N, X, Y the Landau constants at sigma = 1 + 1/(4 D_N)
    D = dvpD(N)
    L = math.log(11 * N + 1)
    l4 = math.log(1 + 4 * D)
    X = 128 / 7 * (L + math.log(2) + 1 + l4 + 1)
    Y = 128 / 7 * (L + 2 * l4 + 1)
    assert 3 + 4 * X + Y <= 4 * D / 5
    assert l4 <= math.log(4) + math.log(1 + D)


def test_mid_constants():
    # pole term d/(d^2 + 4 g^2) <= 1/(5 d) for |g| >= d; final 4/e <= (17/5)/d => e >= 20 d / 17
    for d in [1e-3, 1e-5]:
        for g in [d, 2 * d, 0.3]:
            assert d / (d * d + 4 * g * g) <= 1 / (5 * d) * (1 + 1e-12)
    assert 3 + 1 / 5 + 1 / 5 == pytest.approx(17 / 5)
    assert 20 / 17 - 1 == pytest.approx(3 / 17)
    # 3/(68 D) > 1/(25 D) and 1/(25 D) < 1/(4 D)
    assert 3 / 68 > 1 / 25 and 1 / 25 < 1 / 4


@pytest.mark.parametrize("name", ["mod4_real", "mod5_real", "mod7_real"])
def test_real_char_mid_height(name):
    # no zero with 1/(4D) <= |Im| < 1/2, Re >= 1 - 3/(68 D): |L| bounded below on a grid
    N, chi, _ = CHARS[name]
    D = dvpD(N)
    for s0 in [1 - 3 / (68 * D), 1.0]:
        for t in [1 / (4 * D), 0.01, 0.1, 0.25, 0.49]:
            for sgn in (1, -1):
                v = mpmath.dirichlet(mpmath.mpc(s0, sgn * t), chi)
                assert abs(v) > 0.1, (name, s0, t, v)
