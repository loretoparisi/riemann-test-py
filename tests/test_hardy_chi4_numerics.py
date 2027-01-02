"""Numerical support for the Lean formalisation of Hardy's theorem for L(s, chi_-4)
(lean/RiemannLab/HardyChi4/).

Xi(s) = 2^s Gamma_R(s+1) L(s, chi_-4) (Lean: `chi4Xi`), psi(w) = sum_n (n+1/4) e^{-4 pi (n+1/4)^2 w}
(Lean: `chi4Psi`), G(z) = 4 e^{3iz/2} psi(e^{2iz}) (Lean: `hardyChi4G`). Checks, with mpmath:
1. Xi(1/2+it) is real and even in t (Lean: `conj_chi4Xi_half`, `chi4Xi_half_neg`), and Xi(1-s) = Xi(s);
2. the inversion identity (1/2pi) int Xi(1/2+it) e^{zt} dt = G(z) on the strip |Re z| < pi/4,
   on the imaginary axis and on the real axis (Lean: `hardyChi4Phi_zero_imag`, `hardyChi4Phi_eq_hardyChi4G`);
3. the decay |Xi(1/2+it)| <= C (1+|t|)^2 e^{-pi|t|/4} (Lean: `hardyChi4Decay`), with a safe C;
4. the cusp: psi(w+i) = e^{-i pi/4} psi(w) and G(phi) -> 0 as phi -> pi/4
   (Lean: `tendsto_iteratedDeriv_hardyChi4G_cusp`, m = 0);
5. the first zeros of L(1/2+it, chi_-4) are sign changes of Xi (t = 6.0209489..., 10.2437703...).
All values are floating-point evidence, not certified.
"""
import mpmath as mp
import pytest

mp.mp.dps = 25
CHI = [0, 1, 0, -1]


def xi(s):
    return 2 ** s * mp.pi ** (-(s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, CHI)


def xi_line(t):
    return xi(mp.mpf(1) / 2 + 1j * t)


def psi(w):
    q = mp.mpf(1) / 4
    return mp.nsum(lambda n: (n + q) * mp.exp(-4 * mp.pi * (n + q) ** 2 * w), [-mp.inf, mp.inf])


def g(z):
    return 4 * mp.exp(3j * z / 2) * psi(mp.exp(2j * z))


def moment0(z, cut=200):
    f = lambda t: xi_line(t) * mp.exp(z * t)
    return mp.quad(f, [-cut, -60, -20, 0, 20, 60, cut]) / (2 * mp.pi)


@pytest.mark.parametrize("t", [0.0, 3.0, 7.5, 21.0])
def test_real_even(t):
    a, b = xi_line(t), xi_line(-t)
    assert abs(a.imag) < 1e-20 * max(1, abs(a))
    assert abs(a - b) < 1e-20 * max(1, abs(a))


def test_functional_equation():
    s = mp.mpc("0.3", "4.1")
    assert abs(xi(1 - s) - xi(s)) < 1e-18 * abs(xi(s))


@pytest.mark.parametrize("u", [0.3, -0.7, 1.5])
def test_inversion_imag_axis(u):
    assert abs(moment0(1j * u) - g(1j * mp.mpf(u))) < 1e-12


@pytest.mark.parametrize("phi", [0.0, 0.3, -0.5])
def test_inversion_real(phi):
    assert abs(moment0(mp.mpf(phi)) - g(mp.mpf(phi))) < 1e-10


def test_decay():
    c = 10
    for t in [0, 1, 6.02, 14, 40, 90]:
        assert abs(xi_line(t)) <= c * (1 + abs(t)) ** 2 * mp.exp(-mp.pi / 4 * abs(t))


@pytest.mark.parametrize("w", [mp.mpc("0.2", "0.1"), mp.mpc("0.05", "-0.03"), mp.mpc("1.0", "0.5")])
def test_cusp_shift(w):
    assert abs(psi(w + 1j) - mp.exp(-1j * mp.pi / 4) * psi(w)) < 1e-18


def test_cusp_vanishing():
    vals = [abs(g(mp.pi / 4 - e)) for e in [mp.mpf("0.1"), mp.mpf("0.05"), mp.mpf("0.025")]]
    assert vals[0] > vals[1] > vals[2]
    assert vals[2] < 1e-4 and vals[2] < vals[0] * 1e-3


@pytest.mark.parametrize("t0", [6.020948904697596, 10.243770304166555])
def test_first_zeros_are_sign_changes(t0):
    assert xi_line(t0 - 0.01).real * xi_line(t0 + 0.01).real < 0
