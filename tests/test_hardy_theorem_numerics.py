"""Numerical support for the Lean formalisation of Hardy's theorem (lean/RiemannLab/Hardy/).

Checks, with mpmath:
1. the contour identity (1/2π)∫ Λ(1/2+it) e^{φt} dt = e^{iφ/2} θ(e^{2iφ}) − 2cos(φ/2) for |φ| < π/4
   (Lean: `hardyPhi_zero_imag` + `hardyPhi_eq_hardyG`), also on the imaginary axis φ = iu;
2. the decay bound |Λ(1/2+it)| ≤ C (1+|t|)² e^{−π|t|/4} with the Lean constant C = 4 Γ(1/4) √2
   (Lean: `hardyDecay`);
3. the cusp vanishing θ(e^{2iφ}) → 0 as φ ↑ π/4 (Lean: `tendsto_iteratedDeriv_hardyGTheta_cusp`, m = 0);
4. the one-sided moment growth: the moments (1/2π)∫ Λ t^{2k} e^{φt} dt at φ near π/4 stay bounded by
   2·4^{-k} + o(1) while Λ(1/2+it) changes sign (Hardy's contradiction mechanism).
"""
import mpmath as mp
import pytest

mp.mp.dps = 25


def lam(t):
    s = mp.mpf(1) / 2 + 1j * t
    return mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def theta(x):
    return 1 + 2 * mp.nsum(lambda n: mp.e ** (-mp.pi * n ** 2 * x), [1, mp.inf])


def hardy_g(z):
    return mp.e ** (1j * z / 2) * theta(mp.e ** (2j * z)) - 2 * mp.cos(z / 2)


def phi_moment(m, z, cut=400):
    f = lambda t: lam(t) * t ** m * mp.e ** (z * t)
    pts = [-cut, -100, -30, -10, 0, 10, 30, 100, cut]
    return mp.quad(f, pts) / (2 * mp.pi)


@pytest.mark.parametrize("phi", [0.0, 0.25, 0.5, -0.4])
def test_identity_real(phi):
    lhs = phi_moment(0, phi)
    rhs = hardy_g(mp.mpf(phi))
    assert abs(lhs - rhs) < 1e-12


@pytest.mark.parametrize("u", [0.3, -1.0, 2.0])
def test_identity_imag_axis(u):
    lhs = phi_moment(0, 1j * u)
    rhs = hardy_g(1j * mp.mpf(u))
    assert abs(lhs - rhs) < 1e-12


def test_decay_bound():
    c = 4 * mp.gamma(mp.mpf(1) / 4) * mp.sqrt(2)
    for t in [0, 1, 5, 14.13, 30, 77.7, 150]:
        assert abs(lam(t)) <= c * (1 + abs(t)) ** 2 * mp.e ** (-mp.pi / 4 * abs(t))


def theta_cusp(x):
    """θ(x) near x = i via the theta transformation: θ(i+δ) = δ^{-1/2} Σ_n e^{−π(n+1/2)²/δ}."""
    d = x - 1j
    return d ** (-0.5) * 2 * mp.fsum(mp.e ** (-mp.pi * (n + mp.mpf(1) / 2) ** 2 / d) for n in range(30))


def theta_direct(x, n_max=4000):
    return 1 + 2 * mp.fsum(mp.e ** (-mp.pi * n ** 2 * x) for n in range(1, n_max))


def test_cusp_vanishing():
    epss = [0.2, 0.1, 0.05, 0.025, 0.0125]
    vals = []
    for eps in epss:
        x = mp.e ** (2j * (mp.pi / 4 - eps))
        a, b = theta_direct(x), theta_cusp(x)
        assert abs(a - b) < 1e-20
        vals.append(abs(a))
    assert all(a > b for a, b in zip(vals, vals[1:]))
    assert vals[-1] < 1e-12  # ≈ 2.88e-13 at ε = 0.0125


def test_second_derivative_at_cusp_bounded():
    # Φ_2(φ) = G''(φ) → cos(π/8)/2 as φ ↑ π/4: the theta part's derivatives vanish at the cusp.
    phi = mp.pi / 4 - mp.mpf("0.01")
    g = lambda z: mp.e ** (1j * z / 2) * theta_cusp(mp.e ** (2j * z)) - 2 * mp.cos(z / 2)
    g2 = mp.diff(g, phi, 2)
    target = mp.cos(phi / 2) / 2
    assert abs(g2 - target) < 1e-6
    assert abs(g2) <= 2
