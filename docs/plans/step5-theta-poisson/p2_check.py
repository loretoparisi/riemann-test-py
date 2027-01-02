"""Strand P2 checks: Polya kernel, Turan / higher Turan / Jensen / Laguerre for chi_-4, O-FE, DH.
Uncertified mpmath floats. Deterministic, runs in well under 30 s. Usable as a script or with pytest."""
import functools
import mpmath as mp
import flint

mp.mp.dps = 30
M = 14
KAP = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)   # Davenport-Heilbronn kappa
A5 = {0: 0, 1: 1, 2: KAP, 3: -KAP, 4: -1}                     # a(n) = Re chi(n) + kappa Im chi(n), chi(2) = i mod 5


def theta_m4(t):  # sum_{n>=1} n chi_-4(n) exp(-pi n^2 t/4) = eta(it)^3
    return mp.fsum((-1) ** k * (2 * k + 1) * mp.exp(-mp.pi * (2 * k + 1) ** 2 * t / 4) for k in range(int(12 / mp.sqrt(t)) + 8))


def theta_dh(t):
    return mp.fsum(n * A5[n % 5] * mp.exp(-mp.pi * n * n * t / 5) for n in range(1, int(14 / mp.sqrt(t)) + 8))


def phi(th, u):  # Phi(u) = 2 e^{3u/2} theta(e^{2u}); even by theta(1/t) = t^{3/2} theta(t)
    return 2 * mp.exp(1.5 * u) * th(mp.exp(2 * u))


def lam_m4(s):
    return (4 / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1])


@functools.lru_cache(None)
def moments(which):  # b_m = int_R u^{2m} Phi(u) du, Xi(z) = sum (-1)^m b_m z^{2m}/(2m)!
    th = theta_m4 if which == "m4" else theta_dh
    return tuple(2 * mp.quad(lambda u: u ** (2 * m) * phi(th, u), [0, 0.5, 1, 1.5, 2, 3, 4]) for m in range(M))


def ofe_moments(p, beta):  # Phi_G(u) = Phi(u-l) + Phi(u+l) + 2 cosh(delta l) Phi(u), l = log p
    b = moments("m4"); l = mp.log(p); dl = (mp.mpf(beta) - mp.mpf(1) / 2) * l
    return [2 * mp.cosh(dl) * b[m] + 2 * mp.fsum(mp.binomial(2 * m, 2 * j) * l ** (2 * m - 2 * j) * b[j] for j in range(m + 1)) for m in range(M)]


def turan_ratios(b):  # b_m^2 / ((2m-1)/(2m+1) b_{m-1} b_{m+1}); >= 1 is the Polya/CNV Turan inequality
    return [b[m] ** 2 / (b[m - 1] * b[m + 1]) / (mp.mpf(2 * m - 1) / (2 * m + 1)) for m in range(1, len(b) - 1)]


def gammas(b):  # F(x) = Xi(sqrt(-x)) = sum gamma_m x^m / m!
    return [b[m] * mp.factorial(m) / mp.factorial(2 * m) for m in range(len(b))]


def jensen_hyperbolic(b, d, n):  # exact integer image of the mpf coefficients, real roots counted by Arb
    c = [mp.mpf(mp.binomial(d, j) * gammas(b)[n + j]).man_exp for j in range(d + 1)]
    e0 = min(e for _, e in c)
    P = flint.fmpz_poly([int(m) << (e - e0) for m, e in c])
    return sum(mu for r, mu in P.complex_roots() if flint.acb(r).imag.contains(0)) == d


def test_theta_identities():
    t = mp.mpf("1.3")
    for th in (theta_m4, theta_dh):
        assert abs(th(1 / t) - t ** 1.5 * th(t)) < mp.mpf(10) ** -25
    eta3 = mp.exp(-mp.pi * t / 4) * mp.nprod(lambda n: (1 - mp.exp(-2 * mp.pi * t * n)) ** 3, [1, mp.inf])
    assert abs(theta_m4(t) - eta3) < mp.mpf(10) ** -25


def test_normalisation():  # Lambda(s) = int_0^inf theta(t) t^{(s+1)/2} dt/t (no factor 1/2)
    b = moments("m4")
    assert abs(b[0] - lam_m4(mp.mpf(0.5))) < mp.mpf(10) ** -20
    z = mp.mpf(2)
    xi = mp.fsum((-1) ** m * b[m] * z ** (2 * m) / mp.factorial(2 * m) for m in range(M))
    assert abs(xi - lam_m4(0.5 + 2j).real) < mp.mpf(10) ** -8


def test_kernels_positive():
    for k in range(0, 60):
        u = mp.mpf(k) / 20
        assert phi(theta_m4, u) > 0 and phi(theta_dh, u) > 0


def test_turan_holds_chi_dh_ofe5():
    for b in (moments("m4"), moments("dh"), ofe_moments(5, "0.8")):
        assert min(turan_ratios(b)) > 1


def test_turan_fails_ofe_low_zero():  # p = 1009: off-line zeros at z = pi/log p + 0.45 i ~ 0.455 + 0.45 i
    assert turan_ratios(ofe_moments(1009, "0.95"))[0] < 1


def test_jensen():
    assert all(jensen_hyperbolic(moments("m4"), d, 0) for d in (2, 6, 12))
    assert jensen_hyperbolic(moments("dh"), 12, 0)
    g = ofe_moments(5, "0.8")
    assert jensen_hyperbolic(g, 11, 0) and not jensen_hyperbolic(g, 12, 0) and jensen_hyperbolic(g, 12, 1)


def test_laguerre_fails_near_ofe_zero():
    l = mp.log(5); dl = mp.mpf("0.3") * l
    xi = lambda z: ((2 * mp.cos(z * l) + 2 * mp.cosh(dl)) * lam_m4(0.5 + 1j * z)).real
    z = mp.mpf("1.952")
    assert mp.diff(xi, z, 1) ** 2 - xi(z) * mp.diff(xi, z, 2) < 0


if __name__ == "__main__":
    for name, b in [("chi_-4", moments("m4")), ("DH", moments("dh")), ("O-FE p=5 b0=0.8", ofe_moments(5, "0.8"))]:
        print(name, "b_0..4 =", [mp.nstr(x, 10) for x in b[:5]])
        print("   Turan ratios m=1..6:", [mp.nstr(x, 6) for x in turan_ratios(b)[:6]])
    for f in [v for k, v in dict(globals()).items() if k.startswith("test_")]:
        f(); print("ok", f.__name__)
