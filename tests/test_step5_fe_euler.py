"""Step 5 FE/Euler scout: fast numerical checks (uncertified floats, evidence only)."""

# --- F4: explicit formula window (docs/plans/step5-fe-euler/f4-explicit-formula-window.md) ---
import importlib.util as _ilu_f4
import math as _math_f4
from pathlib import Path as _Path_f4

_spec_f4 = _ilu_f4.spec_from_file_location(
    "f4_check", _Path_f4(__file__).resolve().parents[1] / "docs/plans/step5-fe-euler/f4_check.py")
f4 = _ilu_f4.module_from_spec(_spec_f4)
_spec_f4.loader.exec_module(f4)


def test_f4_zeros_and_explicit_formula():
    zs = f4.zeros_chi4(19.0, step=0.1)
    assert len(zs) == 5 and abs(zs[0] - 6.0209489) < 1e-6
    W, Z = f4.check_explicit_formula(0.5, zs)
    assert abs(W - Z) < 1e-8 and Z > 0


def test_f4_small_support_positivity():
    a0 = 0.224140
    assert abs(f4.c_elem(a0)) < 1e-4 and f4.c_elem(0.2) > 0 > f4.c_elem(0.3)
    # Regression checks only: lambda_min is a Rayleigh-Ritz upper bound on the infimum of the Weil form
    # (discretised g), not a certified lower bound.
    assert f4.lambda_min(0.3466, N=60) > 0.4          # support of g*g~ below log 2: FE-only form
    assert f4.lambda_min(0.5, N=60) > 0.1


def test_f4_mean_square_control():
    ms = f4.mean_square([10 ** 4, 10 ** 5])
    b0 = 0.75
    for X, mc, mf in zip([10 ** 4, 10 ** 5], ms["chi"], ms["O8p"]):
        pred = X ** (2 * b0 - 1) * (2 ** (2 * b0 - 1) - 1) / ((2 * b0 - 1) * b0 ** 2)
        assert mc < 0.5 and 0.9 < mf / pred < 1.1
    assert abs(_math_f4.log(2) * f4.grh_diag_constant() - 0.107832) < 1e-5


# --- F1: O-FE control (docs/plans/step5-fe-euler/f1-selberg-class-converse.md §2) ---
import mpmath as _mp_f1


def _ofe_completed(s, p, b0):
    """Completed O-FE function (4p^2/pi)^{s/2} Gamma((s+1)/2) L(s,chi_-4) (1+p^{b0-s})(1+p^{1-b0-s})."""
    L = _mp_f1.dirichlet(s, [0, 1, 0, -1])
    P = (1 + _mp_f1.power(p, b0 - s)) * (1 + _mp_f1.power(p, 1 - b0 - s))
    return _mp_f1.power(4 * p * p / _mp_f1.pi, s / 2) * _mp_f1.gamma((s + 1) / 2) * L * P


def test_f1_ofe_functional_equation_and_planted_zeros():
    _mp_f1.mp.dps = 30
    p, b0 = 3, _mp_f1.mpf("0.8")
    for s in (_mp_f1.mpc("0.3", "2.7"), _mp_f1.mpc("0.9", "-11.2"), _mp_f1.mpc("1.7", "0.4")):
        lhs, rhs = _ofe_completed(s, p, b0), _ofe_completed(1 - s, p, b0)
        assert abs(lhs / rhs - 1) < _mp_f1.mpf("1e-25")      # exact FE, root number +1
    # planted zeros on Re s = b0 (and their reflections on Re s = 1 - b0); consistency checks of the
    # closed form rho = b0 + i*pi*(2k+1)/log p, which holds by construction
    for k in range(3):
        rho = b0 + 1j * _mp_f1.pi * (2 * k + 1) / _mp_f1.log(p)
        assert abs(_ofe_completed(rho, p, b0)) < _mp_f1.mpf("1e-20")
        assert abs(_ofe_completed(1 - rho, p, b0)) < _mp_f1.mpf("1e-20")
    # real-axis positivity of G itself on (-1, 2) (trivial zeros of L(s,chi_-4) at -1, -3, ...)
    # and of the completed function
    for x in (-0.95, -0.5, -0.1, 0.0, 0.05, 0.3, 0.5, 0.8, 1.2, 1.9):
        x = _mp_f1.mpf(x)
        G = _mp_f1.dirichlet(x, [0, 1, 0, -1]) * (1 + _mp_f1.power(p, b0 - x)) * (1 + _mp_f1.power(p, 1 - b0 - x))
        assert G > 0 and _ofe_completed(x, p, b0) > 0
    _mp_f1.mp.dps = 15


def _chi4(n):
    return (0, 1, 0, -1)[n % 4]


def test_f1_ofe_ramanujan_holds_selberg_fails():
    # O-FE coefficients g = chi_-4 * c, c(1) = 1, c(p) = p^b0 + p^(1-b0), c(p^2) = p: (S4) holds, (S5) fails.
    p, b0, N = 3, 0.8, 2000
    c = {1: 1.0, p: p ** b0 + p ** (1 - b0), p * p: float(p)}
    g = [0.0] * (N + 1)
    for n in range(1, N + 1):
        g[n] = sum(cd * _chi4(n // d) for d, cd in c.items() if n % d == 0)
    # multiplicative: g(mn) = g(m) g(n) for coprime m, n
    for m in range(1, 60):
        for n in range(1, 60):
            if _math_f4.gcd(m, n) == 1 and m * n <= N:
                assert abs(g[m * n] - g[m] * g[n]) < 1e-9
    # periodic mod 4p^2 = 36, hence bounded: Ramanujan (S4) holds
    for n in range(1, N + 1 - 36):
        assert abs(g[n + 36] - g[n]) < 1e-9
    assert max(abs(x) for x in g[1:]) < 1 + c[p] + p
    assert abs(g[3] - 2.654) < 1e-3 and abs(g[9] - 0.346) < 1e-3 and abs(g[27] + 0.346) < 1e-3
    # log-coefficients at p: log(1 + p^b0 X) + log(1 + p^(1-b0) X) - log(1 - chi(p) X), X = p^-s
    for m in range(1, 25):
        b = (-1) ** (m + 1) * (p ** (b0 * m) + p ** ((1 - b0) * m)) / m + _chi4(p) ** m / m
        assert abs(abs(b) * m / p ** (b0 * m) - 1) < 2 * p ** (-0.6 * m) + 0.6 ** m   # |b(p^m)| ~ p^(b0 m)/m
    # so b(n) << n^theta fails for every theta < b0 (in particular theta < 1/2): (S5) fails at p
    bm = lambda m: abs((-1) ** (m + 1) * (p ** (b0 * m) + p ** ((1 - b0) * m)) / m + _chi4(p) ** m / m)
    for m in (20, 40, 60):
        assert abs(_math_f4.log(bm(m) * m) / (m * _math_f4.log(p)) - b0) < 1e-3
    assert bm(60) / p ** (0.7 * 60) > 10 and bm(60) / p ** (0.5 * 60) > 1e6
