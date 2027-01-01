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
    # planted zeros on Re s = b0 (and their reflections on Re s = 1 - b0)
    for k in range(3):
        rho = b0 + 1j * _mp_f1.pi * (2 * k + 1) / _mp_f1.log(p)
        assert abs(_ofe_completed(rho, p, b0)) < _mp_f1.mpf("1e-20")
        assert abs(_ofe_completed(1 - rho, p, b0)) < _mp_f1.mpf("1e-20")
    # real-axis positivity on (0, 2): no real zero
    for x in (0.05, 0.3, 0.5, 0.8, 1.2, 1.9):
        assert _ofe_completed(_mp_f1.mpf(x), p, b0) > 0
    _mp_f1.mp.dps = 15
