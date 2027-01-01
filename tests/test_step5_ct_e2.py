"""Fast checks for E2 (Euler-product approximants of the counterterm), numerical evidence only."""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-counterterm"))
import e2_euler_product as E  # noqa: E402
from riemann_lab import t3_pick as T  # noqa: E402


def test_closed_form_matches_line_quadrature():
    for a in (0.76, 0.9):
        assert abs(E.exact_CP(a, 10) - E.CP_single(a, 10)) < 1e-12


def test_laplace_representation():
    # C_P(alpha) = int_0^inf |f_P(x)|^2 x^{1-2 alpha} dx, f_P = sum (mu chi)(n)/n (e^{-x/n^2} - e^{-x})
    ns, an = [1.0, 3.0, 5.0, 7.0, 15.0, 21.0, 35.0, 105.0], [1, 1, -1, 1, -1, 1, -1, -1]
    f = lambda x: sum(a / n * (math.exp(-x / n ** 2) - math.exp(-x)) for a, n in zip(an, ns))
    a = 0.85
    v = sum(quad(lambda x: f(x) ** 2 * x ** (1 - 2 * a), lo, hi, limit=200)[0]
            for lo, hi in ((0, 1), (1, 1e2), (1e2, 1e4), (1e4, 1e6)))
    assert abs(v - E.exact_CP(a, 10)) < 1e-7 * v


def test_CP_midpoint_log_convex():
    # exact closed form, P = 30: every pair in a grid spanning (3/4, 1), including pairs straddling any alpha
    g = np.linspace(0.7505, 0.999, 11)
    C = {x: E.exact_CP(x, 30) for x in g}
    for i in range(len(g)):
        for j in range(i + 1, len(g)):
            m = (g[i] + g[j]) / 2
            assert E.exact_CP(m, 30) ** 2 <= C[g[i]] * C[g[j]] * (1 + 1e-12)


def test_sharp_bias_and_prime_power_fix():
    C76 = T.counterterm(T.Model("chi4"), 0.76)
    assert E.CP_single(0.76, 10000) > 1.5 * C76            # sharp Euler product overshoots near Re w = 1/2
    assert abs(E.ppow_single(0.76, 10000) / C76 - 1) < 0.03  # prime-power (Conrad-corrected) truncation does not
    C95 = T.counterterm(T.Model("chi4"), 0.95)
    assert abs(E.CP_single(0.95, 10000) / C95 - 1) < 0.03


def test_planted_geometric_truncation():
    D = E.FakeFactor(0.8)
    # right of alpha* = 0.9 the truncated fake local factor converges to C_D ...
    assert abs(T.counterterm(E.GeomTrunc(0.8, 128), 0.95) / T.counterterm(D, 0.95) - 1) < 1e-5
    # ... left of alpha* it diverges at the predicted rate 2 (beta0 - sigma) log 2, although C_D(0.85) is finite
    c1, c2 = (T.counterterm(E.GeomTrunc(0.8, K), 0.85) for K in (32, 64))
    assert abs(math.log(c2 / c1) / 32 - 2 * (0.8 - 0.7) * math.log(2)) < 2e-3
    assert c2 > 1e3 * T.counterterm(D, 0.85)
    # every approximant is log-convex across alpha*, the limit object C_D is not
    a, b = 0.8699, 0.9299
    assert T.pair_defect(lambda x: T.counterterm(E.GeomTrunc(0.8, 64), x), a, b) > 0
    assert T.pair_defect(lambda x: T.counterterm(D, x), a, b) < 0
