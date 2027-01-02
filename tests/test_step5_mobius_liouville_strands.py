"""Fast checks for the Step 5 Moebius / Liouville scout, strands M1, M3, M4.

Numbers are uncertified floats; all comparisons are tolerance-based."""
import math
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-mobius-liouville"))

import m1_check  # noqa: E402
import m3_check  # noqa: E402
import m4_check  # noqa: E402


def test_m1_elementary_bound_and_limit():
    o = m1_check.check(10 ** 5)  # asserts |S(x)| <= (4/pi)(3/2 + 1/(2x)) on [1, 1e5]
    # S(x) = sum_{n<=x} mu chi(n)/n tends to 1/L(1, chi_-4) = 4/pi
    assert abs(o["S(N)"] - 4 / math.pi) < 1e-2
    # the naive bound |S(x)| <= 1 fails for chi_-4: S(3) = 1 + 1/3
    assert o["max|S|"] > 1.3
    assert 0.3 < o["max|M|/sqrt(x)"] < 1.5


def test_m3_planted_control_bounded_and_pretentious():
    o = m3_check.run(N=10 ** 4, b=0.8)
    assert o["maxabs_f"] <= 1          # coefficients of 1/F are bounded by 1
    assert o["flips"] > 0
    assert o["D2"] < 2.0               # finite pretentious distance to chi_-4
    # at x = 1e4, M_f / x^b is of order 1 (pole at b), M_f / x is small
    x, mf_b, _, mf_x, _ = o["rows"][-1]
    assert x == 10 ** 4
    assert 0.1 < abs(mf_b) < 2.0
    assert abs(mf_x) < 0.2


def test_m4_liouville_main_term_and_partial_sums():
    m4_check.test_m4_fast()
