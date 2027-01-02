"""Fast checks for the Step 5 mechanism census (strands c4 and c5).

Research evidence only: not progress on PickHypF, ZeroFreeRe or GRH. Numbers are
uncertified floats; every float comparison is tolerance-based."""
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "docs", "plans", "step5-mechanism-census"))

import c4_check  # noqa: E402
import c5_check  # noqa: E402


def test_c4_growth_transfer_ofe():
    c4_check.test_growth_transfer()


def test_c4_ofe_zero_counts():
    c4_check.test_zero_counts()


def test_c4_montgomery_vaughan_diagonal():
    c4_check.test_mean_square_diagonal()


def test_c5_polya_first_term_zeros_on_line_for_all_controls():
    out = c5_check.check_polya_first_term()
    assert set(out) == {"chi4", "DH", "OFE_p3"}
    assert all(v > 0 for v in out.values())


def test_c5_ofe_three_point_measure_vanishes_off_line():
    assert c5_check.check_ofe_three_point() < 1e-20


def test_c5_cos_sqrt_sections_have_nonreal_zeros():
    assert c5_check.check_sections() == list(range(3, 15))
