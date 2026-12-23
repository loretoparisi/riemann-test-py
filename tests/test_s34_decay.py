"""Fast tests for the S3.4 harness riemann_lab.s34_decay (numerical evidence, not proof)."""
import json

import numpy as np
import pytest

from riemann_lab import combined as C, hecke, majorana_reg as R, s33_tower as S, s34_decay as D


def test_tower_matches_s33_at_small_K():
    c0, c1 = S.tower("chi4", 0.9, 2048, 2 ** 14), D.tower("chi4", 0.9, 2048, 2 ** 14)
    assert np.max(np.abs(c1 - c0)) / np.max(np.abs(c0)) < 1e-11


def test_holo_tails_are_accurate_near_r_minus_one():
    # at |w| N^2 ~ 60 the 40-digit tails of combined.Holo are off by O(1) for zeta; the 140-digit ones agree with N = 6000
    w = np.array([1j * 6.6e-6 + 6e-6])
    old, new, ref = C.Holo(None, 3000)(w)[0], D.holo(None, 3000)(w)[0], D.holo(None, 6000)(w)[0]
    assert abs(new - ref) < 1e-8 * abs(ref)
    assert abs(old - ref) > 1e3 * abs(new - ref)


def test_hardy_Z_matches_mpmath():
    chi = D.character("chi13_1")
    for t in (3.3, 61.7, 300.2):
        assert abs(D.hardy_Z(np.array([t]), chi)[0] - hecke.Z(t, chi)) < 1e-9


def test_zero_cache_counts():
    for lab in ("chi4", "chi13_1", "zeta"):
        d = json.loads((D.OUT / "cache" / f"zeros_{lab}.json").read_text())
        assert abs(d["count_pos"] - d["main_term"]) < 3 and abs(d["count_neg"] - d["main_term"]) < 3


def test_complex_character_uses_both_sides():
    pos, neg = D.zeros("chi7_2")
    assert abs(pos[0] - neg[0]) > 0.1                     # chi and chi-bar have different first ordinates
    nt, _ = D.residue_terms("chi7_2")
    assert len(nt) == len(pos) + len(neg)


def test_ripple_freqs_are_separated():
    for lab in ("chi4", "chi13_1", "zeta"):
        f = D.ripple_freqs(lab)
        assert min(f) >= 1.3 and np.min(np.diff(f)) >= 1.3


@pytest.mark.parametrize("lab", ["chi4", "chi13_1"])
def test_wave1_records(lab):
    for a in D.ALPHAS:
        d = json.loads((D.OUT / "wave1" / f"{lab}_a{a:.2f}.json").read_text())
        assert all(k in d for k in D.SCHEMA)
        assert abs(d["fits"]["expansion"]["ripple"] - (2 * a - 1.5)) < 5e-3
        assert 0.95 < d["A0_ratio"] < 1.05 and 0.45 < d["theta_hat"] < 0.55
        assert max(d["expansion_residual"].values()) < 1e-6
