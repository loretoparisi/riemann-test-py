"""Candidate S1 (Maass-Selberg positivity for PSL2(Z[i])): numbers reported in docs/plans/step5-spectral/maass_selberg.md."""
import warnings

import numpy as np
import pytest

from riemann_lab.step5_spectral_maass_selberg import (MODELS, RHO0, RHO_OUT, chi4_zeros, dh_zero, grid_min, line_min,
                                                      ms, phi, phi_K_direct, winding, winding_zero_sum)

warnings.filterwarnings("ignore", category=RuntimeWarning)
SIG = np.r_[np.linspace(0.05, 0.95, 10), np.linspace(1.05, 1.95, 10)]


@pytest.mark.parametrize("s", [1.3 + 5j, 0.7 + 12j, 1 + 3j])
def test_normalisation_matches_egm(s):
    assert abs(complex(phi("zetaK", np.array([s]))[0]) - complex(phi_K_direct(s))) < 1e-10


@pytest.mark.parametrize("m", MODELS)
def test_unitary_and_functional_equation(m):
    assert abs(abs(phi(m, np.array([1 + 7.3j]))[0]) - 1) < 1e-10
    s = np.array([1.37 + 4.2j])
    assert abs(phi(m, s)[0] * phi(m, 2 - s)[0] - 1) < 1e-10


@pytest.mark.parametrize("m", MODELS)
def test_ms_positive_everywhere_blind(m):
    t = np.linspace(0.5, 120 if m == "DH" else 40, 600)
    g = grid_min(m, SIG, t)
    ln = line_min(m, t)
    assert g[0] > 0.05 and ln[0] > 0.05


def test_planted_pole_and_zero_positive():
    v = ms("planted", np.array([RHO0 + 0.01, RHO0 - 0.01, 1 + RHO0 + 0.01, 2 - np.conj(RHO0) + 0.01]))
    assert v[0] > 1e4 and v[1] > 1e4 and v[2] > 0.5 and v[3] > 2


def test_planted_winding_bump_exact():
    d = winding("planted", np.array([8.0]))[0] - winding("zetaK", np.array([8.0]))[0]
    assert abs(winding_zero_sum([RHO0, 1 - np.conj(RHO0)], [8.0])[0] - 12.5) < 1e-12
    assert abs(d - 12.5) < 0.05


def test_dh_offline_zero_invisible():
    r, res = dh_zero(0.808517 + 85.699348j)
    assert abs(r - (0.8085171824566374 + 85.6993484853776j)) < 1e-9 and res < 1e-20
    v = ms("DH", np.array([r + 0.01, r - 0.01, 1 + r + 0.001]))
    assert np.all(v > 0.5)


def test_zero_beyond_re1_violates():
    assert line_min("planted_out", np.linspace(7, 9, 401))[0] < -17
    assert ms("planted_out", np.array([RHO_OUT + 0.01]), 1.0)[0] < -1000


def test_chi4_first_zeros():
    z = chi4_zeros(2)
    assert abs(z[0] - 6.020948904697597) < 1e-8 and abs(z[1] - 10.243770304166555) < 1e-8
