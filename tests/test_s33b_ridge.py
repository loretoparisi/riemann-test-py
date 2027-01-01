"""Fast tests for S3.3b Stream B steps 3-4 (riemann_lab.s33b_ridge): ridge path, Gram solvers, log-barrier h(u)."""
import math

import numpy as np
import pytest

from riemann_lab import nyman_beurling as nb, s33b_ridge as R


@pytest.fixture(scope="module")
def nb50():
    return R.nb_gram(50), R.nb_rhs(50)


def test_gram_matches_mpmath_and_distance(nb50):
    G, b = nb50
    assert abs(R.Ridge(G[:25, :25], b[:25]).d2() - 0.015520009300714859) < 1e-11
    assert abs(R.Ridge(G, b).d2() - nb.distances(50, 40)[-1]) < 1e-11


def test_ridge_theorem(nb50):
    G, b = nb50
    Rd = R.Ridge(G, b)
    lams = np.geomspace(1e-1, 1e-12, 60)
    assert all(Rd.dJ_diff(l2, l1) > 0 for l1, l2 in zip(lams[:-1], lams[1:]))       # J strictly increasing
    assert all(Rd.dR_diff(l2, l1) > 0 for l1, l2 in zip(lams[:-1], lams[1:]))       # R strictly increasing
    for l in (1e-2, 1e-5):
        h = l * 1e-3
        assert abs(Rd.dJ_diff(l - h, l + h) / (2 * h) / Rd.w2(l) - 1) < 1e-6           # J' = ||w||^2
        assert abs(Rd.dR_diff(l - h, l + h) / (2 * h) / Rd.dR(l) - 1) < 1e-6            # R' = 2 lam w^T A^-1 w
        w = np.linalg.solve(G + l * np.eye(50), b)
        assert abs(w @ w / Rd.w2(l) - 1) < 1e-9
        assert abs(Rd.J(l) - (1 - 2 * b @ w + w @ G @ w + l * w @ w)) < 1e-12
    assert 0 <= Rd.J(1e-10) - Rd.d2() <= 1e-10 * Rd.gap_bound() * (1 + 1e-6)          # lam -> 0 limit d_N^2
    Jn, _ = R.J_all_n(G, b, 1e-6)
    assert np.all(np.diff(Jn) <= 0)                                                    # monotone in N


def test_solvers_plan_numbers(nb50, monkeypatch):
    G, b = nb50
    A = G[:25, :25] + 1e-4 * np.eye(25)
    rhs = b[:25]
    anderson_final = {}
    anderson, done = R.anderson, R._done

    def recording_anderson(*args, **kwargs):
        last = {}

        def recording_done(w, ws, nws):
            last["w"], last["ws"] = w.copy(), ws.copy()
            return done(w, ws, nws)

        with monkeypatch.context() as m:
            m.setattr(R, "_done", recording_done)
            k = anderson(*args, **kwargs)
        anderson_final["JacAnd6" if kwargs.get("P") is not None else "And6"] = last
        return k

    with monkeypatch.context() as m:
        m.setattr(R, "anderson", recording_anderson)
        r = R.bench(G[:25, :25], b[:25], 1e-4, gd_cap=25000)
    assert abs(r["kappa"] / 2.23e3 - 1) < 2e-3
    assert r["Cheb"][0] == 442                                    # plan: 442
    # The Jacobi+Anderson(6) iteration count (plan: about 108; 109 in results/s33b_ridge_report.txt) is a
    # performance measurement, not a mathematical invariant. Anderson acceleration solves a least-squares
    # problem with numpy.linalg.lstsq at every step, and the history can be nearly rank-deficient, so the
    # count changes with the numpy/LAPACK version and the CPU (125 with numpy 2.4.6 locally, 145 on GitHub).
    # Test what the solver must guarantee: both Anderson variants converge to the solution of A w = b, and
    # Jacobi preconditioning with Anderson acceleration still needs far fewer steps than plain gradient descent.
    for name in ("And6", "JacAnd6"):
        assert r[name][0] is not None, name
        w, ws = anderson_final[name]["w"], anderson_final[name]["ws"]
        assert np.linalg.norm(w - ws) / np.linalg.norm(ws) < R.TOL, name
        assert np.linalg.norm(A @ w - rhs) <= 1e-7 * np.linalg.norm(rhs), name
    assert r["JacAnd6"][0] < r["Cheb"][0] < r["GD"][0]
    assert r["CG"][0] <= 40 and r["PCG"][0] <= 35                 # CG beats Anderson(6) ~3x
    assert r["GD"][0] is not None and r["GD"][0] > 3000           # GD converges, but needs > 3000 iterations
    assert r["GD"][0] <= r["GD"][1]                               # within the contraction-factor bound


def test_contraction_factor(nb50):
    G, _ = nb50
    A = G + 1e-4 * np.eye(50)
    s = 1 / np.sqrt(np.diag(A))
    As = A * s[:, None] * s[None, :]
    ev = np.linalg.eigvalsh(As)
    k = ev[-1] / ev[0]
    rho = np.linalg.norm(np.eye(50) - 2 / (ev[0] + ev[-1]) * As, 2)
    assert abs(rho - (k - 1) / (k + 1)) < 1e-12 and rho < 1


def test_splittings_indefinite(nb50):
    G, _ = nb50
    sc = R.splitting_check(G[:25, :25] + 1e-4 * np.eye(25))
    assert abs(sc["lmin_offdiag"] + 0.7995) < 1e-3 and abs(sc["lmin_offtri"] + 0.8949) < 1e-3
    assert abs(sc["trace_offdiag"]) < 1e-14 and sc["s_max"] > 0


def test_log_barrier_h():
    M, B = R.chi4_model()
    assert abs(B / 4.1332e-5 - 1) < 1e-4
    u = 13.0
    assert abs(math.exp(-u) * R.h_of_u(M, u) / B - 1) < 2e-2                          # eps C -> B
    _, h1, h2 = R.h_derivs(M, 2.9)
    assert 0.65 < abs(h2) / h1 < 0.72                                                  # plan's "< 0.64" is exceeded
    _, h1, h2 = R.h_derivs(M, 10.0)
    assert h1 > 0 and 0.9999 < h2 / h1 < 1.0                                           # L1 -> 1 from below
