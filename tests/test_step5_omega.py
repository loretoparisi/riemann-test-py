"""Numerical companion of the Step 5 Omega_+ theorem and of the truncated Pick positivity of the
chi_{-4} counterterm (target (3)).

Honesty label: numerics are evidence, NOT proof. Item 1 is finite-range evidence for
"psi(n) > n + C n^beta infinitely often for beta < 1/2" (and the split / non-split sums); the
proof is the Lean theorem (Landau's theorem with the zero 1/2 + 14.1347... i of zeta). Item 2
checks the truncated Pick inequality lambda_min(P_Y) >= -edge_bound on finite node sets with
double-precision quadrature (cross-checked with mpmath dps = 20) and a SAMPLED edge constant M;
the Lean theorem is the proof of the truncated inequality given the box certificate. The
planted control shows that the test can fail: an off-line zero at Re w = 0.9 makes P indefinite.

Measured on 2026-12-31 (N = 10^6, Y = 20), see the constants below.
"""

import math

import mpmath as mp
import numpy as np
import pytest
import sympy

from riemann_lab.step5_mellin import von_mangoldt_sieve
from riemann_lab.step5_omega import (
    ALPHA_STAR_PLANTED,
    C_CHI,
    DEFAULT_NODES,
    H_fp,
    L_chi4,
    L_chi4_fp,
    PickBuilder,
    argsup_ratio,
    blaschke_planted,
    counterterm_Y_mp,
    edge_M,
    edge_bound,
    edge_direct,
    eig_summary,
    first_witness,
    omega_sums,
    phi0,
    sup_ratio,
    witnesses,
    zeta_first_zero,
)

N = 10**6
BETA = 0.3
Y = 20.0
NAMES = ("psi", "split", "nonsplit")


@pytest.fixture(scope="module")
def sums():
    return omega_sums(N, von_mangoldt_sieve(N))


# 1. Omega_+ evidence (finite range, NOT proof).
#    sup_{n <= M} (S(n) - n)/n^0.3 for M = 10^3, 10^4, 10^5, 10^6 (measured 2026-12-31):
SUP_03 = {
    "psi": (1.6977, 2.9882, 6.4029, 8.7680),
    "split": (4.2178, 7.0338, 12.8162, 24.9486),
    "nonsplit": (3.8968, 6.5692, 11.4845, 20.3904),
}
# argmax for M = 10^6: psi 355111, split 617537, nonsplit 359327 (all in the top decade).
ARGSUP_1E6 = {"psi": 355111, "split": 617537, "nonsplit": 359327}
# smallest n with S(n) > n + C n^0.3 for C = 1, 2, 5:
FIRST_WITNESS = {"psi": (113, 1621, 24113), "split": (41, 113, 2861), "nonsplit": (23, 83, 1579)}


def _psi_direct(n):
    """Independent psi(n) and psi_chi(n) via sympy primes (prime powers p^k <= n)."""
    psi = psic = 0.0
    for p in sympy.primerange(2, n + 1):
        q = p
        chi = (0, 1, 0, -1)[p % 4]
        while q <= n:
            psi += math.log(p)
            psic += math.log(p) * chi ** round(math.log(q, p))
            q *= p
    return psi, psic


def test_sums_against_sympy(sums):
    for n in (1, 2, 23, 41, 83, 113, 1579, 1621, 2861):
        psi, psic = _psi_direct(n)
        assert abs(sums["psi"][n] - psi) < 1e-8
        assert abs(sums["split"][n] - (psi + psic)) < 1e-8
        assert abs(sums["nonsplit"][n] - (psi - psic)) < 1e-8
    for S in sums.values():  # PNT in progressions: S(N) ~ N
        assert abs(S[N] / N - 1) < 5e-3


@pytest.mark.parametrize("name", NAMES)
def test_sup_ratio_grows_beta03(sums, name):
    """beta = 0.3 < 1/2: the normalised sup keeps growing with N (Omega_+ evidence)."""
    S = sums[name]
    vals = [sup_ratio(M, BETA, name, S) for M in (10**3, 10**4, 10**5, 10**6)]
    for v, m in zip(vals, SUP_03[name]):
        assert abs(v - m) < 1e-3
    assert all(a < b for a, b in zip(vals, vals[1:]))
    assert vals[3] / vals[2] > 1.2  # psi 1.369, split 1.947, nonsplit 1.775
    # the sup up to 10^6 is attained in the top decade, not at small n
    assert argsup_ratio(N, BETA, S) == ARGSUP_1E6[name]
    assert argsup_ratio(N, BETA, S) > N // 10


@pytest.mark.parametrize("name", NAMES)
def test_witnesses(sums, name):
    """Explicit n <= 10^6 with S(n) > n + C n^0.3 for C = 1, 2, 5; smallest witnesses reported."""
    S = sums[name]
    for C, w0 in zip((1, 2, 5), FIRST_WITNESS[name]):
        w = first_witness(S, C, BETA)
        assert w == w0 and w <= N
        assert S[w] > w + C * w**BETA
        assert all(S[k] <= k + C * k**BETA for k in range(1, w))
        # witnesses keep appearing in the top decade (consistent with "infinitely many")
        ws = witnesses(S, C, BETA)
        assert np.any(ws > 9 * N // 10)
    # independent check of the smallest psi witness for C = 5 (sympy prime powers)
    if name == "psi":
        w = FIRST_WITNESS["psi"][2]
        psi, _ = _psi_direct(w)
        assert psi > w + 5 * w**BETA
        psi_prev, _ = _psi_direct(w - 1)
        assert psi_prev <= (w - 1) + 5 * (w - 1) ** BETA


def test_input_zeros():
    """zeta(1/2 + i gamma_1) = 0 with gamma_1 in (14.134, 14.135); L(1/2 + i gamma_1, chi_{-4})
    is not ~ 0 (|L| = 2.2285...), via Hurwitz zeta and mpmath.dirichlet."""
    with mp.workdps(20):
        g = zeta_first_zero()
        assert 14.134 < g < 14.135
        assert abs(g - mp.mpf("14.134725141734693790")) < 1e-15
        rho = mp.mpc(0.5, g)
        assert abs(mp.zeta(rho)) < 1e-15
        Lh = L_chi4(rho)
        Ld = mp.dirichlet(rho, [0, 1, 0, -1])
        assert abs(Lh - Ld) < 1e-15
        assert abs(Lh) > 0.1
        assert abs(abs(Lh) - mp.mpf("2.2285140348526")) < 1e-10
        # Hurwitz formula sanity: L(1) = pi/4, L(2) = Catalan
        assert abs(L_chi4(2) - mp.catalan) < 1e-18
    with mp.workdps(45):  # Hurwitz poles cancel at s = 1: extra digits needed
        assert abs(L_chi4(1 + mp.mpf(10) ** -20) - mp.pi / 4) < 1e-15
    assert abs(L_chi4_fp(complex(0.6, -30)) - complex(L_chi4(mp.mpc(0.6, -30)))) < 1e-13


# 2. Truncated Pick positivity (evidence; Lean proves the truncated inequality from the box
#    certificate). Nodes: 3/4 + e^{-4}, 3/4 + e^{-2.5}, 0.88, 0.93, 0.968, 0.99 (both sides of
#    alpha* = 0.95, closest midpoint 0.949). Measured 2026-12-31, Y = 20:
#      chi_{-4}: lambda_min = 2.1263e-10, lambda_max = 0.55004, ratio 3.87e-10,
#                M (sampled) = 2.3437, edge_bound = 6.65e-23, direct edge = 5.3e-28,
#                max |P - G| = 1.9e-15 (quadrature level), C_Y(0.88) = 0.0926407172118
#      planted : lambda_min = -0.18497, lambda_max = 0.48145 (two negative eigenvalues),
#                Gram G still PSD (lambda_min 4.49e-5), max |P - G| = 0.195 (residue).

EIG_CHI4 = (2.1263e-10, 0.55004)
EIG_PLANTED = (-0.18497, 0.48145)


@pytest.fixture(scope="module")
def pb_chi4():
    return PickBuilder(Y, planted=False)


@pytest.fixture(scope="module")
def pb_planted():
    return PickBuilder(Y, planted=True)


def test_definitions():
    assert C_CHI == pytest.approx(4 / math.pi)
    with mp.workdps(45):
        assert phi0(False) == pytest.approx(float(1 / L_chi4(1 + mp.mpf(10) ** -25)), rel=1e-14)
    assert phi0(True) == pytest.approx(C_CHI / blaschke_planted(1.0 + 0j).real, rel=1e-14)
    # B -> 1 at infinity, |B| = 1 on Re w = 1/2 (Blaschke-type), zero at w0
    assert abs(blaschke_planted(1e6j + 0.7) - 1) < 1e-5
    assert abs(abs(blaschke_planted(complex(0.5, 3.3))) - 1) < 1e-12
    assert abs(blaschke_planted(complex(0.9, 5.0))) < 1e-14
    assert ALPHA_STAR_PLANTED == pytest.approx(0.95)
    # H is regular at s = 0 (removable): bounded as s -> 0
    for planted in (False, True):
        vals = [abs(H_fp(complex(e, 0.0), planted)) for e in (1e-3, 1e-5, 1e-7)]
        assert max(vals) < 10 and abs(vals[1] - vals[2]) < 1e-3


def test_counterterm_mp_crosscheck(pb_chi4):
    """Double-precision graded Gauss-Legendre vs mpmath (dps = 20, tanh-sinh over unit pieces)."""
    v_fp = pb_chi4.C(0.88)
    v_mp = counterterm_Y_mp(0.88, Y, dps=20)
    assert abs(v_fp - float(v_mp)) < 1e-14
    assert abs(v_mp - mp.mpf("0.0926407172118541")) < 1e-15


def test_pick_chi4_positive(pb_chi4):
    nodes = DEFAULT_NODES
    assert np.all((nodes > 0.75) & (nodes < 1))
    assert nodes.min() < 0.77 and nodes.max() > 0.98
    assert np.any(nodes < ALPHA_STAR_PLANTED) and np.any(nodes > ALPHA_STAR_PLANTED)
    P = pb_chi4.pick(nodes)
    G = pb_chi4.gram(nodes)
    lo, hi = eig_summary(P)
    M = edge_M(nodes, Y)
    eb = edge_bound(nodes, Y, M)
    assert 2.0 < M < 2.7  # sampled max |1/L| on the edges (evidence)
    assert 1e-23 < eb < 1e-22
    assert edge_direct(nodes, Y) < eb  # the heuristic Gamma(sigma)^2 e^{-pi Y} form dominates
    # truncated Pick inequality and its margin
    assert lo >= -eb
    assert lo > 0
    assert lo == pytest.approx(EIG_CHI4[0], rel=1e-3)
    assert hi == pytest.approx(EIG_CHI4[1], rel=1e-4)
    # contour-shift identity P = G + O(edges): here only quadrature error remains
    dPG = np.max(np.abs(P - G))
    assert dPG < 1e-13
    # the margin is far above the quadrature error (Weyl: |delta lambda| <= n max|delta P|)
    assert lo > 100 * len(nodes) * max(dPG, 1e-14)
    # the Gram matrix is PSD by construction (sanity)
    assert eig_summary(G)[0] > 0


def test_planted_pick_indefinite(pb_planted):
    """Planted zero of 1/phi at w0 = 0.9 + 5i (alpha* = 0.95): truncated P becomes indefinite,
    by far more than the edge bound, while the Gram matrix G stays PSD (P - G = residue)."""
    nodes = DEFAULT_NODES
    P = pb_planted.pick(nodes)
    G = pb_planted.gram(nodes)
    ev = np.linalg.eigvalsh(P)
    lo, hi = ev[0], ev[-1]
    eb = edge_bound(nodes, Y, edge_M(nodes, Y, planted=True))
    assert lo < -0.1 and np.sum(ev < 0) == 2
    assert lo == pytest.approx(EIG_PLANTED[0], rel=1e-3)
    assert hi == pytest.approx(EIG_PLANTED[1], rel=1e-3)
    assert -lo > 1e15 * eb
    assert eig_summary(G)[0] > 0
    assert np.max(np.abs(P - G)) > 0.1
    # nodes all on one side of alpha*: no residue crossing, P = G and P stays PSD
    left = np.array([0.80, 0.85, 0.88, 0.91])
    Pl = pb_planted.pick(left)
    assert np.max(np.abs(Pl - pb_planted.gram(left))) < 1e-12
    assert eig_summary(Pl)[0] > 0


def test_planted_counterterm_blowup(pb_planted, pb_chi4):
    """C_Y(0.95 +- eps) grows like 1/eps for the planted phi; stays bounded for chi_{-4}.
    Measured: planted C_Y(0.95 - eps) = 0.07406, 0.09288, 0.13146 for eps = 0.01, 0.005, 0.0025."""
    a = ALPHA_STAR_PLANTED
    for sgn in (-1, 1):
        c = [pb_planted.C(a + sgn * e) for e in (0.01, 0.005, 0.0025)]
        assert c[0] < c[1] < c[2]
        assert (c[2] - c[1]) / (c[1] - c[0]) == pytest.approx(2.0, rel=0.1)
    assert pb_planted.C(a - 0.0025) == pytest.approx(0.131462, rel=1e-4)
    u = [pb_chi4.C(a + e) for e in (-0.0025, 0.0025)]
    assert all(0.07 < v < 0.09 for v in u)
