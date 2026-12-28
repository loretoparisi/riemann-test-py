"""Track 3 `kernel2`: second positive kernel candidates (numerical evidence, not proof).

Fast checks on the cached driver output (results/track3/kernel2*.json, produced by
`python -m riemann_lab.t3_kernel2 [small|extra]`) plus a few cheap recomputations."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from riemann_lab import t3_kernel2 as K, t3_pick as P

R = Path(__file__).resolve().parents[1] / "results" / "track3"
BIG = json.loads((R / "kernel2.json").read_text())
SMALL = json.loads((R / "kernel2_small.json").read_text())
EXTRA_P = R / "kernel2_extra.json"
REAL = ("chi4+planted(0.8,0)", "chi4+planted(0.6,0)")
PAIR = ("chi4+planted(0.7,6)", "chi4+planted(0.55,10)")
NULL = ("chi4", "chi4+planted(0.5,8)")          # true data and the on-line control


def neg(rep):
    return rep["verdict"].startswith("negative beyond error")


def psd(rep):
    return rep["verdict"] == "PSD within error"


# ------------------------------------------------------------------ cached: model sanity
def test_cached_f_and_residues_consistent():
    assert BIG["f_check"]["max_abs_diff"] < 1e-12            # inverse Mellin f = Moebius f (chi4)
    for name in REAL + PAIR:
        r = BIG["models"][name]
        assert r["f_err"] < 1e-11 and r["g_check_max_rel"] < 1e-10
        for side in ("left", "right"):                         # C ~ sum |r|^2 / (2|alpha - alpha*|)
            assert abs(r["singular_check"][side] - 1) < 5e-3


# ------------------------------------------------------------------ cached: K1 (truncated norm), K3 (cluster, Gram)
def test_cached_K1_K3_blind():
    for name, r in BIG["models"].items():
        assert not any(neg(v) for v in r["K1"].values()), name          # never negative beyond error
        assert not any(neg(v) for v in r["K3a"].values()), name
        assert r["K3b_lmin"] > 1e-8, name
        assert all(psd(v) for v in SMALL[name]["K1_straddle4"].values()), name
        assert all(psd(v) for v in SMALL[name]["K3a_3"].values()), name


# ------------------------------------------------------------------ cached: K2 = C - N_T
def test_cached_K2():
    for name in NULL:
        assert all(psd(v) for v in BIG["models"][name]["K2"].values()), name
    for name in REAL + PAIR:
        r = BIG["models"][name]["K2"]
        assert all(neg(r[f"straddle_T{T:g}"]) for T in (10, 100, 1000)), name
        assert all(psd(r[f"right_T{T:g}"]) for T in (10, 100, 1000)), name   # alpha > alpha*: blind by theory
    for name in REAL:                                                       # one-sided (left) nodes kill real plants
        assert neg(BIG["models"][name]["K2"]["left_T1000"])
    for name in PAIR:                                                       # ... but not the pairs at T <= 1000
        assert all(psd(BIG["models"][name]["K2"][f"left_T{T:g}"]) for T in (10, 100, 1000))


# ------------------------------------------------------------------ cached: K5
def test_cached_K5():
    for name in NULL:
        assert min(SMALL[name]["K5a_4"].values()) > 1e-8
    for name in REAL:
        assert max(SMALL[name]["K5a_4"].values()) < -1e-4
        assert BIG["models"][name]["K5a"]["sigma>1"] < -1e-3
    for name in PAIR:                                       # Loewner on real nodes sigma > 1/2 + 0.05: blind to pairs
        assert min(SMALL[name]["K5a_4"].values()) > 1e-8
    assert min(BIG["models"]["chi4"]["K5b"].values()) > 0.1
    assert min(BIG["models"]["chi4+planted(0.5,8)"]["K5b"].values()) < -1   # on-line control fails too: not specific


# ------------------------------------------------------------------ cached: remote cross-check (run_extra)
@pytest.mark.skipif(not EXTRA_P.exists(), reason="run `python -m riemann_lab.t3_kernel2 extra` first")
def test_cached_extra():
    E = json.loads(EXTRA_P.read_text())["models"]
    W = "1e+09-1e+12"
    # K2 to T = 1e12 on true data: PSD within error for chi4 up to 1e9, never negative beyond error
    for T in ("T1000", "T1e+06", "T1e+09"):
        assert psd(E["chi4"]["K2_bigT"]["straddle"][T])
    for name in ("chi4", "zeta"):
        assert not any(neg(v) for v in E[name]["K2_bigT"]["straddle"].values()), name
        assert E[name]["K3_negcount_straddle"]["n_neg"] == 0
        assert abs(E[name]["K1_onesided"]["windows"][W]["sup_abs/A"] - 1) < 0.05     # |f| x^(1/4) -> A
    assert E["zeta"]["K1_onesided"]["windows"]["1-1000"]["sup_neg/A"] > 1e3           # but K >> A for small x
    # K2 one-sided (left) nodes
    for name in ("chi4+planted(0.8,0)", "chi4+planted(0.6,0)", "zeta+planted(0.8,0)", "zeta+planted(0.7,6)"):
        assert neg(E[name]["K2_bigT"]["left"]["T1000"]), name
    L = E["chi4+planted(0.7,6)"]["K2_bigT"]["left"]
    assert psd(L["T1e+06"]) and neg(L["T1e+09"])
    assert all(psd(v) for v in E["chi4+planted(0.55,10)"]["K2_bigT"]["left"].values())   # not detected to 1e12
    # K1 one-sided bound: real plant flagged iff the residue sign makes f -> -infinity (D -> -D flips it)
    for name in ("chi4+planted(0.8,0)", "chi4+planted(0.6,0)", "zeta+planted(0.8,0)"):
        k = E[name]["K1_onesided"]
        (sg,) = k["planted_real_residue_signs"]
        a, b = k["windows"][W]["sup_neg/A"], k["windows"][W]["sup_neg_minus_D/A"]
        assert (a > 100 and b < 0) if sg > 0 else (a < 0 and b > 100), name
    for name in ("chi4+planted(0.7,6)", "zeta+planted(0.7,6)"):
        assert E[name]["K1_onesided"]["windows"][W]["sup_neg/A"] > 10, name
    assert E["chi4+planted(0.55,10)"]["K1_onesided"]["windows"][W]["sup_neg/A"] > 1.2
    # remote K3: #negative eigenvalues != #crossed lines (beta0 = 0.6 crosses one line, 3 negative eigenvalues)
    assert E["chi4+planted(0.6,0)"]["K3_negcount_straddle"]["n_neg"] == 3


# ------------------------------------------------------------------ cheap recomputations
def test_recompute_f_inverse_mellin_vs_mobius_zeta():
    from riemann_lab import s34_constants as S
    x = np.array([0.5, 3.0, 20.0])
    a = K.f_values(P.Model("zeta"), x)
    b = S.f_values("zeta", x, Nmob=50000)
    assert np.max(np.abs(a - b)) < 1e-12


def test_recompute_K2_one_node_real_plant():
    """1 x 1 K2 (Delta_T >= 0, the `grh_iff_counterterm` form): true chi4 Delta_T(0.752) > 0 for T = 1e3;
    for the beta0 = 0.8 plant, Delta_T(0.752) < 0 already at T = 100 (cached T_sign = 9.3)."""
    a = 0.752
    for name, sign in (("chi4", 1), ("chi4+planted(0.8,0)", -1)):
        m = K.models()[name]
        tr = K.Trunc(m, Ts=(100.0, 1000.0))
        C = P.counterterm(m, a)
        d = C - tr.N(a, 1000.0 if sign > 0 else 100.0)
        assert sign * d > 1e-6 * C, (name, d, C)


def test_recompute_K1_onesided_sign_convention():
    m = P.Model("chi4", [(0.8, 0.0)])
    r = K.k1_onesided(m, xmax=1e8, n=400)
    assert r["planted_real_residue_signs"] == [1.0]
    assert r["sup_neg"] > 100 * r["A"] and r["sup_neg_for_minus_D"] < 0


# ------------------------------------------------------------------ K5a pair plant in high precision
def _k5a_F(planted, x):
    """F(z) = xi'/xi(1/2 + z, chi4) at real z, exact L' (Hurwitz zeta derivative), plus the planted 1/(s - rho)."""
    import mpmath as mp
    s = mp.mpf(1) / 2 + x
    q1, q3 = mp.mpf(1) / 4, mp.mpf(3) / 4
    LpL = -mp.log(4) + (mp.zeta(s, q1, 1) - mp.zeta(s, q3, 1)) / (mp.zeta(s, q1) - mp.zeta(s, q3))
    F = mp.log(4 / mp.pi) / 2 + mp.digamma((s + 1) / 2) / 2 + LpL
    for b, g in planted:
        for rho in {mp.mpc(b, g), mp.mpc(b, -g), mp.mpc(1 - b, g), mp.mpc(1 - b, -g)}:
            F += mp.re(1 / (s - rho))
    return F


def _k5a_lmin(planted, n, dps):
    import mpmath as mp
    with mp.workdps(dps):
        xs = [mp.mpf(repr(float(v))) for v in np.linspace(0.55, 3.0, n)]   # the K5a real node set of t3_kernel2
        Fv = [_k5a_F(planted, x) for x in xs]
        L = mp.matrix(n, n)
        for j in range(n):
            for k in range(n):
                L[j, k] = (Fv[j] + Fv[k]) / (xs[j] + xs[k])
        d = [1 / mp.sqrt(L[j, j]) for j in range(n)]
        for j in range(n):
            for k in range(n):
                L[j, k] *= d[j] * d[k]
        return min(mp.eigsy(L, eigvals_only=True))


def test_k5a_pair_plant_07_6_negative_at_8_nodes_mpmath():
    """K5a Loewner matrix, 8 real nodes (results/track3/kernel2.md): chi4 + (0.7,6) has lambda_min = -6.697e-13,
    the same at dps 40 and 60, so it is not round-off; the unplanted chi4 and chi4 + (0.55,10) are PSD
    (+1.1e-19, +1.2e-19)."""
    l70 = [_k5a_lmin([(0.7, 6.0)], 8, dps) for dps in (40, 60)]
    assert all(-7.0e-13 < v < -6.4e-13 for v in l70)
    assert abs(l70[0] - l70[1]) < 1e-25
    assert 5e-20 < _k5a_lmin([], 8, 40) < 5e-19
    assert 5e-20 < _k5a_lmin([(0.55, 10.0)], 8, 40) < 5e-19
