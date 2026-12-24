"""Tests for the untrusted M1 certificate generator (riemann_lab.lean_cert), in floating point.

The Lean kernel is the only judge of the certificate; these tests check that the generator's exact
integer transcription of the Lean evaluators agrees with mpmath, that the cover trees tile the
strips, and that the committed Lean certificate files are the generator's current output."""
import mpmath as mp
import pytest

from riemann_lab import lean_cert as C

D = C.D
ZCFG = dict(m=12, k=8, K=6)
CCFG = dict(m=12, k=8, K=6, mphi=10)


@pytest.fixture(scope="module")
def zcert():
    return C.zeta_cert(C.ZETA_CFG["N"], 12, 8)


@pytest.fixture(scope="module")
def ccert():
    N = C.CHI4_CFG["N"]
    return (C.hz_cert(N, 1, 12, 8), C.hz_cert(N, 3, 12, 8))


def test_log_balls_contain_log():
    mp.mp.prec = 120
    for num, den in [(2, 1), (3, 1), (5, 4), (15, 4), (1, 4)]:
        L = C.log_ball(num, den, 12, 8)
        assert C.log_ok(12, 8, num, den, L)
        err = abs(mp.log(mp.mpf(num) / den) - mp.mpf(L[0][0]) / D)
        assert err <= mp.mpf(L[1]) / D


def test_bexp_contains_exp():
    mp.mp.prec = 120
    for z in [0.3 - 2j, -1.5 + 14j, 2.4 + 0.1j]:
        c = (int(z.real * D), int(z.imag * D))
        B = C.bexp(12, 8, C.bpt(c))
        assert B[2]
        assert abs(mp.exp(C.gval(c)) - C.gval(B[0])) <= mp.mpf(B[1]) / D


@pytest.mark.parametrize("s", [0.5 + 14j, 0.3 + 3j, 1 + 0.01j, 0.0 + 0.0j, 0.99 + 0j, 0.5 + 7j, 0 + 13.9j])
def test_zeta_tm_matches_mpmath(zcert, s):
    mp.mp.prec = 80
    v, e, ok = C.zeta_tm_value(ZCFG, zcert, s)
    c = complex(round(s.real * D) / D, round(s.imag * D) / D)
    exact = (mp.mpc(c) - 1) * mp.zeta(c) if c != 1 else mp.mpf(1)
    assert ok
    assert abs(v - exact) <= e * 1.001 + mp.mpf(10) ** -15
    assert e < 1  # with N = 3 the EM remainder bound reaches ~0.5 at t = 14 (|(s-1)ζ| ≈ 1.5 there)


@pytest.mark.parametrize("s", [0.5 + 6j, 0.5 + 6.020948904697597j, 1 + 0.001j, 0.2 + 0.3j, 0j, 1 + 0j])
def test_chi4_tm_matches_mpmath(ccert, s):
    mp.mp.prec = 80
    v, e, ok = C.chi4_tm_value(CCFG, ccert, s)
    c = complex(round(s.real * D) / D, round(s.imag * D) / D)
    if c == 1:
        exact = mp.pi  # 4 L(1, χ₋₄) = π
    else:
        exact = mp.power(4, mp.mpc(c)) * C.chi4_mp(c)
    assert ok
    assert abs(v - exact) <= e * 1.001 + mp.mpf(10) ** -15


def _check_cover(leaf, f, T, tol_min):
    """Leaves tile [0,1] x [0,T], all pass, and f is far from 0 at every leaf centre."""
    mp.mp.prec = 53
    min_f = mp.inf
    for k in range(T):
        t = C.build_tree(leaf, 0, k * D, D, D)
        rects = C.tree_rects(t, 0, k * D, D, D)
        assert sum(w * h for (_, _, w, h) in rects) == D * D
        for (x, y, w, h) in rects:
            assert 0 <= x and x + w <= D and k * D <= y and y + h <= (k + 1) * D
            assert leaf(x, y, w, h)
            # the leaf rectangles are disjoint up to boundaries: area sum = D² and containment
            s = complex((x + w / 2) / D, (y + h / 2) / D)
            min_f = min(min_f, abs(f(s)))
    assert min_f > tol_min
    return min_f


def test_zeta_cover(zcert):
    leaf = lambda *a: C.zeta_leaf(ZCFG, zcert, *a)
    f = lambda s: (mp.mpc(s) - 1) * mp.zeta(s) if s != 1 else 1
    m = _check_cover(leaf, f, C.ZETA_CFG["T"], 0.01)
    assert m < 2  # sanity: the cover reaches near the zero 1/2 + 14.1347 i


def test_chi4_cover(ccert):
    leaf = lambda *a: C.chi4_leaf(CCFG, ccert, *a)
    f = lambda s: C.chi4_mp(s) if s != 1 else mp.pi / 4
    _check_cover(leaf, f, C.CHI4_CFG["T"], 0.001)


def test_leaf_fails_on_zero(zcert, ccert):
    # boxes around the first zeros must be rejected
    g = 2 ** 54
    zx, zy = D // 2, int(14.134725 * D)
    assert not C.zeta_leaf(ZCFG, zcert, zx - g, zy - g, 2 * g, 2 * g)
    cx, cy = D // 2, int(6.020949 * D)
    assert not C.chi4_leaf(CCFG, ccert, cx - g, cy - g, 2 * g, 2 * g)


def test_generated_lean_files_are_current():
    for name, fn in (("ZetaCover", C.emit_zeta), ("LChi4Cover", C.emit_chi4)):
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"
