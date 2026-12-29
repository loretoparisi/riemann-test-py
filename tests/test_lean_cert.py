"""Tests for the untrusted M1/M2 certificate generator (riemann_lab.lean_cert), in floating point.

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


# ---------------------------------------------------------------- M2 (segment covers)


@pytest.fixture(scope="module")
def m2_rects():
    return {(kind, which): C.m2_rect(kind, which) for kind in ("zeta", "chi4")
            for which in ("thin", "big")}


@pytest.mark.parametrize("s", [0.5 + 14.2j, 0.0 + 20j, 1 + 17j, 0.3 + 14.1347j])
def test_lchi4_and_zeta1_models_match_mpmath(s):
    mp.mp.prec = 80
    c = (int(round(s.real * D)), int(round(s.imag * D)))
    sc = complex(c[0] / D, c[1] / D)
    zcert, _ = C.zeta_m2_hp()
    cfg = C.ZETA_M2_CFG
    T = C.zeta_t(dict(m=cfg["m"], k=cfg["k"], K=cfg["K"]), zcert, 1, c)
    assert T[3] and abs(C.gval(T[0]) - C.zeta1_mp(sc)) <= mp.mpf(T[2]) / D * 1.001
    (ccert, L4), _ = C.chi4_m2_hp()
    cfg = C.CHI4_M2_CFG
    s4 = complex(s.real, s.imag * 8 / 20)
    c4 = (int(round(s4.real * D)), int(round(s4.imag * D)))
    T = C.lchi4_t(dict(m=cfg["m"], k=cfg["k"], K=cfg["K"], mphi=cfg["mphi"]), ccert, L4, 1, c4)
    exact = C.lchi4_mp(complex(c4[0] / D, c4[1] / D))
    assert T[3] and abs(C.gval(T[0]) - exact) <= mp.mpf(T[2]) / D * 1.001


def test_tm_hp_sound_on_samples():
    """Whenever the half-plane test passes on a leaf, mpmath's value at sample points agrees."""
    mp.mp.prec = 60
    _, hp = C.zeta_m2_hp()
    g = 2 ** 58
    for (x, y) in [(0.1, 15.0), (0.5, 14.13), (0.9, 19.5), (0.0, 16.3)]:
        X, Y = int(x * D), int(y * D)
        for j in range(8):
            if hp(j, X, Y, g, 0):
                for t in (0, 0.5, 1):
                    v = complex(C.zeta1_mp(complex((X + t * g) / D, Y / D)))
                    assert C.DIR_RE[j] * v.real + C.DIR_IM[j] * v.imag > 0


def test_cyclic_step_sum():
    assert C.cyclic_step_sum([0, 1, 2, 3, 4, 5, 6, 7]) == 8
    assert C.cyclic_step_sum([0, 2, 5, 0]) == 8
    assert C.cyclic_step_sum([3, 1, 3]) == 0


@pytest.mark.parametrize("kind", ["zeta", "chi4"])
def test_m2_certificates(m2_rects, kind):
    mp.mp.prec = 80
    f = C.zeta1_mp if kind == "zeta" else C.lchi4_mp
    gamma = mp.im(mp.zetazero(1)) if kind == "zeta" else mp.im(
        mp.findroot(C.lchi4_mp, mp.mpc(0.5, 6.0209)))
    lo, hi = (14.134, 14.135) if kind == "zeta" else (6.020, 6.021)
    T0, T = (14, 20) if kind == "zeta" else (6, 8)
    thin, big = m2_rects[(kind, "thin")], m2_rects[(kind, "big")]
    assert lo <= thin["Y0"] / D < gamma < thin["Y1"] / D <= hi
    assert big["Y0"] == T0 * D and big["Y1"] > T * D and big["X0"] == 0 and big["X1"] == D
    assert thin["X0"] == 0 and thin["X1"] == D
    for rc in (thin, big):
        assert C.cyclic_step_sum(rc["labels"]) == 8
        tour = C.itour(rc)
        assert len(rc["labels"]) == len(rc["trees"]) == len(tour)
        for k in range(len(tour)):
            assert C.piece_box(tour[k], tour[(k + 1) % len(tour)]) is not None
            # the label holds at the start vertex in floating point as well
            v = complex(f(complex(tour[k][0] / D, tour[k][1] / D)))
            j = rc["labels"][k]
            assert C.DIR_RE[j] * v.real + C.DIR_IM[j] * v.imag > 0
        # mpmath winding along the polygon (fine sampling) = 1
        pts = []
        for k in range(len(tour)):
            a, b = tour[k], tour[(k + 1) % len(tour)]
            pts += [complex((a[0] + (b[0] - a[0]) * i / 16) / D, (a[1] + (b[1] - a[1]) * i / 16) / D)
                    for i in range(16)]
        vals = [complex(f(p)) for p in pts] + [complex(f(pts[0]))]
        wind = sum(mp.arg(vals[i + 1] / vals[i]) for i in range(len(vals) - 1)) / (2 * mp.pi)
        assert abs(wind - 1) < 1e-6


@pytest.mark.parametrize("which", ["thin", "big"])
def test_m2_pieces_pass_zeta(m2_rects, which):
    rc = m2_rects[("zeta", which)]
    _, hp = C.zeta_m2_hp()
    assert all(C.piece_chk(hp, rc, k) for k in range(len(rc["labels"])))


def test_generated_m2_files_are_current():
    for name, fn in C.M2_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M3 = N(30), N(15) (PR 6)


@pytest.fixture(scope="module")
def m3_rects():
    return {(kind, w): C.m2_rect(kind, w, C.ZETA_M3_CFG if kind == "zeta" else C.CHI4_M3_CFG)
            for kind in ("zeta", "chi4") for w in ("big2", "thin2", "big3", "thin3")}


def _gammas(kind):
    mp.mp.prec = 80
    if kind == "zeta":
        return [mp.im(mp.zetazero(n)) for n in (1, 2, 3, 4)]
    return [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, g))) for g in (6.0209, 10.2437, 12.9881, 16.3426)]


@pytest.mark.parametrize("kind", ["zeta", "chi4"])
def test_m3_certificates(m3_rects, kind):
    mp.mp.prec = 80
    f = C.zeta1_mp if kind == "zeta" else C.lchi4_mp
    g = _gammas(kind)
    T0, T = (20, 30) if kind == "zeta" else (8, 15)
    win = C.M3_WINDOWS[kind]
    b2, t2, b3, t3 = (m3_rects[(kind, w)] for w in ("big2", "thin2", "big3", "thin3"))
    # the thin rectangles sit in their windows and contain γ₂, γ₃
    assert win["thin2"][0] <= t2["Y0"] / D < g[1] < t2["Y1"] / D <= win["thin2"][1]
    assert win["thin3"][0] <= t3["Y0"] / D < g[2] < t3["Y1"] / D <= win["thin3"][1]
    # the big rectangles: start below T0, overlap, end above T and below γ₄
    assert b2["Y0"] <= T0 * D and b3["Y0"] < b2["Y1"] and T * D < b3["Y1"] < g[3] * D
    assert b2["Y0"] / D > g[0] and b2["Y1"] / D < g[2] and b3["Y0"] / D > g[1]
    for big, thin in ((b2, t2), (b3, t3)):
        assert big["Y0"] <= thin["Y0"] and thin["Y1"] <= big["Y1"]
    for rc in (b2, t2, b3, t3):
        assert rc["X0"] == 0 and rc["X1"] == D
        assert C.cyclic_step_sum(rc["labels"]) == 8
        tour = C.itour(rc)
        assert len(rc["labels"]) == len(rc["trees"]) == len(tour)
        pts = []
        for k in range(len(tour)):
            a, b = tour[k], tour[(k + 1) % len(tour)]
            assert C.piece_box(a, b) is not None
            v = complex(f(complex(a[0] / D, a[1] / D)))
            j = rc["labels"][k]
            assert C.DIR_RE[j] * v.real + C.DIR_IM[j] * v.imag > 0
            pts += [complex((a[0] + (b[0] - a[0]) * i / 16) / D, (a[1] + (b[1] - a[1]) * i / 16) / D)
                    for i in range(16)]
        vals = [complex(f(p)) for p in pts] + [complex(f(pts[0]))]
        wind = sum(mp.arg(vals[i + 1] / vals[i]) for i in range(len(vals) - 1)) / (2 * mp.pi)
        assert abs(wind - 1) < 1e-6


@pytest.mark.parametrize("kind", ["zeta", "chi4"])
def test_m3_models_match_mpmath(kind):
    mp.mp.prec = 80
    for s in (0.0 + 30.2j, 0.7 + 23.0j, 1.0 + 19.0j) if kind == "zeta" else (0.0 + 15.5j, 1.0 + 11.0j, 0.5 + 7.5j):
        c = (int(round(s.real * D)), int(round(s.imag * D)))
        sc = complex(c[0] / D, c[1] / D)
        if kind == "zeta":
            cfg = C.ZETA_M3_CFG
            cert, _ = C.zeta_m2_hp(cfg)
            T = C.zeta_t(dict(m=cfg["m"], k=cfg["k"], K=cfg["K"]), cert, 1, c)
            exact = C.zeta1_mp(sc)
        else:
            cfg = C.CHI4_M3_CFG
            (cert, L4), _ = C.chi4_m2_hp(cfg)
            T = C.lchi4_t(dict(m=cfg["m"], k=cfg["k"], K=cfg["K"], mphi=cfg["mphi"]), cert, L4, 1, c)
            exact = C.lchi4_mp(sc)
        r = mp.mpf(T[2]) / D
        assert T[3] and abs(C.gval(T[0]) - exact) <= r * 1.001 and r < 1e-3


def test_generated_m3_files_are_current():
    for name, fn in C.M3_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M4 = Track 2 bis (higher T)


@pytest.mark.parametrize("kind", ["zeta", "chi4"])
def test_m4_certificates(kind):
    mp.mp.prec = 80
    cfg = C.ZETA_M4_CFG if kind == "zeta" else C.CHI4_M4_CFG
    zs = C.ZETA_M4_ZEROS if kind == "zeta" else C.CHI4_M4_ZEROS
    f = C.zeta1_mp if kind == "zeta" else C.lchi4_mp
    if kind == "zeta":
        g = [mp.im(mp.zetazero(n)) for n in range(1, 12)]
        prev_T, first = mp.mpf(30), 3
    else:
        g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
             for t in (6.0209, 10.2437, 12.9881, 16.3426, 18.2920, 21.4506, 23.2784, 25.7288)]
        prev_T, first = mp.mpf(15), 3
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = 4 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # window, thin inside big, big covers (prev_T, T_k] and holds only this zero
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect(kind, which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == (50 if kind == "zeta" else 25)


def test_generated_m4_files_are_current():
    for name, fn in C.M4_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M5 = Track 2 ter (N(75), N(35))


@pytest.mark.parametrize("kind", ["zeta", "chi4"])
def test_m5_certificates(kind):
    mp.mp.prec = 80
    cfg = C.ZETA_M5_CFG if kind == "zeta" else C.CHI4_M5_CFG
    zs = C.ZETA_M5_ZEROS if kind == "zeta" else C.CHI4_M5_ZEROS
    f = C.zeta1_mp if kind == "zeta" else C.lchi4_mp
    if kind == "zeta":
        g = [mp.im(mp.zetazero(n)) for n in range(1, 20)]
        prev_T, first, k0 = mp.mpf(50), 10, 11
        m4_last = C.ZETA_M4_CFG["big10"]
    else:
        g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
             for t in (6.0209, 10.2437, 12.9881, 16.3426, 18.2920, 21.4506, 23.2784, 25.7288,
                       28.3596, 29.6564, 32.5922, 34.2000, 36.1429)]
        prev_T, first, k0 = mp.mpf(25), 7, 8
        m4_last = C.CHI4_M4_CFG["big7"]
    # the gammas of the generator agree with mpmath, and the chain continues the M4 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M5_GAMMAS[kind], g[first:]))
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M4_GAMMAS[kind], g[3:first]))
    assert cfg[f"big{k0}"][0] < m4_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect(kind, which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == (75 if kind == "zeta" else 35)
    if kind == "chi4":
        # the φ-series condition |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1 on the top corner
        N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
        assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * abs(mp.mpc(1, -top)) <= 1


def test_generated_m5_files_are_current():
    for name, fn in C.M5_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M6 = Track 2 quater (N(100))


def test_m6_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M6_CFG, C.ZETA_M6_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 31)]
    prev_T, first, k0 = mp.mpf(75), 18, 19
    m5_last = C.ZETA_M5_CFG["big18"]
    # the gammas of the generator agree with mpmath, and the chain continues the M5 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M6_GAMMAS["zeta"], g[first:]))
    assert len(C.M6_GAMMAS["zeta"]) == len(zs) == 11
    assert cfg[f"big{k0}"][0] < m5_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 100


def test_generated_m6_files_are_current():
    for name, fn in C.M6_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M7 = Track 2 quinquies (N(45) for χ₋₄)


def test_m7_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M7_CFG, C.CHI4_M7_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (6.0209, 10.2437, 12.9881, 16.3426, 18.2920, 21.4506, 23.2784, 25.7288,
                   28.3596, 29.6564, 32.5922, 34.2000, 36.1429, 38.5119, 40.3227, 41.8071,
                   44.6179, 45.5996)]
    prev_T, first, k0 = mp.mpf(35), 12, 13
    m5_last = C.CHI4_M5_CFG["big12"]
    # the gammas of the generator agree with mpmath, and the chain continues the M5 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M7_GAMMAS["chi4"], g[first:]))
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M5_GAMMAS["chi4"], g[7:first]))
    assert len(C.M7_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m5_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 45
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * abs(mp.mpc(1, -top)) <= 1


def test_generated_m7_files_are_current():
    for name, fn in C.M7_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M8 = Track 2 sexies (N(120) for ζ)


def test_m8_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M8_CFG, C.ZETA_M8_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 40)]
    prev_T, first, k0 = mp.mpf(100), 29, 30
    m6_last = C.ZETA_M6_CFG["big29"]
    # the gammas of the generator agree with mpmath, and the chain continues the M6 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M8_GAMMAS["zeta"], g[first:]))
    assert len(C.M8_GAMMAS["zeta"]) == len(zs) == 9
    assert cfg[f"big{k0}"][0] < m6_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 120


def test_generated_m8_files_are_current():
    for name, fn in C.M8_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M9 = Track 2 septies (N(135) for ζ)


def test_m9_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M9_CFG, C.ZETA_M9_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 50)]
    prev_T, first, k0 = mp.mpf(120), 38, 39
    m8_last = C.ZETA_M8_CFG["big38"]
    # the gammas of the generator agree with mpmath, and the chain continues the M8 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M9_GAMMAS["zeta"], g[first:]))
    assert len(C.M9_GAMMAS["zeta"]) == len(zs) == 8
    assert cfg[f"big{k0}"][0] < m8_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 135


def test_generated_m9_files_are_current():
    for name, fn in C.M9_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M10 = Track 2 octies (N(145) for ζ)


def test_m10_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M10_CFG, C.ZETA_M10_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 52)]
    prev_T, first, k0 = mp.mpf(135), 46, 47
    m9_last = C.ZETA_M9_CFG["big46"]
    # the gammas of the generator agree with mpmath, and the chain continues the M9 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M10_GAMMAS["zeta"], g[first:]))
    assert len(C.M10_GAMMAS["zeta"]) == len(zs) == 4
    assert cfg[f"big{k0}"][0] < m9_last[1]
    # the shifted window of γ₄₇ has width 10^-3 and γ₄₇ is near its centre
    lo47 = zs[0][0]
    assert lo47 == C.Fraction(276231, 2) and abs(float(g[first]) - float((lo47 + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 145


def test_generated_m10_files_are_current():
    for name, fn in C.M10_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M11 = Track 2 nonies (N(50) for χ₋₄)


def test_m11_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M11_CFG, C.CHI4_M11_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (44.6179, 45.5996, 47.7416, 49.7231, 51.6861)]
    prev_T, first, k0 = mp.mpf(45), 1, 18
    m7_last = C.CHI4_M7_CFG["big17"]
    # the gammas of the generator agree with mpmath, and the chain continues the M7 one
    assert abs(g[0] - C.M7_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M11_GAMMAS["chi4"], g[first:]))
    assert len(C.M11_GAMMAS["chi4"]) == len(zs) == 3
    assert cfg[f"big{k0}"][0] < m7_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        assert big[0] <= prev_T * D and mp.mpf(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T = mp.mpf(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 50
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * abs(mp.mpc(1, -top)) <= 1


def test_generated_m11_files_are_current():
    for name, fn in C.M11_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M12 = Track 2 decies (N(160) for ζ)


def test_m12_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M12_CFG, C.ZETA_M12_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 60)]
    prev_T, prev_F, first, k0 = mp.mpf(145), C.Fraction(145), 50, 51
    m10_last = C.ZETA_M10_CFG["big50"]
    # the gammas of the generator agree with mpmath, and the chain continues the M10 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M12_GAMMAS["zeta"], g[first:]))
    assert len(C.M12_GAMMAS["zeta"]) == len(zs) == 8
    assert cfg[f"big{k0}"][0] < m10_last[1]
    # the shifted windows of γ₅₁, γ₅₆, γ₅₈ have width 10^-3 and each zero is near the centre
    for i in (0, 5, 7):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights (mpf(158.2) rounds below 158.2)
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_T == 160


def test_generated_m12_files_are_current():
    for name, fn in C.M12_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M13 = Track 2 undecies (N(175) for ζ)


def test_m13_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M13_CFG, C.ZETA_M13_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 68)]
    prev_T, prev_F, first, k0 = mp.mpf(160), C.Fraction(160), 58, 59
    m12_last = C.ZETA_M12_CFG["big58"]
    # the gammas of the generator agree with mpmath, and the chain continues the M12 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M13_GAMMAS["zeta"], g[first:]))
    assert len(C.M13_GAMMAS["zeta"]) == len(zs) == 8
    assert cfg[f"big{k0}"][0] < m12_last[1]
    # the shifted windows of γ₅₉, γ₆₁, γ₆₄ have width 10^-3 and each zero is near the centre
    for i in (0, 2, 5):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 175


def test_generated_m13_files_are_current():
    for name, fn in C.M13_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M14 = Track 2 duodecies (N(60) for χ₋₄)


def test_m14_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M14_CFG, C.CHI4_M14_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (49.7231, 51.6861, 52.7688, 55.2675, 56.9344, 58.1167, 60.4217)]
    prev_T, prev_F, first, k0 = mp.mpf(50), C.Fraction(50), 1, 21
    m11_last = C.CHI4_M11_CFG["big20"]
    # the gammas of the generator agree with mpmath, and the chain continues the M11 one
    assert abs(g[0] - C.M11_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M14_GAMMAS["chi4"], g[first:]))
    assert len(C.M14_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m11_last[1]
    # the shifted window of γ₂₁ has width 10^-3 and the zero is near the centre
    lo = zs[0][0]
    assert isinstance(lo, C.Fraction) and lo.denominator == 2
    assert abs(float(g[first]) - float((lo + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 60
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m14_files_are_current():
    for name, fn in C.M14_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M15 = Track 2 terdecies (N(190) for ζ)


def test_m15_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M15_CFG, C.ZETA_M15_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 76)]
    prev_T, prev_F, first, k0 = mp.mpf(175), C.Fraction(175), 66, 67
    m13_last = C.ZETA_M13_CFG["big66"]
    # the gammas of the generator agree with mpmath, and the chain continues the M13 one
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M15_GAMMAS["zeta"], g[first:]))
    assert len(C.M15_GAMMAS["zeta"]) == len(zs) == 8
    assert cfg[f"big{k0}"][0] < m13_last[1]
    # the shifted windows of γ₇₀, γ₇₃ have width 10^-3 and each zero is near the centre
    for i in (3, 6):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 190


def test_generated_m15_files_are_current():
    for name, fn in C.M15_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M16 = Track 2 quattuordecies (N(68) for χ₋₄)


def test_m16_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M16_CFG, C.CHI4_M16_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (58.1167, 60.4217, 62.0086, 63.7146, 64.9762, 67.6369, 68.3659)]
    prev_T, prev_F, first, k0 = mp.mpf(60), C.Fraction(60), 1, 26
    m14_last = C.CHI4_M14_CFG["big25"]
    # the gammas of the generator agree with mpmath, and the chain continues the M14 one
    assert abs(g[0] - C.M14_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M16_GAMMAS["chi4"], g[first:]))
    assert len(C.M16_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m14_last[1]
    # the shifted window of γ₃₀ has width 10^-3 and the zero is near the centre
    lo = zs[4][0]
    assert isinstance(lo, C.Fraction) and lo.denominator == 2
    assert abs(float(g[first + 4]) - float((lo + C.Fraction(1, 2)) / 1000)) < 1e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 68
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m16_files_are_current():
    for name, fn in C.M16_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M17 = Track 2 quindecies (N(200) for ζ)


def test_m17_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M17_CFG, C.ZETA_M17_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 83)]
    prev_T, prev_F, first, k0 = mp.mpf(190), C.Fraction(190), 74, 75
    m15_last = C.ZETA_M15_CFG["big74"]
    # the gammas of the generator agree with mpmath, and the chain continues the M15 one
    assert abs(g[first - 1] - C.M15_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M17_GAMMAS["zeta"], g[first:]))
    assert len(C.M17_GAMMAS["zeta"]) == len(zs) == 7
    assert cfg[f"big{k0}"][0] < m15_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows on the grid 10^-3, no zero within 10^-4 of a grid point
        assert isinstance(lo, int) and 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 203


def test_generated_m17_files_are_current():
    for name, fn in C.M17_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M18 = Track 2 sexdecies (N(76) for χ₋₄)


def test_m18_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M18_CFG, C.CHI4_M18_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (67.6369, 68.3659, 70.1859, 72.1555, 73.7676, 75.1431, 76.6963)]
    prev_T, prev_F, first, k0 = mp.mpf(68), C.Fraction(68), 1, 31
    m16_last = C.CHI4_M16_CFG["big30"]
    # the gammas of the generator agree with mpmath, and the chain continues the M16 one
    assert abs(g[0] - C.M16_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M18_GAMMAS["chi4"], g[first:]))
    assert len(C.M18_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m16_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows on the grid 10^-3, no zero within 10^-4 of a grid point
        assert isinstance(lo, int) and 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 76
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m18_files_are_current():
    for name, fn in C.M18_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M19 = Track 2 septendecies (N(214) for ζ)


def test_m19_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M19_CFG, C.ZETA_M19_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 89)]
    prev_T, prev_F, first, k0 = mp.mpf(203), C.Fraction(203), 81, 82
    m17_last = C.ZETA_M17_CFG["big81"]
    # the gammas of the generator agree with mpmath, and the chain continues the M17 one
    assert abs(g[first - 1] - C.M17_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M19_GAMMAS["zeta"], g[first:]))
    assert len(C.M19_GAMMAS["zeta"]) == len(zs) == 6
    assert cfg[f"big{k0}"][0] < m17_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows on the grid 10^-3, no zero within 10^-4 of a grid point
        assert isinstance(lo, int) and 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 214


def test_generated_m19_files_are_current():
    for name, fn in C.M19_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M20 = Track 2 octodecies (N(84) for χ₋₄)


def test_m20_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M20_CFG, C.CHI4_M20_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (75.1431, 76.6963, 78.8100, 80.2101, 81.2140, 83.6667, 84.7317)]
    prev_T, prev_F, first, k0 = mp.mpf(76), C.Fraction(76), 1, 36
    m18_last = C.CHI4_M18_CFG["big35"]
    # the gammas of the generator agree with mpmath, and the chain continues the M18 one
    assert abs(g[0] - C.M18_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M20_GAMMAS["chi4"], g[first:]))
    assert len(C.M20_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m18_last[1]
    # the shifted windows of γ₃₇, γ₃₈, γ₃₉ have width 10^-3 and each zero is near the centre
    for i in (1, 2, 3):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 2e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 84
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m20_files_are_current():
    for name, fn in C.M20_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M21 = Track 2 novodecies (N(225) for ζ)


def test_m21_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M21_CFG, C.ZETA_M21_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 96)]
    prev_T, prev_F, first, k0 = mp.mpf(214), C.Fraction(214), 87, 88
    m19_last = C.ZETA_M19_CFG["big87"]
    # the gammas of the generator agree with mpmath, and the chain continues the M19 one
    assert abs(g[first - 1] - C.M19_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M21_GAMMAS["zeta"], g[first:]))
    assert len(C.M21_GAMMAS["zeta"]) == len(zs) == 7
    assert cfg[f"big{k0}"][0] < m19_last[1]
    # the shifted windows of γ₈₈, γ₉₁, γ₉₃ have width 10^-3 and each zero is near the centre
    for i in (0, 3, 5):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 225


def test_generated_m21_files_are_current():
    for name, fn in C.M21_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M22 = Track 2 vicies (N(91) for χ₋₄)


def test_m22_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M22_CFG, C.CHI4_M22_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (83.6667, 84.7317, 86.5777, 87.6297, 89.8011, 91.3497)]
    prev_T, prev_F, first, k0 = mp.mpf(84), C.Fraction(84), 1, 41
    m20_last = C.CHI4_M20_CFG["big40"]
    # the gammas of the generator agree with mpmath, and the chain continues the M20 one
    assert abs(g[0] - C.M20_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M22_GAMMAS["chi4"], g[first:]))
    assert len(C.M22_GAMMAS["chi4"]) == len(zs) == 4
    assert cfg[f"big{k0}"][0] < m20_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows on the grid 10^-3, no zero within 10^-4 of a grid point
        assert isinstance(lo, int) and 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 91
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 91 >= 0.2 and 91 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m22_files_are_current():
    for name, fn in C.M22_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M23 = Track 2 unvicies (N(235) for ζ)


def test_m23_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M23_CFG, C.ZETA_M23_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(1, 101)]
    prev_T, prev_F, first, k0 = mp.mpf(225), C.Fraction(225), 94, 95
    m21_last = C.ZETA_M21_CFG["big94"]
    # the gammas of the generator agree with mpmath, and the chain continues the M21 one
    assert abs(g[first - 1] - C.M21_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M23_GAMMAS["zeta"], g[first:]))
    assert len(C.M23_GAMMAS["zeta"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] < m21_last[1]
    # the shifted windows of γ₉₇, γ₉₈ have width 10^-3 and each zero is near the centre
    for i in (2, 3):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 235


def test_generated_m23_files_are_current():
    for name, fn in C.M23_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M24 = Track 2 duovicies (N(95) for χ₋₄)


def test_m24_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M24_CFG, C.CHI4_M24_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (89.8011, 91.3497, 92.2375, 94.1666, 96.1360)]
    prev_T, prev_F, first, k0 = mp.mpf(91), C.Fraction(91), 1, 45
    m22_last = C.CHI4_M22_CFG["big44"]
    # the gammas of the generator agree with mpmath, and the chain continues the M22 one
    assert abs(g[0] - C.M22_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M24_GAMMAS["chi4"], g[first:]))
    assert len(C.M24_GAMMAS["chi4"]) == len(zs) == 3
    assert cfg[f"big{k0}"][0] <= C.Fraction(91) * D and cfg[f"big{k0}"][0] < m22_last[1]
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows on the grid 10^-3, no zero within 10^-4 of a grid point
        assert isinstance(lo, int) and 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 95
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 95 >= 0.2 and 95 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m24_files_are_current():
    for name, fn in C.M24_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M25 = Track 2 tervicies (N(249) for ζ)


def test_m25_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M25_CFG, C.ZETA_M25_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(99, 109)]
    prev_T, prev_F, first, k0 = mp.mpf(235), C.Fraction(235), 1, 100
    m23_last = C.ZETA_M23_CFG["big99"]
    # the gammas of the generator agree with mpmath, and the chain continues the M23 one
    assert abs(g[first - 1] - C.M23_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M25_GAMMAS["zeta"], g[first:]))
    assert len(C.M25_GAMMAS["zeta"]) == len(zs) == 8
    assert cfg[f"big{k0}"][0] <= C.Fraction(235) * D and cfg[f"big{k0}"][0] < m23_last[1]
    # the shifted windows of γ₁₀₀, γ₁₀₁, γ₁₀₃, γ₁₀₅, γ₁₀₆, γ₁₀₇ have width 10^-3 and each zero is
    # near the centre
    for i in (0, 1, 3, 5, 6, 7):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 249


def test_generated_m25_files_are_current():
    for name, fn in C.M25_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M26 = Track 2 quattuorvicies (N(101) for χ₋₄)


def test_m26_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M26_CFG, C.CHI4_M26_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (94.1666, 96.1360, 96.9617, 98.7553, 100.1349, 102.1414)]
    prev_T, prev_F, first, k0 = mp.mpf(95), C.Fraction(95), 1, 48
    m24_last = C.CHI4_M24_CFG["big47"]
    # the gammas of the generator agree with mpmath, and the chain continues the M24 one
    assert abs(g[0] - C.M24_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M26_GAMMAS["chi4"], g[first:]))
    assert len(C.M26_GAMMAS["chi4"]) == len(zs) == 4
    assert cfg[f"big{k0}"][0] <= C.Fraction(95) * D and cfg[f"big{k0}"][0] < m24_last[1]
    # the shifted window of γ₄₈ has width 10^-3 and the zero is near its centre
    lo = zs[0][0]
    assert isinstance(lo, C.Fraction) and lo.denominator == 2
    assert abs(float(g[first]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 101
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 101 >= 0.2 and 101 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m26_files_are_current():
    for name, fn in C.M26_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M27 = Track 2 quinvicies (N(266) for ζ)


def test_m27_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M27_CFG, C.ZETA_M27_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(107, 119)]
    prev_T, prev_F, first, k0 = mp.mpf(249), C.Fraction(249), 1, 108
    m25_last = C.ZETA_M25_CFG["big107"]
    # the gammas of the generator agree with mpmath, and the chain continues the M25 one
    assert abs(g[first - 1] - C.M25_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M27_GAMMAS["zeta"], g[first:]))
    assert len(C.M27_GAMMAS["zeta"]) == len(zs) == 10
    assert cfg[f"big{k0}"][0] <= C.Fraction(249) * D and cfg[f"big{k0}"][0] < m25_last[1]
    # the shifted windows of γ₁₀₉, γ₁₁₀, γ₁₁₅, γ₁₁₆, γ₁₁₇ have width 10^-3 and each zero is near
    # the centre
    for i in (1, 2, 7, 8, 9):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 10^-4 of a grid point
            assert 1e-4 < float(gam) * 1000 - lo < 1 - 1e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M27_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M27_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M27_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 266
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 266 >= 0.2 and 266 - g[-2] >= 0.2


def test_generated_m27_files_are_current():
    for name, fn in C.M27_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M28 = Track 2 sexvicies (N(112) for χ₋₄)


def test_m28_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M28_CFG, C.CHI4_M28_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (100.1349, 102.1414, 103.2881, 104.3333, 106.6945, 107.6902, 109.2599, 110.4996, 112.3678)]
    prev_T, prev_F, first, k0 = mp.mpf(101), C.Fraction(101), 1, 52
    m26_last = C.CHI4_M26_CFG["big51"]
    # the gammas of the generator agree with mpmath, and the chain continues the M26 one
    assert abs(g[0] - C.M26_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M28_GAMMAS["chi4"], g[first:]))
    assert len(C.M28_GAMMAS["chi4"]) == len(zs) == 7
    assert cfg[f"big{k0}"][0] <= C.Fraction(101) * D and cfg[f"big{k0}"][0] < m26_last[1]
    assert C.CHI4_M26_ZEROS[-1][3] == "101"
    # the shifted windows of γ₅₃, γ₅₆ and γ₅₇ have width 10^-3 and each zero is near the centre
    for i in (1, 4, 5):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 2.5·10^-4 of a grid point
            assert 2.5e-4 < float(gam) - lo / 1000 < 1e-3 - 2.5e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M28_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M28_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M28_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 112
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 112 >= 0.2 and 112 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m28_files_are_current():
    for name, fn in C.M28_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M29 = Track 2 septemvicies (N(293) for ζ)


def test_m29_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M29_CFG, C.ZETA_M29_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(117, 135)]
    prev_T, prev_F, first, k0 = mp.mpf(266), C.Fraction(266), 1, 118
    m27_last = C.ZETA_M27_CFG["big117"]
    # the gammas of the generator agree with mpmath, and the chain continues the M27 one
    assert abs(g[first - 1] - C.M27_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M29_GAMMAS["zeta"], g[first:]))
    assert len(C.M29_GAMMAS["zeta"]) == len(zs) == 16
    assert cfg[f"big{k0}"][0] <= C.Fraction(266) * D and cfg[f"big{k0}"][0] < m27_last[1]
    assert C.ZETA_M27_ZEROS[-1][3] == "266"
    # the shifted windows of γ₁₁₈, γ₁₁₉, γ₁₂₁, γ₁₂₄, γ₁₂₇, γ₁₂₈, γ₁₂₉, γ₁₃₁, γ₁₃₂ have width 10^-3
    # and each zero is near the centre
    shifted = (0, 1, 3, 6, 9, 10, 11, 13, 14)
    for i in shifted:
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if i not in shifted:
            # windows on the grid 10^-3, no zero within 2.5·10^-4 of a grid point
            assert isinstance(lo, int)
            assert 2.5e-4 < float(gam) - lo / 1000 < 1e-3 - 2.5e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M29_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M29_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M29_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 293
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 293 >= 0.2 and 293 - g[-2] >= 0.2


def test_generated_m29_files_are_current():
    for name, fn in C.M29_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M30 = Track 2 octovicies (N(122) for χ₋₄)


def test_m30_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M30_CFG, C.CHI4_M30_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (110.4996, 112.3678, 113.8148, 115.1424, 116.1932, 118.5376, 119.4530, 120.7313, 122.4475)]
    prev_T, prev_F, first, k0 = mp.mpf(112), C.Fraction(112), 1, 59
    m28_last = C.CHI4_M28_CFG["big58"]
    # the gammas of the generator agree with mpmath, and the chain continues the M28 one
    assert abs(g[0] - C.M28_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M30_GAMMAS["chi4"], g[first:]))
    assert len(C.M30_GAMMAS["chi4"]) == len(zs) == 7
    assert cfg[f"big{k0}"][0] <= C.Fraction(112) * D and cfg[f"big{k0}"][0] < m28_last[1]
    assert C.CHI4_M28_ZEROS[-1][3] == "112"
    # the shifted windows of γ₅₉, γ₆₀, γ₆₂ and γ₆₄ have width 10^-3 and each zero is near the centre
    for i in (0, 1, 3, 5):
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 2.5·10^-4 of a grid point
            assert 2.5e-4 < float(gam) - lo / 1000 < 1e-3 - 2.5e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M30_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M30_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M30_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 122
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 122 >= 0.2 and 122 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m30_files_are_current():
    for name, fn in C.M30_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M31 = Track 2 novovicies (N(313) for ζ)


def test_m31_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M31_CFG, C.ZETA_M31_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(133, 148)]
    prev_T, prev_F, first, k0 = mp.mpf(293), C.Fraction(293), 1, 134
    m29_last = C.ZETA_M29_CFG["big133"]
    # the gammas of the generator agree with mpmath, and the chain continues the M29 one
    assert abs(g[first - 1] - C.M29_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M31_GAMMAS["zeta"], g[first:]))
    assert len(C.M31_GAMMAS["zeta"]) == len(zs) == 13
    assert cfg[f"big{k0}"][0] <= C.Fraction(293) * D and cfg[f"big{k0}"][0] < m29_last[1]
    assert C.ZETA_M29_ZEROS[-1][3] == "293"
    # the shifted windows of γ₁₄₂, γ₁₄₅ and γ₁₄₆ have width 10^-3 and each zero is near the centre
    shifted = (8, 11, 12)
    for i in shifted:
        lo = zs[i][0]
        assert isinstance(lo, C.Fraction) and lo.denominator == 2
        assert abs(float(g[first + i]) - float((lo + C.Fraction(1, 2)) / 1000)) < 3e-4
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if i not in shifted:
            # windows on the grid 10^-3, no zero within 2.5·10^-4 of a grid point
            assert isinstance(lo, int)
            assert 2.5e-4 < float(gam) - lo / 1000 < 1e-3 - 2.5e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M31_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M31_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M31_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 313
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 313 >= 0.2 and 313 - g[-2] >= 0.2


def test_generated_m31_files_are_current():
    for name, fn in C.M31_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M32 = Track 2 tricies (N(129) for χ₋₄)


def test_m32_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M32_CFG, C.CHI4_M32_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (120.7313, 122.4475, 123.7945, 125.7685, 126.2988, 127.9594, 129.8856)]
    prev_T, prev_F, first, k0 = mp.mpf(122), C.Fraction(122), 1, 66
    m30_last = C.CHI4_M30_CFG["big65"]
    # the gammas of the generator agree with mpmath, and the chain continues the M30 one
    assert abs(g[0] - C.M30_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M32_GAMMAS["chi4"], g[first:]))
    assert len(C.M32_GAMMAS["chi4"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] <= C.Fraction(122) * D and cfg[f"big{k0}"][0] < m30_last[1]
    assert C.CHI4_M30_ZEROS[-1][3] == "122"
    # γ₆₉ lies within 2.5·10^-4 of the grid point 126.299; its window (126.2983, 126.2993) has width
    # 10^-3 with the zero at least 4.5·10^-4 from either end
    lo = zs[3][0]
    assert lo == C.Fraction(1262983, 10) and abs(float(g[first + 3]) - 126.299) < 2.5e-4
    assert float(g[first + 3]) - float(lo / 1000) > 4.5e-4 and float((lo + 1) / 1000) - float(g[first + 3]) > 4.5e-4
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M32_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        if isinstance(lo, int):
            # windows on the grid 10^-3, no zero within 2.5·10^-4 of a grid point
            assert 2.5e-4 < float(gam) - lo / 1000 < 1e-3 - 2.5e-4
        assert lo / 1000 <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / 1000
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M32_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M32_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M32_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 129
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 129 >= 0.2 and 129 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m32_files_are_current():
    for name, fn in C.M32_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M33 = Track 2 untricies (N(334) for ζ)


def test_m33_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M33_CFG, C.ZETA_M33_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(146, 161)]
    prev_T, prev_F, first, k0 = mp.mpf(313), C.Fraction(313), 1, 147
    m31_last = C.ZETA_M31_CFG["big146"]
    # the gammas of the generator agree with mpmath, and the chain continues the M31 one
    assert abs(g[first - 1] - C.M31_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M33_GAMMAS["zeta"], g[first:]))
    assert len(C.M33_GAMMAS["zeta"]) == len(zs) == 13
    assert cfg[f"big{k0}"][0] <= C.Fraction(313) * D and cfg[f"big{k0}"][0] < m31_last[1]
    assert C.ZETA_M31_ZEROS[-1][3] == "313"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M33_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M33_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M33_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M33_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 334
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 334 >= 0.2 and 334 - g[-2] >= 0.2


def test_generated_m33_files_are_current():
    for name, fn in C.M33_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M34 = Track 2 duotricies (N(138) for χ₋₄)


def test_m34_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M34_CFG, C.CHI4_M34_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (127.9594, 129.8856, 131.0936, 132.1436, 133.7442, 135.4908, 136.5473, 138.4573)]
    prev_T, prev_F, first, k0 = mp.mpf(129), C.Fraction(129), 1, 71
    m32_last = C.CHI4_M32_CFG["big70"]
    # the gammas of the generator agree with mpmath, and the chain continues the M32 one
    assert abs(g[0] - C.M32_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M34_GAMMAS["chi4"], g[first:]))
    assert len(C.M34_GAMMAS["chi4"]) == len(zs) == 6
    assert cfg[f"big{k0}"][0] <= C.Fraction(129) * D and cfg[f"big{k0}"][0] < m32_last[1]
    assert C.CHI4_M32_ZEROS[-1][3] == "129"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M34_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # the chunks cover the pieces in order, each with at most M34_CHUNK_CAP leaves
            # (or a single piece)
            ch = C._chunks_max(rc, C.M34_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M34_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 138
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 138 >= 0.2 and 138 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1


def test_generated_m34_files_are_current():
    for name, fn in C.M34_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M35 = Track 2 tertricies (N(353) for ζ)


def test_m35_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M35_CFG, C.ZETA_M35_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(159, 173)]
    prev_T, prev_F, first, k0 = mp.mpf(334), C.Fraction(334), 1, 160
    m33_last = C.ZETA_M33_CFG["big159"]
    # the gammas of the generator agree with mpmath, and the chain continues the M33 one
    assert abs(g[first - 1] - C.M33_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M35_GAMMAS["zeta"], g[first:]))
    assert len(C.M35_GAMMAS["zeta"]) == len(zs) == 12
    assert cfg[f"big{k0}"][0] <= C.Fraction(334) * D and cfg[f"big{k0}"][0] < m33_last[1]
    assert C.ZETA_M33_ZEROS[-1][3] == "334"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M35_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M35_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M35_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M35_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 353
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 353 >= 0.2 and 353 - g[-2] >= 0.2


def test_generated_m35_files_are_current():
    for name, fn in C.M35_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M36 = Track 2 quattuortricies (N(143) for χ₋₄)


def test_m36_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M36_CFG, C.CHI4_M36_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (136.5473, 138.4573, 138.7502, 141.2536, 142.3944, 143.3291)]
    prev_T, prev_F, first, k0 = mp.mpf(138), C.Fraction(138), 1, 77
    m34_last = C.CHI4_M34_CFG["big76"]
    # the gammas of the generator agree with mpmath, and the chain continues the M34 one
    assert abs(g[0] - C.M34_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M36_GAMMAS["chi4"], g[first:]))
    assert len(C.M36_GAMMAS["chi4"]) == len(zs) == 4
    assert cfg[f"big{k0}"][0] <= C.Fraction(138) * D and cfg[f"big{k0}"][0] < m34_last[1]
    assert C.CHI4_M34_ZEROS[-1][3] == "138"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M36_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M36_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M36_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M36_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 143
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 143 >= 0.2 and 143 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1
    # with N - 1 the condition fails on the top corner (N is the smallest value)
    assert abs(mp.log((N - mp.mpf(3) / 4) / (N - mp.mpf(1) / 4))) * (1 + top) > 1


def test_generated_m36_files_are_current():
    for name, fn in C.M36_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M37 = Track 2 quintricies (N(367) for ζ)


def test_m37_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M37_CFG, C.ZETA_M37_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(171, 182)]
    prev_T, prev_F, first, k0 = mp.mpf(353), C.Fraction(353), 1, 172
    m35_last = C.ZETA_M35_CFG["big171"]
    # the gammas of the generator agree with mpmath, and the chain continues the M35 one
    assert abs(g[first - 1] - C.M35_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M37_GAMMAS["zeta"], g[first:]))
    assert len(C.M37_GAMMAS["zeta"]) == len(zs) == 9
    assert cfg[f"big{k0}"][0] <= C.Fraction(353) * D and cfg[f"big{k0}"][0] < m35_last[1]
    assert C.ZETA_M35_ZEROS[-1][3] == "353"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M37_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M37_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M37_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M37_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 367
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 367 >= 0.2 and 367 - g[-2] >= 0.2


def test_generated_m37_files_are_current():
    for name, fn in C.M37_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M38 = Track 2 sextricies (N(147) for χ₋₄)


def test_m38_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M38_CFG, C.CHI4_M38_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (142.3944, 143.3291, 144.9782, 146.5220, 147.9345)]
    prev_T, prev_F, first, k0 = mp.mpf(143), C.Fraction(143), 1, 81
    m36_last = C.CHI4_M36_CFG["big80"]
    # the gammas of the generator agree with mpmath, and the chain continues the M36 one
    assert abs(g[0] - C.M36_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M38_GAMMAS["chi4"], g[first:]))
    assert len(C.M38_GAMMAS["chi4"]) == len(zs) == 3
    assert cfg[f"big{k0}"][0] <= C.Fraction(143) * D and cfg[f"big{k0}"][0] < m36_last[1]
    assert C.CHI4_M36_ZEROS[-1][3] == "143"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M38_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M38_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M38_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M38_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 147
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 147 >= 0.2 and 147 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1
    # with N - 1 the condition fails on the top corner (N is the smallest value)
    assert abs(mp.log((N - mp.mpf(3) / 4) / (N - mp.mpf(1) / 4))) * (1 + top) > 1


def test_generated_m38_files_are_current():
    for name, fn in C.M38_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M39 = Track 2 septentricies (N(375) for ζ)


def test_m39_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.ZETA_M39_CFG, C.ZETA_M39_ZEROS, C.zeta1_mp
    g = [mp.im(mp.zetazero(n)) for n in range(180, 187)]
    prev_T, prev_F, first, k0 = mp.mpf(367), C.Fraction(367), 1, 181
    m37_last = C.ZETA_M37_CFG["big180"]
    # the gammas of the generator agree with mpmath, and the chain continues the M37 one
    assert abs(g[first - 1] - C.M37_GAMMAS["zeta"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M39_GAMMAS["zeta"], g[first:]))
    assert len(C.M39_GAMMAS["zeta"]) == len(zs) == 5
    assert cfg[f"big{k0}"][0] <= C.Fraction(367) * D and cfg[f"big{k0}"][0] < m37_last[1]
    assert C.ZETA_M37_ZEROS[-1][3] == "367"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M39_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("zeta", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M39_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M39_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M39_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 375
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 375 >= 0.2 and 375 - g[-2] >= 0.2


def test_generated_m39_files_are_current():
    for name, fn in C.M39_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M40 = Track 2 octotricies (N(150) for χ₋₄)


def test_m40_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M40_CFG, C.CHI4_M40_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (146.5220, 147.9345, 149.1885, 150.2964)]
    prev_T, prev_F, first, k0 = mp.mpf(147), C.Fraction(147), 1, 84
    m38_last = C.CHI4_M38_CFG["big83"]
    # the gammas of the generator agree with mpmath, and the chain continues the M38 one
    assert abs(g[0] - C.M38_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M40_GAMMAS["chi4"], g[first:]))
    assert len(C.M40_GAMMAS["chi4"]) == len(zs) == 2
    assert cfg[f"big{k0}"][0] <= C.Fraction(147) * D and cfg[f"big{k0}"][0] < m38_last[1]
    assert C.CHI4_M38_ZEROS[-1][3] == "147"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M40_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M40_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M40_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M40_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 150
    # the final height lies at least 0.2 below the next zero and 0.2 above the last one
    assert g[-1] - 150 >= 0.2 and 150 - g[-2] >= 0.2
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1
    # with N - 1 the condition fails on the top corner (N is the smallest value)
    assert abs(mp.log((N - mp.mpf(3) / 4) / (N - mp.mpf(1) / 4))) * (1 + top) > 1


def test_generated_m40_files_are_current():
    for name, fn in C.M40_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M41 = Track 2 novotricies (N(153) for χ₋₄)


def test_m41_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M41_CFG, C.CHI4_M41_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (149.1885, 150.2964, 151.9620, 153.6996)]
    prev_T, prev_F, first, k0 = mp.mpf(150), C.Fraction(150), 1, 86
    m40_last = C.CHI4_M40_CFG["big85"]
    # the gammas of the generator agree with mpmath, and the chain continues the M40 one
    assert abs(g[0] - C.M40_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M41_GAMMAS["chi4"], g[first:]))
    assert len(C.M41_GAMMAS["chi4"]) == len(zs) == 2
    assert cfg[f"big{k0}"][0] <= C.Fraction(150) * D and cfg[f"big{k0}"][0] < m40_last[1]
    assert C.CHI4_M40_ZEROS[-1][3] == "150"
    # every thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M41_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M41_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M41_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M41_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 153
    # the final height lies at least 0.6 below the next zero and 0.6 above the last one
    assert g[-1] - 153 >= 0.6 and 153 - g[-2] >= 0.6
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1
    # with N - 1 the condition fails on the top corner (N is the smallest value)
    assert abs(mp.log((N - mp.mpf(3) / 4) / (N - mp.mpf(1) / 4))) * (1 + top) > 1


def test_generated_m41_files_are_current():
    for name, fn in C.M41_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"


# ---------------------------------------------------------------- M42 = Track 2 quadragies (N(154) for χ₋₄)


def test_m42_certificates():
    mp.mp.prec = 80
    cfg, zs, f = C.CHI4_M42_CFG, C.CHI4_M42_ZEROS, C.lchi4_mp
    g = [mp.im(mp.findroot(C.lchi4_mp, mp.mpc(0.5, t)))
         for t in (151.9620, 153.6996, 154.5755)]
    prev_T, prev_F, first, k0 = mp.mpf(153), C.Fraction(153), 1, 88
    m41_last = C.CHI4_M41_CFG["big87"]
    # the gammas of the generator agree with mpmath, and the chain continues the M41 one
    assert abs(g[0] - C.M41_GAMMAS["chi4"][-1]) < 1e-9
    assert all(abs(a - b) < 1e-9 for a, b in zip(C.M42_GAMMAS["chi4"], g[first:]))
    assert len(C.M42_GAMMAS["chi4"]) == len(zs) == 1
    assert cfg[f"big{k0}"][0] <= C.Fraction(153) * D and cfg[f"big{k0}"][0] < m41_last[1]
    assert C.CHI4_M41_ZEROS[-1][3] == "153"
    # the thin rectangle spans its whole window (the margin 10^-3, clipped to the window)
    assert C.M42_MARGINS == {k: C.Fraction(1, 1000) for k in range(k0, k0 + len(zs))}
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = k0 + i
        big, thin = cfg[f"big{k}"], cfg[f"thin{k}"]
        gam = g[first + i]
        # windows of width 10^-3 with lower ends on the grid 10^-4, no zero within 2.5·10^-4 of an end
        assert (C.Fraction(lo) * 10).denominator == 1
        assert 2.5e-4 < float(gam) - float(C.Fraction(lo) / 1000) < 1e-3 - 2.5e-4
        assert lo / C.Fraction(1000) <= thin[0] / D < gam < thin[1] / D <= (lo + 1) / C.Fraction(1000)
        assert thin[1] - thin[0] > (C.Fraction(1, 1000) - C.Fraction(1, 10 ** 5)) * D
        assert big[0] <= thin[0] and thin[1] <= big[1]
        # exact rational chain heights
        assert big[0] <= prev_F * D and C.Fraction(Tk) * D < big[1]
        assert prev_T < gam <= mp.mpf(Tk)
        assert g[first + i - 1] * D < big[0] and big[1] < g[first + i + 1] * D
        prev_T, prev_F = mp.mpf(Tk), C.Fraction(Tk)
        for which in (f"big{k}", f"thin{k}"):
            rc = C.m2_rect("chi4", which, cfg)
            assert rc["X0"] == 0 and rc["X1"] == D and C.cyclic_step_sum(rc["labels"]) == 8
            # one piece per chunk (M42_CHUNK_CAP = 1), in order
            ch = C._chunks_max(rc, C.M42_CHUNK_CAP)
            assert [c[0] for c in ch] == [0] + [a + n for a, n, _ in ch[:-1]]
            assert sum(n for _, n, _ in ch) == len(rc["trees"])
            assert all(lv <= C.M42_CHUNK_CAP or n == 1 for _, n, lv in ch)
            tour = C.itour(rc)
            for j in range(len(tour)):
                a = tour[j]
                v = complex(f(complex(a[0] / D, a[1] / D)))
                lab = rc["labels"][j]
                assert C.DIR_RE[lab] * v.real + C.DIR_IM[lab] * v.imag > 0
    assert prev_F == 154
    # the final height lies at least 0.5 below the next zero and 0.3 above the last one
    assert g[-1] - 154 >= 0.5 and 154 - g[-2] >= 0.3
    # the φ-series condition |log((N + 1/4)/(N + 3/4))| (|1 - σ| + |t|) ≤ 1 on the top corner
    N, top = cfg["N"], cfg[f"big{k0 + len(zs) - 1}"][1] / mp.mpf(D)
    assert abs(mp.log((N + mp.mpf(1) / 4) / (N + mp.mpf(3) / 4))) * (1 + top) <= 1
    # with N - 1 the condition fails on the top corner (N is the smallest value)
    assert abs(mp.log((N - mp.mpf(3) / 4) / (N - mp.mpf(1) / 4))) * (1 + top) > 1


def test_generated_m42_files_are_current():
    for name, fn in C.M42_FILES:
        path = C.LEAN_DIR / f"{name}.lean"
        assert path.exists()
        assert fn()[0] == path.read_text(), f"{name}.lean is stale: run python -m riemann_lab.lean_cert"
