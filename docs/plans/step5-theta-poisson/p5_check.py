"""P5: numerics on the theta kernels of chi_{-4} and of the controls O-FE, DH, O8c.

All numbers are uncertified mpmath floats (dps 30). Nothing here is Arb-certified.

Normalisations (checked below):
  theta(t)   = sum_{n>=1} n chi_{-4}(n) exp(-pi n^2 t / 4)          (= eta(i t)^3)
  Lambda(s)  = (4/pi)^w Gamma(w) L(s, chi_{-4}),  w = (s+1)/2
             = int_0^oo theta(t) t^w dt/t        (no factor 1/2: the sum is over n >= 1)
  theta(1/t) = t^{3/2} theta(t).
  O-FE:  G = L (1+p^{b-s})(1+p^{1-b-s}),  Lambda_G = p^{s-1/2} (1+p^{b-s})(1+p^{1-b-s}) Lambda,
         K_G(t) = p^{-3/2} theta(t/p^2) + C theta(t) + p^{3/2} theta(p^2 t),  C = p^{b-1/2}+p^{1/2-b}.
  DH:    f = ((1-i k)/2) L(s,chi_5) + ((1+i k)/2) L(s,conj chi_5), chi_5(2) = i,
         coefficients a(n) = 1, k, -k, -1, 0 for n = 1,2,3,4,0 mod 5,
         theta_DH(t) = sum n a(n) exp(-pi n^2 t/5),  Lambda_DH = (5/pi)^w Gamma(w) f(s).
  O8c:   Lambda_P = Lambda * P,  P = prod over {rho0, 1-rho0, conj} / [(s-ra)(s-conj ra)(s-rb)(s-conj rb)],
         ra, rb the first two zeros of L(s,chi_{-4}) (on the line), rho0 = b0 + i gamma_a.
         P = 1 + sum_j A_j/(s - r_j), and Lambda/(s-r) has kernel g_r/2 with
         g_r(t) = t^{-a} int_t^oo theta(u) u^{a-1} du,  a = (r+1)/2  (Lambda(r) = 0 makes g_r decay at 0).
         K_P = theta + Re(A_a g_a) + Re(A_b g_b).  Not a theta series (L*P is not a Dirichlet series).
  Polya kernel: Phi(u) = 2 e^{3u/2} K(e^{2u}),  Xi(z) = Lambda(1/2+iz) = int_R Phi(u) e^{izu} du,
         b_m = int_0^oo u^{2m} Phi(u) du,  Turan: T_m = b_m^2 - (2m-1)/(2m+1) b_{m-1} b_{m+1}.
Everything is computed on the log grid x = log t in [-9, 9] (wide enough for the p^{+-2} dilates of O-FE); integrals over x use the trapezoid rule
(spectrally accurate: the integrands are analytic in |Im x| < pi/2 and decay double-exponentially).
"""
import functools
import mpmath as mp

mp.mp.dps = 30
JMAX = 7
P_OFE, B_OFE = 5, mp.mpf("0.8")
KAPPA = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
B0_O8C = mp.mpf("0.75")
XGRID_H = mp.mpf("0.04")
XGRID = [mp.mpf(-9) + i * XGRID_H for i in range(451)]


def chi4(n):
    return (0, 1, 0, -1)[n % 4]


def dh_coef(n):
    return (0, 1, KAPPA, -KAPPA, -1)[n % 5]


@functools.lru_cache(None)
def stirling2(n, k):
    if n == k:
        return 1
    if k == 0 or k > n:
        return 0
    return k * stirling2(n - 1, k) + stirling2(n - 1, k - 1)


@functools.lru_cache(None)
def stirling1(n, k):  # signed
    if n == k:
        return 1
    if k == 0 or k > n:
        return 0
    return stirling1(n - 1, k - 1) - (n - 1) * stirling1(n - 1, k)


def _direct(coef, q, t, jmax, nmax=None):
    """D^j sum n coef(n) exp(-pi n^2 t/q), j = 0..jmax, D = t d/dt (direct series)."""
    out = [mp.mpf(0)] * (jmax + 1)
    n = 1
    while True:
        c = coef(n)
        x = mp.pi * n * n * t / q
        if x > mp.pi * t / q + 120 + 10 * jmax and nmax is None:  # relative cutoff
            break
        if nmax is not None and n > nmax:
            break
        if c != 0:
            e = n * c * mp.exp(-x)
            for j in range(jmax + 1):
                out[j] += e * sum(stirling2(j, k) * (-x) ** k for k in range(j + 1))
        n += 1
    return out


def theta_D(coef, q, t, jmax=JMAX):
    """D^j theta(t), using theta(t) = t^{-3/2} theta(1/t) when t < 1."""
    if t >= 1:
        return _direct(coef, q, t, jmax)
    h = _direct(coef, q, 1 / t, jmax)
    pre = t ** mp.mpf(-1.5)
    # D^j f(t) = t^{-3/2} [(-3/2 - D)^j h](1/t)
    return [pre * sum(mp.binomial(j, i) * mp.mpf(-1.5) ** (j - i) * (-1) ** i * h[i]
                      for i in range(j + 1)) for j in range(jmax + 1)]


def K_chi4(t, jmax=JMAX):
    return theta_D(chi4, 4, t, jmax)


def K_dh(t, jmax=JMAX):
    return theta_D(dh_coef, 5, t, jmax)


def K_ofe(t, jmax=JMAX, p=P_OFE, b=B_OFE):
    C = mp.mpf(p) ** (b - mp.mpf(1) / 2) + mp.mpf(p) ** (mp.mpf(1) / 2 - b)
    lo, mid, hi = K_chi4(t / p**2, jmax), K_chi4(t, jmax), K_chi4(p**2 * t, jmax)
    return [mp.mpf(p) ** -1.5 * lo[j] + C * mid[j] + mp.mpf(p) ** 1.5 * hi[j] for j in range(jmax + 1)]


# ---------------- O8c ----------------
def Lam(s):
    w = (s + 1) / 2
    return (4 / mp.pi) ** w * mp.gamma(w) * mp.dirichlet(s, [0, 1, 0, -1])


def Lam_dh(s):
    w = (s + 1) / 2
    return (5 / mp.pi) ** w * mp.gamma(w) * mp.dirichlet(s, [0, 1, KAPPA, -KAPPA, -1])


@functools.lru_cache(None)
def o8c_data(b0=B0_O8C):
    ga = mp.findroot(lambda g: mp.re(Lam(mp.mpf(1) / 2 + 1j * g)), mp.mpf("6.0209"))
    gb = mp.findroot(lambda g: mp.re(Lam(mp.mpf(1) / 2 + 1j * g)), mp.mpf("10.2438"))
    ra, rb = mp.mpf(1) / 2 + 1j * ga, mp.mpf(1) / 2 + 1j * gb
    rho0 = b0 + 1j * ga
    zeros = [rho0, 1 - rho0, mp.conj(rho0), 1 - mp.conj(rho0)]
    poles = [ra, mp.conj(ra), rb, mp.conj(rb)]

    def P(s):
        num = mp.fprod([s - z for z in zeros])
        den = mp.fprod([s - r for r in poles])
        return num / den

    def resid(r):
        return mp.fprod([r - z for z in zeros]) / mp.fprod([r - q for q in poles if q != r])

    return ga, gb, P, [(ra, resid(ra)), (rb, resid(rb))]


@functools.lru_cache(None)
def o8c_grid(b0=B0_O8C):
    """K_P and D^j K_P on XGRID (list of lists)."""
    ga, gb, P, res = o8c_data(b0)
    ts = [mp.exp(x) for x in XGRID]
    th = [K_chi4(t) for t in ts]
    out = [list(v) for v in th]
    i1 = next(i for i, t in enumerate(ts) if t >= 1)
    for r, A in res:
        a = (r + 1) / 2
        f = lambda u: theta_D(chi4, 4, u, 0)[0] * u ** (a - 1)
        I = [None] * len(ts)
        # t >= 1: I(t) = int_t^oo ; t < 1: I(t) = -int_0^t  (uses Lambda(r) = 0)
        I[-1] = mp.quad(f, [ts[-1], mp.inf])
        for i in range(len(ts) - 2, i1 - 1, -1):
            I[i] = I[i + 1] + mp.quad(f, [ts[i], ts[i + 1]])
        acc = -mp.quad(f, [0, ts[0]])
        I[0] = acc
        for i in range(1, i1):
            acc -= mp.quad(f, [ts[i - 1], ts[i]])
            I[i] = acc
        for i, t in enumerate(ts):
            g = t ** (-a) * I[i]
            Dth = th[i]
            for k in range(JMAX + 1):
                Dg = (-a) ** k * g - sum((-a) ** (k - 1 - j) * Dth[j] for j in range(k))
                out[i][k] += mp.re(A * Dg)
    return out


# ---------------- grid analysis ----------------
KERNELS = {"chi4": K_chi4, "OFE": K_ofe, "DH": K_dh}


@functools.lru_cache(None)
def grid(name):
    if name == "O8c":
        return o8c_grid()
    return [KERNELS[name](mp.exp(x)) for x in XGRID]


def mellin(name, s):
    w = (s + 1) / 2
    return XGRID_H * mp.fsum(v[0] * mp.exp(w * x) for x, v in zip(XGRID, grid(name)))


def completed(name, s):
    if name == "chi4":
        return Lam(s)
    if name == "DH":
        return Lam_dh(s)
    if name == "OFE":
        p, b = P_OFE, B_OFE
        return mp.mpf(p) ** (s - mp.mpf(1) / 2) * (1 + p ** (b - s)) * (1 + p ** (1 - b - s)) * Lam(s)
    if name == "O8c":
        return o8c_data()[2](s) * Lam(s)


def cm_sign_changes(name, k):
    """sign changes of (-d/dt)^k K on XGRID; t^k K^(k) = sum_j s(k,j) D^j K."""
    vals = [(-1) ** k * sum(stirling1(k, j) * v[j] for j in range(k + 1)) for v in grid(name)]
    ch = [mp.exp((XGRID[i] + XGRID[i + 1]) / 2) for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0]
    return ch


def logconc(name):
    """max over grid of D^2 log K = (K D^2K - (DK)^2)/K^2 (<= 0 means log-concave in log t)."""
    return [(v[0] * v[2] - v[1] ** 2) / v[0] ** 2 for v in grid(name)]


def moments(name, mmax=12):
    # b_m = (1/2) int_R u^{2m} Phi(u) du = (1/2) int (x/2)^{2m} e^{3x/4} K(e^x) dx
    g = grid(name)
    return [XGRID_H / 2 * mp.fsum((x / 2) ** (2 * m) * mp.exp(3 * x / 4) * v[0] for x, v in zip(XGRID, g))
            for m in range(mmax + 1)]


def turan(name, mmax=12):
    b = moments(name, mmax)
    return [(b[m] ** 2 - mp.mpf(2 * m - 1) / (2 * m + 1) * b[m - 1] * b[m + 1]) / b[m] ** 2
            for m in range(1, mmax)]


# ---------------- pytest-style checks (< 30 s) ----------------
def test_transformation_laws():
    for coef, q in ((chi4, 4), (dh_coef, 5)):
        for t in (mp.mpf("0.3"), mp.mpf("0.55"), mp.mpf("0.9")):
            lhs = _direct(coef, q, 1 / t, 0, nmax=200)[0]
            rhs = t ** 1.5 * _direct(coef, q, t, 0, nmax=200)[0]
            assert abs(lhs - rhs) < mp.mpf("1e-12") * abs(rhs)
    for t in (mp.mpf("0.3"), mp.mpf("2.1")):
        assert abs(K_ofe(1 / t, 0)[0] - t ** 1.5 * K_ofe(t, 0)[0]) < mp.mpf("1e-12") * K_ofe(1 / t, 0)[0]


def test_eta_cubed():
    for t in (mp.mpf("0.7"), mp.mpf("1.3")):
        eta3 = (mp.exp(-mp.pi * t / 12) * mp.nprod(lambda n: 1 - mp.exp(-2 * mp.pi * n * t), [1, mp.inf])) ** 3
        assert abs(K_chi4(t, 0)[0] - eta3) < mp.mpf("1e-20")


def test_mellin():
    for name in ("chi4", "OFE", "DH", "O8c"):
        for s in (mp.mpf(2), mp.mpc("0.3", "1.7")):
            a, b = mellin(name, s), completed(name, s)
            assert abs(a - b) < mp.mpf("1e-12") * abs(b), (name, s, a, b)


def test_positivity_and_shape():
    for name in ("chi4", "OFE", "DH", "O8c"):
        assert all(v[0] > 0 for v in grid(name)), name
    assert max(logconc("chi4")) < 0
    assert max(logconc("DH")) < 0
    assert max(logconc("OFE")) > 0      # O-FE kernel is not log-concave in log t
    for k in range(1, 7):
        assert len(cm_sign_changes("chi4", k)) == k


def test_turan_low_order():
    for name in ("chi4", "OFE", "DH", "O8c"):
        assert all(x > 0 for x in turan(name, 8)), name


def laguerre(name, zs):
    """(log Lambda)''(1/2+iz) on real z; Laguerre inequality Xi'^2 - Xi Xi'' >= 0  <=>  this is >= 0."""
    f = lambda s: completed(name, s)
    out = []
    for z in zs:
        s = mp.mpf(1) / 2 + 1j * z
        d0, d1, d2 = mp.diff(f, s, 0), mp.diff(f, s, 1), mp.diff(f, s, 2)
        out.append(mp.re((d2 * d0 - d1 ** 2) / d0 ** 2))
    return out


def report_laguerre():
    mp.mp.dps = 20
    wins = {"chi4": [mp.mpf(k) / 4 for k in range(0, 121)], "OFE": [mp.mpf(k) / 20 for k in range(1, 121)],
            "O8c": [mp.mpf(k) / 10 for k in range(1, 121)], "DH": [80 + mp.mpf(k) / 10 for k in range(0, 101)]}
    for name, zs in wins.items():
        v = laguerre(name, zs)
        bad = [mp.nstr(z, 5) for z, x in zip(zs, v) if x < 0]
        print(f"  Laguerre {name} z in [{mp.nstr(zs[0],4)},{mp.nstr(zs[-1],4)}]: min {mp.nstr(min(v),4)},"
              f" fails at {len(bad)} pts", (bad[0], bad[-1]) if bad else "")
    mp.mp.dps = 30


def report():
    names = ("chi4", "OFE", "DH", "O8c")
    print("kappa =", mp.nstr(KAPPA, 15), " O8c zeros:", [mp.nstr(z, 12) for z in o8c_data()[:2]])
    for name in names:
        print(f"\n== {name}")
        for s in (mp.mpf(2), mp.mpc("0.3", "1.7")):
            a, b = mellin(name, s), completed(name, s)
            print(f"  Mellin at s={s}: rel err {mp.nstr(abs(a-b)/abs(b), 3)}")
        g = grid(name)
        print("  min K/(t^{-3/4}) sign:", all(v[0] > 0 for v in g))
        for k in range(1, 7):
            ch = cm_sign_changes(name, k)
            print(f"  (-d/dt)^{k} K: {len(ch)} sign changes at t ~", [mp.nstr(c, 4) for c in ch])
        lc = logconc(name)
        pos = [mp.nstr(mp.exp(x), 4) for x, v in zip(XGRID, lc) if v > 0]
        print("  max D^2 log K =", mp.nstr(max(lc), 5), " positive at t in", (pos[0], pos[-1]) if pos else None)
        print("  Turan T_m/b_m^2, m=1..11:", [mp.nstr(x, 4) for x in turan(name, 12)])
        print("  moments b_0..b_4:", [mp.nstr(x, 8) for x in moments(name, 4)])


if __name__ == "__main__":
    report()
    print("\n== first Laguerre inequality on windows of the real z-axis (finite windows, class (d))")
    report_laguerre()
