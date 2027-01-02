"""Strand P4 (LC) numerics: theta kernel positivity and midpoint log-convexity of the
counterterm energy C^E(alpha) for chi_{-4} and for the O-FE control
G(s) = L(s,chi_{-4}) (1 + p^{b0-s}) (1 + p^{1-b0-s}), p = 5, b0 = 0.8.

All numbers are UNCERTIFIED floats (python-flint acb midpoints, scipy quad).
C^E(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy,  H(s) = Gamma(s+1) (1/F(1-2s) - 1/F(1)) / s,
truncated to |y| <= Y = 20 (tail ~ y^{2sigma+1} e^{-pi y} |1/F|^2, about 1e-25 relative).

Run: python p4_check.py          (full table, about 1-2 min)
     pytest p4_check.py          (cheap checks, < 30 s)
"""
import math
import numpy as np
from scipy.integrate import quad
from flint import acb, arb, dirichlet_char

CHI = dirichlet_char(4, 3)
P, B0 = 5, 0.8
Y = 20.0
ALPHA_STAR = (1 + B0) / 2  # 0.9


def L(w):
    return w.dirichlet_l(CHI)


def Pfac(w):
    return (1 + acb(P) ** (acb(B0) - w)) * (1 + acb(P) ** (acb(1 - B0) - w))


def G(w):
    return L(w) * Pfac(w)


INV1 = {"L": 1 / L(acb(1)), "G": 1 / G(acb(1))}
FUN = {"L": L, "G": G}


def Habs2(name, alpha, y):
    s = acb(1 - alpha, y)
    w = 1 - 2 * s
    h = (s + 1).gamma() * (1 / FUN[name](w) - INV1[name]) / s
    return float(abs(h).mid()) ** 2


# zeros of L(s,chi_-4) on Re s = 1/2 up to height 2Y (sign changes of the real Lambda)
def _lam_half(t):
    s = acb(0.5, t)
    v = (acb(4 / math.pi) ** ((s + 1) / 2)) * ((s + 1) / 2).gamma() * L(s)
    return float(v.real.mid())


def zeros_L(T=2 * Y + 1, h=0.05):
    ts = np.arange(0.5, T, h)
    vs = [_lam_half(t) for t in ts]
    out = []
    for i in range(len(ts) - 1):
        if vs[i] * vs[i + 1] < 0:
            a, b, fa = ts[i], ts[i + 1], vs[i]
            for _ in range(40):
                c = 0.5 * (a + b)
                fc = _lam_half(c)
                if fa * fc < 0:
                    b = c
                else:
                    a, fa = c, fc
            out.append(0.5 * (a + b))
    return out


_ZL = None


def breakpoints(name):
    global _ZL
    if _ZL is None:
        _ZL = zeros_L()
    pts = [g / 2 for g in _ZL] + [-g / 2 for g in _ZL]  # w = 1-2s: y = -Im(rho)/2
    if name == "G":
        k = np.arange(-40, 40)
        gam = (2 * k + 1) * math.pi / math.log(P)
        pts += list(-gam / 2)
    pts = sorted(p for p in pts if abs(p) < Y)
    return [-Y] + pts + [Y]


def CE(name, alpha, eps=1e-10):
    bp = breakpoints(name)
    tot = 0.0
    for a, b in zip(bp[:-1], bp[1:]):
        v, _ = quad(lambda y: Habs2(name, alpha, y), a, b, limit=400, epsabs=eps, epsrel=1e-9)
        tot += v
    return tot / (2 * math.pi)


def residue_sum():
    """sum_k |R_k|^2 / 2 with R_k = Gamma(s_k+1) / (2 s_k G'(rho_k)), s_k = (1-rho_k)/2.
    Predicts delta * C^E(0.9 + delta) -> this limit on both sides."""
    tot = 0.0
    for k in range(-40, 40):
        rho = acb(B0, (2 * k + 1) * math.pi / math.log(P))
        sk = (1 - rho) / 2
        Gp = L(rho) * (1 + acb(P) ** (acb(1 - B0) - rho)) * math.log(P)
        R = (sk + 1).gamma() / (2 * sk * Gp)
        tot += float(abs(R).mid()) ** 2 / 2
    return tot


# --- theta kernel -------------------------------------------------------------
def theta(t, nmax=400):
    if t < 1:  # use theta(t) = t^{-3/2} theta(1/t) for fast convergence
        return t ** -1.5 * theta(1 / t, nmax)
    return theta_series(t, nmax)


def theta_series(t, nmax=400):
    n = np.arange(1, nmax)
    chi = np.where(n % 4 == 1, 1.0, np.where(n % 4 == 3, -1.0, 0.0))
    return float(np.sum(n * chi * np.exp(-math.pi * n * n * t / 4)))


def theta_eta3(t, nmax=400):
    q = math.exp(-math.pi * t / 4)
    prod = 1.0
    for n in range(1, nmax):
        prod *= (1 - q ** (8 * n)) ** 3
    return q * prod


def theta_G(t):
    return theta(t) + (P ** (1 + B0) + P ** (2 - B0)) * theta(P * P * t) + P ** 3 * theta(P ** 4 * t)


# --- pytest checks --------------------------------------------------------------
def test_theta_transformation_and_eta3():
    for t in [0.3, 0.7, 1.0, 1.9]:
        assert abs(theta_series(1 / t) - t ** 1.5 * theta_series(t)) < 1e-10 * max(1, abs(theta(t)))
        assert abs(theta_series(t) - theta_eta3(t)) < 1e-12
        assert theta(t) > 0 and theta_G(t) > 0


def test_mellin_normalisation():
    # Lambda(s) = int_0^inf theta(t) t^{(s+1)/2} dt/t  (no factor 1/2 with n >= 1)
    s = 0.3
    v, _ = quad(lambda t: theta(t) * t ** ((s + 1) / 2 - 1), 0, 60, limit=200)
    lam = (4 / math.pi) ** ((s + 1) / 2) * math.gamma((s + 1) / 2) * float(L(acb(s)).real.mid())
    assert abs(v - lam) < 1e-8
    vG, _ = quad(lambda t: theta_G(t) * t ** ((s + 1) / 2 - 1), 0, 60, limit=400, points=[1e-3, 1e-2])
    lamG = lam * (1 + P ** (B0 - s)) * (1 + P ** (1 - B0 - s))
    assert abs(vG - lamG) < 1e-6 * lamG


def test_ofe_pick_fails_only_straddling():
    c = {a: CE("G", a, eps=1e-8) for a in [0.86, 0.89, 0.92, 0.94, 0.96]}
    # both nodes on the same side of alpha* = 0.9: midpoint log-convex
    assert c[0.94] ** 2 <= c[0.92] * c[0.96]
    # straddling pair (0.86, 0.92), midpoint 0.89 finite: Pick inequality fails
    assert c[0.89] ** 2 > 5 * c[0.86] * c[0.92]


def test_residue_asymptotics():
    rs = residue_sum()
    for d in (0.005, -0.005):
        v = CE("G", ALPHA_STAR + d, eps=1e-9)
        assert abs(abs(d) * v / rs - 1) < 0.03


def main():
    import sys
    log = sys.stdout
    print("zeros of L(chi_-4) up to", 2 * Y + 1, ":", [round(z, 4) for z in zeros_L()][:8], "...", file=log)
    grid = [round(0.78 + 0.01 * i, 2) for i in range(22)]  # 0.78 .. 0.99
    cL, cG = {}, {}
    for a in grid:
        cL[a] = CE("L", a)
        if abs(a - ALPHA_STAR) > 1e-9:
            cG[a] = CE("G", a)
        print(f"alpha={a:.2f}  CE_L={cL[a]:.6e}  CE_G={cG.get(a, float('inf')):.6e}", file=log, flush=True)
    for name, c in [("L", cL), ("G", cG)]:
        keys = sorted(c)
        fails, tot = [], 0
        for i, a in enumerate(keys):
            for b in keys[i + 1:]:
                m = round((a + b) / 2, 3)
                if m in c:
                    tot += 1
                    if c[m] ** 2 > c[a] * c[b] * (1 + 1e-9):
                        fails.append((a, b, m, c[m] ** 2 / (c[a] * c[b])))
        print(f"[{name}] Pick pairs tested {tot}, failures {len(fails)}", file=log)
        for f in fails:
            print("   fail a=%.2f b=%.2f m=%.3f ratio=%.4g  straddles0.9=%s" % (*f, f[0] < 0.9 < f[1]), file=log)
    rs = residue_sum()
    print(f"residue prediction sum|R_k|^2/2 = {rs:.6e}", file=log)
    for d in [0.02, 0.01, 0.005, 0.0025]:
        for sg in (+1, -1):
            a = ALPHA_STAR + sg * d
            v = CE("G", a, eps=1e-10)
            print(f"  delta={sg*d:+.4f}  delta*CE_G={d*v:.6e}  CE_G-rs/|d|={v-rs/d:+.6e}", file=log, flush=True)


if __name__ == "__main__":
    main()
