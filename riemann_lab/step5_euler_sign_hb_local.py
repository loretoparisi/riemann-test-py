"""Step 5 / obstruction O6, candidate hb_local: local Euler-factor Hermite-Biehler / Pick structure (numerics, not proof).

Completed function for chi = chi_{-4} (odd, conductor 4, root number +1):
    Lam(s) = (4/pi)^(s/2) Gamma((s+1)/2) L(s, chi),   Lam(s) = Lam(1 - s),  entire of order 1.
The correct completed log-derivative is
    G(s) = Lam'/Lam(s) = (1/2) log(4/pi) + (1/2) psi((s+1)/2) + L'/L(s, chi)
and Hadamard gives Re G(s) = sum_rho Re 1/(s - rho) (zeros in 0 < Re < 1).  [The brief's expression
-L'/L - (1/2)log(4/pi) - (1/2)psi((s+1)/2) is -G; its positivity is the wrong sign.]

  * Re G > 0 on Re s > 1/2  <=>  GRH (Lagarias-type; Hermite-Biehler property of E(z) = Lam(1/2 - iz)).
  * Re G > 0 on Re s >= 1 unconditionally (all zeros have beta < 1: zero-free line, i.e. the Euler product).
  * Euler product + archimedean only, no zeros: |L'/L(s)| <= sum_{n odd} Lambda(n) n^-sigma, so Re G > 0 wherever
    A(s) := (1/2)log(4/pi) + (1/2) Re psi((s+1)/2) > E(sigma) := -zeta'/zeta(sigma) - log2/(2^sigma - 1).
    This region {sigma > sigma1(t)} has sigma1(t) > 1 always and sigma1(t) -> 1 only as t -> infinity.
  * Real axis (unconditional, blind): L(sigma, chi) = E[1/(1 + e^{-2X})], X ~ Gamma(sigma, 1), so L > 0 and L' > 0
    for every sigma > 0, hence -L'/L(sigma) < 0; and Lam is increasing on (1/2, inf) because its theta kernel
    sum chi(n) n e^{-pi n^2 y/4} = e^{-pi y/4} prod (1 - e^{-2 pi k y})^3 > 0 (Jacobi, eta^3).  The DH function satisfies
    the analogous real-axis statements too (its generating function is positive), so these are BLIND.

Planted model: Lam_pl(s) = Lam(s) (s-rho)(s-conj rho)(s-1+rho)(s-1+conj rho) (entire, order 1, same functional
equation, real on R, no Euler product), so Re G_pl = Re G + sum of the 4 planted Re 1/(s - rho_j).
DH: f(s) = 5^-s [zeta(s,1/5) + k zeta(s,2/5) - k zeta(s,3/5) - zeta(s,4/5)], Lam_DH = (5/pi)^(s/2) Gamma((s+1)/2) f(s).
"""
from __future__ import annotations

import mpmath as mp

from .converse import dh_kappa, dh_zero

def _arch(s, q):
    return mp.log(mp.mpf(q) / mp.pi) / 2 + mp.digamma((s + 1) / 2) / 2


def L_chi4(s, k: int = 0):
    """k-th s-derivative of L(s, chi_{-4}) = 4^-s (zeta(s,1/4) - zeta(s,3/4))."""
    s = mp.mpc(s)
    f = lambda z: mp.power(4, -z) * (mp.zeta(z, mp.mpf(1) / 4) - mp.zeta(z, mp.mpf(3) / 4))
    if k == 0:
        return f(s)
    # exact derivative via Hurwitz derivatives
    a, b = mp.zeta(s, mp.mpf(1) / 4), mp.zeta(s, mp.mpf(3) / 4)
    da, db = mp.zeta(s, mp.mpf(1) / 4, 1), mp.zeta(s, mp.mpf(3) / 4, 1)
    return mp.power(4, -s) * ((da - db) - mp.log(4) * (a - b))


def G_chi4(s, planted=()):
    """Lam'/Lam(s) for chi_{-4}, with optional planted quadruples [(beta0, gamma)]."""
    s = mp.mpc(s)
    g = _arch(s, 4) + L_chi4(s, 1) / L_chi4(s)
    for b, t in planted:
        rho = mp.mpc(b, t)
        for r in (rho, mp.conj(rho), 1 - rho, 1 - mp.conj(rho)):
            g += 1 / (s - r)
    return g


def dh_f_d(s):
    """(f(s), f'(s)) for the Davenport-Heilbronn function."""
    s = mp.mpc(s)
    k = dh_kappa()
    co = [(mp.mpf(1) / 5, 1), (mp.mpf(2) / 5, k), (mp.mpf(3) / 5, -k), (mp.mpf(4) / 5, -1)]
    S = sum(c * mp.zeta(s, a) for a, c in co)
    dS = sum(c * mp.zeta(s, a, 1) for a, c in co)
    p = mp.power(5, -s)
    return p * S, p * (dS - mp.log(5) * S)


def G_dh(s):
    f, df = dh_f_d(s)
    return _arch(mp.mpc(s), 5) + df / f


# ------------------------------------------------------------------ Euler-product + archimedean only region
def euler_majorant(sigma):
    """E(sigma) = sum_{n odd} Lambda(n) n^-sigma = -zeta'/zeta(sigma) - log 2/(2^sigma - 1), sigma > 1."""
    sigma = mp.mpf(sigma)
    return -mp.zeta(sigma, 1, 1) / mp.zeta(sigma) - mp.log(2) / (mp.power(2, sigma) - 1)


def sigma1(t):
    """Smallest sigma > 1 with A(sigma + it) > E(sigma): Euler+archimedean-only positivity of Re Lam'/Lam."""
    h = lambda x: mp.re(_arch(mp.mpc(x, t), 4)) - euler_majorant(x)
    lo, hi = mp.mpf(1) + mp.mpf(10) ** -12, mp.mpf(2)
    while h(hi) <= 0:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if h(mid) <= 0 else (lo, mid)
    return hi


# ------------------------------------------------------------------ grids
def min_re_grid(G, sigmas, ts):
    best = (mp.inf, None)
    for x in sigmas:
        for t in ts:
            v = mp.re(G(mp.mpc(x, t)))
            if v < best[0]:
                best = (v, (x, t))
    return best


def neg_extent_along(G, t, lo=0.5005, hi=1.2, n=140):
    """(min sigma, max sigma) of grid points on Im s = t, lo < sigma < hi, with Re G < 0 (None if none)."""
    xs = [lo + (hi - lo) * j / n for j in range(n + 1)]
    neg = [x for x in xs if mp.re(G(mp.mpc(x, t))) < 0]
    return (min(neg), max(neg)) if neg else None


def real_axis_chi4(sigmas):
    """[(sigma, L, L', Lam'/Lam)] on the real axis."""
    out = []
    for x in sigmas:
        L = mp.re(L_chi4(x)); dL = mp.re(L_chi4(x, 1))
        out.append((x, L, dL, mp.re(G_chi4(x))))
    return out


def dh_real_axis(sigmas):
    out = []
    for x in sigmas:
        f, df = dh_f_d(x)
        out.append((x, mp.re(f), mp.re(df), mp.re(G_dh(x))))
    return out


def eta3_product(y, kmax=200):
    """e^{-pi y/4} prod_k (1 - e^{-2 pi k y})^3 (Jacobi: equals sum chi_{-4}(n) n e^{-pi n^2 y/4})."""
    return mp.exp(-mp.pi * y / 4) * mp.fprod((1 - mp.exp(-2 * mp.pi * k * y)) ** 3 for k in range(1, kmax))


def theta_min(coeffs, q, ys, nmax=400):
    """min over ys of sum_n a(n) n exp(-pi n^2 y / q), a periodic mod q given by coeffs[n % q]."""
    m = mp.inf
    for y in ys:
        v = mp.fsum(coeffs[n % q] * n * mp.exp(-mp.pi * n * n * y / q) for n in range(1, nmax))
        m = min(m, v / mp.exp(-mp.pi * y / q))
    return m


if __name__ == "__main__":
    mp.mp.dps = 15
    print("sigma1:", [(t, mp.nstr(sigma1(t), 6)) for t in (0, 10, 100, 1e4, 1e8)])
    sig = [0.52, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.2]
    ts = [0.25 + 0.5 * j for j in range(60)]
    print("chi4 min Re G:", min_re_grid(G_chi4, sig, ts))
    for pl in [((0.8, 8.0),), ((0.6, 20.0),)]:
        Gp = lambda s, pl=pl: G_chi4(s, pl)
        print(pl, "min", min_re_grid(Gp, sig, ts), "neg extent at t=gamma", neg_extent_along(Gp, pl[0][1]))
        print("  at 0.7+i8 / 0.9+i8:", mp.re(Gp(mp.mpc(0.7, pl[0][1]))), mp.re(Gp(mp.mpc(0.9, pl[0][1]))))
    rho = dh_zero(15)
    print("DH zero", rho)
    print("DH neg extent", neg_extent_along(G_dh, float(mp.im(rho)), hi=1.0, n=100))
    print("DH at rho-0.1:", mp.re(G_dh(rho - 0.1)), " DH min grid:", min_re_grid(G_dh, [0.55, 0.7, 0.9, 1.0], [0.5 * j for j in range(61)]))
    print("real chi4:", [(x, mp.nstr(a, 6), mp.nstr(b, 6), mp.nstr(c, 6)) for x, a, b, c in real_axis_chi4([0.1, 0.5, 0.75, 1.001, 2, 5])])
    print("real DH:", [(x, mp.nstr(a, 6), mp.nstr(b, 6), mp.nstr(c, 6)) for x, a, b, c in dh_real_axis([0.1, 0.5, 0.75, 1.001, 2, 5])])
    k = dh_kappa()
    mp.mp.dps = 30
    print("theta chi4 min:", theta_min([0, 1, 0, -1], 4, [0.3, 0.5, 1, 2, 4]))
    print("theta DH min:", theta_min([0, 1, k, -k, -1], 5, [0.3, 0.5, 1, 2, 4]))
    y = mp.mpf('0.37')
    print("Jacobi check:", mp.fsum([0, 1, 0, -1][n % 4] * n * mp.exp(-mp.pi * n * n * y / 4) for n in range(1, 400)) - eta3_product(y))
    mp.mp.dps = 15
    print("chi4 at 0.7+85.7i:", mp.re(G_chi4(mp.mpc(0.7, 85.699))))
    print("planted real axis 0.75:", mp.re(G_chi4(0.75, ((0.8, 8.0),))))
