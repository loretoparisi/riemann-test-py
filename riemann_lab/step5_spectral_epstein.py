"""Step 5 spectral search, candidate S3: lattice moduli (Epstein zeta / non-holomorphic Eisenstein series).

Numerical evidence and classification only (nothing here proves GRH, and nothing is certified).

Objects.  For tau = x + i y in the upper half plane,

    Z(s; tau) = sum'_{(m,n)} y^s / |m + n tau|^{2s} = 2 zeta(2s) E(tau, s),
    Lambda(s; tau) = pi^{-s} Gamma(s) Z(s; tau) = int_0^oo (theta_tau(t) - 1) t^{s-1} dt,

with theta_tau(t) = sum_{(m,n)} exp(-pi t |m + n tau|^2 / y) (covolume-one lattice).  Fourier (Chowla-Selberg) form

    Lambda(s; tau) = 2 y^s Xi(2s) + 2 y^{1-s} Xi(2s-1)
                     + 8 sqrt(y) sum_{N>=1} N^{s-1/2} sigma_{1-2s}(N) K_{s-1/2}(2 pi N y) cos(2 pi N x),

Xi(w) = pi^{-w/2} Gamma(w/2) zeta(w).  At tau = i: Z(s; i) = 4 zeta(s) L(s, chi_{-4}) (r_2(n) = 4 sum_{d|n} chi(d)).
Lambda(s; tau) = Lambda(1-s; tau) and Lambda(1/2 + it; tau) is real, so on-line zeros are sign changes.

Candidates tested (see docs/plans/step5-spectral/epstein.md):
  C1  tau-identities at tau = i: critical point d_tau Lambda(s; i) = 0, Delta_tau Lambda = s(s-1) Lambda, symmetry.
  C2  Hessian (second variation) at tau = i and its ratio to Lambda.
  C3  theta extremality (Montgomery 1988; rectangular family minimal at y = 1) -> Mellin positivity
      F_y(s) = Lambda(s; iy) - Lambda(s; i) = int (theta_iy - theta_i) t^{s-1} dt with theta_iy - theta_i >= 0,
      hence F_y(sigma) > 0 and |F_y(sigma + it)| <= F_y(sigma).
  C4  monotonicity along the geodesic i -> i y of the number of off-line zeros below height T.
Tests: (a) off-line zeros of the same family (Bateman-Grosswald real zeros for y > y*, complex off-line zeros
born from collisions); (b) a planted off-line quadruplet via an explicit entire factor P(s).
"""
from __future__ import annotations

import math

import mpmath as mp

DPS = 20


def _sigma(N: int, a):
    return mp.fsum(mp.power(d, a) for d in range(1, N + 1) if N % d == 0)


def xi_w(w):
    """Xi(w) = pi^{-w/2} Gamma(w/2) zeta(w)."""
    return mp.power(mp.pi, -w / 2) * mp.gamma(w / 2) * mp.zeta(w)


def lam(s, tau, extra: float = 40.0):
    """Completed Epstein zeta Lambda(s; tau) via the Fourier / Bessel-K expansion."""
    s = mp.mpc(s)
    tau = mp.mpc(tau)
    if abs(s - mp.mpf(1) / 2) < mp.mpf(10) ** (-30):
        # removable cancellation of the zeta(1) poles; Lambda is even about 1/2, so the shift error is O(eps^2)
        with mp.extradps(20):
            return lam(mp.mpf(1) / 2 + mp.mpf(10) ** (-12), tau, extra)
    x, y = tau.real, tau.imag
    val = 2 * mp.power(y, s) * xi_w(2 * s) + 2 * mp.power(y, 1 - s) * xi_w(2 * s - 1)
    nu = s - mp.mpf(1) / 2
    nmax = int(math.ceil((abs(float(s.imag)) + extra) / (2 * math.pi * float(y)))) + 1
    tail = mp.mpf(0)
    for N in range(1, nmax + 1):
        c = mp.cos(2 * mp.pi * N * x) if x != 0 else 1
        tail += mp.power(N, nu) * _sigma(N, 1 - 2 * s) * mp.besselk(nu, 2 * mp.pi * N * y) * c
    return val + 8 * mp.sqrt(y) * tail


def lam_i_euler(s):
    """Lambda(s; i) = 4 pi^{-s} Gamma(s) zeta(s) L(s, chi_{-4}) (Euler-product side)."""
    s = mp.mpc(s)
    L = mp.dirichlet(s, [0, 1, 0, -1])
    return 4 * mp.power(mp.pi, -s) * mp.gamma(s) * mp.zeta(s) * L


def line_value(t, tau) -> float:
    """Real function t -> Lambda(1/2 + it; tau) (imaginary part is rounding)."""
    return float(mp.re(lam(mp.mpc(0.5, t), tau)))


def sign_changes(tau, t0: float, t1: float, dt: float) -> list[float]:
    """Approximate on-line zeros (sign-change midpoints) of Lambda(1/2+it; tau) on [t0, t1]."""
    n = int(round((t1 - t0) / dt))
    ts = [t0 + k * dt for k in range(n + 1)]
    vs = [line_value(t, tau) for t in ts]
    out = []
    for k in range(n):
        if vs[k] == 0 or vs[k] * vs[k + 1] < 0:
            out.append(0.5 * (ts[k] + ts[k + 1]))
    return out


def zero_count(tau, T: float, c: float = 3.0, n1: int = 240, n2: int = 80) -> float:
    """N(T; tau) = #{zeros of Lambda(.; tau) with 0 < Im < T} by the argument principle:
    N = (1/pi) Delta arg Lambda along c -> c + iT -> 1/2 + iT, plus 1 (pole at s = 1).  Returns the raw float."""
    path = [mp.mpc(c, T * k / n1) for k in range(n1 + 1)]
    path += [mp.mpc(c - (c - 0.5) * k / n2, T) for k in range(1, n2 + 1)]
    vals = [lam(p, tau) for p in path]
    tot = 0.0
    for a, b in zip(vals, vals[1:]):
        d = float(mp.arg(b / a))
        tot += d
    return tot / math.pi + 1.0


def find_zero(tau, guess):
    """Newton / secant root of Lambda(.; tau) from a complex guess."""
    return mp.findroot(lambda s: lam(s, tau), mp.mpc(guess), tol=1e-14)


# ---------------------------------------------------------------- C1 / C2: tau-identities and Hessian at tau = i

def tau_derivatives(s, y0: float = 1.0, h: float = 1e-3):
    """(Lambda, d_x, d_y, d_xx, d_yy) at tau = i y0 by central differences."""
    t = mp.mpc(0, y0)
    f0 = lam(s, t)
    fxp, fxm = lam(s, t + h), lam(s, t - h)
    fyp, fym = lam(s, t + 1j * h), lam(s, t - 1j * h)
    return (f0, (fxp - fxm) / (2 * h), (fyp - fym) / (2 * h),
            (fxp - 2 * f0 + fxm) / h ** 2, (fyp - 2 * f0 + fym) / h ** 2)


def laplace_residual(s, y0: float = 1.0, h: float = 1e-3) -> float:
    """|y^2 (L_xx + L_yy) - s(s-1) L| / |L| at tau = i y0."""
    f0, _, _, fxx, fyy = tau_derivatives(s, y0, h)
    s = mp.mpc(s)
    return float(abs(y0 ** 2 * (fxx + fyy) - s * (s - 1) * f0) / abs(f0))


# ---------------------------------------------------------------- C3: theta extremality / Mellin positivity

def theta3(a: float, M: int = 40) -> float:
    """theta3(a) = sum_m exp(-pi a m^2); Jacobi inversion theta3(a) = a^{-1/2} theta3(1/a) for a < 1."""
    if a < 1.0:
        return theta3(1.0 / a, M) / math.sqrt(a)
    return 1.0 + 2.0 * sum(math.exp(-math.pi * a * m * m) for m in range(1, M))


def theta_rect(t: float, y: float) -> float:
    """theta_{iy}(t) = theta3(t/y) theta3(t y) (covolume-one rectangular lattice)."""
    return theta3(t / y) * theta3(t * y)


def theta_gap_min(y: float, ts) -> float:
    """min over ts of theta_{iy}(t) - theta_i(t) (>= 0 by log-convexity of theta3(e^u))."""
    return min(theta_rect(t, y) - theta_rect(t, 1.0) for t in ts)


def mellin_gap(s, y: float):
    """F_y(s) = Lambda(s; iy) - Lambda(s; i)."""
    return lam(s, mp.mpc(0, y)) - lam(s, mp.mpc(0, 1))


def mellin_bound_ratio(sigma: float, t: float, y: float) -> float:
    """|F_y(sigma + it)| / F_y(sigma); <= 1 is the Mellin-positivity constraint."""
    return float(abs(mellin_gap(mp.mpc(sigma, t), y)) / mp.re(mellin_gap(sigma, y)))


# ---------------------------------------------------------------- C4 / tests: off-line zeros in the family

def bateman_grosswald_ystar():
    """Smallest y > 1 with Lambda(1/2; iy) = 0 (double zero at s = 1/2; real zeros in (1/2, 1) for y > y*)."""
    return mp.findroot(lambda y: mp.re(lam(0.5, mp.mpc(0, y))), 7.0)


def real_zero(y: float):
    """Real zero beta in (1/2, 1) of Lambda(.; iy) for y > y*."""
    f = lambda b: mp.re(lam(b, mp.mpc(0, y)))
    # bracket by scanning
    bs = [0.5 + 0.49 * k / 98 for k in range(1, 99)]
    vs = [f(b) for b in bs]
    for k in range(len(bs) - 1):
        if vs[k] * vs[k + 1] < 0:
            return mp.findroot(f, (bs[k], bs[k + 1]), solver="anderson")
    return None


def x2_5y2_euler(s):
    """Sum'_{(m,n)} (m^2 + 5 n^2)^{-s} = zeta(s) L(s, chi_{-20}) + L(s, chi_{-4}) L(s, chi_5) (genus theory, h(-20) = 2).
    Z(s; i sqrt 5) = 5^{s/2} times this.  Neither summand vanishes at an off-line zero of the sum."""
    s = mp.mpc(s)
    chi4 = [0, 1, 0, -1]
    chi5 = [0, 1, -1, -1, 1]
    chi20 = [chi4[n % 4] * chi5[n % 5] for n in range(20)]
    a = mp.zeta(s) * mp.dirichlet(s, chi20)
    b = mp.dirichlet(s, chi4) * mp.dirichlet(s, chi5)
    return a + b, a, b


# ---------------------------------------------------------------- planted model

def planted_factor(s, beta: float = 0.7, gamma: float = 8.0):
    """Entire factor P(s) = prod over the quadruplet {rho, 1-rho, conj rho, 1-conj rho} of (s - r)/(1/2 - r)... normalised
    so that P is real and positive on the real axis, real on Re s = 1/2, and P(s) = P(1-s)."""
    rho = mp.mpc(beta, gamma)
    rs = [rho, 1 - rho, mp.conj(rho), 1 - mp.conj(rho)]
    s = mp.mpc(s)
    num = mp.fprod(s - r for r in rs)
    den = mp.fprod(mp.mpf(2) - r for r in rs)
    return num / den


def planted_lam(s, tau, beta: float = 0.7, gamma: float = 8.0):
    return planted_factor(s, beta, gamma) * lam(s, tau)


def planted_laplace_residual(s, beta=0.7, gamma=8.0, h=1e-3) -> float:
    t = mp.mpc(0, 1)
    f = lambda tt: planted_lam(s, tt, beta, gamma)
    f0 = f(t)
    lap = (f(t + h) + f(t - h) + f(t + 1j * h) + f(t - 1j * h) - 4 * f0) / h ** 2
    s = mp.mpc(s)
    return float(abs(lap - s * (s - 1) * f0) / abs(f0))


def planted_mellin_ratio(sigma, t, y, beta=0.7, gamma=8.0) -> float:
    g = lambda s: planted_lam(s, mp.mpc(0, y), beta, gamma) - planted_lam(s, mp.mpc(0, 1), beta, gamma)
    return float(abs(g(mp.mpc(sigma, t))) / mp.re(g(sigma)))


if __name__ == "__main__":  # exploratory driver (not used by the tests)
    import sys
    mp.mp.dps = DPS
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    if cmd == "check":
        for s in (mp.mpc(0.7, 3.0), mp.mpc(2.0, 0), mp.mpc(0.5, 10.0)):
            print(s, lam(s, 1j), lam_i_euler(s))
        print("N(30; i) =", zero_count(1j, 30.0))
        print("sign changes i:", sign_changes(1j, 0.5, 30.0, 0.1))
