"""Step 5 / obstruction O6, candidate ``theta_kernel``: Polya / de Bruijn-Newman route for conductor 4.

Numerical evidence only. Nothing here proves GRH; every statement checked below is either classical, finite, or
GRH-equivalent, and the verdict is in docs/plans/step5-euler-sign/theta_kernel.md.

Kernel.  For an odd primitive character chi mod q (chi_{-4}: q = 4) put
    theta_chi(x) = sum_{n >= 1} chi(n) n exp(-pi n^2 x / q),
so that int_0^oo theta_chi(x) x^{(s+1)/2} dx/x = (q/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi) = xi(s).
For chi_{-4} the Gauss sum is tau = 2i, the root number tau/(i sqrt q) = 1, and theta(1/x) = x^{3/2} theta(x).
Substituting x = e^{2u}:
    Xi(t) := xi(1/2 + it) = int_R Phi(u) e^{itu} du = 2 int_0^oo Phi(u) cos(tu) du,
    Phi(u) = 2 e^{3u/2} theta_chi(e^{2u}),     Phi(-u) = Phi(u)   (functional equation).
Jacobi: theta_{chi_{-4}}(x) = sum_{m>=0} (-1)^m (2m+1) e^{-pi (2m+1)^2 x/4} = eta(ix)^3
    = e^{-pi x/4} prod_{n>=1} (1 - e^{-2 pi n x})^3  > 0,
so Phi > 0 by the triple product (a modular product, not the Euler product of L).
The Davenport-Heilbronn function f_DH (period 5, a(1..4) = 1, k, -k, -1, same Gamma factor, root number +1)
has the same construction with q = 5: Phi_DH(u) = 2 e^{3u/2} theta_DH(e^{2u}), also even.

Heat flow.  H_lam(t) = int_R e^{lam u^2} Phi(u) e^{itu} du; zeros of H_0 = Xi lie in |Im t| < 1/2; de Bruijn
(1950): zeros of H_lam lie in |Im t|^2 <= max(1/4 - 2 lam, 0), so Lambda_chi <= 1/8 unconditionally (in this
normalisation; Polymath's z = 2t gives 1/2). Lambda_chi <= 0 iff GRH for chi_{-4}.

Planted model.  Replace the first two zeros +-g1, +-g2 of Xi by the quadruple +-gamma +- i delta (delta = beta0 - 1/2):
    F(t) = Xi(t) R(t),   R(t) = ((t-gamma)^2 + delta^2)((t+gamma)^2 + delta^2) / ((t^2 - g1^2)(t^2 - g2^2)).
R = 1 + A/(t^2 - g1^2) + B/(t^2 - g2^2), and the kernel of Xi/(t^2 - a^2) (a a zero of Xi) is
    h_a(u) = -(1/a) int_|u|^oo sin(a (v - |u|)) Phi(v) dv     (solves h'' + a^2 h = -Phi, even since Xi(a) = 0),
so Phi_F = Phi + A h_{g1} + B h_{g2} exactly.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np
from scipy.integrate import cumulative_simpson, simpson

GAMMA1 = 6.0209489046975966549        # first zeros of L(1/2 + it, chi_{-4}) (recomputed by chi4_zero)
GAMMA2 = 10.243770304166554


def dh_kappa() -> float:
    s5 = math.sqrt(5.0)
    return (math.sqrt(10 - 2 * s5) - 2) / (s5 - 1)


def coeffs(label: str):
    """(q, [a(0), ..., a(q-1)]) for 'chi4' or 'dh'."""
    if label == "chi4":
        return 4, [0.0, 1.0, 0.0, -1.0]
    if label == "dh":
        k = dh_kappa()
        return 5, [0.0, 1.0, k, -k, -1.0]
    raise ValueError(label)


# ----------------------------------------------------------------------------- kernel (numpy, u >= 0 used)
def theta(x, label: str = "chi4", nmax: int = 60) -> np.ndarray:
    """theta(x) = sum a(n) n exp(-pi n^2 x / q) by direct summation (accurate for x >= 0.05)."""
    q, a = coeffs(label)
    n = np.arange(1, nmax + 1)
    w = np.array([a[m % q] for m in n]) * n
    x = np.atleast_1d(np.asarray(x, float))
    return (w[None, :] * np.exp(-np.pi * np.outer(x, n.astype(float) ** 2) / q)).sum(1)


def phi(u, label: str = "chi4") -> np.ndarray:
    """Phi(u) = 2 e^{3|u|/2} theta(e^{2|u|}) (evenness = functional equation)."""
    u = np.abs(np.atleast_1d(np.asarray(u, float)))
    return 2 * np.exp(1.5 * u) * theta(np.exp(2 * u), label)


def phi_mp(u, label: str = "chi4", signed_side: bool = False):
    """mpmath Phi(u); with signed_side=True uses the series at x = e^{2u} even for u < 0 (to test evenness)."""
    q, a = coeffs(label)
    if label == "dh":
        k = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
        a = [0, 1, k, -k, -1]
    u = mp.mpf(u)
    if not signed_side:
        u = abs(u)
    x = mp.e ** (2 * u)
    s, n = mp.mpf(0), 1
    while True:
        term = a[n % q] * n * mp.e ** (-mp.pi * n * n * x / q)
        s += term
        if n > 3 and mp.pi * n * n * x / q > mp.mp.prec * 0.7 + 10:
            break
        n += 1
    return 2 * mp.e ** (mp.mpf(3) / 2 * u) * s


def eta_cubed(x: float, nmax: int = 200) -> float:
    """eta(ix)^3 = e^{-pi x/4} prod (1 - e^{-2 pi n x})^3 (Jacobi triple product side)."""
    n = np.arange(1, nmax + 1)
    return float(np.exp(-np.pi * x / 4) * np.prod((1 - np.exp(-2 * np.pi * n * x)) ** 3))


def xi_L(t, label: str = "chi4"):
    """xi(1/2 + it) from mpmath Dirichlet-series L-values (complex t allowed)."""
    q, a = coeffs(label)
    if label == "dh":
        k = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
        a = [0, 1, k, -k, -1]
    s = mp.mpf(1) / 2 + 1j * mp.mpmathify(t)
    return (q / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, a)


def xi_fourier_mp(t, label: str = "chi4"):
    """2 int_0^oo Phi(u) cos(tu) du in mpmath (checks the kernel against L-values)."""
    return 2 * mp.quad(lambda u: phi_mp(u, label) * mp.cos(t * u), [0, 0.5, 1, 1.5, 2, 3])


def chi4_zero(guess: float) -> float:
    def Z(t):
        return mp.re(xi_L(t))
    return float(mp.findroot(Z, guess))


# ----------------------------------------------------------------------------- positivity / log-concavity
def log_concavity(label: str = "chi4", umax: float = 3.0, n: int = 61, dps: int = 30):
    """(max over grid of (log Phi)''(u), max of d^2/dv^2 log Phi(sqrt v)) on u in [0, umax]."""
    with mp.workdps(dps):
        us = [mp.mpf(umax) * i / (n - 1) for i in range(n)]
        d2 = [mp.diff(lambda x: mp.log(phi_mp(x, label)), u, 2) for u in us]
        vs = [mp.mpf(umax) ** 2 * (i + 1) / n for i in range(n)]
        d2v = [mp.diff(lambda v: mp.log(phi_mp(mp.sqrt(v), label)), v, 2) for v in vs]
        return float(max(d2)), float(max(d2v))


def pf_det(xs, ys, label: str = "chi4", dps: int = 50) -> float:
    """Row-normalised det[Phi(x_i - y_j)]; Polya frequency of order k needs >= 0 for x, y increasing."""
    with mp.workdps(dps):
        M = mp.matrix([[phi_mp(mp.mpf(x) - mp.mpf(y), label) for y in ys] for x in xs])
        return float(mp.det(M) / mp.fprod([mp.norm(M[i, :]) for i in range(len(xs))]))


# ----------------------------------------------------------------------------- grid machinery
class Grid:
    """Uniform u-grid on [0, umax] carrying Phi (or a planted kernel) for Fourier / heat-flow transforms."""

    def __init__(self, label: str = "chi4", umax: float = 3.0, n: int = 30001):
        self.u = np.linspace(0.0, umax, n)
        self.phi = phi(self.u, label)

    def _tail(self, f):
        """int_u^umax f(v) dv on the grid."""
        r = cumulative_simpson(f[::-1], x=-self.u[::-1], initial=0.0)
        return r[::-1]

    def h(self, a: float) -> np.ndarray:
        """kernel of Xi(t)/(t^2 - a^2), a a real zero of Xi."""
        S = self._tail(np.sin(a * self.u) * self.phi)
        C = self._tail(np.cos(a * self.u) * self.phi)
        return -(np.cos(a * self.u) * S - np.sin(a * self.u) * C) / a

    def transform(self, t, k=None, lam: float = 0.0):
        """2 int_0^umax e^{lam u^2} k(u) cos(t u) du for an array of (complex) t."""
        k = self.phi if k is None else k
        t = np.atleast_1d(np.asarray(t))
        w = np.exp(lam * self.u ** 2) * k
        return 2 * simpson(w[None, :] * np.cos(np.outer(t, self.u)), x=self.u, axis=1)


def planted_coeffs(gamma: float, delta: float, g1: float = GAMMA1, g2: float = GAMMA2):
    """R(t) = 1 + A/(t^2 - g1^2) + B/(t^2 - g2^2)."""
    c = gamma ** 2 + delta ** 2

    def P(T):
        return (T + c) ** 2 - 4 * gamma ** 2 * T

    A = P(g1 ** 2) / (g1 ** 2 - g2 ** 2)
    B = P(g2 ** 2) / (g2 ** 2 - g1 ** 2)
    return A, B


def R_factor(t, gamma: float, delta: float, g1: float = GAMMA1, g2: float = GAMMA2):
    return ((t - gamma) ** 2 + delta ** 2) * ((t + gamma) ** 2 + delta ** 2) / ((t * t - g1 ** 2) * (t * t - g2 ** 2))


def planted_kernel(grid: Grid, gamma: float = 8.0, delta: float = 0.3, g1: float = GAMMA1, g2: float = GAMMA2):
    A, B = planted_coeffs(gamma, delta, g1, g2)
    return grid.phi + A * grid.h(g1) + B * grid.h(g2)


def sign_changes(y) -> int:
    y = np.asarray(y)
    return int(np.sum(np.signbit(y[1:]) != np.signbit(y[:-1])))


def collision_lambda(grid: Grid, k, t_lo: float, t_hi: float, base: int, lam_lo: float, lam_hi: float,
                     nt: int = 2001, iters: int = 30, grow: bool = True) -> float:
    """Bisection for the lam at which the number of real sign changes of H_lam on [t_lo, t_hi] moves off `base`
    (grow=True: a complex pair lands on the axis as lam increases; grow=False: a real pair collides as lam decreases)."""
    ts = np.linspace(t_lo, t_hi, nt)

    def changed(lam):
        c = sign_changes(grid.transform(ts, k, lam))
        return c > base if grow else c < base

    lo, hi = lam_lo, lam_hi       # grow: changed(hi) True, changed(lo) False; not grow: changed(lo) True
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if changed(mid) == grow:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def track_offline_zero(grid: Grid, k, z0: complex, lams) -> list:
    """Follow the zero of H_lam near z0 (complex) as lam increases; returns [(lam, z)]."""
    out, z = [], z0
    for lam in lams:
        f = lambda w: complex(grid.transform(np.array([complex(w)]), k, lam)[0])
        z = complex(mp.findroot(f, mp.mpc(z)))
        out.append((lam, z))
    return out


# ----------------------------------------------------------------------------- Taylor / Turan
def turan(k_kernel, grid: Grid, K: int = 20) -> np.ndarray:
    """Xi(t) = sum (-1)^m b_m t^{2m} / (2m)!, b_m = 2 int_0^oo u^{2m} Phi; f(x) = sum gamma_m x^m / m!,
    gamma_m = m! b_m / (2m)!; returns gamma_m^2 - gamma_{m-1} gamma_{m+1} normalised by gamma_m^2, m = 1..K-1
    (Laguerre-Polya necessary condition: all >= 0)."""
    b = np.array([2 * simpson(grid.u ** (2 * m) * k_kernel, x=grid.u) for m in range(K + 1)])
    g = np.array([math.factorial(m) * b[m] / math.factorial(2 * m) for m in range(K + 1)])
    return np.array([(g[m] ** 2 - g[m - 1] * g[m + 1]) / g[m] ** 2 for m in range(1, K)])
