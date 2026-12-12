"""The Step 1 converse on a planted off-line real zero (numerical evidence, not proof).

chi = chi_{-4}, beta0 in (1/2, 1). The Dirichlet series

    D(w) = L(w, chi) (1 - 2^beta0 2^-w)

has the zeros of L(w, chi) and, from the factor, the zeros w_k = beta0 + 2 pi i k / log 2 (k in Z) on Re w = beta0,
including the real zero w_0 = beta0. 1/D(w) = sum_m a_m m^-w with a_m = 2^(k beta0) mu(n) chi(n) for m = 2^k n, n odd
(chi(2) = 0, so the factor does not interfere with the Euler product of 1/L). So a_m/m = r^k mu chi(n)/n with
r = 2^(beta0 - 1), and e^(-x/m^2) = e^(-(x/4^k)/n^2):

    M_D(x) = sum_m a_m/m e^(-x/m^2) = sum_(k >= 0) r^k M_chi(x/4^k),     M_D(0+) = 1/D(1) = 1/(L(1, chi)(1 - r)).

Mellin: int_0^oo x^(s-1) (M_D - 1/D(1)) dx = Gamma(s)/D(1 - 2s) on -1 < Re s < 0 (as for M_chi, `hlr`). Moving the
line right picks up the poles s = (1 - w)/2 at the zeros w of D, with M_D = -(residue) x^-s per pole. At the planted
zeros, p_k = (1 - beta0)/2 + i pi k/log 2, D(1 - 2s) = L(1 - 2s)(1 - 2^(beta0 - 1 + 2s)) and
d/ds (1 - 2^(beta0 - 1 + 2s)) = -2 log 2 at s = p_k, so

    M_D(x) = sum_k c_k x^(-p_k) + O(x^(-1/4)),    c_k = Gamma(p_k) / (2 log 2 L(beta0 - 2 pi i k/log 2, chi)),

and c = c_0 = Gamma(p)/(2 log 2 L(beta0, chi)) > 0, p = (1 - beta0)/2. The k != 0 terms carry
|Gamma(p + i pi k/log 2)| ~ e^(-pi^2 |k|/(2 log 2)) ~ 1e-3 |k|-wise: a log-periodic ripple of period log 4 in log x,
of relative size ~1e-4. So with alpha* = (1 + beta0)/2,

    |M_D|^2 x^(1 - 2 alpha) ~ c^2 x^(beta0 - 2 alpha),   d N_X / d log X ~ c^2 X^(1 + beta0 - 2 alpha),

N_X = int_0^X |M_D|^2 x^(1 - 2 alpha) dx: divergent for alpha < alpha*, logarithmically divergent at alpha*
(d N/d log X -> c^2), convergent for alpha > alpha*. That is the converse direction of the Step 1 endpoint theorem:
an off-line zero at beta0 makes the norm infinite exactly for alpha <= (1 + beta0)/2.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np
from numpy.polynomial import chebyshev as Ch

from . import combined as Cb, hecke, hlr, majorana_reg as R
from .criteria import mobius_array

BETA0 = 0.8
Y0 = 30.0                       # M_chi by its zero expansion above Y0, M_D by a Chebyshev interpolant below


def chi4():
    return hecke.primitive_characters(4)[0]


def ratio(beta0: float = BETA0) -> float:
    """r = 2^(beta0 - 1): a_m/m = r^k mu chi(n)/n for m = 2^k n."""
    return 2.0 ** (beta0 - 1)


def inv_D(chi, beta0: float, w):
    """1/D(w) = 1/(L(w, chi)(1 - 2^(beta0 - w)))."""
    return 1 / (hlr.L_of(chi)(w) * (1 - mp.mpf(2) ** (beta0 - w)))


def C0(chi, beta0: float = BETA0) -> float:
    """M_D(0+) = 1/D(1) = 1/(L(1, chi)(1 - r)): the counterterm constant of f = M_D - C e^-x."""
    return float(mp.re(inv_D(chi, mp.mpf(beta0), mp.mpf(1))))


# ------------------------------------------------------------------ residues at the planted zeros
def planted_coeff(chi, beta0: float = BETA0, k: int = 0, dps: int = 30):
    """(p_k, c_k): M_D(x) contains c_k x^(-p_k), p_k = (1 - beta0)/2 + i pi k/log 2,
    c_k = Gamma(p_k)/(2 log 2 L(beta0 - 2 pi i k/log 2, chi)) (= minus the residue of Gamma(s)/D(1 - 2s))."""
    with mp.workdps(dps):
        b = mp.mpf(beta0)
        pk = (1 - b) / 2 + 1j * mp.pi * k / mp.log(2)
        ck = mp.gamma(pk) / (2 * mp.log(2) * hlr.L_of(chi)(1 - 2 * pk))
        return complex(pk), complex(ck)


def lead_coeff(chi, beta0: float = BETA0) -> float:
    return planted_coeff(chi, beta0, 0)[1].real


def lead_coeff_residue(chi, beta0: float = BETA0, h: float = 1e-12, dps: int = 40) -> float:
    """c as -lim (s - p) Gamma(s)/D(1 - 2s), by evaluating D directly at s = p + h (independent of the closed form)."""
    with mp.workdps(dps):
        b = mp.mpf(beta0)
        p = (1 - b) / 2
        s = p + mp.mpf(h)
        D = hlr.L_of(chi)(1 - 2 * s) * (1 - mp.mpf(2) ** (b - (1 - 2 * s)))
        return float(mp.re(-(s - p) * mp.gamma(s) / D))


class Expansion:
    """Full residue expansion of M_D right of Re s = 0: planted zeros (|k| <= kmax), the zeros of L(chi) on the line
    (c_rho / (1 - 2^(beta0 - rho))) and the trivial zeros (same factor). Built only from L, L' and the zeros."""

    def __init__(self, chi, zp, zn, beta0: float = BETA0, kmax: int = 6, n_trivial: int = 60):
        ze = hlr.ZeroExpansion(chi, zp, zn, n_trivial=n_trivial)
        b = beta0
        rho = 1 - 2 * ze.s0
        fac = 1 / (1 - 2.0 ** (b - rho))
        s = list(ze.s0)
        c = list(ze.c * fac)
        self.planted = [planted_coeff(chi, b, k) for k in range(-kmax, kmax + 1)]
        for pk, ck in self.planted:
            s.append(pk)
            c.append(ck)
        self.s = np.array(s, dtype=complex)
        self.c = np.array(c, dtype=complex)
        self.triv = []
        for s0, c0 in ze.triv:
            w = 1 - 2 * s0
            self.triv.append((complex(s0), complex(c0 / (1 - mp.mpf(2) ** (b - w)))))

    def __call__(self, x) -> np.ndarray:
        x = np.atleast_1d(np.asarray(x, dtype=float))
        lx = np.log(x)[:, None]
        v = np.sum(self.c[None, :] * np.exp(-self.s[None, :] * lx), axis=1)
        for s0, c0 in self.triv:
            t = c0 * np.exp(-s0 * lx[:, 0])
            v = v + t
            if np.all(np.abs(t) < 1e-30):
                break
        return v.real

    def trivial_part(self, x) -> np.ndarray:
        x = np.atleast_1d(np.asarray(x, dtype=float))
        return np.real(sum(c0 * np.exp(-s0 * np.log(x)) for s0, c0 in self.triv[:40]))

    def planted_part(self, x) -> np.ndarray:
        x = np.atleast_1d(np.asarray(x, dtype=float))
        return np.real(sum(ck * np.exp(-pk * np.log(x)) for pk, ck in self.planted))


# ------------------------------------------------------------------ M_D by composition: sum_k r^k M_chi(x/4^k)
class MD:
    """M_D(x) = sum_(k <= K) r^k M_chi(x/4^k) + r^(K+1) M_D(x/4^(K+1)), K the last k with x/4^k >= Y0: M_chi by its
    zero expansion (`hlr.ZeroExpansion`, zeros with |gamma| < T) on [Y0, oo), M_D by a Chebyshev interpolant of its
    power series sum_j (-y)^j/(j! L(2j+1, chi)(1 - r 4^-j)) on [0, Y0). Vectorised; real (chi_{-4} is real)."""

    def __init__(self, chi, zp, zn, beta0: float = BETA0, deg: int = 48):
        self.r = ratio(beta0)
        ze = hlr.ZeroExpansion(chi, zp, zn)
        self.s, self.c = Cb._terms(ze, Y0, tol=1e-24)
        ser = hlr.Series(chi, 0, xmax=Y0)
        self.ser = ser
        with mp.workdps(ser.dps):
            fac = [1 / (1 - mp.mpf(self.r) / mp.mpf(4) ** j) for j in range(ser.kmax + 1)]
            self._inv = [ser.inv[j] * fac[j] for j in range(ser.kmax + 1)]

        def small(y):
            with mp.workdps(ser.dps):
                y = mp.mpf(float(y))
                tot, term = mp.mpf(0), mp.mpf(1)
                for j in range(ser.kmax + 1):
                    tot += term * self._inv[j]
                    term *= -y / (j + 1)
                return float(mp.re(tot))
        self.small_exact = small
        # least squares on 600 Chebyshev points: interpolation at deg + 1 points left a 1e-13 noise floor at the ends
        ys = Y0 / 2 * (1 + np.cos(math.pi * (np.arange(600) + 0.5) / 600))
        self.cheb = Ch.Chebyshev.fit(ys, [small(y) for y in ys], deg, domain=[0, Y0])

    def mchi(self, y: np.ndarray) -> np.ndarray:
        """M_chi(y), y >= Y0, from the zero expansion."""
        ly = np.log(y)[:, None]
        return np.real(np.exp(-self.s[None, :] * ly) @ self.c)

    def __call__(self, x) -> np.ndarray:
        x = np.atleast_1d(np.asarray(x, dtype=float))
        out = np.zeros_like(x)
        lo = x < Y0
        out[lo] = self.cheb(x[lo])
        hi = ~lo
        if np.any(hi):
            xh = x[hi]
            K = np.floor(np.log(xh / Y0) / math.log(4) + 1e-12).astype(int)
            K = np.where(xh / 4.0 ** K < Y0, K - 1, K)          # guard rounding: x/4^K >= Y0
            K = np.where(xh / 4.0 ** (K + 1) >= Y0, K + 1, K)
            v = np.zeros_like(xh)
            for k in range(int(K.max()) + 1):
                m = K >= k
                v[m] += self.r ** k * self.mchi(xh[m] / 4.0 ** k)
            v += self.r ** (K + 1) * self.cheb(xh / 4.0 ** (K + 1))
            out[hi] = v
        return out


# ------------------------------------------------------------------ M_D by a direct truncated Dirichlet sum
def planted_weights(N: int, beta0: float = BETA0, chi=None) -> np.ndarray:
    """w[m] = a_m/m for m <= N: r^k mu(n) chi(n)/n at m = 2^k n, n odd; 0 elsewhere (w[0] = 0)."""
    chi = chi or chi4()
    mu = mobius_array(N).astype(float)
    n = np.arange(N + 1)
    base = np.zeros(N + 1)
    odd = n % 2 == 1
    base[odd] = mu[odd] * np.array(chi.values, dtype=complex).real[n[odd] % chi.q] / n[odd]
    w = np.zeros(N + 1)
    r = ratio(beta0)
    k, step = 0, 1
    while step <= N:
        idx = np.arange(1, N // step + 1, 2)
        w[idx * step] = r ** k * base[idx]
        k += 1
        step *= 2
    return w


def _exact_head(N: int, beta0: float, chi, j: int, K: int):
    """sum_(m <= min(N, K)) a_m m^-(2j+1) at the working precision, from exact integers: a_m m^-(2j+1) =
    r^k mu chi(n) n^-(2j+1) 4^(-jk) at m = 2^k n (float weights would carry 1e-16 errors that x^j/j! amplifies)."""
    mu = mobius_array(min(N, K))
    r = mp.mpf(2) ** (mp.mpf(beta0) - 1)
    tot = mp.mpf(0)
    n = 1
    while n <= min(N, K):
        c = int(mu[n]) * int(round(chi.values[n % chi.q].real))
        if c:
            g = c * mp.mpf(n) ** (-2 * j - 1)
            step, k = 1, 0
            while n * step <= min(N, K):
                tot += g * r ** k * mp.mpf(4) ** (-j * k)
                step *= 2
                k += 1
        n += 2
    return tot


class DirichletSum:
    """M_D(x) = sum_(m <= N) a_m/m e^(-x/m^2) + sum_(j <= J) (-x)^j/j! T_j, T_j = 1/D(2j+1) - sum_(m <= N) a_m m^-(2j+1)
    (the same tail device as `hlr.MobiusSum`; remainder <= x^(J+1)/((J+1)!(2J+2) N^(2J+2)) up to the factor
    sum r^k = 1/(1 - r)). No zeros used."""

    def __init__(self, N: int, beta0: float = BETA0, chi=None, J: int = 3, K: int = 20000):
        chi = chi or chi4()
        self.w = planted_weights(N, beta0, chi)
        self.m = np.arange(N + 1, dtype=float)
        self.J = J
        self.T = []
        with mp.workdps(40):
            for j in range(J + 1):
                head = _exact_head(N, beta0, chi, j, K)
                rest = float(np.sum(self.w[K + 1:] * self.m[K + 1:] ** (-2.0 * j))) if N > K else 0.0
                self.T.append(float(inv_D(chi, mp.mpf(beta0), mp.mpf(2 * j + 1)).real - head - rest))

    def __call__(self, x: float) -> float:
        val = float(np.sum(self.w[1:] * np.exp(-x / self.m[1:] ** 2)))
        fact = 1.0
        for j, T in enumerate(self.T):
            if j:
                fact *= j
            val += (-x) ** j / fact * T
        return val


# ------------------------------------------------------------------ weighted norms on the x side
_XG, _WG = np.polynomial.legendre.leggauss(20)


def norm_grid(F, alpha: float, Xs, x0: float = 1e-8, h: float = 0.1, C: float = 0.0) -> np.ndarray:
    """N_X = int_0^X |F(x) - C e^-x|^2 x^(1 - 2 alpha) dx at each X in Xs (increasing), Gauss-Legendre panels of
    width h in u = log x from x0 (the part below x0 is O(x0^(2 - 2 alpha)) when C = F(0), else |F(0)|^2 x0^(2-2a)/(2-2a)
    is added)."""
    Xs = list(Xs)
    lo = math.log(x0)
    edges = [lo]
    for X in Xs:
        uX = math.log(X)
        u = edges[-1]
        n = max(1, int(math.ceil((uX - u) / h - 1e-9)))
        edges += list(np.linspace(u, uX, n + 1)[1:])
    edges = np.array(edges)
    a, b = edges[:-1], edges[1:]
    u = ((b - a)[:, None] / 2) * _XG[None, :] + ((b + a)[:, None] / 2)
    x = np.exp(u).ravel()
    f = F(x) - C * np.exp(-x)
    g = (np.abs(f) ** 2 * x ** (2 - 2 * alpha)).reshape(u.shape)
    panel = (b - a) / 2 * (g @ _WG)
    cum = np.cumsum(panel)
    f0 = float(F(np.array([x0 * 1e-3]))[0]) - C
    head = f0 ** 2 * x0 ** (2 - 2 * alpha) / (2 - 2 * alpha)
    idx = [int(np.argmin(np.abs(b - math.log(X)))) for X in Xs]
    return np.array([head + cum[i] for i in idx])


def log_slope(F, alpha: float, X1: float, X2: float, n: int = 401) -> float:
    """Least-squares slope in log X of log(X |F(X)|^2 X^(1 - 2 alpha)) = log dN/dlog X over [X1, X2]."""
    X = np.exp(np.linspace(math.log(X1), math.log(X2), n))
    y = np.log(X ** (2 - 2 * alpha) * np.abs(F(X)) ** 2)
    return float(np.polyfit(np.log(X), y, 1)[0])


def period_mean(F, alpha: float, X: float, n: int = 256) -> float:
    """Mean of dN/dlog X = X^(2 - 2 alpha) |F|^2 over one log period [X, 4X) of the planted ripple."""
    u = math.log(X) + math.log(4) * np.arange(n) / n
    x = np.exp(u)
    return float(np.mean(x ** (2 - 2 * alpha) * np.abs(F(x)) ** 2))


# ------------------------------------------------------------------ Majorana tower of f = M_D - C e^-x
class PlantedHolo(Cb.Holo):
    """Laplace of M_D: F(w) = sum_(m <= N) a_m/m m^2/(1 - i m^2 w) + (i/w) sum_j (-i/w)^j T_j (w = i p gives
    int_0^oo M_D e^(-pt) dt), T_j = 1/D(2j+1) - sum a_m m^-(2j+1), as `combined.Holo` with the planted a_m."""

    def __init__(self, chi, beta0: float = BETA0, N: int = 3000, J: int = 8):
        wts = planted_weights(N, beta0, chi)
        m = np.arange(N + 1, dtype=float)
        self.cn = (wts[1:] * m[1:] ** 2).astype(complex)
        self.n2 = m[1:] ** 2
        self.T = []
        with mp.workdps(40):
            for j in range(J + 1):
                head = _exact_head(N, beta0, chi, j, N)
                self.T.append(complex(inv_D(chi, mp.mpf(beta0), mp.mpf(2 * j + 1)) - head))


def tower_coeffs(chi, alpha: float, nmax: int, K: int, beta0: float = BETA0, N: int = 3000) -> np.ndarray:
    """c_m(alpha) of f = M_D - C e^-x, C = 1/D(1), in psi_m(t) = N_m t^(2alpha-1) e^-t L_m^(2alpha-1)(2t) (Laguerre
    parameter 2alpha - 1): generating function (1-r)^(-2alpha) Laplace(f)((1+r)/(1-r)), as
    `majorana_counterterm.tower_coeffs_f`."""
    rho, z = R.circle(K)
    p = (1 + z) / (1 - z)
    G = (1 - z) ** (-2 * alpha) * (R.laplace_M(PlantedHolo(chi, beta0, N), p) - C0(chi, beta0) / (p + 1))
    return R.coeffs_from_values(G, rho, nmax, alpha)


# ------------------------------------------------------------------ optional: Davenport-Heilbronn on the Mellin side
DH_RHO = mp.mpc("0.808517182456637", "85.699348485377592")


def dh_kappa():
    s5 = mp.sqrt(5)
    return (mp.sqrt(10 - 2 * s5) - 2) / (s5 - 1)


def dh_f(s):
    k = dh_kappa()
    return mp.mpf(5) ** (-s) * (mp.zeta(s, mp.mpf(1) / 5) + k * mp.zeta(s, mp.mpf(2) / 5)
                                - k * mp.zeta(s, mp.mpf(3) / 5) - mp.zeta(s, mp.mpf(4) / 5))


def dh_zero(dps: int = 25):
    with mp.workdps(dps):
        return mp.findroot(dh_f, DH_RHO)


def dh_ratio(eps: float, rho=None, half_width: float = 0.3, dps: int = 20) -> dict:
    """(c - sigma) int_(|t - Im p| < w) |Gamma(s)/f(1-2s)|^2 dt / (pi |R|^2), s = sigma + it, sigma = c - eps,
    p = (1 - rho)/2, c = Re p, R = -Gamma(p)/(2 f'(rho)). -> 1 as eps -> 0 (the pole of Gamma(s)/f(1-2s) at p)."""
    with mp.workdps(dps + 10):
        rho = rho if rho is not None else dh_zero()
        p = (1 - rho) / 2
        fp = mp.diff(dh_f, rho)
        Rr = -mp.gamma(p) / (2 * fp)
    with mp.workdps(dps):
        sig = mp.re(p) - mp.mpf(eps)
        t0 = mp.im(p)
        g = lambda t: abs(mp.gamma(mp.mpc(sig, t)) / dh_f(1 - 2 * mp.mpc(sig, t))) ** 2
        pts = {t0 - half_width, t0 + half_width, t0}
        k = mp.mpf(eps)
        while k < half_width:
            pts.update((t0 - k, t0 + k))
            k *= 3
        pts = sorted(pts)
        I = mp.quad(g, pts)
        val = mp.mpf(eps) * I / (mp.pi * abs(Rr) ** 2)
    return {"eps": eps, "ratio": float(val), "R": complex(Rr), "rho": complex(rho)}
