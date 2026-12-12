"""Step 2, PR U1: numerics for the unconditional statements about M_chi (numerical evidence, not proof).

M_chi(x) = sum_n mu(n) chi(n)/n e^(-x/n^2) = sum_k (-x)^k / (k! L(2k+1, chi))   (`hlr`).

Unconditional (proved in Lean, PR U1):
* M_chi(x) -> 0 as x -> oo. Partial summation against A(t) = sum_(n <= t) mu chi(n) = o(t) (Landau), with no rate.
* int_1^oo |M|^2 x^(1 - 2 alpha) dx < oo for alpha > 1 (M bounded), and the tail beyond X is o(X^(2 - 2 alpha)).
* For chi != 1 the full norm is infinite for alpha >= 1: M(0+) = 1/L(1, chi) != 0, so
  int_eps^1 |M|^2 x^(1-2alpha) dx ~ |1/L(1)|^2 eps^(2-2alpha)/(2alpha-2)   (alpha > 1),   |1/L(1)|^2 log(1/eps)   (alpha = 1).

What the zeros decide is the rate. With the zeros on the line, x^(1/4)|M - trivial terms| <= A = sum |c_rho| (the GRH
signature). A planted zero at beta0 (`converse`) still has M_D -> 0, but only like x^(-(1 - beta0)/2).

This module holds the numerics. The checks with their done criteria are in `uncond_checks` and
docs/uncond_done_criteria.md.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import combined as Cb, converse as V, hlr
from .criteria import mobius_array

_XG, _WG = np.polynomial.legendre.leggauss(20)


# ------------------------------------------------------------------ expansion terms, vectorised
def expansion_terms(ze: hlr.ZeroExpansion, X0: float, tol: float = 1e-30):
    """(s, c, n_nontrivial): every term c x^(-s) of the zero expansion that matters beyond X0 (nontrivial first)."""
    s, c = Cb._terms(ze, X0, tol=tol)
    return s, c, len(ze.s0)


def eval_terms(s: np.ndarray, c: np.ndarray, x) -> np.ndarray:
    x = np.atleast_1d(np.asarray(x, dtype=float))
    return np.exp(-np.outer(np.log(x), s)) @ c


# ------------------------------------------------------------------ 1. decay
def decade_stats(ze: hlr.ZeroExpansion, k0: int, k1: int, du: float = 0.002) -> dict:
    """On each decade [10^k, 10^(k+1)), k0 <= k < k1, from the zero expansion on a grid of step du in u = log x:
    env  = max |M|,  env_nt = max |M - trivial|,  sup14 = max x^(1/4)|M - trivial|,  rms14 = RMS of x^(1/4)(M - trivial)."""
    s, c, nnt = expansion_terms(ze, 10.0 ** k0)
    out = {"k": [], "env": [], "env_nt": [], "sup14": [], "rms14": []}
    for k in range(k0, k1):
        u = np.arange(k * math.log(10), (k + 1) * math.log(10), du)
        x = np.exp(u)
        E = np.exp(-np.outer(u, s))
        nt = E[:, :nnt] @ c[:nnt]
        full = nt + E[:, nnt:] @ c[nnt:]
        w = np.abs(nt) * x ** 0.25
        out["k"].append(k)
        out["env"].append(float(np.max(np.abs(full))))
        out["env_nt"].append(float(np.max(np.abs(nt))))
        out["sup14"].append(float(np.max(w)))
        out["rms14"].append(float(np.sqrt(np.mean(w ** 2))))
    return {key: np.array(v) for key, v in out.items()}


def loglog_slope(ks, env) -> float:
    """Least-squares slope of log env_k against log x_k, x_k = 10^(k + 1/2) (decade midpoints)."""
    lx = (np.asarray(ks) + 0.5) * math.log(10)
    return float(np.polyfit(lx, np.log(env), 1)[0])


def sqrtlog_coeff(ks, env) -> float:
    """b in the least-squares fit log env_k = a - b sqrt(log x_k). A sanity check only (b > 0: decay)."""
    lx = (np.asarray(ks) + 0.5) * math.log(10)
    return float(-np.polyfit(np.sqrt(lx), np.log(env), 1)[0])


def landau_ratio(coeffs: np.ndarray, Ts) -> list:
    """max_(t in [T/10, T]) |A(t)|/t, A(t) = sum_(n <= t) coeffs[n] (coeffs[0] ignored), for each T."""
    A = np.cumsum(coeffs[1:])
    t = np.arange(1, len(coeffs), dtype=float)
    out = []
    for T in Ts:
        lo, hi = int(T // 10), int(T)
        out.append(float(np.max(np.abs(A[lo - 1:hi]) / t[lo - 1:hi])))
    return out


def mobius_chi(N: int, chi) -> np.ndarray:
    mu = mobius_array(N).astype(float)
    if chi is None:
        return mu.astype(complex)
    vals = np.array(chi.values, dtype=complex)
    return mu * vals[np.arange(N + 1) % chi.q]


# ------------------------------------------------------------------ 2. the tail for alpha > 1
def _panels(u0: float, u1: float, h: float, breaks=()):
    pts = sorted({u0, u1, *[b for b in breaks if u0 < b < u1]})
    edges = [pts[0]]
    for a, b in zip(pts[:-1], pts[1:]):
        n = max(1, int(math.ceil((b - a) / h - 1e-9)))
        edges += list(np.linspace(a, b, n + 1)[1:])
    edges = np.array(edges)
    a, b = edges[:-1], edges[1:]
    u = ((b - a)[:, None] / 2) * _XG[None, :] + ((b + a)[:, None] / 2)
    return edges, u, (b - a)[:, None] / 2 * _WG[None, :]


class HeadIntegral:
    """int_1^X0 |M|^2 x^(1 - 2alpha) dx from the power series (`hlr.Series`, no zeros), Gauss-Legendre panels in
    u = log x. |M|^2 is evaluated once and reused for every alpha and every X0 in `cuts`."""

    def __init__(self, chi, cuts=(20.0, 30.0, 50.0), h: float = 0.05):
        ser = hlr.Series(chi, 0, xmax=max(cuts))
        self.cuts = tuple(cuts)
        self.edges, u, self.w = _panels(0.0, math.log(max(cuts)), h, [math.log(c) for c in cuts])
        self.x = np.exp(u)
        self.M2 = np.array([[abs(complex(ser(float(v)))) ** 2 for v in row] for row in self.x])

    def __call__(self, alpha: float, X0: float) -> float:
        i = int(np.argmin(np.abs(self.edges - math.log(X0))))
        g = self.M2 * self.x ** (2 - 2 * alpha) * self.w           # dx = x du
        return float(np.sum(g[:i]))


def closed_tail(s: np.ndarray, c: np.ndarray, alpha: float, X: float) -> float:
    """int_X^oo |sum c_j x^(-s_j)|^2 x^(1-2alpha) dx = sum_(j,k) c_j conj(c_k) X^(-S_jk)/S_jk, S = s_j + conj s_k + 2alpha - 2."""
    S = s[:, None] + np.conj(s)[None, :] + 2 * alpha - 2
    return float(np.real(np.sum(np.outer(c, np.conj(c)) * np.exp(-S * math.log(X)) / S)))


def expansion_integral(s: np.ndarray, c: np.ndarray, alpha: float, X0: float, Xs, h: float = 0.05) -> np.ndarray:
    """int_X0^X |sum c x^-s|^2 x^(1-2alpha) dx at each X in Xs (increasing), by quadrature."""
    Xs = list(Xs)
    edges, u, w = _panels(math.log(X0), math.log(Xs[-1]), h, [math.log(X) for X in Xs])
    x = np.exp(u)
    f = np.exp(-np.multiply.outer(u, s)) @ c
    cum = np.cumsum(np.sum(np.abs(f) ** 2 * x ** (2 - 2 * alpha) * w, axis=1))
    return np.array([cum[int(np.argmin(np.abs(edges[1:] - math.log(X))))] for X in Xs])


# ------------------------------------------------------------------ 3. the divergence at 0 for alpha >= 1
def series_coeffs(chi, n: int = 40, dps: int = 40) -> list:
    """a_k = (-1)^k / (k! L(2k+1, chi)), k < n (a_0 = 1/L(1, chi); 0 for zeta)."""
    Lf = hlr.L_of(chi)
    with mp.workdps(dps):
        out = []
        for k in range(n):
            inv = hlr.inv_L1(chi) if k == 0 else 1 / Lf(2 * k + 1)
            out.append(mp.mpc((-1) ** k * inv / mp.factorial(k)))
        return out


def eps_closed(a: list, alpha: float, eps: float, dps: int = 40) -> mp.mpf:
    """I_eps = int_eps^1 |M|^2 x^(1-2alpha) dx = sum_n b_n int_eps^1 x^(n+1-2alpha) dx, b_n = sum_(j+k=n) a_j conj(a_k)."""
    with mp.workdps(dps):
        e, al = mp.mpf(eps), mp.mpf(alpha)
        tot = mp.mpf(0)
        n_max = 2 * len(a) - 2
        for n in range(n_max + 1):
            b = mp.re(mp.fsum(a[j] * mp.conj(a[n - j]) for j in range(max(0, n - len(a) + 1), min(n, len(a) - 1) + 1)))
            ex = n + 2 - 2 * al
            tot += b * (mp.log(1 / e) if abs(ex) < mp.mpf(10) ** -20 else (1 - e ** ex) / ex)
        return tot


def eps_quad(chi, alpha: float, epss, h: float = 0.1) -> list:
    """The same integrals by quadrature in u = log x, M from `hlr.Series` (independent of the b_n bookkeeping);
    |M|^2 at the nodes is cached per character and eps list."""
    key = (None if chi is None else chi.label, tuple(epss), h)
    if key not in _QUAD:
        ser = _ser1(chi)
        edges, u, w = _panels(math.log(min(epss)), 0.0, h, [math.log(e) for e in epss])
        x = np.exp(u)
        M2 = np.array([[abs(complex(ser(float(v)))) ** 2 for v in row] for row in x])
        _QUAD[key] = (edges, x, w, M2)
    edges, x, w, M2 = _QUAD[key]
    rev = np.cumsum(np.sum(M2 * x ** (2 - 2 * alpha) * w, axis=1)[::-1])[::-1]     # int from panel i to 1
    return [float(rev[int(np.argmin(np.abs(edges[:-1] - math.log(e))))]) for e in epss]


_QUAD: dict = {}
_SER1: dict = {}


def _ser1(chi):
    key = None if chi is None else chi.label
    if key not in _SER1:
        _SER1[key] = hlr.Series(chi, 0, xmax=1.0)
    return _SER1[key]


# ------------------------------------------------------------------ 4. the planted zero
class PlantedSum(V.DirichletSum):
    """`converse.DirichletSum` with the tail constants T_j formed at `dps` digits: x^3 T_3 at x = 1e11 needs ~50
    digits (40 left a 4e-7 error at x = 1e11)."""

    def __init__(self, N: int, beta0: float = V.BETA0, chi=None, J: int = 3, K: int = 20000, dps: int = 70):
        chi = chi or V.chi4()
        self.w = V.planted_weights(N, beta0, chi)
        self.m = np.arange(N + 1, dtype=float)
        self.J = J
        self.T = []
        with mp.workdps(dps):
            for j in range(J + 1):
                head = V._exact_head(N, beta0, chi, j, K)
                rest = mp.mpf(float(np.sum(self.w[K + 1:] * self.m[K + 1:] ** (-2.0 * j)))) if N > K else 0
                self.T.append(float(mp.re(V.inv_D(chi, mp.mpf(beta0), mp.mpf(2 * j + 1))) - head - rest))

    def coeffs(self) -> np.ndarray:
        """a_m (not a_m/m): for the Landau partial sums A_D(t)."""
        return self.w * self.m


def envelope(F, k0: int, k1: int, du: float = 0.002) -> np.ndarray:
    """max |F| over each decade [10^k, 10^(k+1)), k0 <= k < k1."""
    out = []
    for k in range(k0, k1):
        x = np.exp(np.arange(k * math.log(10), (k + 1) * math.log(10), du))
        out.append(float(np.max(np.abs(F(x)))))
    return np.array(out)
