"""Step 2: numerics for the alpha = 1 endpoint (numerical evidence, not proof).

For a nontrivial character chi, f_chi(x) = M_chi(x) - e^(-x)/L(1, chi) and

    H(s) = Gamma(s) (1/L(1 - 2s, chi) - 1/L(1, chi))

is the Mellin transform of f_chi on -1 < Re s < 0 (`hlr`, `majorana_counterterm`). H is analytic at s = 0 with
H(0) = 2 L'(1, chi)/L(1, chi)^2, and on Re s = 0 it only sees L on Re w = 1, where L has no zeros. The endpoint
statement (Lean, unconditional, no GRH):

    int_0^oo |f_chi(x)|^2 x^(-1) dx = C(1) = (1/2pi) int_R |H(it)|^2 dt,

and Parseval in Majorana's Laguerre tower at alpha = 1: sum_m |c_m(1)|^2 = C(1), c_m(1) the coefficients of f_chi in
psi_m(x) = N_m x e^(-x) L_m^(1)(2x), orthonormal in L^2(x^(-1) dx). The input on the line is a polynomial bound
|1/L(1 + it, chi)| <= C (|t| + 2)^4 (3-4-1); classically it is O(log |t|).

This module holds the numerics: C(1) on the Mellin side (vectorised L and mpmath), the x-side integral two ways,
the tower sums, and the 1/L(1 + it) scan. The checks with their done criteria are in `endpoint_checks` and
docs/endpoint_done_criteria.md.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import combined as Cb, hlr, majorana_counterterm as K, majorana_reg as R

_XG, _WG = np.polynomial.legendre.leggauss(20)
_BERN = [float(mp.bernoulli(2 * k)) for k in range(1, 16)]


# ------------------------------------------------------------------ L(s, chi), vectorised (Hurwitz + Euler-Maclaurin)
def char_values(chi) -> np.ndarray:
    """chi(0), ..., chi(q-1) as complex doubles rebuilt from the exact roots of unity (`hlr.exact_values`)."""
    with mp.workdps(30):
        return np.array([complex(v) for v in hlr.exact_values(chi)], dtype=complex)


def L_vec(chi, s, n_bern: int = 12) -> np.ndarray:
    """L(s, chi) = q^(-s) sum_r chi(r) zeta(s, r/q) for an array s (Re s > 0, s != 1), each Hurwitz zeta by direct sum
    over n < N plus Euler-Maclaurin at a = n + r/q with N >= |s|: the EM terms shrink like (|s|/(2 pi a))^(2k)."""
    s = np.atleast_1d(np.asarray(s, dtype=complex))
    q = chi.q
    vals = char_values(chi)
    out = np.empty(len(s), dtype=complex)
    order = np.argsort(np.abs(s))
    for i0 in range(0, len(s), 256):
        idx = order[i0:i0 + 256]
        ss = s[idx]
        N = int(max(40, np.max(np.abs(ss)))) + 1
        n = np.arange(N, dtype=float)
        tot = np.zeros(len(ss), dtype=complex)
        for r in range(1, q):
            if abs(vals[r]) < 0.5:
                continue
            a = n + r / q
            head = np.exp(-np.outer(ss, np.log(a))).sum(axis=1)
            A = N + r / q
            la = math.log(A)
            em = np.exp((1 - ss) * la) / (ss - 1) + 0.5 * np.exp(-ss * la)
            poch = ss.copy()                       # (s)_(2k-1)
            fact = 2.0                             # (2k)!
            for k in range(1, n_bern + 1):
                em += _BERN[k - 1] / fact * poch * np.exp(-(ss + 2 * k - 1) * la)
                poch = poch * (ss + 2 * k - 1) * (ss + 2 * k)
                fact *= (2 * k + 1) * (2 * k + 2)
            tot += vals[r] * (head + em)
        out[idx] = np.exp(-ss * math.log(q)) * tot
    return out


# ------------------------------------------------------------------ E1. the Mellin side C(1)
def H0(chi, dps: int = 30) -> complex:
    """H(0) = 2 L'(1)/L(1)^2 (L' at w = 1 by `hlr.Ld_of`; it agrees with the Stieltjes-constant formula to 30 digits)."""
    with mp.workdps(dps):
        return complex(2 * hlr.Ld_of(chi)(1) / hlr.L_of(chi)(1) ** 2)


def H0_limit(chi, h: float = 2e-3) -> complex:
    """lim_(t -> 0) H(it) from `H_vec` only: g(h) = (H(ih) + H(-ih))/2 = H(0) + O(h^2), Richardson (4 g(h/2) - g(h))/3."""
    g = lambda u: complex(np.mean(H_vec(chi, np.array([u, -u]))))
    return (4 * g(h / 2) - g(h)) / 3


def H_it(chi, t: float, dps: int = 30) -> complex:
    """H(it) in mpmath; |t| < 1e-8 returns H(0) (removable singularity)."""
    with mp.workdps(dps):
        t = mp.mpf(t)
        if abs(t) < mp.mpf(10) ** -8:
            return H0(chi, dps)
        z = mp.mpc(0, t)
        return complex(mp.gamma(z) * (1 / hlr.L_of(chi)(1 - 2 * z) - 1 / hlr.L_of(chi)(1)))


def H_vec(chi, t: np.ndarray) -> np.ndarray:
    """H(it) for an array t (no t = 0), from `L_vec` and scipy's complex Gamma."""
    from scipy.special import gamma
    t = np.asarray(t, dtype=float)
    inv1 = complex(hlr.inv_L1(chi))
    return gamma(1j * t) * (1 / L_vec(chi, 1 - 2j * t) - inv1)


def C1_vec(chi, y_max: float = 30.0, width: float = 1.0) -> float:
    """(1/2pi) int_(-y_max)^(y_max) |H(it)|^2 dt by 20-point Gauss-Legendre panels (t = 0 is a panel edge, never a node);
    |H(it)|^2 ~ |1/L|^2 (2pi/|t|) e^(-pi|t|) makes the cut at y_max = 30 an e^(-94) error."""
    edges = np.arange(-y_max, y_max + 1e-9, width)
    a, b = edges[:-1], edges[1:]
    t = ((b - a)[:, None] / 2) * _XG[None, :] + ((b + a)[:, None] / 2)
    w = (b - a)[:, None] / 2 * _WG[None, :]
    v = np.abs(H_vec(chi, t.ravel())) ** 2
    return float(np.sum(v * w.ravel()) / (2 * math.pi))


def C1_mp(chi, y_max: float = 30.0, step: float = 2.0, dps: int = 20) -> float:
    """The same integral by mpmath tanh-sinh with mp.dirichlet (independent of `L_vec` and of the panels)."""
    with mp.workdps(dps):
        vals = hlr.exact_values(chi)                       # once, not per evaluation (`hlr.L_of` rebuilds them)
        inv1 = hlr.inv_L1(chi)
        h0 = mp.mpc(H0(chi, dps))

        def f(t):
            if abs(t) < mp.mpf(10) ** -8:
                return abs(h0) ** 2
            z = mp.mpc(0, t)
            return abs(mp.gamma(z) * (1 / mp.dirichlet(1 - 2 * z, vals) - inv1)) ** 2
        pts = [mp.mpf(p) for p in np.arange(-y_max, y_max + 1e-9, step).round(6).tolist()]
        return float(mp.quad(f, pts) / (2 * mp.pi))


def cut_bound(chi, y_max: float) -> float:
    """(1/pi) int_(y_max)^oo |H(it)|^2 dt <~ (1/pi) |H(i y_max)|^2/pi (|H|^2 decays like e^(-pi t))."""
    return max(abs(H_it(chi, y_max)) ** 2, abs(H_it(chi, -y_max)) ** 2) / math.pi ** 2 * 2


# ------------------------------------------------------------------ E2. the x side
def f_series(chi, X0: float = 50.0):
    """x -> f_chi(x) from the power series (`hlr.Series`, mpmath, no zeros) on (0, X0]."""
    ser = hlr.Series(chi, 0, xmax=X0)
    inv1 = hlr.inv_L1(chi)

    def f(x):
        with mp.workdps(ser.dps):
            return complex(ser(x) - inv1 * mp.exp(-mp.mpf(x)))
    return f


def head_integral(f, x0: float, X0: float, h: float = 0.1) -> float:
    """int_x0^X0 |f|^2 x^(-1) dx: Gauss-Legendre panels of width h in u = log x (dx/x = du)."""
    u0, u1 = math.log(x0), math.log(X0)
    n = int(math.ceil((u1 - u0) / h))
    edges = np.linspace(u0, u1, n + 1)
    tot = 0.0
    for a, b in zip(edges[:-1], edges[1:]):
        xs = np.exp((b - a) / 2 * _XG + (b + a) / 2)
        tot += (b - a) / 2 * float(np.sum(_WG * np.array([abs(f(float(x))) ** 2 for x in xs])))
    return tot


def near_zero(chi, x0: float) -> float:
    """int_0^x0 |f|^2/x ~ |f'(0)|^2 x0^2/2, f'(0) = 1/L(1) - 1/L(3) (f = O(x) at 0 since M(0+) = 1/L(1))."""
    Lf = hlr.L_of(chi)
    with mp.workdps(30):
        b1 = complex(hlr.inv_L1(chi) - 1 / Lf(3))
    return abs(b1) ** 2 * x0 ** 2 / 2


def closed_tail1(s: np.ndarray, c: np.ndarray, X: float) -> float:
    """int_X^oo |sum c_j x^(-s_j)|^2 x^(-1) dx = sum c_j conj(c_k) X^(-S)/S, S = s_j + conj(s_k) (alpha = 1)."""
    S = s[:, None] + np.conj(s)[None, :]
    return float(np.real(np.sum(np.outer(c, np.conj(c)) * np.exp(-S * math.log(X)) / S)))


def x_side_series(chi, ze: hlr.ZeroExpansion, X0: float = 50.0, x0: float = 1e-8, h: float = 0.1) -> dict:
    """Method A: power series on [x0, X0] + |f'(0)|^2 x0^2/2 below + the zero expansion in closed form beyond X0
    (e^(-X0)/L(1) is dropped there: e^(-50) = 2e-22)."""
    head = head_integral(f_series(chi, X0), x0, X0, h)
    s, c = Cb._terms(ze, X0, tol=1e-24)
    tail = closed_tail1(s, c, X0)
    return {"head": head, "tail": tail, "zero": near_zero(chi, x0), "total": head + tail + near_zero(chi, x0)}


def x_side_mobius(chi, ze: hlr.ZeroExpansion, N: int = 100000, x0: float = 1e-6, X: float = 1e4, h: float = 0.1) -> dict:
    """Method B: the Moebius sum with tails (`majorana_counterterm.FSide`, no zeros, no series) on [x0, X], the zero
    expansion in closed form beyond X."""
    F = K.FSide(chi, N)
    head = K.truncated_norms(F, 1.0, [X], x0=x0, h=h)[0]
    s, c = Cb._terms(ze, X, tol=1e-24)
    tail = closed_tail1(s, c, X)
    return {"head": head, "tail": tail, "zero": near_zero(chi, x0), "total": head + tail + near_zero(chi, x0)}


# ------------------------------------------------------------------ E3. the tower at alpha = 1
def tower_coeffs(chi, nmax: int, Kfft: int, N: int = 3000) -> np.ndarray:
    """c_m(1), m < nmax, from Majorana's generating function (1 - r)^(-2) Laplace(f)((1 + r)/(1 - r)) on |r| = rho
    (`majorana_counterterm.tower_coeffs_f` at alpha = 1)."""
    return K.tower_coeffs_f(chi, 1.0, nmax, Kfft, N)


def partial_sums(c: np.ndarray) -> np.ndarray:
    """S_n = sum_(m < n) |c_m|^2 for n = 1 .. len(c) (S[n - 1] = S_n)."""
    return np.cumsum(np.abs(c) ** 2)


def gap_law(ze: hlr.ZeroExpansion, ns, kappa: float = 2.0) -> np.ndarray:
    """Predicted C(1) - S_n: the x-side tail beyond kappa n (psi_m lives on x <~ 2m), from the zero expansion with
    its trivial terms. With only the zeros: ~ 2B (kappa n)^(-1/2) * 2 = (B/h)(2n)^(-2h) at h = 1/4 (`majorana_cutoff`)."""
    s, c = Cb._terms(ze, kappa * min(ns), tol=1e-24)
    return np.array([closed_tail1(s, c, kappa * n) for n in ns])


def loglog_fit(ns, vals) -> float:
    return float(np.polyfit(np.log(np.asarray(ns, dtype=float)), np.log(np.asarray(vals)), 1)[0])


# ------------------------------------------------------------------ E4. 1/L(1 + it)
def inv_L_scan(chi, T: float, step: float = 0.02) -> tuple[np.ndarray, np.ndarray]:
    """t in [-T, T] (step) and |1/L(1 + it, chi)| from `L_vec`."""
    t = np.arange(-T, T + 1e-9, step)
    return t, 1 / np.abs(L_vec(chi, 1 + 1j * t))


def refine_peaks(chi, t: np.ndarray, v: np.ndarray, k: int = 5, half: float = 0.05, n: int = 401) -> list:
    """(t*, grid value, refined value) at the k largest local maxima of v/log(|t| + 3): a fine grid of n points on
    [t* - half, t* + half] around each."""
    r = v / np.log(np.abs(t) + 3)
    loc = np.where((r[1:-1] >= r[:-2]) & (r[1:-1] >= r[2:]))[0] + 1
    loc = loc[np.argsort(r[loc])[::-1][:k]]
    out = []
    for i in loc:
        tt = np.linspace(t[i] - half, t[i] + half, n)
        rr = 1 / np.abs(L_vec(chi, 1 + 1j * tt)) / np.log(np.abs(tt) + 3)
        out.append((float(t[i]), float(r[i]), float(rr.max())))
    return out


def window_max(t: np.ndarray, r: np.ndarray, Ts) -> list:
    """max of r over T/10 <= |t| <= T for each T (the first window is |t| <= T)."""
    out = []
    for j, T in enumerate(Ts):
        lo = 0.0 if j == 0 else T / 10
        m = (np.abs(t) >= lo) & (np.abs(t) <= T)
        out.append(float(r[m].max()))
    return out
