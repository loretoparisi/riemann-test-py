"""Step 2, U4: numerics for the zeta case of the Hardy-Littlewood equivalence (numerical evidence, not proof).

M_zeta(x) = sum_n mu(n)/n e^(-x/n^2) = sum_k (-x)^k / (k! zeta(2k+1)). There is no constant term: the would-be constant
sum mu(n)/n = 1/zeta(1) is 0 (PNT strength). On -1 < Re s < 0 its Mellin transform is

    H_zeta(s) = Gamma(s)/zeta(1 - 2s) = -2 Gamma(s+1)/Z1(1 - 2s),     Z1(w) = (w - 1) zeta(w)  (`riemannZeta_1` form),

analytic at s = 0 with H_zeta(0) = -2: the pole of Gamma and the pole of zeta cancel, 1/zeta(1 - 2s) ~ -2s, and
H_zeta(s) = -2 - 2 gamma s + O(s^2). Lean (Step 2 U4): RH <=> int_0^oo |M_zeta|^2 x^(1-2alpha) dx < oo for all
alpha in (3/4, 1) (Hardy-Littlewood 1918, L^2 form), and a finite norm at alpha excludes zeros with Re w > 2alpha - 1.

This module holds the numerics: H_zeta and its clean form (Z1 from the Stieltjes series), the x-side Mellin integral
including 0 <= Re s < 1/4, decade maxima of x^(1/4)|M|, the line norm near alpha = 3/4 with the diagonal exponent
formed from h = 1/4 - c exactly, and the planted series D(w) = zeta(w)(1 - 2^(beta - w)) with a direct Dirichlet sum.
The checks with their done criteria are in `zeta_u4_checks` and docs/zeta_done_criteria.md. (`riemann_lab.zeta` is the
unrelated Riemann-Siegel module.)
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import combined as Cb, converse as V, hlr, uncond as U, zeros
from .criteria import mobius_array

BETA = 0.8


# ------------------------------------------------------------------ zeros
def zeta_zeros(T: float = 80.0) -> np.ndarray:
    """Positive ordinates of the zeros of zeta below T (`zeros.first_zeros`)."""
    z = zeros.first_zeros(int(T / 2.5) + 5)
    return np.asarray(z)[np.asarray(z) <= T]


def expansion(T: float = 80.0) -> hlr.ZeroExpansion:
    z = zeta_zeros(T)
    return hlr.ZeroExpansion(None, z, z)


def B_const(ze: hlr.ZeroExpansion) -> float:
    """B = (1/2) sum |c_rho|^2 = (1/8) sum |Gamma((1-rho)/2)/zeta'(rho)|^2, the limit of (alpha - 3/4) N(alpha)."""
    return Cb.B_from_zeros(ze)


# ------------------------------------------------------------------ S1. H_zeta at s = 0
def H(s):
    """Gamma(s)/zeta(1 - 2s) at the working precision (s != 0)."""
    s = mp.mpmathify(s)
    return mp.gamma(s) / mp.zeta(1 - 2 * s)


def Z1_stieltjes(w, n: int = 40):
    """Z1(w) = (w - 1) zeta(w) = 1 + sum_(k<n) (-1)^k gamma_k (w - 1)^(k+1)/k!  (Stieltjes constants; entire)."""
    u = mp.mpmathify(w) - 1
    return 1 + mp.fsum((-1) ** k * mp.stieltjes(k) * u ** (k + 1) / mp.factorial(k) for k in range(n))


def H_clean(s, n: int = 40):
    """-2 Gamma(s + 1)/Z1(1 - 2s), Z1 from the Stieltjes series: defined at s = 0 (value -2), independent of mp.zeta."""
    s = mp.mpmathify(s)
    return -2 * mp.gamma(s + 1) / Z1_stieltjes(1 - 2 * s, n)


def analytic_scan(radii, n_dir: int = 8, dps: int = 40) -> dict:
    """For each radius r and direction theta = 2 pi k/n_dir: |H(s) + 2|/r, |(H + 2)/s + 2 gamma|/r and the clean-form
    relative difference, s = r e^(i theta)."""
    out = {"r": list(radii), "d0": [], "d1": [], "e1": [], "clean": []}
    with mp.workdps(dps):
        g2 = 2 * mp.euler
        for r in radii:
            d0, d1, e1, cl = 0.0, 0.0, 0.0, 0.0
            for k in range(n_dir):
                s = mp.mpf(r) * mp.expjpi(mp.mpf(2 * k) / n_dir)
                h = H(s)
                d0 = max(d0, float(abs(h + 2) / r))
                e = abs((h + 2) / s + g2)
                e1 = max(e1, float(e))
                d1 = max(d1, float(e / r))
                cl = max(cl, float(abs(H_clean(s) / h - 1)))
            out["d0"].append(d0)
            out["d1"].append(d1)
            out["e1"].append(e1)
            out["clean"].append(cl)
    return out


# ------------------------------------------------------------------ S2. Mellin, x side (no constant term)
def mellin_x(s, ser: hlr.Series, ze: hlr.ZeroExpansion, X0: float, dps: int = 20) -> complex:
    """int_0^oo M(x) x^(s-1) dx for -1 < Re s < 1/4 (Re s >= 0 needs the zeros on the line): the power series termwise
    on [0, 1] (int_0^1 x^(s-1+k) dx = 1/(s+k), k >= 1; the k = 0 coefficient 1/zeta(1) is 0), quadrature on [1, X0], the
    zero expansion termwise in closed form on [X0, oo). `hlr.mellin_strip` without its c0 X0^s/s term (0/0 at s = 0)."""
    with mp.workdps(dps):
        s = mp.mpc(s)
        head = mp.fsum((-1) ** k / (mp.factorial(k) * (s + k)) * ser.inv[k] for k in range(1, ser.kmax + 1))
        pts = [1] + [p for p in (5, 20, 50, 80) if p < X0] + [X0]
        head += mp.quad(lambda x: x ** (s - 1) * ser(x), pts)
        tail = mp.mpc(0)
        for s0, c in zip(ze.s0, ze.c):
            tail += mp.mpc(c) * mp.mpf(X0) ** (s - s0) / (s0 - s)
        for s0, c in ze.triv:
            t = c * mp.mpf(X0) ** (s - s0) / (s0 - s)
            tail += t
            if abs(t) < 1e-25:
                break
        return complex(head + tail)


def H_value(s, dps: int = 30) -> complex:
    with mp.workdps(dps):
        return complex(H_clean(s) if s == 0 else H(s))


# ------------------------------------------------------------------ S3. decade maxima of x^(1/4)|M|
def decade_p14(ze: hlr.ZeroExpansion, k0: int, k1: int, du: float = 0.002) -> np.ndarray:
    """P_k = max x^(1/4)|M(x)| on [10^k, 10^(k+1)), from the zero expansion (with the trivial terms; valid for x >= 1)."""
    s, c, _ = U.expansion_terms(ze, 1.0)
    out = []
    for k in range(k0, k1):
        u = np.arange(k * math.log(10), (k + 1) * math.log(10), du)
        f = np.exp(-np.outer(u, s)) @ c
        out.append(float(np.max(np.abs(f) * np.exp(u / 4))))
    return np.array(out)


def small_x_p14(ser: hlr.Series, n: int = 200) -> float:
    """max x^(1/4)|M(x)| over (0, 1] from the power series (M ~ -x/zeta(3) at 0)."""
    xs = np.logspace(-6, 0, n)
    return max(abs(complex(ser(float(x)))) * x ** 0.25 for x in xs)


def mobius_scan(mob: hlr.MobiusSum, ze: hlr.ZeroExpansion, k0: int, k1: int, npts: int = 300):
    """Decade maxima of x^(1/4)|M| from the Moebius sum alone on npts log-spaced points per decade, and the largest
    x^(1/4)(|Moebius - expansion| + budget) at those points."""
    s, c, _ = U.expansion_terms(ze, 1.0)
    mx, worst = [], 0.0
    for k in range(k0, k1):
        xs = np.exp(np.linspace(k * math.log(10), (k + 1) * math.log(10), npts, endpoint=False))
        m = 0.0
        ex = U.eval_terms(s, c, xs)
        for x, e in zip(xs, ex):
            v, b = mob(float(x))
            m = max(m, abs(v) * x ** 0.25)
            worst = max(worst, (abs(v - e) + b) * x ** 0.25)
        mx.append(m)
    return np.array(mx), worst


# ------------------------------------------------------------------ S4. line norm near alpha = 3/4
def _tail_h(s: np.ndarray, c: np.ndarray, h, X0: float) -> float:
    """sum_(j,k) c_j conj(c_k) X0^(-S)/S, S = s_j + conj(s_k) - 2c with c = 1/4 - h, the real part formed as
    (Re s_j + Re s_k - 1/2) + 2h so that the diagonal of the nontrivial terms is exactly 2h (h may be tiny)."""
    re = np.real(s)[:, None] + np.real(s)[None, :] - 0.5
    im = np.imag(s)[:, None] - np.imag(s)[None, :]
    S = (re + 2 * float(h)) + 1j * im
    return float(np.real(np.sum(np.outer(c, np.conj(c)) * np.exp(-S * math.log(X0)) / S)))


def norm_near_quarter(h, ser: hlr.Series, ze: hlr.ZeroExpansion, X0: float = 30.0) -> float:
    """N at c = 1/4 - h on the x side: head on [0, X0] by `combined.line_norm_x` (its own closed tail removed; the head
    is insensitive to rounding c to a double), plus the closed tail with the exact diagonal exponent."""
    c = 0.25 - float(h)
    s, cc = Cb._terms(ze, X0)
    S = s[:, None] + np.conj(s)[None, :] - 2 * c
    tail_float = float(np.real(np.sum(np.outer(cc, np.conj(cc)) * np.exp(-S * math.log(X0)) / S)))
    head = Cb.line_norm_x(c, ser, ze, X0) - tail_float
    return head + _tail_h(s, cc, h, X0)


def partial_integrals(alpha: float, ser: hlr.Series, ze: hlr.ZeroExpansion, Xs, X0: float = 30.0) -> dict:
    """I(oo) = int_0^oo |M|^2 x^(1-2alpha), I(X) by quadrature of the zero expansion beyond X0, the closed tails, and
    the segment integrals int_(X_i)^(X_(i+1)) by their own quadrature."""
    c = 1 - alpha
    Iinf = Cb.line_norm_x(c, ser, ze, X0)
    s, cc = Cb._terms(ze, X0)
    head = Iinf - U.closed_tail(s, cc, alpha, X0)
    IX = head + U.expansion_integral(s, cc, alpha, X0, Xs)
    tails = np.array([U.closed_tail(s, cc, alpha, X) for X in Xs])
    seg = np.array([U.expansion_integral(s, cc, alpha, X1, [X2])[0] for X1, X2 in zip(Xs[:-1], Xs[1:])])
    return {"Iinf": Iinf, "IX": IX, "tails": tails, "seg": seg}


def growth_limit(hs, vals, B: float) -> float:
    """Quadratic fit of hN in h on the three smallest h (hN = B + a h + b h^2), extrapolated to h = 0."""
    hs, vals = np.asarray(hs), np.asarray(vals)
    sc = hs[-3:] / hs[-1]
    return float(np.polyfit(sc, vals[-3:] / B, 2)[-1]) * B


# ------------------------------------------------------------------ S5. planted zero: D(w) = zeta(w)(1 - 2^(beta - w))
def ratio(beta: float = BETA) -> float:
    return 2.0 ** (beta - 1)


def inv_D(beta, w):
    """1/D(w) = 1/(zeta(w)(1 - 2^(beta - w))); 0 at w = 1 (pole of zeta)."""
    w = mp.mpmathify(w)
    if w == 1:
        return mp.mpf(0)
    return 1 / (mp.zeta(w) * (1 - mp.mpf(2) ** (mp.mpf(beta) - w)))


def planted_md(beta: float = BETA, T: float = 80.0) -> V.MD:
    """M_D(x) = sum_k r^k M_zeta(x/4^k) by `converse.MD` with chi = None (the composition needs no chi(2) = 0: 1/D is
    1/zeta convolved with sum_k 2^(k beta) 2^(-kw), supported on the powers of 2)."""
    z = zeta_zeros(T)
    return V.MD(None, z, z, beta)


def planted_coeff(beta: float = BETA) -> float:
    """c = Gamma(p)/(2 log 2 zeta(beta)), p = (1 - beta)/2: M_D ~ c x^(-p)."""
    return V.lead_coeff(None, beta)


def planted_residue(beta: float = BETA, h: float = 1e-12, dps: int = 40) -> float:
    """-lim (s - p) Gamma(s)/D(1 - 2s), from D evaluated directly at s = p + h."""
    with mp.workdps(dps):
        p = (1 - mp.mpf(beta)) / 2
        s = p + mp.mpf(h)
        return float(mp.re(-(s - p) * mp.gamma(s) * inv_D(beta, 1 - 2 * s)))


class PlantedSum:
    """M_D(x) = sum_(m <= N) a_m/m e^(-x/m^2) + sum_(j <= J) (-x)^j/j! T_j,  a_m/m = sum_(2^k d = m) r^k mu(d)/d,
    T_j = 1/D(2j+1) - sum_(m <= N) a_m m^-(2j+1) (head m <= K in mpmath from exact mu, the rest in float). No zeros.
    Remainder <= x^(J+1)/((J+1)!(2J+2)N^(2J+2)(1 - r))."""

    def __init__(self, N: int, beta: float = BETA, J: int = 3, K: int = 20000, dps: int = 50):
        mu = mobius_array(N)
        r = ratio(beta)
        w = np.zeros(N + 1)
        d = np.arange(1, N + 1)
        k, step = 0, 1
        while step <= N:
            dd = d[: N // step]
            w[dd * step] += r ** k * mu[dd] / dd
            k += 1
            step *= 2
        self.w, self.m, self.J, self.N, self.r = w, np.arange(N + 1, dtype=float), J, N, r
        self.T = []
        Km = min(N, K)
        with mp.workdps(dps):
            rm = mp.mpf(2) ** (mp.mpf(beta) - 1)
            for j in range(J + 1):
                head = mp.mpf(0)
                q = rm / mp.mpf(4) ** j
                for dv in range(1, Km + 1):
                    if mu[dv]:
                        kmax = (Km // dv).bit_length() - 1          # largest k with dv 2^k <= Km
                        geo = (1 - q ** (kmax + 1)) / (1 - q)
                        head += int(mu[dv]) * mp.mpf(dv) ** (-2 * j - 1) * geo
                rest = float(np.sum(w[Km + 1:] * self.m[Km + 1:] ** (-2.0 * j))) if N > Km else 0.0
                self.T.append(float(inv_D(beta, 2 * j + 1) - head - rest))

    def __call__(self, x: float) -> tuple[float, float]:
        val = float(np.sum(self.w[1:] * np.exp(-x / self.m[1:] ** 2)))
        fact = 1.0
        for j, T in enumerate(self.T):
            if j:
                fact *= j
            val += (-x) ** j / fact * T
        J = self.J
        bound = x ** (J + 1) / (math.factorial(J + 1) * (2 * J + 2) * float(self.N) ** (2 * J + 2) * (1 - self.r))
        return val, bound
