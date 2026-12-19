"""Step 2 U3: numerics for the zero-free-region decay of M_chi (numerical evidence, not proof).

Lean states the classical region as a named predicate

    ZeroFreeRegion chi c A:  for |Im w| >= 1 and 1 - c/log(|Im w| + 3) <= Re w <= 3,
                             L(w, chi) != 0 and |1/L(w, chi)| <= C log(|Im w| + 3)^A

and proves it with A = 1 for every chi != 1 (zeroFreeRegion_holds: Landau's lemma, the 3-4-1 inequality for -L'/L,
de la Vallee Poussin's argument, 1/L << log t by Gronwall). Under it, Lean shifts the Mellin inversion of f_chi = M_chi - e^(-x)/L(1, chi), whose transform is
H(s) = Gamma(s) (1/L(1 - 2s, chi) - 1/L(1, chi)), from Re s = 0 to Re s = sigma = c1/log(T + 3) on |Im s| <= T,
T = sqrt(log x). With w = 1 - 2s:

    f(x) = (1/2pi) int_(-T)^T H(sigma + iy) x^(-sigma - iy) dy                      (right edge)
         + (1/2pi i) int_0^sigma [H(u - iT) x^(-u + iT) - H(u + iT) x^(-u - iT)] du   (horizontals)
         + (1/2pi) int_(|y| > T) H(iy) x^(-iy) dy                                     (tails)

and |f(x)| <= B(x), the same three pieces with absolute values. That gives |M| <= C exp(-c' sqrt(log x)) and
N_alpha(X) = int_0^X |M|^2 x^(1-2alpha) dx <= C (1 + X^(2-2alpha) exp(-c' sqrt(log X))) for alpha < 1.

This module holds the numerics: the region scan (L and 1/L off the line), the contour pieces, the decay profile,
N_alpha, and the intermediate statements of the Lean proof of the region (Z6). The checks with their done criteria are in `zfr_checks` and docs/zfr_done_criteria.md.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import endpoint as E, hecke, hlr, uncond as U
from .primes import sieve

_XG, _WG = np.polynomial.legendre.leggauss(20)


# ------------------------------------------------------------------ helpers
def gl_panels(edges) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Gauss-Legendre nodes (n_panels, 20), weights, and the panel midpoints for the given panel edges."""
    edges = np.asarray(edges, dtype=float)
    a, b = edges[:-1], edges[1:]
    y = ((b - a)[:, None] / 2) * _XG[None, :] + ((b + a)[:, None] / 2)
    return y, (b - a)[:, None] / 2 * _WG[None, :], (a + b) / 2


def uniform_edges(a: float, b: float, width: float) -> np.ndarray:
    n = max(1, int(math.ceil((b - a) / width - 1e-9)))
    return np.linspace(a, b, n + 1)


def H_s(chi, s) -> np.ndarray:
    """H(s) = Gamma(s) (1/L(1 - 2s) - 1/L(1)) for an array s (no s = 0), from `endpoint.L_vec` and scipy's Gamma."""
    from scipy.special import gamma
    s = np.asarray(s, dtype=complex)
    inv1 = complex(hlr.inv_L1(chi))
    return gamma(s) * (1 / E.L_vec(chi, (1 - 2 * s).ravel()).reshape(s.shape) - inv1)


def T_of(x: float) -> float:
    return math.sqrt(math.log(x))


def sigma_of(T: float, c1: float) -> float:
    return c1 / math.log(T + 3)


def c_needed(T: float, c1: float) -> float:
    """Smallest c with the right edge w = 1 - 2 sigma - 2iy, 1/2 <= |y| <= T, inside R(c): 2 c1 log(2T + 3)/log(T + 3)
    (log(2|y| + 3)/log(T + 3) is largest at |y| = T)."""
    return 2 * c1 * math.log(2 * T + 3) / math.log(T + 3)


# ------------------------------------------------------------------ Z1. the region: L and 1/L in R(c)
def re_curve(t, c: float, theta: float = 1.0) -> np.ndarray:
    """Re w = 1 - theta c/log(|t| + 3): theta = 1 is the boundary of R(c), theta = 0 the line Re w = 1."""
    return 1 - theta * c / np.log(np.abs(np.asarray(t, dtype=float)) + 3)


def t_grid(T: float, step: float, t0: float = 1.0) -> np.ndarray:
    """t in -[t0, T] U [t0, T] with the given step."""
    t = np.arange(t0, T + 1e-9, step)
    return np.concatenate([-t[::-1], t])


def L_on(chi, re, t) -> np.ndarray:
    return E.L_vec(chi, np.asarray(re, dtype=float) + 1j * np.asarray(t, dtype=float))


def refine_extrema(chi, t: np.ndarray, vals: np.ndarray, re_fn, k: int = 5, largest: bool = True,
                   half: float = 0.05, n: int = 401, fn=None, tmin: float = 1.0) -> list:
    """(t*, grid value, refined value) at the k largest (or smallest) interior local extrema of vals on a fine grid
    of n points of [t* - half, t* + half], clipped to |t| >= tmin on the side of t* (the grid of `t_grid` puts
    t = -tmin next to t = tmin; that seam is not an extremum); fn(t, L) gives the quantity (default |L|), re_fn(t)
    the real part."""
    fn = fn or (lambda tt, L: np.abs(L))
    v = vals if largest else -vals
    same = np.sign(t[:-2]) == np.sign(t[2:])
    loc = np.where((v[1:-1] >= v[:-2]) & (v[1:-1] >= v[2:]) & same)[0] + 1
    loc = loc[np.argsort(v[loc])[::-1][:k]]
    out = []
    for i in loc:
        lo, hi = t[i] - half, t[i] + half
        lo, hi = (max(lo, tmin), hi) if t[i] > 0 else (lo, min(hi, -tmin))
        tt = np.linspace(lo, hi, n)
        rr = fn(tt, L_on(chi, re_fn(tt), tt))
        out.append((float(t[i]), float(vals[i]), float(rr.max() if largest else rr.min())))
    return out


def window_max(t: np.ndarray, r: np.ndarray, edges) -> list:
    """max of r over edges[j] <= |t| <= edges[j + 1]."""
    return [float(r[(np.abs(t) >= lo) & (np.abs(t) <= hi)].max()) for lo, hi in zip(edges[:-1], edges[1:])]


def box_min(chi, c: float, h: float = 0.01) -> float:
    """min |L| on |Im w| <= 1, 1 - c/log 3 <= Re w <= 1 (grid h x h): the part of the contour the region skips."""
    re = np.arange(1 - c / math.log(3), 1 + 1e-12, h)
    im = np.arange(-1, 1 + 1e-12, h)
    R, I = np.meshgrid(re, im)
    return float(np.abs(E.L_vec(chi, (R + 1j * I).ravel())).min())


# ------------------------------------------------------------------ Z2. the contour pieces
class LineH:
    """H(iy) on Gauss-Legendre panels of Re s = 0, |y| <= ycut, whose edges contain 0, every +-T in Ts and a uniform
    grid of the given width: reused for every x (only the phase x^(-iy) changes)."""

    def __init__(self, chi, Ts, width: float = 0.1, ycut: float = 40.0):
        base = uniform_edges(-ycut, ycut, width)
        edges = np.unique(np.concatenate([base, [0.0], Ts, -np.asarray(Ts)]))
        edges = edges[np.concatenate([[True], np.diff(edges) > 1e-9])]
        self.y, self.w, self.mid = gl_panels(edges)
        self.H = H_s(chi, 1j * self.y)

    def pieces(self, x: float, T: float) -> dict:
        """line = (1/2pi) int_R H(iy) x^(-iy) dy, tails (signed) and tails_abs = (1/2pi) int_(|y|>T) |H(iy)| dy."""
        ph = np.exp(-1j * self.y * math.log(x))
        g = self.H * ph * self.w
        out = np.abs(self.mid) > T
        return {"line": complex(g.sum() / (2 * math.pi)), "tails": complex(g[out].sum() / (2 * math.pi)),
                "tails_abs": float((np.abs(self.H) * self.w)[out].sum() / (2 * math.pi))}


def rect_pieces(chi, x: float, T: float, sigma: float, width: float = 0.1) -> dict:
    """The right edge Re s = sigma, |y| <= T, and the two horizontals Im s = +-T, 0 <= Re s <= sigma, signed and in
    absolute value (the horizontals use one 20-node panel per unit 0.02 of u; sigma <= 0.03)."""
    lx = math.log(x)
    y, w, _ = gl_panels(np.unique(np.concatenate([uniform_edges(-T, T, width), [0.0]])))
    s = sigma + 1j * y
    Hr = H_s(chi, s)
    right = complex(np.sum(Hr * np.exp(-s * lx) * w) / (2 * math.pi))
    right_abs = float(math.exp(-sigma * lx) * np.sum(np.abs(Hr) * w) / (2 * math.pi))
    u, wu, _ = gl_panels(uniform_edges(0.0, sigma, 0.02))
    sb, st = u - 1j * T, u + 1j * T
    Hb, Ht = H_s(chi, sb), H_s(chi, st)
    hor = complex((np.sum(Hb * np.exp(-sb * lx) * wu) - np.sum(Ht * np.exp(-st * lx) * wu)) / (2j * math.pi))
    hor_abs = float(np.sum(np.exp(-u * lx) * (np.abs(Hb) + np.abs(Ht)) * wu) / (2 * math.pi))
    return {"right": right, "right_abs": right_abs, "hor": hor, "hor_abs": hor_abs}


def contour(chi, line: LineH, x: float, c1: float, width: float = 0.1) -> dict:
    """All pieces at x for sigma = c1/log(T + 3), T = sqrt(log x): signed sum and the bound B = sum of |pieces|."""
    T = T_of(x)
    sig = sigma_of(T, c1)
    d = {"x": x, "T": T, "sigma": sig}
    d.update(rect_pieces(chi, x, T, sig, width))
    d.update(line.pieces(x, T))
    d["signed"] = d["right"] + d["hor"] + d["tails"]
    d["B"] = d["right_abs"] + d["hor_abs"] + d["tails_abs"]
    return d


def lean_K(chi, c1: float, ymax: float = 40.0, step: float = 0.01, levels=(0.0, 0.25, 0.5, 0.75, 1.0)) -> float:
    """K = max |H(s)| e^(|Im s|) over 0 <= Re s <= c1/log(|Im s| + 3), |Im s| <= ymax (grid; y avoids 0): the constant
    of `norm_fM_le_rect`, |f(x)| <= K x^(-sigma) + 5 K e^(-T/2)."""
    y = np.arange(-ymax + step / 2, ymax, step)
    best = 0.0
    for th in levels:
        s = th * c1 / np.log(np.abs(y) + 3) + 1j * y
        best = max(best, float(np.max(np.abs(H_s(chi, s)) * np.exp(np.abs(y)))))
    return best


def f_reference(chi, ze: hlr.ZeroExpansion, ser: hlr.Series | None, x: float) -> complex:
    """f(x) = M(x) - e^(-x)/L(1): power series for x <= ser.xmax, zero expansion beyond."""
    inv1 = complex(hlr.inv_L1(chi))
    if ser is not None and x <= ser.xmax:
        return complex(ser(x)) - inv1 * math.exp(-x)
    return complex(ze(x)[0]) - inv1 * math.exp(-x)


# ------------------------------------------------------------------ Z3. the decay profile
def decade_profile(ze: hlr.ZeroExpansion, k0: int, k1: int, du: float = 0.002) -> list:
    """[(u, |M|)] per decade [10^k, 10^(k+1)), k0 <= k < k1, M from the zero expansion with its trivial terms."""
    s, c, _ = U.expansion_terms(ze, 10.0 ** k0)
    out = []
    for k in range(k0, k1):
        u = np.arange(k * math.log(10), (k + 1) * math.log(10), du)
        out.append((u, np.abs(np.exp(-np.outer(u, s)) @ c)))
    return out


def weighted_max(prof: list, weight) -> np.ndarray:
    """max over each decade of |M| * weight(u), u = log x."""
    return np.array([float(np.max(m * weight(u))) for u, m in prof])


def fit_sqrtlog(prof: list) -> tuple[float, float]:
    """(c', residual RMS) of log E_k = a - c' sqrt(log x_k) on the decade maxima at their argmax."""
    lx = np.array([u[np.argmax(m)] for u, m in prof])
    le = np.log([m.max() for _, m in prof])
    p = np.polyfit(np.sqrt(lx), le, 1)
    return float(-p[0]), float(np.sqrt(np.mean((np.polyval(p, np.sqrt(lx)) - le) ** 2)))


def fit_power(prof: list) -> tuple[float, float]:
    """(p, residual RMS) of log E_k = a + p log x_k."""
    lx = np.array([u[np.argmax(m)] for u, m in prof])
    le = np.log([m.max() for _, m in prof])
    p = np.polyfit(lx, le, 1)
    return float(p[0]), float(np.sqrt(np.mean((np.polyval(p, lx) - le) ** 2)))


# ------------------------------------------------------------------ Z4. N_alpha(X), alpha < 1
def zero_to_one(chi, alpha: float, n: int = 40) -> float:
    """int_0^1 |M|^2 x^(1-2alpha) dx = sum_n b_n/(n + 2 - 2alpha) (`uncond.eps_closed` at eps = 1e-300)."""
    with mp.workdps(40):
        return float(U.eps_closed(U.series_coeffs(chi, n), alpha, 1e-300))


def zero_to_one_quad(chi, alpha: float, eps: float = 1e-12) -> float:
    """The same by quadrature: `uncond.eps_quad` on [eps, 1] + |1/L(1)|^2 eps^(2-2alpha)/(2-2alpha) below eps."""
    a0 = abs(complex(hlr.inv_L1(chi))) ** 2
    return U.eps_quad(chi, alpha, (eps,))[0] + a0 * eps ** (2 - 2 * alpha) / (2 - 2 * alpha)


class NAlpha:
    """N_alpha(X) = int_0^X |M|^2 x^(1-2alpha) dx: closed series on [0, 1], `uncond.HeadIntegral` on [1, X0], the zero
    expansion by quadrature on [X0, X] and in closed form beyond (N(oo), the GRH limit with the zeros used)."""

    def __init__(self, chi, ze: hlr.ZeroExpansion, X0: float = 30.0, cuts=(10.0, 30.0)):
        self.chi, self.X0 = chi, X0
        self.head = U.HeadIntegral(chi, cuts)
        self.s, self.c, _ = U.expansion_terms(ze, X0, tol=1e-24)
        self._z: dict = {}

    def zero_part(self, alpha: float) -> float:
        if alpha not in self._z:
            self._z[alpha] = zero_to_one(self.chi, alpha)
        return self._z[alpha]

    def __call__(self, alpha: float, Xs) -> np.ndarray:
        z = self.zero_part(alpha)
        out = []
        big = [X for X in Xs if X > self.X0]
        tail = dict(zip(big, U.expansion_integral(self.s, self.c, alpha, self.X0, big))) if big else {}
        for X in Xs:
            if X <= 1:
                out.append(z if X == 1 else float("nan"))
            elif X <= self.X0:
                out.append(z + self.head(alpha, X))
            else:
                out.append(z + self.head(alpha, self.X0) + tail[X])
        return np.array(out)

    def tail(self, alpha: float, X: float) -> float:
        return U.closed_tail(self.s, self.c, alpha, X)

    def limit(self, alpha: float) -> float:
        return self.zero_part(alpha) + self.head(alpha, self.X0) + self.tail(alpha, self.X0)


def bound_shape(X, alpha: float, cp: float) -> np.ndarray:
    """1 + X^(2-2alpha) exp(-c' sqrt(log X)) (the shape Lean proves for N_alpha, constant left out)."""
    X = np.asarray(X, dtype=float)
    return 1 + np.exp((2 - 2 * alpha) * np.log(X) - cp * np.sqrt(np.log(X)))


# ------------------------------------------------------------------ Z6. the Lean proof of the region (S3.1)
# Lean now proves ZeroFreeRegion chi c 1 for every chi != 1 (zeroFreeRegion_holds). These helpers check the
# intermediate statements numerically: the log-derivative 3-4-1 inequality (logDeriv_341), the von Mangoldt sum
# against 1/(sigma - 1) (exists_vonMangoldt_sum_le), |L'/L| <= sum Lambda(n) n^(-sigma) (norm_logDeriv_LFunction_le),
# |1/L| <= 1 + 1/(sigma - 1) (norm_inv_LFunction_le_of_one_lt), |L| <= C(|t| + 3) on the strip
# (exists_norm_LFunction_strip_le) and, in the region, L != 0 with |1/L| and |L'/L| both O(log(|t| + 3))
# (exists_norm_logDeriv_LFunction_le_log, zeroFreeRegion_holds).
def principal(q: int) -> hecke.Character:
    """The trivial character mod q (the Lean `1 : DirichletCharacter C q`), 0 at n with gcd(n, q) > 1."""
    return hecke.Character(q, f"chi{q}_0", tuple(complex(1 if math.gcd(n, q) == 1 else 0) for n in range(q)))


def char_sq(chi) -> hecke.Character:
    """chi^2 (exact on the roots of unity used by `hecke`)."""
    return hecke.Character(chi.q, chi.label + "^2", tuple(complex(v) * complex(v) for v in chi.values))


def induced(chi, q: int) -> hecke.Character:
    """chi induced to modulus q (a multiple of chi.q): an imprimitive character != 1."""
    assert q % chi.q == 0
    return hecke.Character(q, f"{chi.label}@{q}",
                           tuple(complex(chi.values[n % chi.q]) if math.gcd(n, q) == 1 else 0j for n in range(q)))


def L_logderiv(chi, s, r=0.05, n: int = 16) -> tuple[np.ndarray, np.ndarray]:
    """(L(s), L'(s)/L(s)) for an array s, L' by the trapezoid rule for Cauchy's formula on circles of radius r (an
    array: keep r below half the distance to s = 1 for the trivial character); the error is geometric in n."""
    s = np.atleast_1d(np.asarray(s, dtype=complex))
    r = np.broadcast_to(np.asarray(r, dtype=float), s.shape)
    th = np.exp(2j * math.pi * np.arange(n) / n)
    pts = s[:, None] + r[:, None] * th[None, :]
    Lc = E.L_vec(chi, pts.ravel()).reshape(pts.shape)
    d = (Lc / th[None, :]).mean(axis=1) / r
    L0 = E.L_vec(chi, s)
    return L0, d / L0


def vonmangoldt(N: int) -> np.ndarray:
    """Lambda(n), n = 0 .. N."""
    lam = np.zeros(N + 1)
    for p in sieve(N):
        pk = int(p)
        while pk <= N:
            lam[pk] = math.log(p)
            pk *= p
    return lam


def minus_zeta_logderiv(sigma) -> float:
    """sum Lambda(n) n^(-sigma) = -zeta'/zeta(sigma), sigma > 1 (mpmath)."""
    with mp.workdps(30):
        s = mp.mpf(sigma)
        return float(-mp.zeta(s, 1, 1) / mp.zeta(s))


def dirichlet_logderiv(chi, s: complex, lam: np.ndarray) -> tuple[complex, float]:
    """(-L'/L(s, chi) by its Dirichlet series sum_{n<=N} chi(n) Lambda(n) n^(-s), the tail bound
    sum_{n>N} log n n^(-sigma) <= (log N + 1/(sigma-1)) N^(1-sigma)/(sigma-1)), for Re s > 1."""
    N = len(lam) - 1
    n = np.arange(1, N + 1)
    cv = E.char_values(chi)[n % chi.q]
    v = complex(np.sum(cv * lam[1:] * np.exp(-s * np.log(n))))
    sg = s.real
    return v, (math.log(N) + 1 / (sg - 1)) * N ** (1 - sg) / (sg - 1)


def mp_logderiv(chi, s: complex) -> complex:
    """L'/L(s, chi) by mp.dirichlet (reference)."""
    with mp.workdps(25):
        vals = [mp.mpc(complex(v)) for v in chi.values]
        ss = mp.mpc(s)
        return complex(mp.dirichlet(ss, vals, 1) / mp.dirichlet(ss, vals))


def combo_341(chi, sigmas, t) -> np.ndarray:
    """Re(3(-L'/L)(sigma, chi_0) + 4(-L'/L)(sigma + it, chi) + (-L'/L)(sigma + 2it, chi^2)) on the grid sigmas x t
    (chi_0 the trivial character mod q: the Lean `logDeriv_341`); shape (len(sigmas), len(t))."""
    t = np.asarray(t, dtype=float)
    chi0, chi2 = principal(chi.q), char_sq(chi)
    out = []
    for sg in sigmas:
        r = min(0.05, (sg - 1) / 2)
        n = 16 if r == 0.05 else 48
        _, d0 = L_logderiv(chi0, np.array([sg + 0j]), r, n)
        _, d1 = L_logderiv(chi, sg + 1j * t, r, n)
        r2 = np.where(np.abs(2 * t) < 0.1, r, 0.05)       # chi^2 may be trivial: keep the pole at 1 outside the circle
        _, d2 = L_logderiv(chi2, sg + 2j * t, r2, 48)
        out.append(-(3 * d0[0] + 4 * d1 + d2).real)
    return np.array(out)


def combo_341_series(chi, sigma: float, t, lam: np.ndarray) -> tuple[np.ndarray, float]:
    """The same combination from the Dirichlet series: sum_n Lambda(n) n^(-sigma) (3 chi_0(n) + 4 Re(chi(n) n^(-it))
    + Re(chi(n)^2 n^(-2it))), termwise >= 0 since 3 + 4 cos a + cos 2a = 2(1 + cos a)^2; and the tail bound (x 8)."""
    N = len(lam) - 1
    n = np.arange(1, N + 1)
    cv = E.char_values(chi)[n % chi.q]
    w = lam[1:] * n ** (-sigma)
    ph = np.exp(-1j * np.outer(np.asarray(t, dtype=float), np.log(n)))
    terms = (3 * np.abs(cv) ** 2 + 4 * (cv * ph).real + (cv ** 2 * ph ** 2).real)
    tail = (math.log(N) + 1 / (sigma - 1)) * N ** (1 - sigma) / (sigma - 1)
    return terms @ w, 8 * tail


def region_scan(chi, c: float, T: float, step: float, thetas=(1.0, 0.5, 0.0), extra=(1.5, 2.0, 3.0), eta=1 / 16):
    """On 1 <= |t| <= T: for each level Re w = 1 - theta c/log(|t|+3), Re w = 1 + eta/log(|t|+3) (the point s_1 of the
    Lean proof) and the fixed lines in extra: (name, min |L|, window maxima of R = |1/L|/log(|t|+3) and of
    D = |L'/L|/log(|t|+3) over 1-10 and 10-T)."""
    t = t_grid(T, step)
    lg = np.log(np.abs(t) + 3)
    levels = [(f"theta {th}", re_curve(t, c, th)) for th in thetas]
    levels.append((f"1 + {eta:g}/log", 1 + eta / lg))
    levels += [(f"Re w = {re}", np.full(len(t), re)) for re in extra]
    edges = (1.0, 10.0, T)
    out = []
    for name, re in levels:
        L, d = L_logderiv(chi, re + 1j * t)
        out.append((name, float(np.abs(L).min()), window_max(t, 1 / np.abs(L) / lg, edges),
                    window_max(t, np.abs(d) / lg, edges)))
    return out
