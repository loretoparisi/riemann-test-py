"""Step 3 S3.2: numerics for the zeta parity results (numerical evidence, not proof).

M_zeta(x) = sum_n mu(n)/n (e^(-x/n^2) - 1) = sum_n mu(n)/n e^(-x/n^2) (sum mu(n)/n = 0: no constant term; the first form
is the Lean `Mzeta`, `Mt` for the trivial character mod 1). Its Mellin transform is

    H_zeta(s) = Gamma(s)/zeta(1 - 2s) = -2 Gamma(s + 1)/Z1(1 - 2s),     Z1(w) = (w - 1) zeta(w)  (`riemannZeta_1`),

analytic at s = 0 with H_zeta(0) = -2. Lean (S3.2) proves for zeta what S3.1 and Step 2 proved for chi != 1:

* the alpha = 1 endpoint: |1/Z1(w)| <= C (|Im w| + 2)^K on 1 <= Re w <= 3; M_zeta = inverse Mellin transform of
  H_zeta on Re s = 0; int_0^oo |M_zeta|^2 x^(-1) dx = C_zeta(1) = (1/2pi) int |H_zeta(iy)|^2 dy;
* the Majorana tower: sum_(m<n) |c_m^zeta(alpha)|^2 bounded <=> finite norm at alpha (0 < alpha < 1), RH <=> bounded for
  every alpha in (3/4, 1), and Parseval sum_m |c_m^zeta(1)|^2 = C_zeta(1), unconditionally;
* the classical zero-free region: zeta(w) != 0 and |1/zeta(w)| <= C log(|Im w| + 3) on |Im w| >= 1,
  1 - c/log(|Im w| + 3) <= Re w <= 3;
* the decay |M_zeta(x)| <= C exp(-c' sqrt(log x)) (x >= 2) and int_0^X |M_zeta|^2 x^(1-2alpha) dx
  <= C (1 + X^(2-2alpha) exp(-c' sqrt(log X))) for alpha < 1.

This module holds the numerics: a vectorised zeta and Z1 (Euler-Maclaurin; Stieltjes series near w = 1), H_zeta on
arrays, C_zeta(1) two ways, Mellin inversion on Re s = 0, the region scan, and the contour pieces of the decay proof
for zeta, and (F) the explicit inputs and constants of the effective zero-free region (`cZetaZFR`, `CZetaInv`
read from the Lean files). The x side, the tower coefficients and the norms reuse `endpoint`, `majorana_counterterm`, `combined` and
`zeta_u4` with chi = None. The checks with their done criteria are in `zeta_s32_checks` and
docs/zeta_s32_done_criteria.md.
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np

from . import endpoint as E, zeta_u4 as Z, zfr as F

_BERN = [float(mp.bernoulli(2 * k)) for k in range(1, 16)]
_STIELTJES: list = []


# ------------------------------------------------------------------ zeta and Z1, vectorised
def zeta_vec(s, n_bern: int = 12) -> np.ndarray:
    """zeta(s) for an array s (s != 1): sum_(k <= N) k^(-s) plus Euler-Maclaurin for the Hurwitz tail zeta(s, N + 1),
    N >= |s| (the EM terms shrink like (|s|/(2 pi N))^(2k)); the `endpoint.L_vec` scheme with q = 1."""
    s = np.atleast_1d(np.asarray(s, dtype=complex))
    out = np.empty(len(s), dtype=complex)
    order = np.argsort(np.abs(s))
    for i0 in range(0, len(s), 256):
        idx = order[i0:i0 + 256]
        ss = s[idx]
        N = int(max(40, np.max(np.abs(ss)))) + 1
        k = np.arange(1, N + 1, dtype=float)
        head = np.exp(-np.outer(ss, np.log(k))).sum(axis=1)
        A = N + 1.0
        la = math.log(A)
        em = np.exp((1 - ss) * la) / (ss - 1) + 0.5 * np.exp(-ss * la)
        poch = ss.copy()
        fact = 2.0
        for j in range(1, n_bern + 1):
            em += _BERN[j - 1] / fact * poch * np.exp(-(ss + 2 * j - 1) * la)
            poch = poch * (ss + 2 * j - 1) * (ss + 2 * j)
            fact *= (2 * j + 1) * (2 * j + 2)
        out[idx] = head + em
    return out


def _stieltjes(n: int = 30) -> list:
    if len(_STIELTJES) < n:
        with mp.workdps(30):
            _STIELTJES[:] = [float(mp.stieltjes(k)) / math.factorial(k) for k in range(n)]
    return _STIELTJES[:n]


def zeta1_vec(w, near: float = 0.25) -> np.ndarray:
    """Z1(w) = (w - 1) zeta(w) for an array w: Euler-Maclaurin away from w = 1, the Stieltjes series
    Z1(w) = 1 + sum_k (-1)^k gamma_k (w - 1)^(k+1)/k! for |w - 1| < near (so Z1(1) = 1, no 0 * inf)."""
    w = np.atleast_1d(np.asarray(w, dtype=complex))
    out = np.empty(len(w), dtype=complex)
    u = w - 1
    close = np.abs(u) < near
    if np.any(close):
        uc = u[close]
        tot = np.ones(len(uc), dtype=complex)
        p = uc.copy()
        for k, g in enumerate(_stieltjes()):
            tot += (-1) ** k * g * p
            p = p * uc
        out[close] = tot
    if np.any(~close):
        out[~close] = u[~close] * zeta_vec(w[~close])
    return out


def H_vec(s) -> np.ndarray:
    """H_zeta(s) = -2 Gamma(s + 1)/Z1(1 - 2s) for an array s (regular at s = 0, value -2)."""
    from scipy.special import gamma
    s = np.asarray(s, dtype=complex)
    return -2 * gamma(s.ravel() + 1).reshape(s.shape) / zeta1_vec((1 - 2 * s).ravel()).reshape(s.shape)


def H_mp(s, dps: int = 20):
    """H_zeta(s) in mpmath: Gamma(s)/zeta(1 - 2s), -2 at |s| < 1e-8 (removable singularity)."""
    with mp.workdps(dps):
        s = mp.mpmathify(s)
        if abs(s) < mp.mpf(10) ** -8:
            return mp.mpf(-2)
        return Z.H(s)


# ------------------------------------------------------------------ A. 1/Z1 on 1 <= Re w <= 3
def inv_zeta1_scan(res, T: float, step: float = 0.02) -> dict:
    """t in [-T, T] and, for each Re w in res, |1/Z1(Re w + it)| and |1/zeta(Re w + it)| on that grid."""
    t = np.arange(-T, T + 1e-9, step)
    out = {"t": t}
    for re in res:
        z1 = zeta1_vec(re + 1j * t)
        out[re] = 1 / np.abs(z1)
    return out


def window_max(t: np.ndarray, v: np.ndarray, edges) -> list:
    """max of v over edges[j] <= |t| <= edges[j + 1]."""
    return [float(v[(np.abs(t) >= lo) & (np.abs(t) <= hi)].max()) for lo, hi in zip(edges[:-1], edges[1:])]


def poly_exponent(t: np.ndarray, v: np.ndarray, tmin: float = 10.0) -> float:
    """Least K with v <= C (|t| + 2)^K beyond tmin, estimated as the slope of log(window max) against log(|t| + 2)
    over dyadic windows (negative: v decays)."""
    T = float(np.abs(t).max())
    edges = [tmin]
    while edges[-1] * 2 <= T:
        edges.append(edges[-1] * 2)
    m = window_max(t, v, edges)
    mid = np.sqrt(np.array(edges[:-1]) * np.array(edges[1:])) + 2
    return float(np.polyfit(np.log(mid), np.log(m), 1)[0])


# ------------------------------------------------------------------ B. the endpoint C_zeta(1)
def C1_vec(y_max: float = 30.0, width: float = 1.0) -> float:
    """(1/2pi) int_(-y_max)^(y_max) |H_zeta(iy)|^2 dy by 20-point Gauss-Legendre panels (|H|^2 ~ e^(-pi|y|) |y|^(-1)
    |1/zeta(1 - 2iy)|^2: the cut at 30 is an e^(-94) error)."""
    y, w, _ = F.gl_panels(F.uniform_edges(-y_max, y_max, width))
    return float(np.sum(np.abs(H_vec(1j * y)) ** 2 * w) / (2 * math.pi))


def C1_mp(y_max: float = 30.0, step: float = 2.0, dps: int = 20) -> float:
    """The same integral by mpmath tanh-sinh with Gamma(s)/mp.zeta(1 - 2s) (independent of `zeta_vec` and the panels)."""
    with mp.workdps(dps):
        f = lambda y: abs(H_mp(mp.mpc(0, y), dps)) ** 2
        pts = [mp.mpf(p) for p in np.arange(-y_max, y_max + 1e-9, step).round(6).tolist()]
        return float(mp.quad(f, pts) / (2 * mp.pi))


def C1_cut(y_max: float) -> float:
    """(1/pi) int_(y_max)^oo |H(iy)|^2 dy <~ 2 |H(i y_max)|^2/pi^2 (|H|^2 decays like e^(-pi y))."""
    return 2 * max(abs(complex(H_mp(complex(0, y_max)))) ** 2, abs(complex(H_mp(complex(0, -y_max)))) ** 2) / math.pi ** 2


def H_series_at_zero(dps: int = 30) -> tuple[complex, complex]:
    """(H(0), H'(0)) = (-2, -2 gamma) from the Stieltjes form (`zeta_u4.H_clean`) and the vectorised H at s = 0."""
    with mp.workdps(dps):
        return complex(Z.H_clean(0)), complex(H_vec(np.array([0j]))[0])


class LineH:
    """H_zeta(iy) on Gauss-Legendre panels of Re s = 0, |y| <= ycut (edges at 0, at every +-T in Ts and on a uniform grid
    of the given width): reused for every x, only the phase x^(-iy) changes."""

    def __init__(self, Ts=(), width: float = 0.1, ycut: float = 40.0):
        base = F.uniform_edges(-ycut, ycut, width)
        edges = np.unique(np.concatenate([base, [0.0], Ts, -np.asarray(Ts, dtype=float)]))
        edges = edges[np.concatenate([[True], np.diff(edges) > 1e-9])]
        self.y, self.w, self.mid = F.gl_panels(edges)
        self.H = H_vec(1j * self.y)

    def inverse(self, x: float) -> complex:
        """(1/2pi) int_R H(iy) x^(-iy) dy: the Mellin inversion of `Mzeta_eq_mellinInv_zero`."""
        return complex(np.sum(self.H * np.exp(-1j * self.y * math.log(x)) * self.w) / (2 * math.pi))

    def pieces(self, x: float, T: float) -> dict:
        """tails (signed) = (1/2pi) int_(|y|>T) H(iy) x^(-iy) dy and tails_abs = (1/2pi) int_(|y|>T) |H(iy)| dy."""
        g = self.H * np.exp(-1j * self.y * math.log(x)) * self.w
        out = np.abs(self.mid) > T
        return {"tails": complex(g[out].sum() / (2 * math.pi)),
                "tails_abs": float((np.abs(self.H) * self.w)[out].sum() / (2 * math.pi))}


# ------------------------------------------------------------------ D. the zero-free region for zeta
def region_scan(c: float, T: float, step: float, thetas=(1.0, 0.5, 0.0), extra=(1.5, 2.0, 3.0), edges=None) -> list:
    """On 1 <= |t| <= T: for each level Re w = 1 - theta c/log(|t| + 3) and each fixed line in extra:
    (name, min |zeta|, window maxima of |1/zeta|/log(|t| + 3) over edges)."""
    t = F.t_grid(T, step)
    lg = np.log(np.abs(t) + 3)
    edges = edges or (1.0, 10.0, T)
    levels = [(f"theta {th}", F.re_curve(t, c, th)) for th in thetas]
    levels += [(f"Re w = {re}", np.full(len(t), re)) for re in extra]
    out = []
    for name, re in levels:
        z = zeta_vec(re + 1j * t)
        out.append((name, float(np.abs(z).min()), window_max(t, 1 / np.abs(z) / lg, edges)))
    return out


def box_min(c: float, T: float, n_re: int = 12, step: float = 0.02) -> tuple[float, float, float]:
    """min |zeta| over the 2-D grid of the region 1 <= |t| <= T, 1 - c/log(|t| + 3) <= Re w <= 3 (n_re levels of
    Re w spaced uniformly between the boundary and 3 at each t), with the (Re w, t) where it is attained."""
    t = F.t_grid(T, step)
    lo = F.re_curve(t, c)
    th = np.linspace(0, 1, n_re)
    R = lo[None, :] + th[:, None] * (3 - lo[None, :])
    W = (R + 1j * t[None, :]).ravel()
    z = np.abs(zeta_vec(W))
    i = int(z.argmin())
    return float(z[i]), float(W[i].real), float(W[i].imag)


def zero_margins(c: float, T: float) -> tuple[int, float]:
    """The zeros 1/2 + i gamma, 1/2 <= gamma <= T (`zeta_u4.zeta_zeros`): their number and the smallest gap
    (1 - c/log(gamma + 3)) - 1/2 to the boundary of the region (exists_zeroFree_riemannZeta)."""
    g = Z.zeta_zeros(T)
    return len(g), float(np.min(1 - c / np.log(g + 3) - 0.5))


# ------------------------------------------------------------------ E. decay: the contour shift for zeta
def lean_K(c1: float, ymax: float = 40.0, step: float = 0.01, levels=(0.0, 0.25, 0.5, 0.75, 1.0)) -> float:
    """K = max |H_zeta(s)| e^(|Im s|) over 0 <= Re s <= c1/log(|Im s| + 3), |Im s| <= ymax (grid): the constant of the
    rectangle bound |M_zeta(x)| <= K x^(-sigma) + 5K e^(-T/2) (`exists_Hzeta_bound_zfr`, then `norm_Mzeta_le_zfr`)."""
    y = np.arange(-ymax + step / 2, ymax, step)
    best = 0.0
    for th in levels:
        s = th * c1 / np.log(np.abs(y) + 3) + 1j * y
        best = max(best, float(np.max(np.abs(H_vec(s)) * np.exp(np.abs(y)))))
    return best


def rect_pieces(x: float, T: float, sigma: float, width: float = 0.1) -> dict:
    """The right edge Re s = sigma, |y| <= T, and the horizontals Im s = +-T, 0 <= Re s <= sigma, signed and in
    absolute value (as `zfr.rect_pieces`, with H_zeta)."""
    lx = math.log(x)
    y, w, _ = F.gl_panels(np.unique(np.concatenate([F.uniform_edges(-T, T, width), [0.0]])))
    s = sigma + 1j * y
    Hr = H_vec(s)
    right = complex(np.sum(Hr * np.exp(-s * lx) * w) / (2 * math.pi))
    right_abs = float(math.exp(-sigma * lx) * np.sum(np.abs(Hr) * w) / (2 * math.pi))
    u, wu, _ = F.gl_panels(F.uniform_edges(0.0, sigma, 0.02))
    sb, st = u - 1j * T, u + 1j * T
    Hb, Ht = H_vec(sb), H_vec(st)
    hor = complex((np.sum(Hb * np.exp(-sb * lx) * wu) - np.sum(Ht * np.exp(-st * lx) * wu)) / (2j * math.pi))
    hor_abs = float(np.sum(np.exp(-u * lx) * (np.abs(Hb) + np.abs(Ht)) * wu) / (2 * math.pi))
    return {"right": right, "right_abs": right_abs, "hor": hor, "hor_abs": hor_abs}


def contour(line: LineH, x: float, c1: float, width: float = 0.1) -> dict:
    """All pieces at x for sigma = c1/log(T + 3), T = sqrt(log x): the signed sum (= M_zeta(x): no zero of zeta(1 - 2s)
    is crossed) and the bound B = sum of |pieces|."""
    T = F.T_of(x)
    sig = F.sigma_of(T, c1)
    d = {"x": x, "T": T, "sigma": sig}
    d.update(rect_pieces(x, T, sig, width))
    d.update(line.pieces(x, T))
    d["signed"] = d["right"] + d["hor"] + d["tails"]
    d["B"] = d["right_abs"] + d["hor_abs"] + d["tails_abs"]
    return d


def M_reference(ze, ser, x: float) -> float:
    """M_zeta(x): power series for x <= ser.xmax, the zero expansion (on-line zeros, trivial terms) beyond."""
    if x <= ser.xmax:
        return float(complex(ser(x)).real)
    return float(ze(x)[0].real)


def truncated_norms(alpha: float, ser, ze, Xs, X0: float = 30.0) -> np.ndarray:
    """N_alpha(X) = int_0^X |M_zeta|^2 x^(1-2alpha) dx for X in Xs (> X0): series on [0, X0], the zero expansion by
    quadrature beyond (`zeta_u4.partial_integrals`; for alpha <= 3/4 the closed-form terms cancel exactly)."""
    return Z.partial_integrals(alpha, ser, ze, list(Xs), X0)["IX"]


def x_side(ze, X0: float = 50.0, h: float = 0.1) -> dict:
    """int_0^oo |M_zeta|^2 dx/x by the power series on [1e-8, X0] + |M'(0)|^2 x0^2/2 + the closed zero tail
    (`endpoint.x_side_series` with chi = None: f_zeta = M_zeta, M'(0) = -1/zeta(3))."""
    return E.x_side_series(None, ze, X0=X0, h=h)


def x_side_mobius(ze, N: int = 100000) -> dict:
    """The same from the Moebius sum with tails on [1e-6, 1e4] (`endpoint.x_side_mobius` with chi = None)."""
    return E.x_side_mobius(None, ze, N=N)


# ------------------------------------------------------------------ F. the effective constants
LEAN_DIR = __import__("pathlib").Path(__file__).resolve().parent.parent / "lean" / "RiemannLab"

# classical explicit zero-free regions sigma >= 1 - 1/(R log|t|), |t| >= 2 (context only, not used by any proof here)
LITERATURE_R = (("Kadiri 2005", 5.69693), ("Mossinghoff-Trudgian 2015", 5.573412),
                ("Mossinghoff-Trudgian-Yang 2022", 5.558691))


_FUNCS = {"exp": mp.exp, "log": mp.log, "sqrt": mp.sqrt}
_LEAN_FILES = ("ZetaExplicit.lean", "ZetaZFRExplicit.lean", "ZetaInvExplicit.lean", "ZetaHzetaExplicit.lean",
               "ZetaDecayExplicit.lean")


def _eval_num(node, env):
    import ast
    import operator as op
    ops = {ast.Add: op.add, ast.Sub: op.sub, ast.Mult: op.mul, ast.Div: op.truediv, ast.Pow: op.pow}
    if isinstance(node, ast.Expression):
        return _eval_num(node.body, env)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return mp.mpf(node.value)
    if isinstance(node, ast.Name):
        return env(node.id)
    if isinstance(node, ast.BinOp) and type(node.op) in ops:
        return ops[type(node.op)](_eval_num(node.left, env), _eval_num(node.right, env))
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        v = _eval_num(node.operand, env)
        return -v if isinstance(node.op, ast.USub) else v
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in _FUNCS
            and len(node.args) == 1 and not node.keywords):
        return _FUNCS[node.func.id](_eval_num(node.args[0], env))
    raise ValueError("not a numeral expression")


def lean_constant(name: str, file: str | None = None, dps: int = 30):
    """The value (mpmath mpf: the constants can exceed the float range) and source text of `def <name> : ℝ := <expr>`
    in lean/RiemannLab/<file> (default: the effective-constant files). <expr> may use numerals, + - * / ^,
    parentheses, Real.exp / Real.log / Real.sqrt applied to a parenthesised argument, and other such constants. The
    constants may change, so they are read from the Lean files, not copied."""
    import ast
    import re
    files = (file,) if file else _LEAN_FILES
    for f in files:
        m = re.search(rf"def\s+{re.escape(name)}\s*:\s*ℝ\s*:=\s*(.+)", (LEAN_DIR / f).read_text())
        if m:
            break
    else:
        raise ValueError(f"{name} not found in {files}")
    src = m.group(1).strip()
    expr = re.sub(r"\(\s*([0-9.]+)\s*:\s*ℝ\s*\)", r"\1", src).replace("^", "**")
    expr = re.sub(r"Real\.(exp|log|sqrt)\s*\(", r"\1(", expr)
    with mp.workdps(dps):
        return +_eval_num(ast.parse(expr, mode="eval"), lambda n: lean_constant(n, None, dps)[0]), src


GAMMA_A = 100.0   # the constant A of norm_Gamma_upper_strip_explicit


def gamma_ratio_max(n_re: int = 81, y_max: float = 60.0, step: float = 0.01, n_circle: int = 2001) -> tuple[float, complex]:
    """max |Gamma(z)|/((1 + |y|)^2 e^(-pi|y|/2)), z = x + iy, over a grid of -1/4 <= x <= 7/4, 0 <= y <= y_max (the ratio
    is even in y) with |z| >= 1/4, plus the arc |z| = 1/4 (norm_Gamma_upper_strip_explicit claims <= 100); with its point."""
    from scipy.special import loggamma
    X = np.linspace(-0.25, 1.75, n_re)
    Y = np.arange(0.0, y_max + 1e-9, step)
    Zg = (X[:, None] + 1j * Y[None, :]).ravel()
    th = np.linspace(0.0, math.pi, n_circle)
    Zg = np.concatenate([Zg[np.abs(Zg) >= 0.25], 0.25 * np.exp(1j * th)])
    y = np.abs(Zg.imag)
    lr = loggamma(Zg).real - 2 * np.log1p(y) + math.pi * y / 2
    i = int(lr.argmax())
    return float(math.exp(lr[i])), complex(Zg[i])


def zeta1_logderiv(sigmas, dps: int = 30) -> np.ndarray:
    """Z1'/Z1(sigma) on real sigma >= 1: 1/(sigma - 1) + zeta'/zeta(sigma) = -vm_gap(sigma) for sigma > 1, the Stieltjes
    value gamma_0 at sigma = 1 (Z1(w) = 1 + gamma_0 (w - 1) + ...)."""
    sig = np.asarray(sigmas, dtype=float)
    out = np.empty(len(sig))
    one = sig == 1.0
    out[one] = float(mp.euler)
    if np.any(~one):
        out[~one] = -vm_gap(sig[~one], dps)
    return out


def strip_zeta_min(c: float, n_re: int = 201, n_im: int = 201, excl: float = 0.05) -> tuple[float, complex]:
    """min |zeta(w)| over a grid of 1 - c/2 <= Re w <= 3, |Im w| <= 1, |w - 1| >= excl (riemannZeta_ne_zero_strip_explicit:
    no zeros there, w != 1), with its point."""
    R = np.linspace(1 - c / 2, 3.0, n_re)
    Tm = np.linspace(-1.0, 1.0, n_im)
    W = (R[:, None] + 1j * Tm[None, :]).ravel()
    W = W[np.abs(W - 1) >= excl]
    a = np.abs(zeta1_vec(W)) / np.abs(W - 1)
    i = int(a.argmin())
    return float(a[i]), complex(W[i])


def H_thin_max(c: float, T: float, step: float, levels=(0.0, 0.5, 1.0)) -> tuple[float, complex]:
    """max |H_zeta(s)| e^|Im s| over 0 <= Im s <= T (|H_zeta| is even in Im s) on the lines Re s = theta * sigma(t),
    sigma(t) = (c/16)/log(|t| + 3), theta in levels (Hzeta_bound_explicit claims <= KHzeta); in logs (no underflow)."""
    from scipy.special import loggamma
    t = np.arange(0.0, T + 1e-9, step)
    best = (-math.inf, 0j)
    for th in levels:
        s = th * (c / 16) / np.log(t + 3) + 1j * t
        lh = math.log(2) + loggamma(s + 1).real - np.log(np.abs(zeta1_vec(1 - 2 * s))) + t
        i = int(lh.argmax())
        if lh[i] > best[0]:
            best = (float(lh[i]), complex(s[i]))
    return math.exp(best[0]), best[1]


def vm_gap(sigmas, dps: int = 30) -> np.ndarray:
    """-zeta'/zeta(sigma) - 1/(sigma - 1) = sum Lambda(n) n^(-sigma) - 1/(sigma - 1) (mpmath); -> -gamma as sigma -> 1+."""
    with mp.workdps(dps):
        out = []
        for s in sigmas:
            s = mp.mpf(s)
            out.append(float(-mp.zeta(s, derivative=1) / mp.zeta(s) - 1 / (s - 1)))
    return np.array(out)


def vm_sum_direct(sigma: float, N: int = 10 ** 6) -> float:
    """sum_(n <= N) Lambda(n) n^(-sigma) from a prime sieve, plus the tail int_N^oo x^(-sigma) dx (PNT, error << the
    printed digits for sigma >= 2)."""
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    tot = 0.0
    for p in np.nonzero(sieve)[0].astype(float):
        lp = math.log(p)
        k = 1
        pk = p
        while pk <= N:
            tot += lp * pk ** (-sigma)
            k += 1
            pk *= p
    return tot + N ** (1 - sigma) / (sigma - 1)


def strip_ratio(T: float, step: float, res=None) -> tuple[float, float, float]:
    """max |zeta(s)|/(|Im s| + 3) over the grid 1/4 <= Re s <= 4 (res), 1/4 <= Im s <= T, step in Im s (the bound is
    symmetric in Im s by zeta(conj s) = conj zeta(s)); returns (max, Re, Im) of the maximiser."""
    res = np.linspace(0.25, 4.0, 31) if res is None else np.asarray(res)
    t = np.arange(0.25, T + 1e-9, step)
    best = (0.0, 0.0, 0.0)
    for re in res:
        v = np.abs(zeta_vec(re + 1j * t)) / (t + 3)
        i = int(v.argmax())
        if v[i] > best[0]:
            best = (float(v[i]), float(re), float(t[i]))
    return best


def low_strip_min(n_re: int = 211, n_im: int = 101, re_max: float = 3.0, im_max: float = 0.5) -> tuple[float, complex]:
    """min |Z1(w)| over a grid of 9/10 <= Re w <= re_max, |Im w| <= im_max (riemannZeta1_ne_zero_low with 1/2,
    norm_riemannZeta1_ge_box with 1), with its point."""
    R = np.linspace(0.9, re_max, n_re)
    Tm = np.linspace(-im_max, im_max, n_im)
    W = (R[:, None] + 1j * Tm[None, :]).ravel()
    a = np.abs(zeta1_vec(W))
    i = int(a.argmin())
    return float(a[i]), complex(W[i])


def zeros_upto(T: float):
    """The zeros 1/2 + i gamma, 0 < gamma <= T: sign changes of Z counted against N(T) (`zeros.verify_window`)."""
    from . import zeros
    rep, g = zeros.verify_window(10.0, T)
    return rep, np.asarray(g)


def explicit_margin(c: float, gammas) -> float:
    """min over the zeros of (1 - c/log(gamma + 3)) - 1/2: the zeros lie left of the explicit boundary iff > 0."""
    g = np.asarray(gammas, dtype=float)
    return float(np.min(1 - c / np.log(g + 3) - 0.5))
