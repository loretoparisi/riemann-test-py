"""S3.3b, Stream B steps 1-2: Laguerre diffusion semigroup = Abel regularisation of the Majorana tower, and tail isolation
(numerical evidence, not proof).

Notation as in `s33_tower`: c_n(alpha) = coefficients of f_chi = M_chi - e^-x/L(1, chi) in the orthonormal Laguerre basis
psi_n(x) = N_n x^(2alpha-1) e^-x L_n^(2alpha-1)(2x) of H_alpha = L^2(x^(1-2alpha) dx), S_N = sum_(n<N) |c_n|^2.

Step 1 (Pillar 1 of the S3.3b plan).
  * L_alpha f = -(x/2) f'' + (alpha - 1) f' + (x/2 - alpha) f has L_alpha psi_n = n psi_n; P_t = e^(-t L_alpha) has the
    Hille-Hardy kernel sum_n e^(-nt) psi_n(x) psi_n(x').
  * A(t) = ||P_t f||^2 = sum_n e^(-2nt) |c_n|^2 (Abel norm). Exact Abel summation: A(t) = (1 - e^(-2t)) sum_n e^(-2nt) S_(n+1).
  * Abelian asymptotics. If |c_n|^2 ~ C n^(delta-1):
        delta > 0:       A(t) = C Gamma(delta) (2t)^(-delta) + K_0 + o(1)       (K_0 finite, contains C zeta(1 - delta));
        -1 < delta < 0:  S_oo - A(t) ~ -C Gamma(delta) (2t)^(-delta);
        GRH (delta = 3/2 - 2alpha = -g, C = g A_0):  S_oo - A(t) ~ A_0 Gamma(1 - g) (2t)^g,
    and for every k >= 0, D_k(t) := sum_n n^k e^(-2nt) |c_n|^2 ~ C Gamma(k + delta) (2t)^(-(k + delta)) (k + delta > 0).
    Abel estimator of Theta = sup Re rho (|c_n|^2 ~ n^(Theta - 2alpha)):  Theta_k(t) = 2alpha - 1 - k - dlog D_k/dlog t.
    D_k is a Gamma window in log n (centre ~ k/(2t), width ~ (k + delta)^(-1/2)); k = 0 is the plan's dlog A/dlog t,
    k = 1 is the Rayleigh quotient E_p(t)[n] = D_1/A.

Step 2 (Pillar 2): unit-sphere diagnostics (IPR, EffDim, E[n]) and tail projection; detection horizon of an off-line zero.
  Leading alternating part (`s33_tower`): |c_m|^2 ~ 2^(2-2alpha) m^(1-2alpha) |f_oo(2m)|^2, f_oo = sum d x^-s. Every
  alternating background term and the off-line term share the factor m^(1-2alpha), so the crossing level
        n*(beta, gamma):   2|d_beta|^2 (2n)^-(1-beta) = |d_t|^2 (2n)^(-2 s_t) + sum'_rho 2|d_rho|^2 (2n)^(-1/2)
  does not depend on alpha (up to the non-alternating small-x part, which vanishes at alpha = 1). Two regimes:
        trivial-zero barrier  n*_t = (1/2) (|d_t|^2 / (2|d_beta|^2))^(1/(2 s_t - 1 + beta)),
        on-line barrier       n*_o = (1/2) (sum'|d_rho|^2 / |d_beta|^2)^(1/(beta - 1/2)),
  n* ~ max(n*_t, n*_o); the "cleaned" tower (minus the unconditional part) removes the first barrier. With
  |d| ~ |Gamma((1 - beta - i gamma)/2)|/|L'| ~ e^(-pi gamma/4): log n*_o ~ pi (gamma - gamma_1)/(2 (beta - 1/2)).

Run: python -m riemann_lab.s33b_semigroup [gen cv ineq abel theta ext sphere horizon verdict] [--write [--append]].
"""
from __future__ import annotations

import math
import time
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import gamma as Gfun, loggamma, zeta as zeta_fn

from . import converse as V, majorana_counterterm as K, majorana_reg as R, s33_tower as S


# ------------------------------------------------------------------ Step 1(a): generator and Hille-Hardy kernel
def psi_mp(alpha, n: int, x):
    """psi_n(x) = N_n x^(2alpha-1) e^-x L_n^(2alpha-1)(2x), N_n^2 = 2^(2alpha) n!/Gamma(n+2alpha) (mpmath)."""
    a = mp.mpf(alpha)
    Nn = mp.sqrt(2 ** (2 * a) * mp.factorial(n) / mp.gamma(n + 2 * a))
    return Nn * x ** (2 * a - 1) * mp.exp(-x) * mp.laguerre(n, 2 * a - 1, 2 * x)


def generator_residual(alpha, n: int, x, dps: int = 40) -> float:
    """|L_alpha psi_n - n psi_n| / |psi_n| at x (derivatives by mpmath numerical differentiation)."""
    with mp.workdps(dps):
        a, x = mp.mpf(alpha), mp.mpf(x)
        f = lambda y: psi_mp(a, n, y)
        Lf = -x / 2 * mp.diff(f, x, 2) + (a - 1) * mp.diff(f, x) + (x / 2 - a) * f(x)
        return float(abs(Lf - n * f(x)) / abs(f(x)))


def sturm_liouville_residual(alpha, n: int, x, dps: int = 40) -> float:
    """Same check in the form -(1/2) x^(2alpha-1) (x^(2-2alpha) f')' + (x/2 - alpha) f."""
    with mp.workdps(dps):
        a, x = mp.mpf(alpha), mp.mpf(x)
        f = lambda y: psi_mp(a, n, y)
        g = lambda y: y ** (2 - 2 * a) * mp.diff(f, y)
        Lf = -x ** (2 * a - 1) / 2 * mp.diff(g, x) + (x / 2 - a) * f(x)
        return float(abs(Lf - n * f(x)) / abs(f(x)))


def hille_hardy(alpha, t, x, xp, nterms: int = 400, dps: int = 30) -> tuple[float, float]:
    """(series sum_n e^(-nt) psi_n(x) psi_n(x'), closed-form kernel K_t(x, x'))."""
    with mp.workdps(dps):
        a, t, x, xp = mp.mpf(alpha), mp.mpf(t), mp.mpf(x), mp.mpf(xp)
        r, b = mp.exp(-t), 2 * a - 1
        ser = mp.fsum(r ** n * psi_mp(a, n, x) * psi_mp(a, n, xp) for n in range(nterms))
        ker = (2 ** (2 * a) * (x * xp) ** b * mp.exp(-(x + xp)) / ((1 - r) * (4 * x * xp * r) ** (b / 2))
               * mp.exp(-2 * r * (x + xp) / (1 - r)) * mp.besseli(b, 4 * mp.sqrt(x * xp * r) / (1 - r)))
        return float(ser), float(ker)


# ------------------------------------------------------------------ Abel norm and its moments
def abel_moment(c2: np.ndarray, ts, k: float = 0.0) -> np.ndarray:
    """D_k(t) = sum_n n^k e^(-2nt) c2[n] (D_0 = A)."""
    n = np.arange(len(c2), dtype=float)
    ln = np.log(np.where(n > 0, n, 1.0))
    w = (k * ln) if k else np.zeros_like(n)
    if k:
        w[0] = -np.inf
    return np.array([float(np.sum(np.exp(w - 2 * n * t) * c2)) for t in ts])


def abel_norm(c2: np.ndarray, ts) -> np.ndarray:
    return abel_moment(c2, ts, 0.0)


def abel_by_parts(c2: np.ndarray, t: float) -> float:
    """(1 - e^(-2t)) sum_(n<len) e^(-2nt) S_(n+1) + e^(-2 len t) S_len  (exact Abel summation of the finite sum)."""
    Sn = np.cumsum(c2)
    n = np.arange(len(c2), dtype=float)
    return float(-np.expm1(-2 * t) * np.sum(np.exp(-2 * n * t) * Sn) + math.exp(-2 * len(c2) * t) * Sn[-1])


def theta_abel(c2: np.ndarray, ns, alpha: float, k: float) -> np.ndarray:
    """Theta_k on consecutive nominal levels ns, t_n = max(k, 1)/(2n) (window centred near n for k >= 1)."""
    ts = np.array([max(k, 1) / (2.0 * n) for n in ns])
    D = abel_moment(c2, ts, k)
    return 2 * alpha - 1 - k - np.log(D[1:] / D[:-1]) / np.log(ts[1:] / ts[:-1])


def theta_abel_ls(c2: np.ndarray, ns_dense, alpha: float, k: float) -> tuple[float, float]:
    """Least-squares slope of log D_k against log t on a dense grid (classic fallback): (Theta, rms)."""
    ts = np.array([max(k, 1) / (2.0 * n) for n in ns_dense])
    D = abel_moment(c2, ts, k)
    p = np.polyfit(np.log(ts), np.log(D), 1)
    rms = float(np.sqrt(np.mean((np.log(D) - np.polyval(p, np.log(ts))) ** 2)))
    return 2 * alpha - 1 - k - float(p[0]), rms


def theta_two_power(ns, W, alpha: float, shift: float = 0.0) -> tuple[float, float]:
    """Classic LS fallback for the partner drift: W(n) = a n^(e1) + b n^(e1 - (Theta - 1/2)), e1 = Theta - 2alpha + 1 + shift
    (shift = k for the Abel moment D_k at nominal n = k/(2t)); Theta scanned on [0.5, 1] (the model needs an off-line pair; on [0.3, 1] GRH data run to the 0.3 edge: ill-posed below 1/2), a, b linear. (Theta, rel rms)."""
    ns, W = np.asarray(ns, float), np.asarray(W, float)
    best = (None, np.inf)
    for th in np.arange(0.5, 1.0001, 0.0005):
        e1 = th - 2 * alpha + 1 + shift
        X = np.array([ns ** e1, ns ** (e1 - (th - 0.5))]).T / W[:, None]
        coef, *_ = np.linalg.lstsq(X, np.ones_like(W), rcond=None)
        r = float(np.sqrt(np.mean((X @ coef - 1) ** 2)))
        if r < best[1]:
            best = (float(th), r)
    return best


def gamma_window_damping(f: float, k: float, delta: float) -> float:
    """|Gamma(k + delta + i f)/Gamma(k + delta)|: damping of a log-periodic ripple cos(f log n) by D_k."""
    return float(np.exp((loggamma(k + delta + 1j * f) - loggamma(k + delta)).real))


def gauss_window_damping(f: float, sigma: float = 0.6) -> float:
    return math.exp(-sigma ** 2 * f ** 2 / 2)


# ------------------------------------------------------------------ unit-sphere diagnostics
def sphere_stats(c2: np.ndarray, N: int) -> dict:
    p = c2[:N] / np.sum(c2[:N])
    ipr = float(np.sum(p ** 2))
    n = np.arange(N)
    return dict(S=float(np.sum(c2[:N])), IPR=ipr, EffDim=1 / ipr, low=float(np.sum(p[:10])),
                high=float(np.sum(p[N // 2:])), En=float(np.sum(n * p)))


def rayleigh_abel(c2: np.ndarray, t: float) -> float:
    """E_p(t)[n] = D_1/D_0 = -(1/2) dlog A/dt."""
    return float(abel_moment(c2, [t], 1)[0] / abel_moment(c2, [t], 0)[0])


# ------------------------------------------------------------------ detection horizon
@lru_cache(maxsize=None)
def offline_terms(label: str, k: int, beta: float):
    """Residue terms of L(chi) with its k-th zero pair moved to beta, 1 - beta (`majorana_reg.model_terms`):
    (removed on-line pair, off-line pair at beta, partner pair at 1 - beta)."""
    g = S.zeros_upto(label)[k - 1]
    mt = R.model_terms(beta, g, chi=S.character(label))
    rem = [(complex(s), complex(d)) for s, d in mt if abs(s.real - 0.25) < 1e-9]
    off = [(complex(s), complex(d)) for s, d in mt if abs(s.real - (1 - beta) / 2) < 1e-9]
    par = [(complex(s), complex(d)) for s, d in mt if abs(s.real - beta / 2) < 1e-9]
    return tuple(rem), tuple(off), tuple(par)


def horizon(label: str, k: int, beta: float) -> dict:
    """n*_t, n*_o, n* (all alpha-independent) for the k-th zero of `label` moved to beta (leading-power formula)."""
    nt, tr = S.residue_terms(label)
    rem, off, _ = offline_terms(label, k, beta)
    db2 = abs(off[0][1]) ** 2
    st, dt = tr[0][0].real, abs(tr[0][1])
    on =sum(abs(d) ** 2 for s, d in nt if abs(abs(s.imag) - abs(rem[0][0].imag)) > 1e-6) / 2      # per sign
    nt_ = 0.5 * (dt ** 2 / (2 * db2)) ** (1 / (2 * st - 1 + beta))
    no_ = 0.5 * (on / db2) ** (1 / (beta - 0.5))

    def F(n):           # off-line minus background (per the common factor 2^(2-2alpha) n^(1-2alpha))
        return 2 * db2 * (2 * n) ** (beta - 1) - dt ** 2 * (2 * n) ** (-2 * st) - 2 * on * (2 * n) ** -0.5
    lo, hi = 1e-3, 1e250
    for _ in range(400):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if F(mid) < 0 else (lo, mid)
    return dict(gamma=abs(rem[0][0].imag) * 2, d_beta=math.sqrt(db2), d_t=dt, on=math.sqrt(on), n_t=nt_, n_o=no_,
                n_star=math.sqrt(lo * hi))


def _crossing(ns, ratio) -> float | None:
    """First crossing of ratio = 1 (log-linear interpolation in n)."""
    for i in range(1, len(ns)):
        if ratio[i - 1] < 1 <= ratio[i]:
            u = math.log(ratio[i - 1]) / (math.log(ratio[i - 1]) - math.log(ratio[i]))
            return math.exp(math.log(ns[i - 1]) + u * (math.log(ns[i]) - math.log(ns[i - 1])))
    return None


# ------------------------------------------------------------------ report sections
def _fmt(v, f="{:.4f}"):
    return ", ".join(f.format(x) for x in v)


def section_gen(lines):
    lines.append("== 1(a) generator L_alpha psi_n = n psi_n and Hille-Hardy kernel (mpmath, 40 digits) ==")
    worst, worst_sl = 0.0, 0.0
    for a in ("0.76", "0.8", "0.9", "1.0"):
        for n in (0, 1, 2, 5, 10, 20):
            for x in ("0.3", "1.7", "6.0", "15.0"):
                worst = max(worst, generator_residual(a, n, x))
                worst_sl = max(worst_sl, sturm_liouville_residual(a, n, x))
    lines.append(f"max relative residual over alpha in (0.76, 0.8, 0.9, 1.0), n in (0,1,2,5,10,20), x in (0.3,1.7,6,15): "
                 f"expanded {worst:.1e}, Sturm-Liouville form {worst_sl:.1e}")
    hh = []
    for (a, t, x, xp) in (("0.8", "0.5", "0.7", "1.3"), ("0.8", "0.5", "2.0", "3.5"), ("0.76", "0.1", "1.0", "1.5"),
                          ("0.95", "1.0", "0.2", "4.0")):
        s, kk = hille_hardy(a, t, x, xp, nterms=400 if t != "0.1" else 1200)
        hh.append(abs(s / kk - 1))
        lines.append(f"Hille-Hardy alpha {a}, t {t}, (x, x') = ({x}, {xp}): series {s:.15f}, kernel {kk:.15f}, rel {abs(s / kk - 1):.1e}")
    return dict(gen=worst, sl=worst_sl, hh=max(hh))


def section_ineq(lines, nmax=8192, Kf=2 ** 16):
    """Theorem 1.2 (1)-(4) on real towers."""
    lines.append("== 1(c) Theorem 1.2 inequalities on towers (nmax = %d) ==" % nmax)
    out = {}
    ts = np.geomspace(2e-3, 2.0, 40)
    for lab, c in (("chi4 GRH alpha 0.8", S.tower("chi4", 0.8, nmax, Kf)),
                   ("planted beta0 0.8 alpha 0.8", S.planted_tower(0.8, 0.8, nmax, Kf))):
        c2 = np.abs(c) ** 2
        A = abel_norm(c2, ts)
        Sn = np.cumsum(c2)
        T = Sn[-1] - np.concatenate([[0.0], Sn[:-1]])       # T_N within the truncation
        mono = bool(np.all(np.diff(A) < 0))
        parts = max(abs(abel_by_parts(c2, t) / a - 1) for t, a in zip(ts, A))
        viol_lo, viol_hi, gap = 0, 0, []
        for t, a in zip(ts, A):
            for N in (1, 2, 4, 16, 64, 256, 1024, 4096):
                lo = math.exp(-2 * (N - 1) * t) * Sn[N - 1]
                hi = Sn[N - 1] + math.exp(-2 * N * t) * T[N]
                viol_lo += lo > a * (1 + 1e-13)
                viol_hi += hi < a * (1 - 1e-13)
            gap.append(a / Sn[-1])
        out[lab] = dict(mono=mono, parts=parts, lo=viol_lo, hi=viol_hi)
        lines.append(f"{lab}: A(t) strictly decreasing on t in [2e-3, 2]: {mono}; Abel-summation identity rel err {parts:.1e};"
                     f" lower/upper bound violations {viol_lo}/{viol_hi} of {len(ts) * 8}; A(2e-3)/S_nmax = {gap[0]:.6f}")
    Cm = K.counterterm(S.character("chi4"), 0.8)
    c2 = np.abs(S.tower("chi4", 0.8, nmax, Kf)) ** 2
    A = abel_norm(c2, [2e-3, 1e-2, 1e-1])
    lines.append(f"GRH chi4 alpha 0.8: C(alpha) (Mellin, zero-free) = {Cm:.10f} >= A(t) at t = 2e-3, 1e-2, 1e-1: "
                 + _fmt(A, "{:.10f}") + "  (sup_t A = S_oo = C under GRH)")
    lines.append("   bounds (3) hold by termwise comparison; the upper bound is vacuous when T_N = oo (off-line zero, 2alpha < 1 + beta).")
    out["C_minus_A"] = float(Cm - A[0])
    return out


def section_cv(lines):
    """The plan's '5.2x lower oscillation CV' (pure off-line pole model beta = 0.8, alpha = 0.77, d = 1, N = 512)."""
    lines.append("== 1(b) the plan's oscillation-CV claim (pole pair s = 0.1 -+ i gamma1/2, d = 1, alpha = 0.77) ==")
    a, g1 = 0.77, S.zeros_upto("chi4")[0]
    terms = [(complex(0.1, -g1 / 2), 1.0), (complex(0.1, g1 / 2), 1.0)]
    out = {}
    for nmax in (512, 16384):
        c2 = np.abs(R.tower_coeffs_model_exact(terms, a, nmax)) ** 2
        inc = c2[50:451]
        cv_s = float(inc.std() / inc.mean())
        res = {}
        for grid in ("log", "lin"):
            tg = np.geomspace(0.002, 0.05, 50) if grid == "log" else np.linspace(0.002, 0.05, 50)
            dA = -np.diff(abel_norm(c2, tg))
            res[grid] = float(dA.std() / dA.mean())
        # matched, detrended: log S_N vs log A(1/(2N)), N in [10, 250], ripple = rms of residual from a quadratic in log
        Ns = np.unique(np.geomspace(10, 250, 60).astype(int))
        Sn = np.cumsum(c2)[Ns - 1]
        A = abel_norm(c2, 1 / (2.0 * Ns))
        def rip(y):
            x = np.log(Ns)
            return float(np.std(np.log(y) - np.polyval(np.polyfit(x, np.log(y), 2), x)))
        out[nmax] = dict(cv_s=cv_s, cv_log=res["log"], cv_lin=res["lin"], rip_S=rip(Sn), rip_A=rip(A))
        lines.append(f"nmax {nmax}: increment CV sharp (|c_n|^2, n = 50..450) {cv_s:.4f}; Abel increments t in [0.002, 0.05], "
                     f"50 log-spaced {res['log']:.4f} (ratio {cv_s / res['log']:.2f}), 50 linear {res['lin']:.4f} (ratio {cv_s / res['lin']:.2f})")
        lines.append(f"   detrended log-ripple, matched levels N = 1/(2t) in [10, 250]: S_N {out[nmax]['rip_S']:.2e}, A(t) {out[nmax]['rip_A']:.2e}"
                     f" (ratio {out[nmax]['rip_S'] / out[nmax]['rip_A']:.1f})")
    lines.append("   The 0.931 / 0.1795 pair is reproduced only for the log-spaced t grid; on a linear grid the same 'CV' says Abel is")
    lines.append("   1.5x WORSE: increment CV measures the power-law trend and the grid, not oscillation. At t = 0.002 and N = 512,")
    lines.append("   e^(-2Nt) = 0.13, so the plan's A(t) was also truncation-dominated. The meaningful number is the detrended ripple at")
    d = 1 + 0.8 - 2 * a
    lines.append(f"   matched levels. Ripple of |c_n|^2 here is 100% (1 + cos(gamma1 log 2n)); theory relative ripple at f = gamma1 = {g1:.2f},")
    lines.append(f"   delta = {d:.2f}: S_N delta/|delta + i f| = {d / abs(complex(d, g1)):.1e}, A(t) |Gamma(delta + i f)/Gamma(delta)| = "
                 f"{gamma_window_damping(g1, 0, d):.1e}; the A(t) residual above is the detrending floor (non-power terms), not ripple.")
    lines.append("   Verdict: Abel IS smoother (>= 8x in log-ripple at matched levels), but the '5.2x CV' figure is a grid artifact.")
    return out


def section_abel(lines, nmax=32768, Kf=2 ** 18):
    """Abelian asymptotics on the planted model and on GRH data."""
    lines.append("== 1(b) Abelian asymptotics of A(t) ==")
    out = {}
    chi = V.chi4()
    for b0, a in ((0.8, 0.8), (0.7, 0.8), (0.6, 0.9)):
        c2 = np.abs(S.planted_tower(b0, a, nmax, Kf)) ** 2
        d = 1 + b0 - 2 * a
        cl = V.planted_coeff(chi, b0, 0)[1]
        C = 2 ** (2 - 2 * a) * abs(cl) ** 2 * 2 ** (-(1 - b0))
        m = np.arange(nmax // 4, nmax)
        Cfit = float(np.mean(c2[m] * m ** (1.0 - d)))
        ts = np.array([1e-2, 3e-3, 1e-3, 3e-4])
        A = abel_norm(c2, ts)
        if d > 0:
            pred = C * Gfun(d) * (2 * ts) ** (-d)
            diff = A - pred
            lines.append(f"planted beta0 {b0}, alpha {a} (delta = {d:+.2f}): C = 2^(2-2a)|c|^2 2^-(1-b0) = {C:.5f} (tail fit / C = "
                         f"{Cfit / C:.6f}); t = {_fmt(ts, '{:.0e}')}: A/(C Gamma(delta)(2t)^-delta) = {_fmt(A / pred, '{:.4f}')};"
                         f" A - C Gamma(delta)(2t)^-delta = {_fmt(diff, '{:.2f}')} -> K_0 (C zeta(1-delta) = {C * zeta_fn(1 - d):.2f})")
            out[(b0, a)] = dict(C=C, Cfit=Cfit, ratio=A / pred, diff=diff)
        else:
            Sinf = float(np.sum(c2) + C * nmax ** d / (-d))      # truncation tail from the power law
            pred = -C * Gfun(d) * (2 * ts) ** (-d)
            r = (Sinf - A) / pred
            lines.append(f"planted beta0 {b0}, alpha {a} (delta = {d:+.2f}): C = {C:.5f} (tail fit / C = {Cfit / C:.6f}); "
                         f"(S_oo - A)/(-C Gamma(delta)(2t)^-delta) = {_fmt(r, '{:.4f}')}")
            out[(b0, a)] = dict(C=C, Cfit=Cfit, ratio=r)
    # GRH: C(alpha) - A(t) ~ A_0 Gamma(1-g)(2t)^g + K_1 t (K_1 = 2 sum n |c_n|^2 of the low modes)
    lines.append("GRH chi4: C(alpha) - A(t) = A_0 Gamma(1-g) (2t)^g + K_1 t + ..., g = 2alpha - 3/2 (C zero-free, Mellin side);")
    lines.append("   raw tower (nmax 8192) vs cleaned tower (minus trivial-zero + small-x part; its S_oo from the expansion):")
    nt, _ = S.residue_terms("chi4")
    for a in (0.8, 0.9, 1.0):
        g = 2 * a - 1.5
        A0 = S.diag_amplitude(nt, a)
        c = S.tower("chi4", a, 8192, 2 ** 16)
        c2 = np.abs(c) ** 2
        Cm = K.counterterm(S.character("chi4"), a)
        ts = np.geomspace(2.5e-3, 2.5e-2, 12)
        y = Cm - abel_norm(c2, ts)
        X = np.array([A0 * Gfun(1 - g) * (2 * ts) ** g, ts]).T
        coef, *_ = np.linalg.lstsq(X / y[:, None], np.ones_like(y), rcond=None)
        pfree = np.polyfit(np.log(ts), np.log(y), 1)[0]
        cc = S.cleaned("chi4", a, c)
        c2c = np.abs(cc) ** 2
        Sinf = float(np.sum(c2c) + S.alt_tail_beyond(nt, a, 8192))
        yc = Sinf - abel_norm(c2c, ts)
        rc = yc / (A0 * Gfun(1 - g) * (2 * ts) ** g)
        pc = np.polyfit(np.log(ts), np.log(yc), 1)[0]
        gs = np.linspace(0.01, 0.99, 197)
        best = min(gs, key=lambda gg: _two_term_resid(ts, yc, gg))
        out[("grh", a)] = dict(free_raw=pfree, free_clean=pc, amp=coef[0], K1=coef[1], rc=rc, g2=float(best))
        lines.append(f"alpha {a} (g = {g:.2f}): raw: free power slope {pfree:.4f}; 2-term fit amplitude/A_0Gamma(1-g) = {coef[0]:.3f}, "
                     f"K_1 = {coef[1]:.4f} (low-mode O(t) term dominates); clean: slope {pc:.4f}, (S_oo - A)/(A_0 Gamma(1-g)(2t)^g)"
                     f" at t = 2.5e-3, 2.5e-2: {rc[0]:.3f}, {rc[-1]:.3f}; LS fallback a (2t)^g + b t, g scanned: g = {best:.3f}")
    return out


NC = [128, 256, 512, 1024]


def _two_term_resid(ts, y, g) -> float:
    """Relative LS residual of y ~ a (2t)^g + b t (a, b linear)."""
    X = np.array([(2 * ts) ** g, ts]).T / y[:, None]
    coef, *_ = np.linalg.lstsq(X, np.ones_like(y), rcond=None)
    return float(np.sum((X @ coef - 1) ** 2))


def section_theta(lines, nmax=32768, Kf=2 ** 18):
    """Abel estimators Theta_k vs the Gaussian window of s33_tower (centres matched: t = k/(2n))."""
    lines.append("== 1(b) estimators of Theta = sup Re rho at nominal levels n = %s (error Theta_hat - Theta) ==" % NC)
    lines.append("   G = Gaussian window sigma 0.6 (s33_tower); A_k = Abel moment D_k, t = max(k,1)/(2n); k = 0 is dlog A/dlog t.")
    out = {}
    cases = []
    for b0, a in ((0.8, 0.8), (0.6, 0.9), (0.8, 1.0)):
        cases.append((f"planted b0 {b0} a {a}", b0, a, lambda b0=b0, a=a: np.abs(S.planted_tower(b0, a, nmax, Kf)) ** 2))
    for a in (0.8, 1.0):
        cases.append((f"GRH chi4 clean a {a}", 0.5, a,
                      lambda a=a: np.abs(S.cleaned("chi4", a, S.tower("chi4", a, nmax, Kf))) ** 2))
        cases.append((f"moved 0.75 chi4 clean a {a}", 0.75, a,
                      lambda a=a: np.abs(S.cleaned("chi4", a, S.moved_zero_tower("chi4", 0.75, a, nmax, Kf))) ** 2))
    for name, th, a, mk in cases:
        c2 = mk()
        r = {"G": S.theta_smooth(S.smoothed(c2, NC), NC, a) - th}
        for k in (0, 1, 2, 3, 4):
            if k == 0 and 1 + th - 2 * a <= 0:
                continue
            r[f"A{k}"] = theta_abel(c2, NC, a, k) - th
        out[name] = r
        lines.append(f"{name}: " + "; ".join(f"{key} {_fmt(v, '{:+.4f}')}" for key, v in r.items()))
    lines.append("   ripple damping at f = 1.06 / 2.11 / 6.02 (beat, beat, gamma1): Gauss "
                 + " / ".join(f"{gauss_window_damping(f):.1e}" for f in (1.06, 2.11, 6.02))
                 + "; A1 " + " / ".join(f"{gamma_window_damping(f, 1, 0.1):.1e}" for f in (1.06, 2.11, 6.02))
                 + "; A3 " + " / ".join(f"{gamma_window_damping(f, 3, 0.1):.1e}" for f in (1.06, 2.11, 6.02)))
    return out


def section_ext(lines, alpha=0.9, Mbig=2 ** 20):
    """Push to n = 2^15 on the residue expansion (validated in s33_tower to ~1e-10): local + LS fallback."""
    lines.append(f"== 1(b) extended to n = 2^15 on the nontrivial-zero expansion, alpha = {alpha}: local octave values and LS slope ==")
    out = {}
    ns = [2 ** k for k in range(7, 16)]
    nd = sorted({int(round(2 ** t)) for t in np.linspace(7, 15, 49)})
    nt, _ = S.residue_terms("chi4")
    mt = R.model_terms(0.75, S.zeros_upto("chi4")[0], chi=S.character("chi4"))
    for name, th, terms in (("GRH chi4", 0.5, nt), ("moved 0.75 chi4", 0.75, nt + [(complex(x), complex(y)) for x, y in mt])):
        c2 = np.zeros(Mbig)
        c2[16:] = S.alt_c2(terms, alpha, Mbig)
        W = S.smoothed(c2, ns)
        g, rmsg = S.gamma_fit(S.smoothed(c2, nd), nd)
        r = {"G": (S.theta_smooth(W, ns, alpha), 2 * alpha - 1 - g, rmsg)}
        for k in (1, 3):
            loc = theta_abel(c2, ns, alpha, k)
            ls, rms = theta_abel_ls(c2, nd, alpha, k)
            r[f"A{k}"] = (loc, ls, rms)
        tp = {"G": theta_two_power(nd, S.smoothed(c2, nd), alpha)}
        for k in (1, 3):
            tp[f"A{k}"] = theta_two_power(nd, abel_moment(c2, [k / (2.0 * n) for n in nd], k), alpha, k)
        out[name] = r
        out[name + " 2pow"] = tp
        for key, (loc, ls, rms) in r.items():
            lines.append(f"{name} {key}: local {_fmt(loc, '{:.3f}')}; max|err| last 4 octaves {np.max(np.abs(loc[-4:] - th)):.3f};"
                         f" LS {ls:.4f} (rms {rms:.1e})")
        lines.append(f"{name} two-power LS (partner cross term n^-(Theta-1/2) modelled): "
                     + "; ".join(f"{key} {th:.4f} (rms {rr:.1e})" for key, (th, rr) in tp.items()))
    lines.append("   The common bias of all windows on the moved model is the beta/(1 - beta) pair interference (same gamma, no")
    lines.append("   oscillation): a second power n^-(Theta - 1/2) in the mass (the amplitude ratio d_(1-b) x^(-b/2) / d_b x^(-(1-b)/2)")
    lines.append("   is x^-(b - 1/2); a fit with exponent (Theta - 1/2)/2 diverged: 0.806 G / 0.644 A1). Not a window effect. The A1")
    lines.append("   (Rayleigh) window is too wide/one-sided for the two-power model (its low-n leakage is a third power) and diverges.")
    lines.append("   On GRH data the two-power model is degenerate (Theta = 1/2 gives e2 = e1); scanned on [0.5, 1] it returns the 0.5 edge,")
    lines.append("   and on [0.3, 1] it runs to the 0.3 edge: it refines Theta only AFTER an off-line pair is detected, it is not a detector.")
    return out


def section_sphere(lines, nmax=8192, Kf=2 ** 16):
    """Plan table B (N = 256) and the tail(n >= 100) claim at N = 512, GRH vs first zero moved to beta = 0.8."""
    lines.append("== 2 unit-sphere diagnostics and tail isolation, chi4, first zero moved to beta = 0.8 ==")
    out = {}
    for a in (0.85, 0.8, 0.77):
        c2 = np.abs(S.tower("chi4", a, nmax, Kf)) ** 2
        m2 = np.abs(S.moved_zero_tower("chi4", 0.8, a, nmax, Kf)) ** 2
        st, sm = sphere_stats(c2, 256), sphere_stats(m2, 256)
        t100, t100m = float(np.sum(c2[100:512])), float(np.sum(m2[100:512]))
        r = dict(grh=st, moved=sm, t100=t100, t100m=t100m, A01=abel_norm(c2, [0.01])[0], A01m=abel_norm(m2, [0.01])[0])
        lines.append(f"alpha {a} N 256: GRH S {st['S']:.6f} IPR {st['IPR']:.4f} EffDim {st['EffDim']:.2f} frac(n<10) {st['low']:.4f} "
                     f"frac(n>=128) {st['high']:.5f} E[n] {st['En']:.2f} A(0.01) {r['A01']:.6f}")
        lines.append(f"            moved: S {sm['S']:.6f} IPR {sm['IPR']:.4f} EffDim {sm['EffDim']:.2f} frac(n<10) {sm['low']:.4f} "
                     f"frac(n>=128) {sm['high']:.5f} E[n] {sm['En']:.2f} A(0.01) {r['A01m']:.6f}")
        rel = {}
        for M, N in ((0, 512), (100, 512), (1000, 8192), (4000, 8192)):
            x, y = float(np.sum(c2[M:N])), float(np.sum(m2[M:N]))
            rel[(M, N)] = (x, y, y / x - 1)
        r["rel"] = rel
        lines.append("   tail-projected sum_(M<=n<N): " + "; ".join(f"[{M},{N}) GRH {x:.4e} moved {y:.4e} ({z:+.1%})"
                                                              for (M, N), (x, y, z) in rel.items()))
        out[a] = r
    lines.append("   Plan's claim: tail(n>=100) at N = 512, alpha 0.77, changes by +1.30e-8 (2.407578e-4 -> 2.407708e-4). Measured: "
                 f"{out[0.77]['t100']:.6e} -> {out[0.77]['t100m']:.6e} (+{out[0.77]['t100m'] - out[0.77]['t100']:.2e}). GRH value reproduced,")
    lines.append("   moved value NOT: the off-line residue is |d_beta| = 3.3e-3 (|d|^2 ~ 1e-5, not 1e-7) and the moved term already")
    lines.append("   dominates the raw tower above n* ~ 1.6e2 (see horizon).")
    return out


def section_horizon(lines, nmax=32768, Kf=2 ** 18):
    lines.append("== 2 detection horizon n*(beta, gamma) of an off-line zero (alpha-independent leading-power formula) ==")
    lines.append("   chi4 (trivial s_t = 1, |d_t| = 0.857); zero k moved to beta (pair split as in `majorana_reg.model_terms`).")
    out = {}
    for k in (1, 2, 3, 4, 5):
        for beta in (0.6, 0.7, 0.8, 0.9):
            h = horizon("chi4", k, beta)
            out[(k, beta)] = h
            lines.append(f"k {k} gamma {h['gamma']:.3f} beta {beta}: |d_beta| {h['d_beta']:.2e}, sqrt(sum' |d_rho|^2) {h['on']:.2e}; "
                         f"n*_t {h['n_t']:.3g}, n*_o {h['n_o']:.3g}, n* {h['n_star']:.3g}")
    # numerical verification: W_off / W_bg on the raw tower (k = 1) and on the cleaned expansion (k = 2)
    ns = sorted({int(round(2 ** t)) for t in np.linspace(5, 10, 41)})
    lines.append("verification (Gaussian-window masses W_n, sigma 0.6): crossing of W(off-line pair)/W(background) = 1;")
    lines.append("   window-corrected formula n*_W = n* exp(sigma^2 ((2alpha)^2 - (1 + beta - 2alpha)^2) / (2 (1 + beta))) (power-law window factors)")
    ns = sorted({int(round(2 ** t)) for t in np.linspace(5, 10, 41)})
    rem, _, _ = offline_terms("chi4", 1, 0.8)          # removed on-line pair: the same for every beta
    m = np.arange(16, nmax)
    meas = {}
    for a in (0.8, 0.9, 1.0):
        bg = S.tower("chi4", a, nmax, Kf)
        bg[16:] += S.pred_alt(list(rem), a, m)          # background = GRH tower without its first pair
        Wb = S.smoothed(np.abs(bg) ** 2, ns)
        for beta in (0.7, 0.8, 0.9):
            _, off, _ = offline_terms("chi4", 1, beta)
            o2 = np.zeros(nmax)
            o2[16:] = np.abs(S.pred_alt(list(off), a, m)) ** 2
            meas[(a, beta)] = _crossing(ns, S.smoothed(o2, ns) / Wb)
    sig = 0.6
    for beta in (0.7, 0.8, 0.9):
        h = out[(1, beta)]
        row = [meas[(a, beta)] for a in (0.8, 0.9, 1.0)]
        wc = [h['n_star'] * math.exp(sig ** 2 * ((2 * a) ** 2 - (1 + beta - 2 * a) ** 2) / (2 * (1 + beta))) for a in (0.8, 0.9, 1.0)]
        out[("ver", beta)] = (row, wc)
        lines.append(f"   k 1 beta {beta}: pointwise n* {h['n_star']:.0f}; window-corrected at alpha 0.8 / 0.9 / 1.0: "
                     + " / ".join(f"{x:.0f}" for x in wc) + "; measured: "
                     + " / ".join("none" if x is None else f"{x:.0f}" for x in row))
    # k = 2 cleaned: ratio at reachable n vs formula (crossing unreachable)
    nt, _ = S.residue_terms("chi4")
    a = 0.9
    n_chk = [1024, 8192, 65536]
    for beta in (0.8, 0.9):
        rem, off, _ = offline_terms("chi4", 2, beta)
        bgt = [t for t in nt if abs(abs(t[0].imag) - abs(rem[0][0].imag)) > 1e-6]
        M = 2 ** 18
        o2, b2 = np.zeros(M), np.zeros(M)
        o2[16:] = S.alt_c2(list(off), a, M)
        b2[16:] = S.alt_c2(bgt, a, M)
        meas = S.smoothed(o2, n_chk) / S.smoothed(b2, n_chk)
        h = out[(2, beta)]
        pred = np.array([(2 * n) ** (beta - 0.5) * h['d_beta'] ** 2 / h['on'] ** 2 for n in n_chk])
        out[("ver2", beta)] = (meas, pred)
        lines.append(f"   k 2 beta {beta} (cleaned, alpha {a}): W_off/W_bg at n = {n_chk}: measured {_fmt(meas, '{:.2e}')}, "
                     f"formula {_fmt(pred, '{:.2e}')}; n* = {h['n_star']:.2e}")
    lines.append("   log10 n*_o ~ (pi/(2 ln 10)) (gamma_k - gamma_1)/(beta - 1/2) = 0.682 (gamma_k - gamma_1)/(beta - 1/2) is the leading")
    lines.append("   rate only; the exact n*_o = (1/2)(sum'|d_rho|^2/|d_beta|^2)^(1/(beta - 1/2)) adds the L'/Gamma-power constants")
    lines.append("   (k 2, beta 0.8: rate 9.6 decades, exact 12.6):")
    lines.append("   only the LOWEST zero of chi4 is visible at reachable n; a zero at height gamma above the first is hidden")
    lines.append("   behind the first on-line zero until n ~ 10^(0.68 (gamma - gamma_1)/(beta - 1/2)), at every alpha.")
    return out


def section_verdict(lines):
    """Summary of the plan's claims against the numbers above (static text; the numbers are in the sections)."""
    lines += [
        "== verdict on the S3.3b plan (Pillars 1-2) ==",
        "CONFIRMED  L_alpha psi_n = n psi_n (both forms) and the Hille-Hardy kernel; Theorem 1.2 (1)-(4) incl. the Abel",
        "           summation identity A(t) = (1 - e^-2t) sum e^-2nt S_(n+1); plan table B (GRH chi4, zeta not rerun) reproduced.",
        "CONFIRMED  Abelian law: A - C Gamma(delta)(2t)^-delta -> K_0 (delta > 0); (S_oo - A) ~ -C Gamma(delta)(2t)^-delta (delta < 0).",
        "           The ratio A/(C Gamma(delta)(2t)^-delta) converges only like 1 + O(t^delta) (0.77 at t = 3e-4, delta = 0.2).",
        "CORRECTED  '5.2x lower oscillation CV': reproduced only for a log-spaced t grid (linear grid: 0.68x, Abel 'worse');",
        "           A(t) at t = 0.002, N = 512 is truncation-dominated. Abel IS smoother at matched levels (log-ripple 8-11x).",
        "CORRECTED  'Abel estimator of sup Re rho from dlog A/dlog t converges faster': k = 0 has error 0.07-0.11 (planted)",
        "           and needs delta > 0; k = 1 (Rayleigh E_p(t)[n]) is 2-4x worse than the Gaussian window; k = 3-4 ties it.",
        "           GRH tail exponent from C(alpha) - A(t): raw data dominated by the low-mode K_1 t term; cleaned + 2-term LS",
        "           gives g within 5-10% (same quality as the sharp-tail fit of s33_tower).",
        "CORRECTED  'moving chi4's first zero to beta = 0.80 shifts tail(n>=100) at N = 512 by 1.3e-8': it shifts it by",
        "           +1.34e-4 (+56%); [1000, 8192) by +297%. The total S_N / A(t) / EffDim / E[n] move by 0.1-7%.",
        "NEW        detection horizon n*(beta, gamma) alpha-independent; verified to 1-2% (window-corrected) for k = 1 and",
        "           in the ratio law for k = 2. The first zero of chi4 is visible at n ~ 1e2-3.5e2; the second at beta = 0.9 needs",
        "           n ~ 2e9, at beta = 0.6 ~ 1e38. Fixed-alpha tower detectors only see the lowest zeros.",
        "DETECTOR   detection = any local high-pass statistic beyond n* (tail projection, Gaussian window, Abel D_k k >= 3 are",
        "           equivalent: the horizon is a property of the data). Estimation of Theta: Gaussian sigma 0.6 ~ Abel k = 3-4 at",
        "           matched centres; plain LS slope (fallback) on GRH; two-power LS (cross term n^-(Theta - 1/2)) after detection.",
    ]
    return {}


SECTIONS = {"gen": section_gen, "ineq": section_ineq, "cv": section_cv, "abel": section_abel, "theta": section_theta,
            "ext": section_ext, "sphere": section_sphere, "horizon": section_horizon,
            "verdict": section_verdict}


def run(path: str | None = "results/s33b_semigroup_report.txt", parts=tuple(SECTIONS), append: bool = False) -> str:
    """Report for the given sections (each < ~3 min on one core; run in separate calls with append=True)."""
    lines = [] if append else ["S3.3b Stream B steps 1-2: Laguerre diffusion semigroup / Abel norm and tail isolation "
                               "(numerical evidence, not proof)", ""]
    for p in parts:
        t = time.time()
        SECTIONS[p](lines)
        lines.append(f"   [{p}: {time.time() - t:.1f}s]")
        lines.append("")
    rep = "\n".join(lines)
    if path:
        with open(path, "a" if append else "w") as fh:
            fh.write(rep + "\n")
    return rep


if __name__ == "__main__":
    import sys
    args = sys.argv[1:]
    app = "--append" in args
    parts = tuple(x for x in args if not x.startswith("--")) or tuple(SECTIONS)
    print(run("results/s33b_semigroup_report.txt" if "--write" in args else None, parts, app))
