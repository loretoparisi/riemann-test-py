"""S3.3 sub-problem 1, "tower tails" (numerical evidence, not proof).

c_m(alpha) are the coefficients of f_chi = M_chi - e^-x/L(1, chi) in the orthonormal Laguerre basis
psi_m(t) = N_m t^(2alpha-1) e^-t L_m^(2alpha-1)(2t) of L^2(t^(1-2alpha) dt), from the generating function
G(r) = sum_m r^m c_m/N_m = (1-r)^(-2alpha) Laplace(f)((1+r)/(1-r)) (`majorana_counterterm.tower_coeffs_f`).

S_n = sum_(m<n) |c_m|^2,  T_n = sum_(m>=n) |c_m|^2,  B_n = S_2n - S_n (dyadic block).

Singularity analysis of G (the only singular points on |r| = 1 are r = -1, P = 0 <-> large x, and r = 1, P = oo <->
small x):

  * a residue term d x^(-s) of f at large x (s = (1 - rho)/2 for a zero rho of L, s = (1 + a)/2 + j for a trivial
    zero) gives Laplace d Gamma(1-s) P^(s-1) and the ALTERNATING coefficients
        c_m/N_m ~ d (-1)^m 2^A sum_k binom(A, k) (-1/2)^k [prod_(i<k) (-s-i)] Gamma(m+1-s-k)/m!,   A = 1 - s - 2alpha
    (Taylor of (1-r)^A at r = -1); leading term (-1)^m d 2^(1-s-2alpha) m^(-s);
  * the small-x Taylor data f(x) = e^-x sum_j b_j x^j (b_j = Taylor coefficients of f e^x) give the NON-alternating
        c_m/N_m ~ sum_j b_j j! 2^(-j-1) Gamma(m - B_j)/(Gamma(-B_j) m!),   B_j = j + 1 - 2alpha
    (identically 0 for m > j at alpha = 1).

Since N_m^2 ~ 2^(2alpha) m^(1-2alpha), the leading alternating part reads c_m ~ (-1)^m 2^(1-alpha) m^(1/2-alpha) f_oo(2m),
f_oo = sum d x^(-s) (the "tower samples f at x = 2m" rule; S_n ~ N_(2n) is its summed form, converse check 6), so

    |c_m|^2 ~ 2^(2-2alpha) m^(1-2alpha) |f_oo(2m)|^2,   B_n ~ n^(1 + Theta - 2alpha),   Theta = max Re rho,

and under GRH T_n ~ n^(-(2alpha - 3/2)) (A_0 + log-periodic ripple), A_0 = 2^(3/2-2alpha) sum_rho |d_rho|^2 / (2alpha-3/2)
(diagonal part; the off-diagonal ripple has relative size O((2alpha-3/2)/|gamma - gamma'|)).

Criterion tested: Theta_hat_n(alpha) = 2alpha - 1 + dlog W_n/dlog n, W_n = sum_m |c_m|^2 exp(-log(m/n)^2/(2 sigma^2))
(Gaussian window in log m; raw dyadic blocks B_n do NOT converge: log-periodic ripple and the trivial-zero term), on the
raw tower and on the "cleaned" tower (minus trivial-zero residues and small-x Taylor part, which use no nontrivial zero).
Theta_hat -> Theta at every single alpha in (3/4, 1], whether S_n converges (alpha > (1+Theta)/2) or not.

Run: python -m riemann_lab.s33_tower [grh mellin conv crit planted moved ext] [--write [--append]].
"""
from __future__ import annotations

import math
import time
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import gammaln, loggamma, rgamma

from . import converse as V, hecke, hlr, majorana_counterterm as K, majorana_reg as R, zeros as Z

LABELS = ("chi4", "chi3_1", "chi5_2", "zeta")


# ------------------------------------------------------------------ data
@lru_cache(maxsize=None)
def character(label: str):
    if label == "zeta":
        return None
    q = int(label[3:].split("_")[0])
    return next(c for c in hecke.primitive_characters(q) if c.label == label)


@lru_cache(maxsize=None)
def zeros_upto(label: str, T: float = 60.0) -> tuple:
    """Positive ordinates gamma <= T (real characters and zeta: the negative ones are their mirror images)."""
    chi = character(label)
    if chi is None:
        n = int(T / 2.5) + 6
        z = Z.first_zeros(n)
        return tuple(float(g) for g in z if g <= T)
    return tuple(float(g) for g in hecke.line_zeros(chi, T, step=0.1))


@lru_cache(maxsize=None)
def residue_terms(label: str, T: float = 60.0, n_trivial: int = 8):
    """(nontrivial, trivial): lists of (s, d), f ~ sum d x^(-s) at large x (`hlr.ZeroExpansion`)."""
    chi = character(label)
    zp = np.array(zeros_upto(label, T))
    ze = hlr.ZeroExpansion(chi, zp, zp, n_trivial=n_trivial)
    nontriv = [(complex(s), complex(c)) for s, c in zip(ze.s0, ze.c)]
    triv = [(complex(s), complex(c)) for s, c in ze.triv]
    return nontriv, triv


@lru_cache(maxsize=None)
def small_x_coeffs(label: str, J: int = 8) -> tuple:
    """b_j: f(x) = e^-x sum_j b_j x^j + O(x^(J+1)), f = M - e^-x/L(1), M = sum_i (-x)^i/(i! L(2i+1))."""
    chi = character(label)
    Lf = hlr.L_of(chi)
    with mp.workdps(30):
        a = [complex(hlr.inv_L1(chi))] + [complex((-1) ** i / (mp.factorial(i) * Lf(2 * i + 1))) for i in range(1, J + 1)]
    b = [sum(a[i] / math.factorial(j - i) for i in range(j + 1)) for j in range(J + 1)]
    b[0] -= complex(hlr.inv_L1(chi))
    return tuple(b)


def lognorm(m: np.ndarray, alpha: float) -> np.ndarray:
    return R._lognorm(np.asarray(m, dtype=float), alpha)


# ------------------------------------------------------------------ singular expansions of G at r = -1 and r = 1
def pred_alt(terms, alpha: float, m: np.ndarray, kmax: int = 3) -> np.ndarray:
    """Alternating part of c_m from residue terms (s, d) (see module doc); m >= max|s| + kmax + 1."""
    m = np.asarray(m, dtype=float)
    out = np.zeros(len(m), dtype=complex)
    sgn = np.where(m.astype(np.int64) % 2 == 0, 1.0, -1.0)
    for s, d in terms:
        A = 1 - s - 2 * alpha
        bk, fac = 1.0 + 0j, 1.0 + 0j
        for k in range(kmax + 1):
            out += d * 2 ** A * bk * (-0.5) ** k * fac * np.exp(loggamma(m + 1 - s - k) - gammaln(m + 1))
            bk *= (A - k) / (k + 1)
            fac *= (-s - k)
    return sgn * out * np.exp(lognorm(m, alpha))


def pred_nonalt(b, alpha: float, m: np.ndarray) -> np.ndarray:
    """Non-alternating part of c_m from the small-x Taylor data b_j."""
    m = np.asarray(m, dtype=float)
    out = np.zeros(len(m), dtype=complex)
    for j, bj in enumerate(b):
        B = j + 1 - 2 * alpha
        g = rgamma(-B)
        if g != 0:
            out += bj * math.factorial(j) * 2.0 ** (-j - 1) * g * np.exp(gammaln(m - B) - gammaln(m + 1))
    return out * np.exp(lognorm(m, alpha))


def tower(label: str, alpha: float, nmax: int, K_fft: int, N: int = 3000) -> np.ndarray:
    return K.tower_coeffs_f(character(label), alpha, nmax, K_fft, N)


def decomposition(label: str, alpha: float, c: np.ndarray, m0: int = 16, T: float = 60.0) -> dict:
    """Split c_m (m >= m0) into nontrivial-zero part, trivial-zero part, small-x part and residual."""
    m = np.arange(m0, len(c))
    nt, tr = residue_terms(label, T)
    tr = [(s, d) for s, d in tr if s.real < m0 - 4]
    zp = pred_alt(nt, alpha, m)
    tp = pred_alt(tr, alpha, m) if tr else np.zeros(len(m), complex)
    npart = pred_nonalt(small_x_coeffs(label), alpha, m)
    return {"m": m, "zero": zp, "triv": tp, "nonalt": npart, "res": c[m0:] - zp - tp - npart}


# ------------------------------------------------------------------ sums, tails, fits
def blocks(c2: np.ndarray, ns) -> np.ndarray:
    """B_n = sum_(n <= m < 2n) c2[m]."""
    cs = np.concatenate([[0.0], np.cumsum(c2)])
    return np.array([cs[2 * n] - cs[n] for n in ns])


def smoothed(c2: np.ndarray, ns, sigma: float = 0.6) -> np.ndarray:
    """W_n = sum_m c2[m] exp(-log(m/n)^2/(2 sigma^2)): level-n mass in a Gaussian window in log m. The log-periodic
    ripple of |c_m|^2 at frequency g is damped by exp(-sigma^2 g^2/2); truncation at nmax is < 1e-7 relative for
    n <= nmax/32 (sigma = 0.6)."""
    m = np.arange(len(c2), dtype=float)
    m[0] = 1e-300
    lm = np.log(m)
    return np.array([float(np.sum(c2 * np.exp(-(lm - math.log(n)) ** 2 / (2 * sigma ** 2)))) for n in ns])


def theta_smooth(W: np.ndarray, ns, alpha: float) -> np.ndarray:
    """Theta_hat_n = 2alpha - 1 + log(W_n'/W_n)/log(n'/n) for consecutive n < n' in ns."""
    ns = np.array(ns, float)
    return 2 * alpha - 1 + np.log(W[1:] / W[:-1]) / np.log(ns[1:] / ns[:-1])


def theta_span(W: np.ndarray, ns, alpha: float) -> float:
    """2alpha - 1 + log(W_last/W_first)/log(n_last/n_first) (averages the residual ripple)."""
    return 2 * alpha - 1 + math.log(W[-1] / W[0]) / math.log(ns[-1] / ns[0])


def unconditional_part(triv, b, alpha: float, nmax: int, m0: int = 16) -> np.ndarray:
    """Trivial-zero (alternating) + small-x (non-alternating) parts of c_m, m0 <= m < nmax; 0 below m0. Both come from
    L at negative integers / at 2j+1 only: no nontrivial zero is used."""
    m = np.arange(m0, nmax)
    tr = [(s, d) for s, d in triv if s.real < m0 - 4]
    out = np.zeros(nmax, dtype=complex)
    out[m0:] = pred_nonalt(b, alpha, m) + (pred_alt(tr, alpha, m) if tr else 0)
    return out


def cleaned(label: str, alpha: float, c: np.ndarray, m0: int = 16) -> np.ndarray:
    """c_m minus its unconditional part, zeroed below m0: the nontrivial-zero part of the tower."""
    _, tr = residue_terms(label)
    out = c - unconditional_part(tr, small_x_coeffs(label), alpha, len(c), m0)
    out[:m0] = 0
    return out


def planted_unconditional(beta0: float, alpha: float, nmax: int, J: int = 8, n_trivial: int = 8) -> np.ndarray:
    """Unconditional part for D = L(chi_-4)(1 - 2^(beta0 - w)): trivial zeros w = -1-2j of L with residues divided by
    (1 - 2^(beta0 - w)), and b_j from 1/D(2i+1), C = 1/D(1)."""
    chi = V.chi4()
    Ld = hlr.Ld_of(chi)
    with mp.workdps(30):
        b0 = mp.mpf(beta0)
        triv = []
        for j in range(n_trivial):
            w = -1 - 2 * j
            sj = mp.mpf(1 - w) / 2
            triv.append((complex(sj), complex(mp.gamma(sj) / (2 * Ld(w)) / (1 - mp.mpf(2) ** (b0 - w)))))
        a = [complex((-1) ** i / mp.factorial(i) * V.inv_D(chi, b0, mp.mpf(2 * i + 1))) for i in range(J + 1)]
    b = [sum(a[i] / math.factorial(j - i) for i in range(j + 1)) for j in range(J + 1)]
    b[0] -= V.C0(chi, beta0)
    return unconditional_part(triv, b, alpha, nmax)


def theta_hat(B: np.ndarray, ns, alpha: float) -> np.ndarray:
    """2alpha - 1 + log2(B_2n/B_n) for consecutive dyadic n."""
    return 2 * alpha - 1 + np.log2(B[1:] / B[:-1])


def theta_fit(B: np.ndarray, ns, alpha: float) -> float:
    """Least-squares slope of log2 B_n against log2 n, plus 2alpha - 1."""
    return 2 * alpha - 1 + float(np.polyfit(np.log2(np.array(ns, float)), np.log2(B), 1)[0])


def alt_c2(terms, alpha: float, Mbig: int = 2 ** 21, m0: int = 16, chunk: int = 2 ** 18) -> np.ndarray:
    """|pred_alt|^2 on m0 <= m < Mbig (index m - m0); terms with |d| < 1e-13 max|d| dropped."""
    dmax = max(abs(d) for s, d in terms)
    terms = [(s, d) for s, d in terms if abs(d) > 1e-13 * dmax]
    out = np.empty(Mbig - m0)
    for lo in range(m0, Mbig, chunk):
        m = np.arange(lo, min(lo + chunk, Mbig))
        out[lo - m0:lo - m0 + len(m)] = np.abs(pred_alt(terms, alpha, m, kmax=2)) ** 2
    return out


def alt_far(terms, alpha: float, Mbig: int) -> float:
    """sum_(m >= Mbig) of the leading term 2^(2-2alpha) m^(1-2alpha) |sum d (2m)^-s|^2: integral + half the boundary term."""
    s = np.array([t[0] for t in terms])
    d = np.array([t[1] for t in terms])
    E = s[:, None] + np.conj(s)[None, :] + 2 * alpha - 2
    W = d[:, None] * np.conj(d)[None, :] * 2.0 ** (-s[:, None] - np.conj(s)[None, :])
    integral = 2 ** (2 - 2 * alpha) * float(np.sum(W * np.exp(-E * math.log(Mbig)) / E).real)
    g = 2 ** (2 - 2 * alpha) * Mbig ** (1 - 2 * alpha) * abs(np.sum(d * (2.0 * Mbig) ** (-s))) ** 2
    return integral + 0.5 * g


def alt_tails(terms, alpha: float, ns, Mbig: int = 2 ** 21, m0: int = 16) -> np.ndarray:
    """T_n of the alternating zero part alone: explicit to Mbig, then `alt_far`."""
    c2 = alt_c2(terms, alpha, Mbig, m0)
    rc = np.concatenate([np.cumsum(c2[::-1])[::-1], [0.0]])
    far = alt_far(terms, alpha, Mbig)
    return np.array([rc[n - m0] + far for n in ns])


def alt_tail_beyond(terms, alpha: float, M: int, Mbig: int = 2 ** 20) -> float:
    """sum_(m >= M) |pred_alt|^2 (explicit from M to Mbig, then `alt_far`)."""
    return float(alt_tails(terms, alpha, [M], Mbig, m0=M)[0])


def full_alt_terms(label: str, max_s: float = 12.0) -> list:
    """Nontrivial + trivial residue terms (the whole alternating part of the tower)."""
    nt, tr = residue_terms(label)
    return nt + [(s, d) for s, d in tr if s.real < max_s]


def tails(c: np.ndarray, ns, beyond: float) -> np.ndarray:
    """T_n = sum_(n <= m < nmax) |c_m|^2 + beyond."""
    c2 = np.abs(c) ** 2
    rc = np.concatenate([np.cumsum(c2[::-1])[::-1], [0.0]])
    return np.array([rc[n] + beyond for n in ns])


def gamma_fit(Tn: np.ndarray, ns, freqs=()) -> tuple[float, float]:
    """Least squares log T_n = log A - gamma log n [+ sum_f (a_f cos(f log 2n) + b_f sin(f log 2n))]: (gamma, rms)."""
    x, y = np.log(np.array(ns, float)), np.log(Tn)
    cols = [np.ones_like(x), x]
    for f in freqs:
        cols += [np.cos(f * (x + math.log(2))), np.sin(f * (x + math.log(2)))]
    X = np.array(cols).T
    p, *_ = np.linalg.lstsq(X, y, rcond=None)
    return float(-p[1]), float(np.sqrt(np.mean((y - X @ p) ** 2)))


def diag_amplitude(terms, alpha: float) -> float:
    """A_0 = 2^(3/2-2alpha) sum |d|^2/(2alpha-3/2) over on-line terms: T_n n^gamma -> A_0 (diagonal part)."""
    g = 2 * alpha - 1.5
    return 2 ** (1.5 - 2 * alpha) * sum(abs(d) ** 2 for s, d in terms) / g


# ------------------------------------------------------------------ planted models
def planted_tower(beta0: float, alpha: float, nmax: int, K_fft: int, N: int = 3000) -> np.ndarray:
    """chi_-4 times (1 - 2^beta0 2^-w): off-line zeros on Re w = beta0 (`converse`)."""
    return V.tower_coeffs(V.chi4(), alpha, nmax, K_fft, beta0, N)


def moved_zero_tower(label: str, beta: float, alpha: float, nmax: int, K_fft: int, N: int = 3000) -> np.ndarray:
    """L(chi) with its first zero pair moved to beta +- i gamma1, 1 - beta +- i gamma1 (`majorana_reg.model_terms`):
    tower of f_chi + model terms; the model part from exact binomial series."""
    chi = character(label)
    g1 = zeros_upto(label)[0]
    terms = R.model_terms(beta, g1 if chi is not None else None, chi=chi)
    return tower(label, alpha, nmax, K_fft, N) + R.tower_coeffs_model_exact(terms, alpha, nmax)


# ------------------------------------------------------------------ report
NS = [2 ** k for k in range(4, 13)]           # 16 ... 4096 (blocks up to 8192)
ALPHAS = (0.8, 0.85, 0.9, 0.95, 1.0)


def _fmt(v, f="{:.4f}"):
    return ", ".join(f.format(x) for x in v)


def ripple_freqs(label: str, k: int = 3) -> list:
    """Frequencies in log x of |f_oo|^2: |gamma_i +- gamma_j|/2 for the first k ordinates (gamma_i itself included)."""
    g = zeros_upto(label)[:k]
    f = {round(x, 9) for x in g}
    for i in range(k):
        for j in range(i + 1, k):
            f.update((round((g[i] + g[j]) / 2, 9), round((g[j] - g[i]) / 2, 9)))
    return sorted(f)


def section_grh(lines, nmax=8192, Kf=2 ** 16, Mbig=2 ** 20):
    lab = "chi4"
    nt, _ = residue_terms(lab)
    fr = ripple_freqs(lab)
    lines.append("== (a) GRH-true data, chi_-4 (zeros |gamma| < 60, first gamma1 = %.6f) ==" % zeros_upto(lab)[0])
    lines.append(f"tower: nmax = {nmax}, FFT K = {Kf}, Moebius N = 3000. T_n = sum_(n<=m<nmax) |c_m|^2 + (alternating part, zeros")
    lines.append(f"and trivial zeros, summed from nmax to {Mbig}, then its integral). 'expansion' = nontrivial-zero part only. LS fits use log T = log A - gamma log n + ripple terms at the")
    lines.append("frequencies " + ", ".join(f"{x:.3f}" for x in fr) + " in log 2n (|gamma_i +- gamma_j|/2, first 3 zeros).")
    out = {}
    nfine = sorted({int(round(2 ** t)) for t in np.linspace(10, 19, 160)})
    for a in ALPHAS:
        c = tower(lab, a, nmax, Kf)
        dec = decomposition(lab, a, c)
        sel = dec["m"] >= 1024
        res = float(np.max(np.abs(dec["res"][sel])) / np.max(np.abs(c[1024:])))
        Tf = alt_tails(nt, a, nfine, Mbig)
        beyond = alt_tail_beyond(full_alt_terms(lab), a, nmax, Mbig)
        ns = [n for n in (64, 128, 256, 512, 1024, 2048, 4096) if n < nmax]
        Tn = tails(c, ns, beyond)
        nlow = list(range(256, 4097, 16))
        Tlow = tails(c, nlow, beyond)
        g_low0, r_low0 = gamma_fit(Tlow, nlow)
        g_low, r_low = gamma_fit(Tlow, nlow, [zeros_upto(lab)[0]])
        g_big0, r_big0 = gamma_fit(Tf, nfine)
        g_big, r_big = gamma_fit(Tf, nfine, fr)
        A0 = diag_amplitude(nt, a)
        ns_big = [2 ** k for k in range(10, 20)]
        amp = alt_tails(nt, a, ns_big, Mbig) * np.array(ns_big, float) ** (2 * a - 1.5) / A0
        B = blocks(np.abs(c) ** 2, NS)
        out[a] = dict(res=res, g_low=g_low, g_big=g_big, g_big0=g_big0, g_low0=g_low0, thb=theta_hat(B, NS, a),
                      amp=amp)
        lines.append(f"alpha = {a}: singular expansion residual max|c - pred| / max|c| on m in [1024, {nmax}): {res:.1e}")
        lines.append(f"   T_n at n = {ns}: " + _fmt(Tn, "{:.4e}"))
        lines.append(f"   gamma, tower data n in [256, 4096]: plain {g_low0:.4f} (rms {r_low0:.1e}), with gamma1 ripple {g_low:.4f} "
                     f"(rms {r_low:.1e}); predicted 2alpha - 3/2 = {2 * a - 1.5:.4f}")
        lines.append(f"   gamma, expansion n in [2^10, 2^19]: plain {g_big0:.5f} (rms {r_big0:.1e}), with ripple {g_big:.5f} (rms {r_big:.1e})")
        lines.append(f"   T_n n^(2alpha-3/2) / A_0, A_0 = 2^(3/2-2alpha) sum|d_rho|^2/(2alpha-3/2) = {A0:.4e}, n = 2^10..2^19: "
                     + _fmt(amp, "{:.3f}"))
        lines.append(f"   2alpha - 1 + log2(B_2n/B_n) from raw dyadic blocks (n = 16..2048): " + _fmt(out[a]['thb'], "{:.2f}")
                     + "  <- does not converge (ripple + trivial-zero term); replaced by the smoothed criterion (c)")
    return out


def section_mellin_check(lines, alphas=(0.85, 1.0), nmax=8192, Kf=2 ** 16):
    """Independent (zero-free) tail: T_n = C(alpha) - S_n with C the Mellin-side counterterm."""
    lab = "chi4"
    nt, _ = residue_terms(lab)
    lines.append("-- zero-free cross-check: T_n = C(alpha) - S_n, C from the Mellin side (`counterterm`) --")
    out = {}
    for a in alphas:
        c = tower(lab, a, nmax, Kf)
        Cm = K.counterterm(character(lab), a)
        S = np.cumsum(np.abs(c) ** 2)
        beyond = alt_tail_beyond(full_alt_terms(lab), a, nmax)
        ns = (256, 1024, 4096)
        T1 = np.array([Cm - S[n - 1] for n in ns])
        T2 = tails(c, ns, beyond)
        out[a] = float(np.max(np.abs(T1 / T2 - 1)))
        lines.append(f"alpha = {a}: C = {Cm:.12f}; (C - S_n)/T_n(expansion) - 1 at n = {ns}: "
                     + _fmt(T1 / T2 - 1, "{:+.1e}"))
    return out


def section_convergence(lines, a=0.9):
    """Local convergence of the measured quantities in nmax, K (FFT), N (Moebius)."""
    lab = "chi4"
    lines.append(f"-- convergence at alpha = {a} (block sums B_n, n = 256..2048) --")
    ref = None
    out = {}
    for (nmax, Kf, N) in ((4096, 2 ** 15, 3000), (8192, 2 ** 16, 3000), (8192, 2 ** 17, 3000), (8192, 2 ** 16, 6000)):
        c = tower(lab, a, nmax, Kf, N)
        ns = [256, 512, 1024, 2048] if nmax > 4096 else [256, 512, 1024]
        B = blocks(np.abs(c) ** 2, ns)
        if ref is None:
            ref = B
        lines.append(f"nmax {nmax}, K {Kf}, N {N}: B_n = " + _fmt(B, "{:.10e}"))
        out[(nmax, Kf, N)] = B
    base = out[(8192, 2 ** 16, 3000)]
    dK = float(np.max(np.abs(out[(8192, 2 ** 17, 3000)] / base - 1)))
    dN = float(np.max(np.abs(out[(8192, 2 ** 16, 6000)] / base - 1)))
    dn = float(np.max(np.abs(out[(4096, 2 ** 15, 3000)] / base[:3] - 1)))
    lines.append(f"max rel. change: K 2^16 -> 2^17 {dK:.1e}; N 3000 -> 6000 {dN:.1e}; (nmax 4096, K 2^15) vs base {dn:.1e}")
    return dict(dK=dK, dN=dN, dn=dn)


NC = [128, 256, 512, 1024]                   # criterion levels (Gaussian window, nmax = 32768)


def _criterion_line(c: np.ndarray, cc: np.ndarray, alpha: float) -> dict:
    Wr = smoothed(np.abs(c) ** 2, NC)
    Wc = smoothed(np.abs(cc) ** 2, NC)
    return dict(raw=theta_smooth(Wr, NC, alpha), clean=theta_smooth(Wc, NC, alpha), raw_span=theta_span(Wr, NC, alpha),
                clean_span=theta_span(Wc, NC, alpha))


def section_criterion_grh(lines, alphas=(0.8, 0.9, 1.0), nmax=32768, Kf=2 ** 18):
    lines.append("== (c) criterion on GRH-true data: Theta_hat_n(alpha) = 2alpha - 1 + dlog W_n/dlog n, W_n = Gaussian-window")
    lines.append(f"   mass of |c_m|^2 around m = n (sigma = 0.6 in log m), n = {NC}, nmax = {nmax}, K = {Kf}.")
    lines.append("   raw: the tower itself; clean: minus its unconditional part (trivial-zero residues + small-x Taylor data).")
    out = {}
    for lab in LABELS:
        g1 = zeros_upto(lab)[0]
        nt, tr = residue_terms(lab)
        d1 = abs(nt[0][1])
        dt = abs(tr[0][1])
        for a in (alphas if lab == "chi4" else (alphas[0], alphas[-1])):
            c = tower(lab, a, nmax, Kf)
            r = _criterion_line(c, cleaned(lab, a, c), a)
            out[(lab, a)] = r
            lines.append(f"{lab} (gamma1 = {g1:.3f}, |d_rho1| = {d1:.2e}, trivial s = {tr[0][0].real:g}, |d| = {dt:.2e}), "
                         f"alpha = {a}: raw {_fmt(r['raw'], '{:+.3f}')} (span {r['raw_span']:+.4f}); clean "
                         f"{_fmt(r['clean'], '{:.4f}')} (span {r['clean_span']:.4f})")
    lines.append("   Height of the lowest zero: |d_rho1| = |Gamma(1/4 + i gamma1/2)|/(2|L'(rho1)|) ~ e^(-pi gamma1/4) sets the amplitude;")
    lines.append("   the raw tower shows Theta only after the trivial-zero term d_t x^(-s_t) (Theta_t = 1 - 2 s_t) is outgrown,")
    lines.append("   n > (|d_t|/|d_rho1|)^(1/(s_t - 1/4)) up to constants (chi4 ~ 7e2, chi3_1 ~ 1e4, zeta ~ 6e4, even chi5_2 ~ 1e11).")
    return out


def section_planted(lines, betas=(0.6, 0.7, 0.8), alphas=(0.8, 0.9, 1.0), nmax=32768, Kf=2 ** 18):
    lines.append("== (b) planted off-line zeros: D = L(chi_-4)(1 - 2^beta0 2^-w) (`converse`), nmax = %d, K = %d ==" % (nmax, Kf))
    lines.append("prediction: c_m ~ (-1)^m 2^(1-alpha) m^(1/2-alpha) c (2m)^(-(1-beta0)/2), |c_m|^2 ~ m^(delta-1),")
    lines.append("delta = 1 + beta0 - 2alpha: S_n ~ n^delta/delta (delta > 0), log n (delta = 0), convergent (delta < 0);")
    lines.append("Theta_hat -> beta0 at every alpha. delta_S = slope of log(S_2n - S_n) for n = 1024..8192 (planted ripple ~1e-4)")
    out = {}
    for b0 in betas:
        for a in alphas:
            c = planted_tower(b0, a, nmax, Kf)
            cc = c - planted_unconditional(b0, a, nmax)
            cc[:16] = 0
            r = _criterion_line(c, cc, a)
            B = blocks(np.abs(c) ** 2, [1024, 2048, 4096, 8192])
            dS = float(np.polyfit(np.log([1024, 2048, 4096, 8192]), np.log(B), 1)[0])
            r["delta_S"] = dS
            out[(b0, a)] = r
            lines.append(f"beta0 = {b0}, alpha = {a}: delta pred {1 + b0 - 2 * a:+.3f}, delta_S {dS:+.4f}; Theta_hat raw "
                         f"{_fmt(r['raw'], '{:.4f}')}; clean {_fmt(r['clean'], '{:.4f}')} (span {r['clean_span']:.4f})")
    return out


def section_moved(lines, beta=0.75, alphas=(0.8, 1.0), nmax=32768, Kf=2 ** 18):
    lines.append(f"== moved first zero pair to beta = {beta} (and 1 - beta), `majorana_reg.model_terms` ==")
    out = {}
    for lab in ("chi4", "chi3_1", "chi5_2"):
        for a in alphas:
            c = moved_zero_tower(lab, beta, a, nmax, Kf)
            r = _criterion_line(c, cleaned(lab, a, c), a)
            out[(lab, a)] = r
            lines.append(f"{lab}, alpha = {a}: Theta_hat clean {_fmt(r['clean'], '{:.4f}')} (span {r['clean_span']:.4f}); "
                         f"raw {_fmt(r['raw'], '{:+.3f}')}")
    return out


def _ext_theta(terms, alpha: float, Mbig: int = 2 ** 20) -> dict:
    """Theta_hat from the alternating expansion alone (no FFT), extended to n = 2^15: local values on octaves and the
    least-squares slope of log W_n on a dense grid n in [2^7, 2^15] (classic fallback)."""
    c2 = np.zeros(Mbig)
    c2[16:] = alt_c2(terms, alpha, Mbig)
    ns = [2 ** k for k in range(7, 16)]
    W = smoothed(c2, ns)
    nd = sorted({int(round(2 ** t)) for t in np.linspace(7, 15, 97)})
    Wd = smoothed(c2, nd)
    g, rms = gamma_fit(Wd, nd)
    return dict(local=theta_smooth(W, ns, alpha), ls=2 * alpha - 1 - g, rms=rms)


def section_extended(lines, alpha=0.9):
    lines.append(f"== criterion pushed to n = 2^15 on the residue expansion (validated against the tower to ~1e-10), alpha = {alpha} ==")
    lines.append("   local Theta_hat on octaves n = 2^7..2^15, and LS slope over [2^7, 2^15] (fallback)")
    out = {}
    for lab in LABELS:
        nt, _ = residue_terms(lab)
        r = _ext_theta(nt, alpha)
        out[("grh", lab)] = r
        lines.append(f"GRH {lab}: local {_fmt(r['local'], '{:.3f}')}; LS {r['ls']:.4f} (rms {r['rms']:.1e})")
    for lab in ("chi4", "chi3_1", "chi5_2"):
        nt, _ = residue_terms(lab)
        mt = R.model_terms(0.75, zeros_upto(lab)[0], chi=character(lab))
        r = _ext_theta(nt + [(complex(x), complex(y)) for x, y in mt], alpha)
        out[("moved", lab)] = r
        lines.append(f"moved beta = 0.75 {lab}: local {_fmt(r['local'], '{:.3f}')}; LS {r['ls']:.4f} (rms {r['rms']:.1e})")
    lines.append("   With several terms of comparable size the local estimate carries a log-periodic error at the beat frequencies")
    lines.append("   |gamma_i - gamma_j|/2 (barely damped by the window) and a second power n^(-(Theta - 1/2)) in the mass from the beta/(1-beta) cross term (two-power fit in s33b_semigroup gives 0.747):")
    lines.append("   it does not settle to 3 digits at reachable n; the LS slope is the closest consistent exponent.")
    return out


SECTIONS = {"grh": section_grh, "mellin": section_mellin_check, "conv": section_convergence,
            "crit": section_criterion_grh, "planted": section_planted, "moved": section_moved,
            "ext": section_extended}


def run(path: str | None = "results/s33_tower_report.txt", parts=tuple(SECTIONS), append: bool = False) -> str:
    """Report for the given sections (each section < ~2 min on one core; run them in separate calls with append=True
    to keep each call short)."""
    t0 = time.time()
    lines = [] if append else ["S3.3 sub-problem 1: Majorana tower tails (numerical evidence, not proof)", ""]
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
    print(run("results/s33_tower_report.txt" if "--write" in args else None, parts, app))
