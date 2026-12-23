"""S3.4 wave 3: falsification and controls for the tower decay criterion (numerical evidence, not proof).

Question: how small an off-line zero (beta - 1/2) and how high (gamma) can the tower criteria of `s33_tower` /
`s34_decay` still detect, and at which level n of the tower?

Models (all built on chi_-4 unless said otherwise):

  * converse planted model D = L(chi_-4)(1 - 2^beta0 2^-w) (`converse`): zeros on Re w = beta0 at the heights
    2 pi k/log 2 (k in Z), the real zero w = beta0 (height 0) carries residue c = Gamma(p)/(2 log 2 L(beta0)) = O(1),
    i.e. ~150x the lowest on-line residue of chi_-4. "Low gamma".
  * moved-zero models: the k-th zero pair 1/2 +- i gamma_k of L(chi) replaced by beta +- i gamma_k, 1 - beta +- i gamma_k
    (`combined.moved_zero_L`; `model_terms_k` generalises `majorana_reg.model_terms` to the k-th zero). The tower is
    the true tower plus the FFT of the model residue terms (1 - e^-x) x^(-s) (`majorana_reg.model_G`). k = 1 (gamma ~ 6,
    low), k = 10 (gamma ~ 29.7), k = 20 (gamma ~ 49.7).

Criteria (cleaned tower = minus trivial-zero residues and small-x Taylor part, `s34_decay.cleaned` /
`s33_tower.planted_unconditional`); W_n is the Gaussian-window mass (`s33_tower.smoothed`, sigma = 0.6):

  * Theta_loc(n)  = 2 alpha - 1 + log(W_n / W_(n/2)) / log 2           (local, one octave)
  * Theta_ls(n)   = LS slope of log W over [2^7, n], plus 2 alpha - 1    (`s34_decay.theta_ls` type)
  * Theta_rip(n)  = same with log-periodic ripple terms at the GRH beat frequencies (`s34_decay.ripple_freqs`)
  * growth(n)     = log(W_n n^(2alpha-3/2)) - min_(2^7 <= n' <= n) log(W_n' n'^(2alpha-3/2))   (bounded under GRH)
  * T_n n^(2alpha-3/2) growth and the tail exponent (only for alpha > alpha* = (1+beta)/2, where T_n is finite).

GRH spread: the same statistic on the true tower of the same character at the same alpha and n range; a model is
detected at n when its statistic exceeds 1/2 (resp. 0) by more than the GRH spread, from n on (sustained).

Leading-order ("lead") closed form, valid for every n: |c_m|^2 ~ 2^(2-2alpha) m^(1-2alpha) |f_oo(2m)|^2 with
f_oo = sum_j d_j x^(-s_j) (`s33_tower` module doc), so

    W_n ~ sqrt(2 pi) sigma 2^(2-2alpha) sum_(j,k) d_j conj(d_k) 2^(-S) n^(e) exp(sigma^2 e^2/2),  S = s_j + conj s_k,
    e = 2 - 2alpha - S;   T_n ~ 2^(2-2alpha) sum d_j conj(d_k) 2^(-S) n^(e)/(-e)   (Re e < 0).

It is validated against the towers at n <= 2^13 and gives the detection level far beyond any computable tower.
The amplitude of a zero at height gamma is |d| = |Gamma((1-rho)/2)/(2 L'(rho))| ~ e^(-pi gamma/4), so with
Theta_hat - 1/2 ~ (beta - 1/2) w(n), w ~ (|d_beta|^2/A_on) n^(beta - 1/2), detection needs
n ~ (eps A_on / ((beta - 1/2) |d_beta|^2))^(1/(beta - 1/2)) (and beta - 1/2 > eps for the local statistic at all).

Counterterm certificate (jobs 9-10, Lean `not_grh_of_counterterm_midpoint`): C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy
on a 41-point grid in (3/4, 1); scan of C(a)C(b) < C((a+b)/2)^2 over all grid pairs with grid midpoints, and the
Pick matrix C((a_j+a_k)/2). C is computed twice: mpmath (`majorana_counterterm.counterterm` integrand, breakpoints
graded towards the pole ordinates) and vectorised Gauss-Legendre (`s33_gram` style).

Run (each command one process, < 5 min):  python -m riemann_lab.s34_falsify
    ref LABEL | conv BETA0 | moved LABEL BETA K1,K2,... | ct MODEL I0 I1 | combine_beta BETA0 | combine_controls |
    combine_ct
Intermediate parts go to $S34_CACHE/wave3_parts; the combine_* commands write results/s34/wave3/*.json.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from . import combined, converse as V, hlr, majorana_counterterm as MC, majorana_reg as R, s33_gram as G, s33_tower as S
from . import s34_decay as D

NMAX = 2 ** 18
K_FFT = 2 ** 21
N_MOB = 3000
ALPHAS = (0.8, 0.9, 1.0)
BETAS = (0.51, 0.52, 0.55, 0.6, 0.7, 0.8)
KS_TOWER = (1, 10, 20)
KS_LEAD = (1, 2, 5, 10, 20)
N_LO = 7                                    # statistics start at n = 2^7
SIGMA = 0.6
PARTS = D.CACHE / "wave3_parts"
CT_GRID = [0.75 + (i + 0.5) * 0.25 / 41 for i in range(41)]


# ------------------------------------------------------------------ converse planted model at high precision
class PlantedHoloHP(V.PlantedHolo):
    """`converse.PlantedHolo` with T_j = 1/D(2j+1) - sum_(m<=N) a_m m^-(2j+1) at dps digits (as `s34_decay.holo`: at
    40 digits T_8 ~ N^-16 has no correct digit, and it is amplified by |w|^-8 near r = -1 on circles K >= 2^19)."""

    def __init__(self, chi, beta0: float, N: int = N_MOB, J: int = 8, dps: int = 140):
        wts = V.planted_weights(N, beta0, chi)
        m = np.arange(N + 1, dtype=float)
        self.cn = (wts[1:] * m[1:] ** 2).astype(complex)
        self.n2 = m[1:] ** 2
        self.T = []
        with mp.workdps(dps):
            for j in range(J + 1):
                head = V._exact_head(N, beta0, chi, j, N)
                self.T.append(complex(V.inv_D(chi, mp.mpf(beta0), mp.mpf(2 * j + 1)) - head))


def planted_laplace(beta0: float, K_fft: int = K_FFT, N: int = N_MOB, dps: int = 140) -> np.ndarray:
    """Laplace(M_D)(p) on `majorana_reg.circle(K_fft)` (real coefficients: half circle + conjugation); cached."""
    path = D.CACHE / f"F2_planted{beta0}_K{K_fft}_N{N}.npy"
    if path.exists():
        return np.load(path)
    H = PlantedHoloHP(V.chi4(), beta0, N, dps=dps)
    keep = H.cn != 0
    H.cn, H.n2 = H.cn[keep], H.n2[keep]
    _, r = R.circle(K_fft)
    h = K_fft // 2 + 1
    half = R.laplace_M(H, (1 + r[:h]) / (1 - r[:h]))
    F = np.empty(K_fft, dtype=complex)
    F[:h] = half
    F[h:] = np.conj(half[1:K_fft - h + 1][::-1])
    D.CACHE.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.stem}.{os.getpid()}.npy")
    np.save(tmp, F)
    os.replace(tmp, path)
    return F


def planted_tower(beta0: float, alpha: float, nmax: int = NMAX, K_fft: int = K_FFT, N: int = N_MOB, F=None) -> np.ndarray:
    """c_m(alpha) of f = M_D - e^-x/D(1) (`converse.tower_coeffs` with the high-precision tails)."""
    rho, r = R.circle(K_fft)
    F = planted_laplace(beta0, K_fft, N) if F is None else F
    p = (1 + r) / (1 - r)
    G_ = (1 - r) ** (-2 * alpha) * (F - V.C0(V.chi4(), beta0) / (p + 1))
    return R.coeffs_from_values(G_, rho, nmax, alpha)


def planted_cleaned(beta0: float, alpha: float, c: np.ndarray) -> np.ndarray:
    out = c - S.planted_unconditional(beta0, alpha, len(c))
    out[:16] = 0
    return out


@lru_cache(maxsize=None)
def planted_terms(beta0: float, kmax: int = 6) -> tuple:
    """Large-x residue terms (s, d) of M_D: zeros of L(chi_-4) with d / (1 - 2^(beta0 - rho)) and the planted
    zeros p_k, |k| <= kmax (`converse.Expansion`)."""
    nt, _ = D.residue_terms("chi4")
    out = [(s, d / (1 - 2.0 ** (beta0 - (1 - 2 * s)))) for s, d in nt]
    out += [V.planted_coeff(V.chi4(), beta0, k) for k in range(-kmax, kmax + 1)]
    return tuple(out)


@lru_cache(maxsize=None)
def planted_trivial(beta0: float, n_trivial: int = 8) -> tuple:
    _, tr = D.residue_terms("chi4")
    return tuple((s, d / (1 - 2.0 ** (beta0 - (1 - 2 * s)))) for s, d in tr)


# ------------------------------------------------------------------ moved-zero models at the k-th zero
def gamma_k(label: str, k: int) -> float:
    return D.zeros(label)[0][k - 1]


@lru_cache(maxsize=None)
def model_terms_k(label: str, beta: float, k: int, dps: int = 30) -> tuple:
    """`majorana_reg.model_terms` for the k-th zero pair 1/2 +- i gamma_k of a real character: the residue terms
    (s, d) to add on the x side (the removed on-line pair with -d_rho, the moved pairs at beta and 1 - beta)."""
    chi = D.character(label)
    with mp.workdps(dps):
        g = mp.re(mp.findroot(lambda t: hlr.L_of(chi)(mp.mpc(0.5, mp.re(t))), mp.mpf(gamma_k(label, k))))
        Lmod = combined.moved_zero_L(chi, g, mp.mpf(beta))
        Ld = hlr.Ld_of(chi)
        out = []
        for sgn in (1, -1):
            rho = mp.mpc(0.5, sgn * g)
            s = (1 - rho) / 2
            out.append((complex(s), -complex(mp.gamma(s) / (2 * Ld(rho)))))
            for b in (mp.mpf(beta), 1 - mp.mpf(beta)):
                rp = mp.mpc(b, sgn * g)
                sp = (1 - rp) / 2
                out.append((complex(sp), complex(mp.gamma(sp) / (2 * mp.diff(Lmod, rp)))))
    return tuple(out)


def moved_lead_terms(label: str, beta: float, k: int) -> list:
    """Nontrivial residue terms of the moved model: the on-line pair k removed from the list, the 4 new terms added."""
    nt, _ = D.residue_terms(label)
    mt = model_terms_k(label, beta, k)
    rm = {int(np.argmin([abs(s - t[0]) for s, _ in nt])) for t in mt if abs(t[0].real - 0.25) < 1e-12}
    return [t for i, t in enumerate(nt) if i not in rm] + [t for t in mt if abs(t[0].real - 0.25) > 1e-12]


def moved_tower(label: str, beta: float, k: int, alpha: float, nmax: int = NMAX, K_fft: int = K_FFT) -> np.ndarray:
    rho, r = R.circle(K_fft)
    return D.tower(label, alpha, nmax, K_fft) + R.coeffs_from_values(R.model_G(model_terms_k(label, beta, k), alpha, r),
                                                                     rho, nmax, alpha)


# ------------------------------------------------------------------ statistics on a tower
def ngrid(L2: int) -> list:
    return D.log_grid(4, L2 - 5, 4)                 # 2^4 .. nmax/32, 4 per octave


def theta_loc(W: np.ndarray, ns, alpha: float) -> np.ndarray:
    """2alpha - 1 + log(W_i/W_(i-4))/log(n_i/n_(i-4)) (one octave back on the 4-per-octave grid); nan for i < 4."""
    ns = np.asarray(ns, float)
    out = np.full(len(ns), np.nan)
    out[4:] = 2 * alpha - 1 + np.log(W[4:] / W[:-4]) / np.log(ns[4:] / ns[:-4])
    return out


def theta_ls_curve(W: np.ndarray, ns, alpha: float, freqs=()) -> np.ndarray:
    """LS exponent over [2^7, n] for each n (nan while fewer than 8 + 2 len(freqs) points)."""
    ns = np.asarray(ns, float)
    out = np.full(len(ns), np.nan)
    sel = np.nonzero(ns >= 2 ** N_LO)[0]
    for i in sel:
        idx = sel[sel <= i]
        if len(idx) >= 8 + 2 * len(freqs):
            out[i] = 2 * alpha - 1 - S.gamma_fit(W[idx], ns[idx], freqs)[0]
    return out


def growth(W: np.ndarray, ns, alpha: float) -> np.ndarray:
    """log(W n^(2alpha-3/2)) minus its running minimum from n = 2^7 (bounded by the ripple under GRH)."""
    ns = np.asarray(ns, float)
    y = np.log(W) + (2 * alpha - 1.5) * np.log(ns)
    out = np.full(len(ns), np.nan)
    sel = ns >= 2 ** N_LO
    out[sel] = y[sel] - np.minimum.accumulate(y[sel])
    return out


def far_tail(terms, alpha: float, M: int) -> float:
    """Leading-order sum_(m >= M) |c_m|^2 of the alternating part (`s33_tower.alt_far`); inf if some term with
    non-negligible d has Re(s + conj s) + 2alpha - 2 <= 0 (T_n infinite: alpha <= alpha*)."""
    dmax = max(abs(d) for _, d in terms)
    terms = [(s, d) for s, d in terms if abs(d) > 1e-13 * dmax]
    if any(2 * s.real + 2 * alpha - 2 <= 1e-12 for s, _ in terms):
        return math.inf
    return S.alt_far(terms, alpha, M)


def block_exponent(c2: np.ndarray, lo: int = 9) -> float:
    """Slope of log B_n, B_n = S_2n - S_n, n = 2^lo .. nmax/2 (GRH: 3/2 - 2alpha; off-line beta: 1 + beta - 2alpha)."""
    L2 = int(math.log2(len(c2)))
    ns = [2 ** k for k in range(lo, L2)]
    return float(np.polyfit(np.log(ns), np.log(S.blocks(c2, ns)), 1)[0])


def measure(c: np.ndarray, cc: np.ndarray, alpha: float, terms_full, terms_zero, freqs=()) -> dict:
    """All statistics of one tower (raw c, cleaned cc)."""
    nmax = len(c)
    L2 = int(math.log2(nmax))
    ns = ngrid(L2)
    c2, cc2 = np.abs(c) ** 2, np.abs(cc) ** 2
    Wr, Wc = S.smoothed(c2, ns, SIGMA), S.smoothed(cc2, ns, SIGMA)
    nT = [2 ** k for k in range(4, L2)]
    bf, bz = far_tail(terms_full, alpha, nmax), far_tail(terms_zero, alpha, nmax)
    out = dict(ns=ns, W_raw=Wr.tolist(), W_clean=Wc.tolist(),
               theta_loc_raw=theta_loc(Wr, ns, alpha).tolist(), theta_loc_clean=theta_loc(Wc, ns, alpha).tolist(),
               theta_ls_clean=theta_ls_curve(Wc, ns, alpha).tolist(),
               theta_rip_clean=theta_ls_curve(Wc, ns, alpha, freqs).tolist() if freqs else None,
               growth_clean=growth(Wc, ns, alpha).tolist(), delta_S=block_exponent(c2), delta_S_clean=block_exponent(cc2),
               theta_hat=D.theta_ls(cc2, alpha, N_LO, L2 - 5), theta_hat_raw=D.theta_ls(c2, alpha, N_LO, L2 - 5),
               T_finite=bool(np.isfinite(bz)))
    if np.isfinite(bz):
        Tr, Tc = S.tails(c, nT, bf), S.tails(cc, nT, bz)
        nf = D.log_grid(10, L2 - 1)
        Tcf = S.tails(cc, nf, bz)
        g0, r0 = S.gamma_fit(Tcf, nf)
        out.update(T_n_raw={str(n): float(v) for n, v in zip(nT, Tr)}, T_n_clean={str(n): float(v) for n, v in zip(nT, Tc)},
                   gamma_fit=g0, gamma_fit_rms=r0,
                   gamma_fit_ripple=S.gamma_fit(Tcf, nf, freqs)[0] if freqs else None,
                   T_growth_clean=growth(Tcf, nf, alpha).tolist(), T_growth_ns=nf)
    else:
        out.update(T_n_raw=None, T_n_clean=None, gamma_fit=None, gamma_fit_rms=None, gamma_fit_ripple=None,
                   T_growth_clean=None, T_growth_ns=None)
    return out


# ------------------------------------------------------------------ leading-order closed form
def _pairs(terms, alpha: float, keep: float = 1e-8):
    """(log coefficient, exponent e) per pair j,k; on-line terms with |d| < keep max|d| dropped (they change W by < 1e-16
    relative; off-line terms are always kept)."""
    dmax = max(abs(d) for _, d in terms)
    terms = [(s, d) for s, d in terms if abs(d) > keep * dmax or abs(s.real - 0.25) > 1e-9]
    s = np.array([t[0] for t in terms])
    d = np.array([t[1] for t in terms])
    Sm = (s[:, None] + np.conj(s)[None, :]).ravel()
    logD = (np.log(d)[:, None] + np.conj(np.log(d))[None, :]).ravel() - Sm * math.log(2)
    return logD, 2 - 2 * alpha - Sm


def _logsum(logt: np.ndarray) -> np.ndarray:
    """log Re sum exp(logt) along the last axis (the sum is real by conjugate symmetry)."""
    M = logt.real.max(axis=-1, keepdims=True)
    v = np.exp(logt - M).sum(axis=-1).real
    return np.log(np.maximum(v, 1e-300)) + M[..., 0]


def lead_logW(terms, alpha: float, L: np.ndarray, sigma: float = SIGMA, chunk: int = 256) -> np.ndarray:
    """log W_n (leading order, constants dropped) at log n = L."""
    logD, e = _pairs(terms, alpha)
    base = logD + sigma ** 2 * e ** 2 / 2
    L = np.asarray(L, float)
    out = np.empty(len(L))
    for i in range(0, len(L), chunk):
        out[i:i + chunk] = _logsum(base[None, :] + e[None, :] * L[i:i + chunk, None])
    return out + math.log(math.sqrt(2 * math.pi) * sigma) + (2 - 2 * alpha) * math.log(2)


def lead_logT(terms, alpha: float, L: np.ndarray, chunk: int = 256) -> np.ndarray:
    """log T_n (leading order) at log n = L; +inf if divergent."""
    logD, e = _pairs(terms, alpha)
    if np.any(e.real >= -1e-12):
        return np.full(len(L), np.inf)
    base = logD - np.log(-e)
    out = np.empty(len(L))
    for i in range(0, len(L), chunk):
        out[i:i + chunk] = _logsum(base[None, :] + e[None, :] * np.asarray(L)[i:i + chunk, None])
    return out + (2 - 2 * alpha) * math.log(2)


def lead_grid(l2max: float = 1e5) -> np.ndarray:
    """log2 n: 8 per octave up to 2^256, then geometric in log2 n (ratio 1.002) up to 2^l2max."""
    a = np.arange(4, 256, 1 / 8)
    b = np.geomspace(256, l2max, int(math.log(l2max / 256) / math.log(1.002)) + 1)
    return np.concatenate([a, b])


def lead_stats(terms, alpha: float, l2: np.ndarray) -> dict:
    L = l2 * math.log(2)
    lW = lead_logW(terms, alpha, L)
    lWm = lead_logW(terms, alpha, L - math.log(2))
    th = 2 * alpha - 1 + (lW - lWm) / math.log(2)
    y = lW + (2 * alpha - 1.5) * L
    sel = l2 >= N_LO
    gr = np.full(len(l2), np.nan)
    gr[sel] = y[sel] - np.minimum.accumulate(y[sel])
    return dict(theta=th, growth=gr)


def first_sustained(x: np.ndarray, ok: np.ndarray):
    """First index i such that ok[j] for every j >= i (None if ok[-1] is false)."""
    if not len(ok) or not ok[-1]:
        return None
    bad = np.nonzero(~ok)[0]
    return int(bad[-1] + 1) if len(bad) else 0


# ------------------------------------------------------------------ part runners (one process each)
def _dump(name: str, obj) -> Path:
    PARTS.mkdir(parents=True, exist_ok=True)
    p = PARTS / f"{name}.json"
    p.write_text(json.dumps(obj, default=_js) + "\n")
    return p


def _js(o):
    if isinstance(o, (np.floating, np.integer)):
        return o.item()
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, complex):
        return [o.real, o.imag]
    raise TypeError(type(o))


def _plain(o):
    """JSON-safe copy: complex -> [re, im], numpy scalars/arrays -> Python, non-finite floats -> None."""
    if isinstance(o, dict):
        return {str(k): _plain(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_plain(v) for v in o]
    if isinstance(o, np.ndarray):
        return _plain(o.tolist())
    if isinstance(o, (np.floating, np.integer, np.bool_)):
        return _plain(o.item())
    if isinstance(o, complex):
        return [_plain(o.real), _plain(o.imag)]
    if isinstance(o, float) and not math.isfinite(o):
        return None
    return o


def _write(rec: dict, name: str) -> str:
    return str(D.write(_plain(rec), "wave3", name))


def _nan(x):
    return None if x is None or (isinstance(x, float) and not math.isfinite(x)) else x


def run_ref(label: str, nmax: int = NMAX, K_fft: int = K_FFT) -> dict:
    """True tower of `label` at ALPHAS: the GRH reference statistics."""
    t0 = time.time()
    nt, tr = D.residue_terms(label)
    full = nt + [(s, d) for s, d in tr if s.real < 12]
    fr = D.ripple_freqs(label)
    out = {}
    for a in ALPHAS:
        c = D.tower(label, a, nmax, K_fft)
        out[str(a)] = measure(c, D.cleaned(label, a, c), a, full, nt, fr)
        out[str(a)]["A0"] = S.diag_amplitude(nt, a)
    out["runtime_s"] = time.time() - t0
    out["freqs"] = fr
    _dump(f"ref_{label}", out)
    return out


def run_conv(beta0: float, nmax: int = NMAX, K_fft: int = K_FFT) -> dict:
    t0 = time.time()
    F = planted_laplace(beta0, K_fft)
    t_lap = time.time() - t0
    zt = list(planted_terms(beta0))
    full = zt + [(s, d) for s, d in planted_trivial(beta0) if s.real < 12]
    fr = D.ripple_freqs("chi4")
    out = {"laplace_s": t_lap}
    for a in ALPHAS:
        c = planted_tower(beta0, a, nmax, K_fft, F=F)
        out[str(a)] = measure(c, planted_cleaned(beta0, a, c), a, full, zt, fr)
    out["runtime_s"] = time.time() - t0
    _dump(f"conv_b{beta0}", out)
    return out


def run_moved(label: str, beta: float, ks, nmax: int = NMAX, K_fft: int = K_FFT) -> dict:
    t0 = time.time()
    _, tr = D.residue_terms(label)
    fr = D.ripple_freqs(label)
    out = {}
    for k in ks:
        zt = moved_lead_terms(label, beta, k)
        full = zt + [(s, d) for s, d in tr if s.real < 12]
        ok = {"gamma": gamma_k(label, k), "terms": [[complex(s), complex(d)] for s, d in model_terms_k(label, beta, k)]}
        for a in ALPHAS:
            c = moved_tower(label, beta, k, a, nmax, K_fft)
            ok[str(a)] = measure(c, D.cleaned(label, a, c), a, full, zt, fr)
        out[str(k)] = ok
    out["runtime_s"] = time.time() - t0
    _dump(f"moved_{label}_b{beta}_k{'-'.join(map(str, ks))}", out)
    return out


# ------------------------------------------------------------------ counterterm C(alpha)
CT_MODELS = {"chi4": None, "moved0.7": ("chi4", 0.7, 1), "moved0.55": ("chi4", 0.55, 1)}
CONV_CT = (0.51, 0.55, 0.6, 0.7, 0.8)


def _peaks(label: str, alpha: float, terms=(), Y: float = 12.0) -> list:
    """(ordinate, distance to the line) of the poles of the integrand near Re z = 1 - alpha, |y| < Y (above, the pole
    weight |Gamma|^2 ~ e^(-pi |y|) is below 1e-16 of C even at the grid point nearest 3/4)."""
    out = [(sg * g / 2, abs(alpha - 0.75)) for g in D.zeros(label)[0] if g / 2 < Y for sg in (1, -1)]
    for s, _ in terms:
        out.append((s.imag, abs((1 - alpha) - s.real)))
    return out


def counterterm_mp(label: str, alpha: float, terms=(), dps: int = 20, y_max: float = 40.0, step: float = 1.0) -> float:
    """`majorana_counterterm.counterterm` (same integrand, mpmath) with extra breakpoints graded geometrically
    towards the pole ordinates (peaks of width |distance| near alpha = 3/4 and near alpha* for an off-line term)."""
    chi = D.character(label)
    Lf = hlr.L_of(chi)
    pts = set(np.arange(-y_max, y_max + 1e-9, step).round(6).tolist())
    for y0, dist in _peaks(label, alpha, terms):
        r = max(dist, 1e-6) / 4
        while r < 2 * step:
            pts.update(y for y in (y0 - r, y0 + r) if -y_max < y < y_max)
            r *= 2
        pts.add(y0)
    with mp.workdps(dps):
        c = mp.mpf(1) - mp.mpf(alpha)
        Cm = mp.mpc(hlr.inv_L1(chi))
        tm = [(mp.mpc(s), mp.mpc(d)) for s, d in terms]

        def f(y):
            z = mp.mpc(c, y)
            v = mp.gamma(z) * (1 / Lf(1 - 2 * z) - Cm)
            for s, d in tm:
                v -= d * mp.gamma(z - s)
            return abs(v) ** 2
        return float(mp.quad(f, [mp.mpf(p) for p in sorted(pts)]) / (2 * mp.pi))


class MovedModel(G.Model):
    """`s33_gram.Model` for chi_-4 minus model terms: H(z) - sum d Gamma(z - s) (vectorised)."""

    def __init__(self, terms, gammas):
        super().__init__(False, gammas=gammas)
        self.terms = list(terms)
        self.name = "moved"

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        v = super().H(s)
        for s0, d in self.terms:
            v = v - d * np.exp(loggamma(s - s0))
        return v

    def peaks(self, alpha: float, Y: float):
        out = super().peaks(alpha, Y)
        for s0, _ in self.terms:
            if abs(s0.imag) < Y:
                out.append((abs(s0.imag), abs((1 - alpha) - s0.real)))
        return out


def counterterm_fast(model, alpha: float) -> float:
    """Vectorised Gauss-Legendre counterterm (`s33_gram.counterterm`; conjugate symmetry, integral over [0, 40])."""
    return G.counterterm(model, alpha, Y=40.0, width=0.25, n_gl=24)


def fast_model(name: str):
    g = list(D.zeros("chi4")[0])
    if name == "chi4":
        return G.Model(False, gammas=g)
    if name.startswith("conv"):
        return G.Model(True, beta0=float(name[4:]), gammas=g)
    lab, b, k = CT_MODELS[name]
    return MovedModel(model_terms_k(lab, b, k), g)


def run_ct(name: str, i0: int, i1: int) -> dict:
    """mpmath C(alpha) at the even grid indices in [i0, i1) (the 21-node subgrid) for model `name` (chi4 or movedB)."""
    t0 = time.time()
    terms = () if CT_MODELS[name] is None else model_terms_k(*CT_MODELS[name])
    out = {str(i): counterterm_mp("chi4", CT_GRID[i], terms) for i in range(i0, i1) if i % 2 == 0}
    _dump(f"ct_{name}_{i0}_{i1}", {"C": out, "runtime_s": time.time() - t0})
    return out


def certificate_scan(Cv: np.ndarray, grid, alpha_star=None) -> dict:
    """margin(a, b) = log C(a) + log C(b) - 2 log C((a+b)/2) over all grid pairs i < j, i + j even (midpoint on the
    grid). A negative margin is the certificate C(a)C(b) < C((a+b)/2)^2 of `not_grh_of_counterterm_midpoint`."""
    lc = np.log(Cv)
    n = len(Cv)
    rows = []
    for i in range(n):
        for j in range(i + 2, n, 2):
            rows.append((i, j, float(lc[i] + lc[j] - 2 * lc[(i + j) // 2])))
    m = np.array([r[2] for r in rows])
    k = int(np.argmin(m))
    out = dict(n_pairs=len(rows), n_violations=int(np.sum(m < 0)), min_margin=float(m[k]),
               min_pair=[grid[rows[k][0]], grid[rows[k][1]]], max_margin=float(m.max()))
    if alpha_star is not None:
        side = [(a < alpha_star) == (b < alpha_star) for a, b in ((grid[i], grid[j]) for i, j, _ in rows)]
        same = m[np.array(side)]
        cross = m[~np.array(side)]
        out.update(alpha_star=alpha_star, same_side_min_margin=float(same.min()) if len(same) else None,
                   same_side_violations=int(np.sum(same < 0)), straddling_pairs=int(len(cross)),
                   straddling_violations=int(np.sum(cross < 0)), straddling_min_margin=float(cross.min()) if len(cross) else None)
        viol = [(grid[i], grid[j], v) for i, j, v in rows if v < 0]
        if viol:
            b = min(viol, key=lambda t: t[2])
            out["best_certificate"] = dict(a=b[0], b=b[1], mid=(b[0] + b[1]) / 2, margin=b[2])
            close = min(viol, key=lambda t: t[1] - t[0])
            out["narrowest_certificate"] = dict(a=close[0], b=close[1], margin=close[2])
    return out


def pick_stats(Cv: np.ndarray, grid) -> dict:
    """Pick matrix P_jk = C((a_j + a_k)/2) on the 21 nodes with even grid index (midpoints on the grid): minimal
    scaled eigenvalue (`s33_gram.scaled_eigs`), and the minimum over sliding windows of 2, 3, 4 consecutive nodes."""
    idx = list(range(0, len(Cv), 2))
    P = np.array([[Cv[(i + j) // 2] for j in idx] for i in idx])
    out = {"nodes": len(idx), "min_scaled_eig": float(G.scaled_eigs(P).min())}
    for w in (2, 3, 4):
        mins = [float(G.scaled_eigs(P[s:s + w, s:s + w]).min()) for s in range(len(idx) - w + 1)]
        k = int(np.argmin(mins))
        out[f"window{w}_min_eig"] = mins[k]
        out[f"window{w}_at"] = [grid[idx[k]], grid[idx[k + w - 1]]]
    return out


# ------------------------------------------------------------------ combine: detection tables and JSON records
def _load(name):
    p = PARTS / f"{name}.json"
    return json.loads(p.read_text()) if p.exists() else None


def _arr(x):
    return np.array([np.nan if v is None else v for v in x], float)


def _n_detect(ns, ok):
    """First n from which ok holds to the end of the range, provided that is at least one octave before the end."""
    ns = np.asarray(ns)
    i = first_sustained(ns, ok)
    return None if i is None or ns[i] > ns[-1] / 2 else int(ns[i])


def tower_detection(model: dict, ref: dict, alpha: float, freqs=()) -> dict:
    """Minimal n (sustained to the end of the range, and at least one octave before it) at which each statistic of
    `model` exceeds the GRH spread of `ref` (same alpha, n range 2^7 .. nmax/32). theta_rip is recomputed here from
    the stored W_clean with the ripple frequencies `freqs`."""
    ns = np.array(model["ns"], float)
    sel = ns >= 2 ** N_LO
    if freqs:
        model = dict(model, theta_rip_clean=theta_ls_curve(np.array(model["W_clean"]), ns, alpha, freqs).tolist())
        ref = dict(ref, theta_rip_clean=theta_ls_curve(np.array(ref["W_clean"]), ns, alpha, freqs).tolist())
    res = {}
    for key, center in (("theta_loc_clean", 0.5), ("theta_ls_clean", 0.5), ("theta_rip_clean", 0.5), ("growth_clean", 0.0)):
        if model.get(key) is None or ref.get(key) is None:
            continue
        x, r = _arr(model[key])[sel], _arr(ref[key])[sel]
        ok_r = np.isfinite(r)
        if key == "growth_clean":
            eps = float(np.nanmax(r))
            ok = x - center > eps
        elif key == "theta_loc_clean":
            eps = float(np.nanmax(np.abs(r - center)))
            ok = x - center > eps
        else:     # LS curves: envelope sup_(n' >= n) |ref - 1/2|
            dev = np.where(ok_r, np.abs(r - center), 0.0)
            env = np.maximum.accumulate(dev[::-1])[::-1]
            eps = float(env[ok_r][0]) if ok_r.any() else None
            ok = np.isfinite(x) & (x - center > env)
        res[key] = dict(grh_spread=eps, n_detect=_n_detect(ns[sel], ok),
                        value_at_max_n=_nan(float(x[-1])), grh_value_at_max_n=_nan(float(r[-1])))
    if model.get("T_growth_clean") is not None and ref.get("T_growth_clean") is not None:
        x, r = _arr(model["T_growth_clean"]), _arr(ref["T_growth_clean"])
        eps = float(np.nanmax(r))
        res["T_growth_clean"] = dict(grh_spread=eps, n_detect=_n_detect(model["T_growth_ns"], x > eps),
                                     value_at_max_n=float(x[-1]))
    return res


def lead_detection(terms, ref_terms, alpha: float, l2=None) -> dict:
    """Detection level (log2 n) from the leading-order closed form: local Theta and growth statistic against the GRH
    band of `ref_terms` (sup over log2 n in [7, 256])."""
    l2 = lead_grid() if l2 is None else l2
    gr = lead_grid(256.0)[:-1]
    ref = lead_stats(ref_terms, alpha, gr)
    sr = gr >= N_LO
    eps_t = float(np.max(np.abs(ref["theta"][sr] - 0.5)))
    eps_g = float(np.nanmax(ref["growth"][sr]))
    st = lead_stats(terms, alpha, l2)
    s = l2 >= N_LO
    out = {"grh_theta_band": eps_t, "grh_growth_band": eps_g}
    for key, x, eps in (("theta_loc", st["theta"][s] - 0.5, eps_t), ("growth", st["growth"][s], eps_g)):
        i = first_sustained(l2[s], x > eps)
        out[key] = dict(log2_n_detect=None if i is None else float(l2[s][i]), value_at_max=float(x[-1]),
                        log2_n_max=float(l2[-1]))
    return out


def lead_vs_tower(terms, alpha: float, cell: dict) -> float:
    """max |log W_tower,clean - log W_lead| over n in [2^10, nmax/32] (no fitted constant)."""
    ns = np.array(cell["ns"], float)
    sel = ns >= min(2 ** 10, ns[-1])
    lw = lead_logW(terms, alpha, np.log(ns[sel]))
    return float(np.max(np.abs(np.log(np.array(cell["W_clean"])[sel]) - lw)))


def amplitude_info(terms, ref_terms) -> dict:
    on = sum(abs(d) ** 2 for s, d in ref_terms)
    off = [(s, d) for s, d in terms if s.real < 0.25 - 1e-9]
    return dict(A_on=on, off_terms=[[complex(s), abs(d)] for s, d in off],
                max_off_over_Aon=max(abs(d) ** 2 for s, d in off) / on if off else None)


def _schema(label, alpha, method, extra=None, **kw) -> dict:
    rec = {k: None for k in D.SCHEMA}
    rec.update(label=label, alpha=alpha, nmax=NMAX, K_fft=K_FFT, N_moebius=N_MOB, T_zeros=60.0, method=method,
               git_sha=D.git_sha())
    rec.update(kw)
    if extra:
        rec.update(extra)
    return rec


def _cell_summary(cell: dict, alpha: float) -> dict:
    keep = ("theta_hat", "theta_hat_raw", "delta_S", "delta_S_clean", "gamma_fit", "gamma_fit_rms", "gamma_fit_ripple",
            "T_finite")
    out = {k: cell.get(k) for k in keep}
    ns = cell["ns"]
    out["theta_loc_clean"] = {str(n): _nan(v) for n, v in zip(ns, cell["theta_loc_clean"]) if n >= 2 ** N_LO and v is not None}
    out["theta_ls_clean_at_max_n"] = cell["theta_ls_clean"][-1]
    out["theta_rip_clean_at_max_n"] = cell["theta_rip_clean"][-1] if cell.get("theta_rip_clean") else None
    out["growth_clean_at_max_n"] = cell["growth_clean"][-1]
    out["T_n_clean"] = cell.get("T_n_clean")
    out["gamma_pred_grh"] = 2 * alpha - 1.5
    return out


def combine_beta(b: float) -> str:
    """Jobs 1-6: results/s34/wave3/planted_b<beta0>.json."""
    refs = {"chi4": _load("ref_chi4")}
    ref_terms = {"chi4": D.residue_terms("chi4")[0]}
    if True:
        t0 = time.time()
        conv = _load(f"conv_b{b}")
        mv = _load(f"moved_chi4_b{b}_k{'-'.join(map(str, KS_TOWER))}")
        cells, table = {}, []
        families = [("converse", 0.0, list(planted_terms(b)), conv)]
        for k in KS_LEAD:
            families.append((f"moved_k{k}", gamma_k("chi4", k), moved_lead_terms("chi4", b, k),
                             None if mv is None else mv.get(str(k))))
        for fam, gam, terms, part in families:
            amp = amplitude_info(terms, ref_terms["chi4"])
            for a in ALPHAS:
                c = {"family": fam, "gamma": gam, "alpha": a, "alpha_star": (1 + b) / 2, "amplitude": amp}
                c["lead"] = lead_detection(terms, ref_terms["chi4"], a)
                if part is not None and refs["chi4"] is not None:
                    cell, rc = part[str(a)], refs["chi4"][str(a)]
                    c["tower"] = _cell_summary(cell, a)
                    c["tower_detection"] = tower_detection(cell, rc, a, D.ripple_freqs("chi4", 2))
                    c["tower"]["theta_rip_clean_at_max_n"] = theta_ls_curve(np.array(cell["W_clean"]), cell["ns"], a,
                                                                            D.ripple_freqs("chi4", 2))[-1]
                    c["lead_vs_tower_logW"] = lead_vs_tower(terms, a, cell)
                cells[f"{fam}_a{a}"] = c
                td = c.get("tower_detection", {})
                table.append(dict(beta0=b, family=fam, gamma=gam, alpha=a,
                                  tower_theta_loc=td.get("theta_loc_clean", {}).get("n_detect"),
                                  tower_theta_ls=td.get("theta_ls_clean", {}).get("n_detect"),
                                  tower_theta_rip=td.get("theta_rip_clean", {}).get("n_detect"),
                                  tower_growth=td.get("growth_clean", {}).get("n_detect"),
                                  tower_T_growth=td.get("T_growth_clean", {}).get("n_detect"),
                                  lead_theta_log2n=c["lead"]["theta_loc"]["log2_n_detect"],
                                  lead_growth_log2n=c["lead"]["growth"]["log2_n_detect"],
                                  theta_hat=c.get("tower", {}).get("theta_hat")))
        cv = cells.get("converse_a0.9", {}).get("tower", {})
        rec = _schema(f"planted_b{b}", None, "converse planted D = L(chi4)(1 - 2^beta0 2^-w) and moved-zero chi4 models; "
                      "FFT tower (high-precision tails) + leading-order closed form",
                      theta_hat=cv.get("theta_hat"), gamma_pred=None, gamma_fit=cv.get("gamma_fit"),
                      runtime_s=round(time.time() - t0 + sum(p.get("runtime_s", 0) for p in (conv or {}, mv or {})), 1),
                      extra=dict(beta0=b, alpha_star=(1 + b) / 2, alphas=list(ALPHAS), detection_table=table, cells=cells,
                                 notes="n_detect: smallest n (sustained to the end of the range) where the statistic of the "
                                       "cleaned tower exceeds the GRH spread of the true chi4 tower at the same alpha; None = "
                                       "not detected in range. lead: log2 n from the closed form."))
        return _write(rec, f"planted_b{b}")


def combine_controls() -> list:
    """Jobs 7-8: results/s34/wave3/moved_chi3_1.json, moved_chi5_2.json."""
    written = []
    refs = {lab: _load(f"ref_{lab}") for lab in ("chi3_1", "chi5_2")}
    ref_terms = {lab: D.residue_terms(lab)[0] for lab in refs}
    for lab in ("chi3_1", "chi5_2"):
        cells, table = {}, []
        rt = 0.0
        for b in (0.6, 0.75):
            part = _load(f"moved_{lab}_b{b}_k1")
            terms = moved_lead_terms(lab, b, 1)
            for a in ALPHAS:
                c = {"beta": b, "alpha": a, "gamma": gamma_k(lab, 1), "alpha_star": (1 + b) / 2,
                     "lead": lead_detection(terms, ref_terms[lab], a), "amplitude": amplitude_info(terms, ref_terms[lab])}
                if part is not None and refs[lab] is not None:
                    c["tower"] = _cell_summary(part["1"][str(a)], a)
                    c["tower_detection"] = tower_detection(part["1"][str(a)], refs[lab][str(a)], a, D.ripple_freqs(lab, 2))
                    c["lead_vs_tower_logW"] = lead_vs_tower(terms, a, part["1"][str(a)])
                    c["grh_ref"] = _cell_summary(refs[lab][str(a)], a)
                cells[f"b{b}_a{a}"] = c
                td = c.get("tower_detection", {})
                table.append(dict(beta=b, alpha=a, theta_hat=c.get("tower", {}).get("theta_hat"),
                                  theta_hat_grh=c.get("grh_ref", {}).get("theta_hat"),
                                  tower_theta_loc=td.get("theta_loc_clean", {}).get("n_detect"),
                                  tower_theta_ls=td.get("theta_ls_clean", {}).get("n_detect"),
                                  tower_growth=td.get("growth_clean", {}).get("n_detect"),
                                  lead_theta_log2n=c["lead"]["theta_loc"]["log2_n_detect"],
                                  lead_growth_log2n=c["lead"]["growth"]["log2_n_detect"]))
            rt += (part or {}).get("runtime_s", 0)
        rec = _schema(f"moved_{lab}", None, "moved first zero pair to beta (s33 moved_zero_tower, K = 2^21 cached Laplace)",
                      runtime_s=round(rt, 1), extra=dict(betas=[0.6, 0.75], alphas=list(ALPHAS), detection_table=table,
                                                         cells=cells, grh_ref_runtime_s=(refs[lab] or {}).get("runtime_s")))
        written.append(_write(rec, f"moved_{lab}"))
    return written


def _ct_values(name: str) -> dict:
    vals = {}
    for p in sorted(PARTS.glob(f"ct_{name}_*.json")):
        vals.update({int(k): v for k, v in json.loads(p.read_text())["C"].items()})
    return vals


def _mp_block(mpv: dict, fast: np.ndarray, grid, alpha_star=None) -> dict:
    """mpmath values on the 21-node even subgrid: agreement with the fast values and the scans on that subgrid."""
    if not mpv:
        return {"C_mpmath": None}
    idx = sorted(mpv)
    out = {"C_mpmath": {str(grid[i]): mpv[i] for i in idx},
           "mp_vs_fast_max_rel": float(max(abs(mpv[i] / fast[i] - 1) for i in idx))}
    if idx == list(range(0, len(grid), 2)):
        sub = [grid[i] for i in idx]
        Cm = np.array([mpv[i] for i in idx])
        out.update(certificate_mpmath_subgrid=certificate_scan(Cm, sub, alpha_star), pick_mpmath_subgrid=pick_stats(Cm, sub))
    return out


def combine_ct() -> list:
    written = []
    t0 = time.time()
    grid = CT_GRID
    # job 9: true chi4
    mpv = _ct_values("chi4")
    fm = fast_model("chi4")
    fast = np.array([counterterm_fast(fm, a) for a in grid])
    rec9 = dict(grid=grid, C_fast=fast.tolist(), certificate_fast=certificate_scan(fast, grid), pick_fast=pick_stats(fast, grid))
    rec9.update(_mp_block(mpv, fast, grid))
    r9 = _schema("counterterm_chi4", None, "counterterm C(alpha) on 41-point grid in (3/4,1): mpmath (graded breakpoints) "
                 "and vectorised Gauss-Legendre; 2-node certificate scan and Pick matrix", runtime_s=round(time.time() - t0, 1),
                 extra=rec9)
    written.append(_write(r9, "counterterm_chi4"))
    # job 10: off-line models
    t0 = time.time()
    models = {}
    for name in ("moved0.7", "moved0.55"):
        lab, b, k = CT_MODELS[name]
        fmod = fast_model(name)
        fv = np.array([counterterm_fast(fmod, a) for a in grid])
        m = dict(kind="moved first zero pair of chi4", beta=b, gamma=gamma_k(lab, k), alpha_star=(1 + b) / 2, C_fast=fv.tolist(),
                 certificate_fast=certificate_scan(fv, grid, (1 + b) / 2), pick_fast=pick_stats(fv, grid))
        m.update(_mp_block(_ct_values(name), fv, grid, (1 + b) / 2))
        models[name] = m
    for b in CONV_CT:
        fmod = fast_model(f"conv{b}")
        fv = np.array([counterterm_fast(fmod, a) for a in grid])
        models[f"conv{b}"] = dict(kind="converse planted D = L(chi4)(1 - 2^beta0 2^-w)", beta=b, alpha_star=(1 + b) / 2,
                                  C_fast=fv.tolist(), certificate_fast=certificate_scan(fv, grid, (1 + b) / 2),
                                  pick_fast=pick_stats(fv, grid))
    r10 = _schema("counterterm_offline", None, "counterterm certificate scan for off-line models (moved chi4 zero; converse "
                  "planted): C finite on both sides of alpha* = (1+beta)/2, pole at alpha*; equals the x-side norm only for "
                  "alpha > alpha*", runtime_s=round(time.time() - t0, 1),
                  extra=dict(grid=grid, models=models,
                             notes="The Lean certificate is stated for Dirichlet characters; for the models it is a "
                                   "demonstration that the 2-node test separates. Grid avoids every alpha*."))
    written.append(_write(r10, "counterterm_offline"))
    return written


if __name__ == "__main__":
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "ref":
        run_ref(args[0])
    elif cmd == "conv":
        run_conv(float(args[0]))
    elif cmd == "moved":
        run_moved(args[0], float(args[1]), [int(x) for x in args[2].split(",")])
    elif cmd == "ct":
        run_ct(args[0], int(args[1]), int(args[2]))
    elif cmd == "combine_beta":
        print(combine_beta(float(args[0])))
    elif cmd == "combine_controls":
        print("\n".join(combine_controls()))
    elif cmd == "combine_ct":
        print("\n".join(combine_ct()))
    print(cmd, args, "done", flush=True)
