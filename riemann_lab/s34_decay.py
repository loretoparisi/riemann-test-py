"""S3.4 tower decay campaign: shared harness (numerical evidence, not proof).

Extends `s33_tower` (same mathematics, same formulas) to 12 primitive characters, real and complex, and to nmax = 2^18:

  * the Laplace values F(p) = Laplace(M_chi)(p) on the FFT circle do not depend on alpha, so they are computed once per
    (character, K, N) and cached on disk; a tower at any alpha is then one FFT;
  * for a complex character the zeros with negative ordinate are the conjugates of those of chi-bar; both sides are used;
  * T_n = sum_(m>=n) |c_m|^2 is the computed tower for m < nmax plus the singular expansion beyond nmax;
  * every run returns one flat record with the keys of SCHEMA (plus extras), written as results/s34/<wave>/<label>_a<alpha>.json.

Notation of `s33_tower`: gamma_pred = 2 alpha - 3/2 is the GRH tail rate, A_0 the diagonal amplitude, Theta_hat the
smoothed criterion, C_emp(alpha, alpha') = sup_n T_n n^(2 alpha - 2 alpha').

Run: python -m riemann_lab.s34_decay cache [labels] | cell LABEL ALPHA WAVE | regress
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import time
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np

from . import combined as C, hecke, hlr, majorana_reg as R, s33_tower as S, zeros as Z

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "s34"
CACHE = Path(os.environ.get("S34_CACHE", str(ROOT / ".s34_cache")))      # large arrays, not committed

LABELS = ("zeta", "chi4", "chi3_1", "chi5_2", "chi5_1", "chi7_2", "chi7_3", "chi8a", "chi8b", "chi11_5", "chi13_1", "chi13_6")
ALPHAS = (0.80, 0.85, 0.90, 0.95, 1.00)
SCHEMA = ("label", "alpha", "nmax", "K_fft", "N_moebius", "T_zeros", "method", "gamma_fit", "gamma_pred", "theta_hat",
          "A0_ratio", "C_emp", "runtime_s", "git_sha")


# ------------------------------------------------------------------ characters, zeros, residues
@lru_cache(maxsize=None)
def character(label: str):
    if label == "zeta":
        return None
    q = int("".join(ch for ch in label[3:].split("_")[0] if ch.isdigit()))
    return next(c for c in hecke.primitive_characters(q) if c.label == label)


_B2K = [float(mp.bernoulli(2 * j) / mp.factorial(2 * j)) for j in range(1, 19)]


def hardy_Z(t: np.ndarray, chi, chunk: int = 512) -> np.ndarray:
    """Vectorised Z_chi(t) (`hecke.Z`) for 0 < t <= 1100: Dirichlet sum over n <= qK plus Euler-Maclaurin tails."""
    from scipy.special import loggamma
    t = np.atleast_1d(np.asarray(t, float))
    q, a = chi.q, chi.parity
    K0 = int(max(40, 0.45 * t.max()))
    n = np.arange(1, q * K0 + 1)
    v = np.array(chi.values, complex)[n % q]
    ln, amp = np.log(n[v != 0]), (v / np.sqrt(n))[v != 0]
    rot = 1 / np.sqrt(complex(chi.root_number()))
    x = np.array([r for r in range(1, q) if chi.values[r % q] != 0], float)
    cx = np.array([chi.values[int(r)] for r in x], complex)
    X = K0 + x / q
    out = np.empty(len(t))
    for i in range(0, len(t), chunk):
        s = 0.5 + 1j * t[i:i + chunk]
        tot = np.exp(-1j * t[i:i + chunk, None] * ln[None, :]) @ amp
        Xs = np.exp(-s[:, None] * np.log(X)[None, :])
        tail = Xs * X / (s[:, None] - 1) + Xs / 2
        poch = s[:, None] * Xs / X
        for j, bj in enumerate(_B2K):
            tail += bj * poch
            poch = poch * (s[:, None] + 2 * j + 1) * (s[:, None] + 2 * j + 2) / X ** 2
        tot += np.exp(-s * math.log(q)) * (tail @ cx)
        th = loggamma((s + a) / 2).imag + s.imag / 2 * math.log(q / math.pi)
        out[i:i + chunk] = (np.exp(1j * th) * tot * rot).real
    return out


def fast_line_zeros(chi, T: float, t0: float = 0.0, step: float = 0.02) -> list:
    """Sign changes of `hardy_Z` on a grid, refined by simultaneous bisection (about 1e-12)."""
    ts = np.linspace(t0 + 1e-9, T, int((T - t0) / step) + 2)
    v = hardy_Z(ts, chi)
    i = np.nonzero(v[:-1] * v[1:] < 0)[0]
    lo, hi, sl = ts[i], ts[i + 1], np.sign(v[i])
    for _ in range(36):
        mid = (lo + hi) / 2
        left = np.sign(hardy_Z(mid, chi)) == sl
        lo, hi = np.where(left, mid, lo), np.where(left, hi, mid)
    return [float(z) for z in (lo + hi) / 2]


def _side(chi, T: float) -> list:
    """`hecke.line_zeros` (mpmath) up to 60, where the residues matter, and `fast_line_zeros` above."""
    low = [float(x) for x in hecke.line_zeros(chi, min(T, 60.0), step=0.05)]
    return low + (fast_line_zeros(chi, T, 60.0) if T > 60 else [])


def _compute_zeros(label: str, T: float) -> dict:
    chi = character(label)
    if chi is None:
        n = int(T / (2 * math.pi) * math.log(max(T, 20) / (2 * math.pi * math.e)) + 8)
        pos = [g for g in (float(mp.zetazero(k).imag) for k in range(1, n + 1)) if g <= T]
        return {"pos": pos, "neg": pos}
    pos = _side(chi, T)
    return {"pos": pos, "neg": pos if chi.is_real else _side(chi.conj(), T)}


@lru_cache(maxsize=None)
def zeros(label: str, T: float = 60.0) -> tuple:
    """(positive ordinates, |negative ordinates|) up to T, from results/s34/cache/zeros_<label>.json when it covers T."""
    p = OUT / "cache" / f"zeros_{label}.json"
    d = json.loads(p.read_text()) if p.exists() else None
    if d is None or d["T"] < T:
        d = _compute_zeros(label, T)
    return tuple(g for g in d["pos"] if g <= T), tuple(g for g in d["neg"] if g <= T)


@lru_cache(maxsize=None)
def residue_terms(label: str, T: float = 60.0, n_trivial: int = 8):
    """(nontrivial, trivial) residue terms (s, d) of f_chi at large x, both signs of the ordinates."""
    pos, neg = zeros(label, T)
    ze = hlr.ZeroExpansion(character(label), np.array(pos), np.array(neg), n_trivial=n_trivial)
    return ([(complex(s), complex(c)) for s, c in zip(ze.s0, ze.c)], [(complex(s), complex(c)) for s, c in ze.triv])


@lru_cache(maxsize=None)
def small_x_coeffs(label: str, J: int = 8) -> tuple:
    """`s33_tower.small_x_coeffs` for any label of this module."""
    chi = character(label)
    Lf = hlr.L_of(chi)
    with mp.workdps(30):
        a = [complex(hlr.inv_L1(chi))] + [complex((-1) ** i / (mp.factorial(i) * Lf(2 * i + 1))) for i in range(1, J + 1)]
    b = [sum(a[i] / math.factorial(j - i) for i in range(j + 1)) for j in range(J + 1)]
    b[0] -= complex(hlr.inv_L1(chi))
    return tuple(b)


def full_alt_terms(label: str, T: float = 60.0, max_s: float = 12.0) -> list:
    nt, tr = residue_terms(label, T)
    return nt + [(s, d) for s, d in tr if s.real < max_s]


def ripple_freqs(label: str, k: int = 3, fmin: float = 1.3) -> list:
    """Frequencies in log n of the off-diagonal ripple of T_n: |gamma - gamma'|/2 over the 2k signed ordinates with the
    largest residues, taken in order of the pair weight |d d'|. A frequency is kept only if it is >= fmin and at least
    fmin away from every frequency already kept: fmin = 2 pi / 4.85 is one period over the fitted range [2^10, 2^17],
    and slower or nearly equal frequencies are collinear with the power law (for complex characters, where the
    ordinates do not come in +- pairs, keeping them made the least-squares fit meaningless)."""
    nt, _ = residue_terms(label)
    top = sorted(nt, key=lambda t: -abs(t[1]))[:2 * k]
    pairs = sorted(((abs(x[1] * y[1]), abs(x[0].imag - y[0].imag)) for i, x in enumerate(top) for y in top[i + 1:]),
                   reverse=True)
    out = []
    for _, f in pairs:
        if f >= fmin and all(abs(f - g) >= fmin for g in out):
            out.append(round(f, 9))
    return sorted(out)


# ------------------------------------------------------------------ tower
def holo(chi, N: int = 3000, J: int = 8, dps: int = 140) -> C.Holo:
    """`combined.Holo` with its tail sums T_(2j+1)(N) = 1/L(2j+1) - sum_(n<=N) mu chi(n) n^-(2j+1) recomputed at dps digits.
    T_(2j+1) ~ N^(-2j) and enters multiplied by |w|^-j: at 40 digits the j = 8 term loses all accuracy once |w| N^2 < 1e5,
    which happens near r = -1 on circles with K >= 2^19."""
    from .criteria import mobius_array
    H = C.Holo(chi, N, J)
    mu = mobius_array(N)
    Lf = hlr.L_of(chi)
    with mp.workdps(dps):
        vals = None if chi is None else hlr.exact_values(chi)
        cv = [mp.mpf(int(mu[k])) * (1 if vals is None else vals[k % chi.q]) for k in range(N + 1)]
        T = []
        for j in range(J + 1):
            m = 2 * j + 1
            Linv = (mp.mpf(0) if chi is None else 1 / Lf(1)) if m == 1 else 1 / Lf(m)
            T.append(complex(Linv - mp.fsum(cv[k] * mp.mpf(k) ** (-m) for k in range(1, N + 1) if mu[k])))
    H.T = T
    return H


def laplace_circle(label: str, K_fft: int, N: int = 3000) -> np.ndarray:
    """F(p) = Laplace(M_chi)(p) at p = (1+r)/(1-r), r on `majorana_reg.circle(K_fft)`; cached in CACHE."""
    path = CACHE / f"F2_{label}_K{K_fft}_N{N}.npy"
    if path.exists():
        return np.load(path)
    chi = character(label)
    _, r = R.circle(K_fft)
    H = holo(chi, N)
    keep = H.cn != 0
    H.cn, H.n2 = H.cn[keep], H.n2[keep]
    if chi is None or chi.is_real:                 # F(conj p) = conj F(p)
        h = K_fft // 2 + 1
        half = R.laplace_M(H, (1 + r[:h]) / (1 - r[:h]))
        F = np.empty(K_fft, dtype=complex)
        F[:h] = half
        F[h:] = np.conj(half[1:K_fft - h + 1][::-1])
    else:
        F = R.laplace_M(H, (1 + r) / (1 - r))
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.stem}.{os.getpid()}.npy")
    np.save(tmp, F)
    os.replace(tmp, path)
    return F


def tower(label: str, alpha: float, nmax: int, K_fft: int, N: int = 3000) -> np.ndarray:
    """c_m(alpha), m < nmax (`majorana_counterterm.tower_coeffs_f` with cached Laplace values)."""
    rho, r = R.circle(K_fft)
    F = laplace_circle(label, K_fft, N)
    p = (1 + r) / (1 - r)
    G = (1 - r) ** (-2 * alpha) * (F - complex(hlr.inv_L1(character(label))) / (p + 1))
    return R.coeffs_from_values(G, rho, nmax, alpha)


def unconditional_part(label: str, alpha: float, nmax: int, m0: int = 16) -> np.ndarray:
    _, tr = residue_terms(label)
    return S.unconditional_part(tr, small_x_coeffs(label), alpha, nmax, m0)


def cleaned(label: str, alpha: float, c: np.ndarray, m0: int = 16) -> np.ndarray:
    """c minus trivial-zero and small-x parts, zero below m0: the nontrivial-zero part of the tower."""
    out = c - unconditional_part(label, alpha, len(c), m0)
    out[:m0] = 0
    return out


# ------------------------------------------------------------------ one grid cell
def git_sha() -> str:
    try:
        return subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"], text=True).strip()
    except Exception:
        return "unknown"


def alpha_primes(alpha: float, k: int = 5) -> list:
    """k exponents alpha' equally spaced inside (3/4, alpha)."""
    return [round(0.75 + (alpha - 0.75) * j / (k + 1), 6) for j in range(1, k + 1)]


def log_grid(lo: float, hi: float, per_octave: int = 18) -> list:
    k = int(round((hi - lo) * per_octave)) + 1
    return sorted({int(round(2 ** t)) for t in np.linspace(lo, hi, k)})


def theta_ls(c2: np.ndarray, alpha: float, lo: float, hi: float) -> float:
    """Theta_hat as the least-squares slope of log W_n (Gaussian window) over 2^lo <= n <= 2^hi."""
    ns = log_grid(lo, hi, 6)
    return 2 * alpha - 1 - S.gamma_fit(S.smoothed(c2, ns), ns)[0]


def run_cell(label: str, alpha: float, nmax: int = 2 ** 18, K_fft: int = 2 ** 21, N: int = 3000, T: float = 60.0,
             Mbig: int = 2 ** 21) -> dict:
    """All decay measurements for one (character, alpha)."""
    t0 = time.time()
    L2 = int(math.log2(nmax))
    c = tower(label, alpha, nmax, K_fft, N)
    nt, _ = residue_terms(label, T)
    m = np.arange(16, nmax)
    cc = cleaned(label, alpha, c)
    zero_part = np.zeros(nmax, complex)
    zero_part[16:] = S.pred_alt(nt, alpha, m)
    res = np.abs(cc - zero_part)
    residual = {str(n): float(res[n:2 * n].max() / np.abs(zero_part[n:2 * n]).max()) for n in (2 ** k for k in range(8, L2))}
    # tails: measured tower up to nmax, singular expansion beyond
    beyond_full = S.alt_tail_beyond(full_alt_terms(label, T), alpha, nmax, Mbig)
    beyond_zero = S.alt_tail_beyond(nt, alpha, nmax, Mbig)
    all_n = np.arange(1, nmax)
    T_raw = S.tails(c, all_n, beyond_full)
    T_cl = S.tails(cc, all_n, beyond_zero)
    fr = ripple_freqs(label)
    gp = 2 * alpha - 1.5
    A0 = S.diag_amplitude(nt, alpha)
    fits = {}
    for name, Tn, lo in (("raw", T_raw, 10), ("clean", T_cl, 10)):
        ns = log_grid(lo, L2 - 1)
        y = Tn[np.array(ns) - 1]
        g0, r0 = S.gamma_fit(y, ns)
        g1, r1 = S.gamma_fit(y, ns, fr)
        fits[name] = dict(plain=g0, plain_rms=r0, ripple=g1, ripple_rms=r1, n_range=[ns[0], ns[-1]])
    nexp = log_grid(10, 19)
    Te = S.alt_tails(nt, alpha, nexp, Mbig)
    g0, r0 = S.gamma_fit(Te, nexp)
    g1, r1 = S.gamma_fit(Te, nexp, fr)
    fits["expansion"] = dict(plain=g0, plain_rms=r0, ripple=g1, ripple_rms=r1, n_range=[nexp[0], nexp[-1]])
    # convergence of the fit in n: ripple fits of the expansion tail on [2^10, 2^k], k = 13..19
    fits["expansion_by_range"] = {str(k): S.gamma_fit(Te[:len(log_grid(10, k))], log_grid(10, k), fr)[0] for k in range(13, 20)}
    nA = np.array(log_grid(10, L2 - 1))
    amp = T_cl[nA - 1] * nA ** gp / A0
    c2c, c2r = np.abs(cc) ** 2, np.abs(c) ** 2
    # empirical constants: sup over 1 <= n <= 2^19 of T_n n^(2 alpha - 2 alpha'), raw and cleaned
    C_emp, C_clean = {}, {}
    ne = np.array([n for n in nexp if n >= nmax])
    Tfull = S.alt_tails(full_alt_terms(label, T), alpha, list(ne), Mbig) if len(ne) else np.array([])
    for ap in alpha_primes(alpha):
        e = 2 * alpha - 2 * ap
        v = np.concatenate([T_raw * all_n ** e, Tfull * ne ** e])
        i = int(np.argmax(v))
        C_emp[str(ap)] = [float(v[i]), int(np.concatenate([all_n, ne])[i])]
        w = T_cl[15:] * all_n[15:] ** e
        C_clean[str(ap)] = [float(w.max()), int(all_n[15:][int(np.argmax(w))])]
    chi = character(label)
    return {
        "label": label, "alpha": alpha, "nmax": nmax, "K_fft": K_fft, "N_moebius": N, "T_zeros": T,
        "method": "FFT tower + singular expansion beyond nmax",
        "gamma_fit": fits["clean"]["ripple"], "gamma_pred": gp,
        "theta_hat": theta_ls(c2c, alpha, 7, L2 - 5), "A0_ratio": float(np.exp(np.mean(np.log(amp)))),
        "C_emp": C_emp, "runtime_s": round(time.time() - t0, 2), "git_sha": git_sha(),
        "real": chi is None or chi.is_real, "parity": 0 if chi is None else chi.parity,
        "gamma1": min(zeros(label)[0][0], zeros(label)[1][0]), "fits": fits, "A0": A0,
        "A0_ratio_range": [float(amp.min()), float(amp.max())], "theta_hat_raw": theta_ls(c2r, alpha, 7, L2 - 5),
        "C_emp_clean": C_clean, "expansion_residual": residual, "T_0": float(c2r.sum() + beyond_full),
        "T_n_raw": {str(2 ** k): float(T_raw[2 ** k - 1]) for k in range(0, L2)},
        "T_n_clean": {str(2 ** k): float(T_cl[2 ** k - 1]) for k in range(4, L2)},
        "T_n_expansion": {str(2 ** k): float(S.alt_tails(nt, alpha, [2 ** k], Mbig)[0]) for k in (10, 14, 18, 19)},
    }


def write(rec: dict, wave: str, name: str | None = None) -> Path:
    """Write one record to results/s34/<wave>/<label>_a<alpha>.json (or <name>.json); every SCHEMA key must be present."""
    missing = [k for k in SCHEMA if k not in rec]
    if missing:
        raise ValueError(f"record lacks {missing}")
    d = OUT / wave
    d.mkdir(parents=True, exist_ok=True)
    p = d / f"{name or '%s_a%.2f' % (rec['label'], rec['alpha'])}.json"
    p.write_text(json.dumps(rec, indent=1, default=_plain) + "\n")
    return p


def _plain(v):
    """JSON fallback for numpy scalars/arrays and complex numbers."""
    if isinstance(v, np.ndarray):
        return v.tolist()
    if isinstance(v, np.generic):
        return v.item()
    if isinstance(v, complex):
        return [v.real, v.imag]
    raise TypeError(type(v))


# ------------------------------------------------------------------ cache and regression
def build_zero_cache(label: str, T: float = 1000.0) -> dict:
    """Zeros up to T with the Riemann-von Mangoldt main term as a completeness check."""
    d = _compute_zeros(label, T)
    q = 1 if label == "zeta" else character(label).q
    main = T / (2 * math.pi) * math.log(q * T / (2 * math.pi * math.e)) + (7 / 8 if label == "zeta" else 0)
    rec = {"label": label, "T": T, "count_pos": len(d["pos"]), "count_neg": len(d["neg"]), "main_term": main, **d}
    (OUT / "cache").mkdir(parents=True, exist_ok=True)
    (OUT / "cache" / f"zeros_{label}.json").write_text(json.dumps(rec) + "\n")
    return rec


def regression(nmax: int = 8192, K_fft: int = 2 ** 16) -> dict:
    """Max relative deviation from `s33_tower` at its own report parameters: tower, tails and alternating expansion."""
    out = {}
    for lab in ("chi4", "chi3_1", "chi5_2", "zeta"):
        for a in (0.8, 1.0):
            c0, c1 = S.tower(lab, a, nmax, K_fft), tower(lab, a, nmax, K_fft)
            t0 = S.tails(c0, [64, 1024, 4096], S.alt_tail_beyond(S.full_alt_terms(lab), a, nmax))
            t1 = S.tails(c1, [64, 1024, 4096], S.alt_tail_beyond(full_alt_terms(lab), a, nmax))
            out[f"{lab}_a{a}"] = {"tower": float(np.max(np.abs(c1 - c0)) / np.max(np.abs(c0))),
                                  "tails": float(np.max(np.abs(t1 / t0 - 1))), "T_64_1024_4096": [float(x) for x in t1]}
    return out


if __name__ == "__main__":
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "zeros":
        for lab in args or LABELS:
            r = build_zero_cache(lab)
            print(lab, r["count_pos"], r["count_neg"], round(r["main_term"], 2), flush=True)
    elif cmd == "cache":
        for lab in args or LABELS:
            t = time.time()
            laplace_circle(lab, 2 ** 21)
            print(lab, round(time.time() - t, 1), flush=True)
    elif cmd == "cell":
        print(write(run_cell(args[0], float(args[1])), args[2] if len(args) > 2 else "wave1"))
    elif cmd == "regress":
        r = regression()
        (OUT / "wave0").mkdir(parents=True, exist_ok=True)
        (OUT / "wave0" / "regression.json").write_text(json.dumps(r, indent=1) + "\n")
        print(json.dumps(r, indent=1))
