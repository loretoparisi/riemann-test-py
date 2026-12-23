"""S3.4 wave 4, edges of the alpha range (numerical evidence, not proof).

Two edges of (3/4, 1]:

  * alpha -> 3/4: the GRH tail rate gamma = 2alpha - 3/2 tends to 0, so T_n ~ A_0 n^-gamma decays very slowly and the
    diagonal amplitude A_0 = 2^(3/2-2alpha) sum|d|^2/gamma blows up like 1/gamma. The off-diagonal (ripple) part of the
    far tail is sum_(i != j) W_ij n^-E_ij/E_ij with E_ij = gamma + i(gamma_j - gamma_i)/2 (`s33_tower.alt_far`), so its
    size relative to the diagonal is about gamma/|E_ij| ~ 2gamma/|gamma_i - gamma_j|: the ripple shrinks with gamma.
    `ripple_scale` measures it, `ext_tails` extends the singular expansion to n = 2^40 (explicit sum to Mbig, then the
    leading-term integral `alt_far`, which is analytic and cheap), and `fit_convergence` fits gamma on [2^10, 2^k].
  * alpha = 1: the tower at maximal nmax (2^20, K = 2^23) and Parseval sum_m |c_m(1)|^2 = C(1) (Mellin-side counterterm
    `majorana_counterterm.counterterm`, unconditional), `endpoint`.

Run (heavy, through the slot wrapper): python -m riemann_lab.s34_edges near LABEL ALPHA | cache LABEL K | endpoint LABEL NMAX K [MBIG]
"""
from __future__ import annotations

import math
import sys
import time

import numpy as np

from . import majorana_counterterm as MC, s33_tower as S, s34_decay as D

WAVE = "wave4"


# ------------------------------------------------------------------ alpha -> 3/4
def far_tails(terms, alpha: float, ns) -> np.ndarray:
    """T_n of the alternating zero part from the leading-term integral alone (`alt_far` at Mbig = n); relative error
    O(1/n) against the explicit sum, so usable for n >= 2^20 up to any n."""
    return np.array([S.alt_far(terms, alpha, int(n)) for n in ns])


def offdiag_split(terms, alpha: float, n: float) -> tuple[float, float]:
    """(diagonal, off-diagonal) parts of the integral in `alt_far` at n; the diagonal part is A_0 n^-(2alpha-3/2) exactly
    for on-line terms (Re s = 1/4)."""
    s = np.array([t[0] for t in terms])
    d = np.array([t[1] for t in terms])
    E = s[:, None] + np.conj(s)[None, :] + 2 * alpha - 2
    W = d[:, None] * np.conj(d)[None, :] * 2.0 ** (-s[:, None] - np.conj(s)[None, :])
    M = 2 ** (2 - 2 * alpha) * W * np.exp(-E * math.log(n)) / E
    diag = float(np.trace(M).real)
    return diag, float(M.sum().real) - diag


def ripple_scale(terms, alpha: float, top: int = 4) -> dict:
    """Relative size of the off-diagonal ripple of the far tail: bound sum_(i != j)|W_ij/E_ij| / sum_i W_ii/E_ii, the
    biggest pairs, and the scale estimate gamma/|E_ij| for each."""
    s = np.array([t[0] for t in terms])
    d = np.array([t[1] for t in terms])
    gp = 2 * alpha - 1.5
    E = s[:, None] + np.conj(s)[None, :] + 2 * alpha - 2
    W = np.abs(d[:, None] * np.conj(d)[None, :] * 2.0 ** (-s[:, None] - np.conj(s)[None, :]))
    A = W / np.abs(E)
    diag = float(np.trace(A))
    off = A.copy()
    np.fill_diagonal(off, 0)
    bound = float(off.sum()) / diag
    iu = np.triu_indices(len(s), 1)
    order = np.argsort(-off[iu])[:top]
    pairs = []
    for k in order:
        i, j = iu[0][k], iu[1][k]
        gi, gj = -2 * s[i].imag, -2 * s[j].imag
        pairs.append(dict(gamma_i=float(gi), gamma_j=float(gj), rel=2 * float(off[i, j]) / diag,
                          gp_over_absE=float(gp / abs(E[i, j])), freq=abs(gi - gj) / 2))
    return dict(bound=bound, bound_over_gp=bound / gp, top_pairs=pairs)


def ext_tails(terms, alpha: float, Mbig: int = 2 ** 23, k_explicit: int = 22, k_far: int = 40) -> tuple:
    """Expansion tails on a log grid: explicit sum to Mbig (+ `alt_far`) for 2^10 <= n <= 2^k_explicit, then
    `far_tails` up to 2^k_far. Returns (ns, T, check) with check = far/explicit - 1 at a few n."""
    n1 = D.log_grid(10, k_explicit)
    T1 = S.alt_tails(terms, alpha, n1, Mbig)
    n2 = [n for n in D.log_grid(k_explicit, k_far) if n > n1[-1]]
    T2 = far_tails(terms, alpha, n2)
    chk = {}
    for k in range(k_explicit - 6, k_explicit + 1, 2):
        i = n1.index(2 ** k)
        chk[str(2 ** k)] = float(far_tails(terms, alpha, [2 ** k])[0] / T1[i] - 1)
    return np.array(n1 + n2), np.concatenate([T1, T2]), chk


def fit_convergence(ns, Tn, gp: float, freqs, ks, lo: int = 10) -> dict:
    """gamma fits (plain and with ripple terms) on [2^lo, 2^k] for each k, with relative errors against gp."""
    ns = np.asarray(ns)
    out = {}
    for k in ks:
        sel = (ns >= 2 ** lo) & (ns <= 2 ** k)
        g0, r0 = S.gamma_fit(Tn[sel], ns[sel])
        g1, r1 = S.gamma_fit(Tn[sel], ns[sel], freqs)
        out[str(k)] = dict(plain=g0, ripple=g1, plain_relerr=g0 / gp - 1, ripple_relerr=g1 / gp - 1, plain_rms=r0, ripple_rms=r1)
    return out


def local_slopes(ns, Tn, ks) -> dict:
    """-dlog T/dlog n between 2^k and 2^(k+1) (carries the ripple)."""
    ns = list(ns)
    return {str(k): float(-math.log(Tn[ns.index(2 ** (k + 1))] / Tn[ns.index(2 ** k)]) / math.log(2)) for k in ks}


def near_cell(label: str, alpha: float, nmax: int = 2 ** 18, K_fft: int = 2 ** 21, Mbig_ext: int = 2 ** 23) -> dict:
    """`s34_decay.run_cell` plus the alpha -> 3/4 diagnostics under key "edge"."""
    t0 = time.time()
    rec = D.run_cell(label, alpha, nmax, K_fft)
    nt, _ = D.residue_terms(label)
    gp = 2 * alpha - 1.5
    A0 = S.diag_amplitude(nt, alpha)
    fr = D.ripple_freqs(label)
    ns, Tn, chk = ext_tails(nt, alpha, Mbig_ext, int(math.log2(Mbig_ext)) - 1)
    amp = Tn * ns.astype(float) ** gp / A0
    split = {str(2 ** k): offdiag_split(nt, alpha, 2.0 ** k) for k in (10, 14, 18, 22, 30, 40)}
    split = {k: dict(diag_over_A0n=v[0] / (A0 * float(k) ** -gp), off_over_diag=v[1] / v[0]) for k, v in split.items()}
    scales = {f"{a:.2f}": ripple_scale(nt, a) for a in sorted({alpha, 0.76, 0.77, 0.78, 0.80, 0.85, 0.90, 1.00})}
    ks = list(range(12, 41, 2))
    conv = fit_convergence(ns, Tn, gp, fr, ks)
    rec["edge"] = dict(
        A0=A0, A0_times_gp=A0 * gp, sum_d2=float(sum(abs(d) ** 2 for _, d in nt)),
        far_vs_explicit=chk, ext_grid=[int(ns[0]), int(ns[-1])], Mbig_ext=Mbig_ext,
        A0_ratio_ext={str(2 ** k): float(amp[list(ns).index(2 ** k)]) for k in range(10, 41, 2)},
        A0_ratio_ext_range={"2^10..2^19": [float(amp[ns <= 2 ** 19].min()), float(amp[ns <= 2 ** 19].max())],
                            "2^30..2^40": [float(amp[ns >= 2 ** 30].min()), float(amp[ns >= 2 ** 30].max())]},
        offdiag_split=split, ripple_scale=scales, fit_by_range=conv,
        local_slope=local_slopes(ns, Tn, range(10, 40, 3)), ripple_freqs=fr,
        T_ext={str(2 ** k): float(Tn[list(ns).index(2 ** k)]) for k in range(10, 41, 5)},
        runtime_edge_s=round(time.time() - t0 - rec["runtime_s"], 2))
    rec["runtime_s"] = round(time.time() - t0, 2)
    rec["method"] += "; edge: expansion to 2^22 explicit (Mbig 2^23) and alt_far integral to 2^40"
    return rec


# ------------------------------------------------------------------ alpha = 1
def parseval(label: str, c: np.ndarray, beyond: float, dps=(20, 30)) -> dict:
    """sum_m |c_m(1)|^2 (tower + expansion beyond nmax) against the unconditional counterterm C(1)."""
    chi = D.character(label)
    T0 = float(np.sum(np.abs(c) ** 2) + beyond)
    out = dict(T_0=T0, beyond=beyond, nmax=len(c))
    for p in dps:
        t = time.time()
        Cv = MC.counterterm(chi, 1.0, dps=p, y_max=40.0 if p <= 20 else 50.0, step=1.0 if p <= 20 else 0.5)
        out[f"C1_dps{p}"] = Cv
        out[f"rel_diff_dps{p}"] = T0 / Cv - 1
        out[f"C1_dps{p}_s"] = round(time.time() - t, 1)
    out["C1_quad_spread"] = out[f"C1_dps{dps[-1]}"] / out[f"C1_dps{dps[0]}"] - 1
    return out


def endpoint(label: str, nmax: int, K_fft: int, Mbig: int, base_nmax: int = 2 ** 18, base_K: int = 2 ** 21) -> dict:
    """`run_cell` at alpha = 1 and maximal nmax, comparison with the base nmax 2^18 / K 2^21 tower, Parseval."""
    t0 = time.time()
    rec = D.run_cell(label, 1.0, nmax, K_fft, Mbig=Mbig)
    c = D.tower(label, 1.0, nmax, K_fft)
    full = D.full_alt_terms(label)
    beyond = S.alt_tail_beyond(full, 1.0, nmax, Mbig)
    cb = D.tower(label, 1.0, base_nmax, base_K)
    beyond_b = S.alt_tail_beyond(full, 1.0, base_nmax, Mbig)
    scale = np.abs(c[:base_nmax])
    dc = np.abs(c[:base_nmax] - cb)
    blocks = {str(2 ** k): float(dc[2 ** k:2 ** (k + 1)].max() / scale[2 ** k:2 ** (k + 1)].max()) for k in range(8, int(math.log2(base_nmax)))}
    ns = [2 ** k for k in range(4, int(math.log2(base_nmax)))]
    Tb = S.tails(cb, ns, beyond_b)
    Tm = S.tails(c, ns, beyond)
    rec["compare_base"] = dict(
        base_nmax=base_nmax, base_K=base_K, max_rel_dc_by_octave=blocks,
        tail_rel_diff={str(n): float(a / b - 1) for n, a, b in zip(ns, Tm, Tb)},
        beyond_base=beyond_b, beyond_max=beyond,
        tower_part_beyond_base=float(np.sum(np.abs(c[base_nmax:]) ** 2)),
        expansion_estimate_same_range=beyond_b - beyond)
    rec["parseval"] = parseval(label, c, beyond)
    rec["parseval_base"] = dict(T_0=float(np.sum(np.abs(cb) ** 2) + beyond_b),
                                rel_diff_dps30=float((np.sum(np.abs(cb) ** 2) + beyond_b) / rec["parseval"]["C1_dps30"] - 1))
    rec["runtime_s"] = round(time.time() - t0, 2)
    rec["method"] += f"; endpoint alpha = 1 at nmax {nmax}, K {K_fft}, Mbig {Mbig}; Parseval vs counterterm C(1)"
    return rec


if __name__ == "__main__":
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == "near":
        print(D.write(near_cell(a[0], float(a[1])), WAVE))
    elif cmd == "cache":
        t = time.time()
        D.laplace_circle(a[0], int(a[1]))
        print("cache", a[0], a[1], round(time.time() - t, 1))
    elif cmd == "endpoint":
        nmax, K = int(a[1]), int(a[2])
        Mbig = int(a[3]) if len(a) > 3 else 2 * nmax
        rec = endpoint(a[0], nmax, K, Mbig)
        print(D.write(rec, WAVE, f"{a[0]}_a1.00_n2^{int(math.log2(nmax))}"))
