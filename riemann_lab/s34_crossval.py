"""S3.4 Wave 2: an independent second method for the tower coefficients c_m(alpha) (numerical evidence, not proof).

The exact formula of `towerCoeff_eq_alt` (lean/RiemannLab/TowerCoeff.lean):

    c_m = (levelNorm(alpha, m) * m! / Gamma(m + 2 alpha) / 2)
          * ( sum_(k=1..m) dd(2 alpha - 1, m, k) (-1)^k Gt(k) + (-1)^m Gt(m + 1) ),

    levelNorm(alpha, m) = sqrt(2^(2 alpha) Gamma(m + 2 alpha) / m!)            (MajoranaBasis.lean)
    bb(a, i) = Gamma(a + i) / (Gamma(a) i!),  dd(a, m, k) = bb(a, m - k) - bb(a, m - k + 1)   (TowerExact.lean)
    Gt(k) = sum_n coef(n) (q(b_n)^k - 1) - C (q(1)^k - 1),  q(beta) = (1 - beta)/(1 + beta)   (TowerG.lean)
    b_n = 1/n^2, coef(n) = mu(n) chi(n) / n  (CombinedNorm.lean),  C = 1/L(1, chi)  (GRHFromNorm.lean).

Zeta: Lean's statement is for any `DirichletCharacter`, the trivial one included, but there `Cχ = 1/LFunction 1 1` is
Mathlib's junk value of zeta at 1. Both sides of the identity are linear in Cχ (towerCoeff through fM = Mt - Cχ g, Gt
through its last term), and the derivation only uses absolute convergence of sum_n coef(n) (q_n^k - 1) (|.| <= 2k/n^3)
and of the integrals, never the value of Cχ. So the identity also holds with C = 0, f = Mt = sum mu(n)/n e^(-x/n^2)
(because sum mu(n)/n = 0): this is what `s34_decay` uses for zeta (`hlr.inv_L1(None) = 0`).

Evaluation of Gt(k), k = 1..M, all k at once (Gt does not depend on alpha), with q(1) = 0, q_1 = 0:

    Gt(k) = sum_(2<=n<=N0) coef(n) q_n^k  +  [C - sum_(n<=N0) coef(n)]  +  tail_k,
    tail_k = sum_(n>N0) coef(n) (q_n^k - 1) = sum_(i>=1) (-2k)^i / i! sum_(j>=i, j=i mod 2) P_ij T_(2j+1)(N0),

where q_n^k = exp(-2k artanh(1/n^2)), P_ij = [u^j] artanh(u)^i, and T_s(N0) = 1/L(s) - sum_(n<=N0) mu chi(n) n^-s
(for s = 1: C - partial sum) is evaluated at dps_tail = dps + 2 J log10(N0) + 20 digits (the trick of `s34_decay.holo`).
The explicit part is exact fixed-point integer arithmetic at P = 3.33 dps + 40 bits (q_n^k by repeated multiplication,
grouped by residue class of n mod q, so a complex character costs q real sums); the tail polynomial in k is evaluated
by fixed-point Horner. The dd-sum is done in the same fixed point, then multiplied by the mpmath prefactor.
Truncation: |neglected| <~ (2k)^(J+1)/(J+1)! N0^(-2J-2), below 10^-dps for the defaults at k <= 2^15.

Run:  python -m riemann_lab.s34_crossval job LABEL ALPHA[,ALPHA..] [M] [dps]
      python -m riemann_lab.s34_crossval sens_T LABEL ALPHA | sens_NK LABEL ALPHA
"""
from __future__ import annotations

import json
import math
import sys
import time

import mpmath as mp
import numpy as np

from . import hlr, s33_tower as S, s34_decay as D
from .criteria import mobius_array

SAMPLE_M = (1, 2, 3, 5, 10, 30, 100, 300, 1000, 3000, 8192, 16384, 32768)


# ------------------------------------------------------------------ Gt table
def _artanh_powers(J: int) -> list:
    """P[i][j] = [u^j] artanh(u)^i for 1 <= i <= j <= J (exact rationals as mpf at the working precision)."""
    at = [mp.mpf(0)] * (J + 1)
    for j in range(1, J + 1, 2):
        at[j] = mp.mpf(1) / j
    P = [[mp.mpf(0)] * (J + 1) for _ in range(J + 1)]
    P[1] = at[:]
    for i in range(2, J + 1):
        for j in range(i, J + 1):
            P[i][j] = mp.fsum(P[i - 1][l] * at[j - l] for l in range(i - 1, j) if at[j - l])
    return P


def tail_sums(label: str, N0: int, J: int, dps_tail: int) -> list:
    """T_(2j+1)(N0), j = 0..J, at dps_tail digits (j = 0: C - sum_(n<=N0) coef(n), C = 1/L(1) or 0 for zeta)."""
    chi = D.character(label)
    mu = mobius_array(N0)
    Lf = hlr.L_of(chi)
    with mp.workdps(dps_tail):
        vals = None if chi is None else hlr.exact_values(chi)
        cv = {k: mp.mpf(int(mu[k])) * (1 if vals is None else vals[k % chi.q]) for k in range(1, N0 + 1) if mu[k]}
        cv = {k: v for k, v in cv.items() if v != 0}
        out = []
        for j in range(J + 1):
            s = 2 * j + 1
            Linv = (mp.mpf(0) if chi is None else 1 / Lf(1)) if s == 1 else 1 / Lf(s)
            out.append(Linv - mp.fsum(v * mp.mpf(k) ** (-s) for k, v in cv.items()))
        return out


def _fix(x, P: int) -> int:
    return int(mp.nint(x * mp.mpf(2) ** P))


def gt_table(label: str, M: int, dps: int = 60, N0: int = 1000, J: int = 40):
    """Gt(k), k = 0..M+1, as two object arrays (real, imag) of integers at scale 2^P; returns (re, im, P, info).
    Gt(0) = 0 by definition."""
    chi = D.character(label)
    P = int(3.33 * dps) + 40
    dps_tail = dps + int(2 * J * math.log10(N0)) + 20
    t0 = time.time()
    T = tail_sums(label, N0, J, dps_tail)
    q = 1 if chi is None else chi.q
    with mp.workdps(dps_tail):
        vals = [mp.mpc(1)] if chi is None else hlr.exact_values(chi)
        Pij = _artanh_powers(J)
        # tail_k = sum_i B_i k^i,  B_i = (-2)^i / i! sum_j P_ij T_(2j+1); stored as round(B_i 2^(P + 16 i))
        B = [mp.mpc(0)] + [(-2) ** i / mp.factorial(i) * mp.fsum(Pij[i][j] * T[j] for j in range(i, J + 1, 2))
                           for i in range(1, J + 1)]
        Bre = [_fix(mp.re(b) * mp.mpf(2) ** (16 * i), P) for i, b in enumerate(B)]
        Bim = [_fix(mp.im(b) * mp.mpf(2) ** (16 * i), P) for i, b in enumerate(B)]
        c0re, c0im = _fix(mp.re(T[0]), P), _fix(mp.im(T[0]), P)
        chre = [_fix(mp.re(v), P) for v in vals]
        chim = [_fix(mp.im(v), P) for v in vals]
        mu = mobius_array(N0)
        ns = [n for n in range(2, N0 + 1) if mu[n] and (chi is None or vals[n % q] != 0)]
        ns.sort(key=lambda n: (n % q, n))
        res = [n % q for n in ns]
        starts = [i for i in range(len(ns)) if i == 0 or res[i] != res[i - 1]]
        rcls = [res[i] for i in starts]
        X = np.array([int(mu[n]) * _fix(mp.mpf(1) / n, P) for n in ns], dtype=object)
        Q = np.array([_fix(mp.mpf(n * n - 1) / (n * n + 1), P) for n in ns], dtype=object)
    k = np.arange(M + 2, dtype=object)
    # tail polynomial, Horner in y = k / 2^16
    tre, tim = np.full(M + 2, Bre[J], dtype=object), np.full(M + 2, Bim[J], dtype=object)
    for i in range(J - 1, -1, -1):
        tre = ((tre * k) >> 16) + Bre[i]
        tim = ((tim * k) >> 16) + Bim[i]
    Sr = np.zeros((M + 2, len(rcls)), dtype=object)
    for kk in range(1, M + 2):
        X = (X * Q) >> P
        Sr[kk] = np.add.reduceat(X, starts)
    cre = np.array([chre[r] for r in rcls], dtype=object)
    cim = np.array([chim[r] for r in rcls], dtype=object)
    gre = ((Sr @ cre) >> P) + tre + c0re
    gim = ((Sr @ cim) >> P) + tim + c0im
    gre[0] = gim[0] = 0
    info = {"P_bits": P, "dps": dps, "N0": N0, "J": J, "dps_tail": dps_tail, "gt_seconds": round(time.time() - t0, 2),
            "trunc_bound_log10": float((J + 1) * math.log10(2 * (M + 1)) - float(mp.log10(mp.factorial(J + 1)))
                                       - (2 * J + 2) * math.log10(N0))}
    return gre, gim, P, info


# ------------------------------------------------------------------ c_m from the dd-sum
def bb_fixed(a: float, M: int, P: int, dps: int) -> np.ndarray:
    """round(bb(a, i) 2^P), i = 0..M+1, by bb(a, i+1) = bb(a, i) (a + i)/(i + 1) in mpmath."""
    with mp.workdps(dps + 20):
        a = mp.mpf(a)
        out, v = [], mp.mpf(1)
        for i in range(M + 2):
            out.append(_fix(v, P))
            v = v * (a + i) / (i + 1)
    return np.array(out, dtype=object)


def exact_coeffs(gt, alpha: float, ms, dps: int = 60) -> dict:
    """c_m(alpha) for m in ms from `towerCoeff_eq_alt`; also log10 of the cancellation sum|terms| / |sum|."""
    gre, gim, P, _ = gt
    M = max(ms)
    bb = bb_fixed(2 * alpha - 1, M, P, dps)
    out = {}
    with mp.workdps(dps):
        a = mp.mpf(alpha)
        for m in ms:
            kk = np.arange(1, m + 1)
            dd = bb[m - kk] - bb[m - kk + 1]                       # dd(2 alpha - 1, m, k), k = 1..m
            sg = np.where(kk % 2 == 0, 1, -1).astype(object)
            w = dd * sg
            sm = 1 if m % 2 == 0 else -1
            sre = int(w @ gre[1:m + 1]) + sm * int(gre[m + 1]) * (1 << P)
            sim = int(w @ gim[1:m + 1]) + sm * int(gim[m + 1]) * (1 << P)
            pref = mp.sqrt(mp.mpf(2) ** (2 * a) * mp.exp(mp.loggamma(m + 1) - mp.loggamma(m + 2 * a))) / 2
            scale = mp.mpf(2) ** (-2 * P)
            c = pref * mp.mpc(sre, sim) * scale
            absum = (int(np.abs(w) @ (np.abs(gre[1:m + 1]) + np.abs(gim[1:m + 1]))) + (abs(int(gre[m + 1])) +
                     abs(int(gim[m + 1]))) * (1 << P))
            canc = float(mp.log10(mp.mpf(absum) / max(abs(mp.mpc(sre, sim)), mp.mpf(1))))
            out[m] = (c, canc)
    return out


# ------------------------------------------------------------------ one cross-validation job
def sample_ms(M: int) -> list:
    return [m for m in SAMPLE_M if m <= M]


def run_job(label: str, alpha: float, M: int = 32768, dps: int = 60, K_fft: int = 2 ** 21, N: int = 3000,
            gt=None, gt2=None) -> dict:
    """Exact c_m at dps and 2 dps versus the FFT route `s34_decay.tower(label, alpha, M+1, K_fft, N)`."""
    t0 = time.time()
    ms = sample_ms(M)
    gt = gt or gt_table(label, M, dps)
    gt2 = gt2 or gt_table(label, M, 2 * dps, N0=1500, J=48)
    e1, e2 = exact_coeffs(gt, alpha, ms, dps), exact_coeffs(gt2, alpha, ms, 2 * dps)
    c_fft = D.tower(label, alpha, M + 1, K_fft, N)
    rows, rel, prec, loc = [], [], [], []
    for m in ms:
        ce, ce2 = e1[m][0], e2[m][0]
        dprec = float(abs(ce - ce2) / abs(ce2))
        cf = complex(c_fft[m])
        r = abs(complex(ce2) - cf) / abs(complex(ce2))
        scale = float(np.abs(c_fft[max(1, m // 2):min(2 * m + 1, M + 1)]).max())
        rel.append(r)
        loc.append(abs(complex(ce2) - cf) / scale)
        prec.append(dprec)
        rows.append({"m": m, "exact_re": mp.nstr(mp.re(ce2), 25), "exact_im": mp.nstr(mp.im(ce2), 25),
                     "fft_re": cf.real, "fft_im": cf.imag, "rel_err": r, "local_scale": scale, "err_vs_local_scale": loc[-1],
                     "dps_doubling_rel_change": dprec,
                     "cancellation_log10": e1[m][1]})
    info = gt[3]
    worst = max(range(len(ms)), key=lambda i: rel[i])
    chi = D.character(label)
    return {
        "label": label, "alpha": alpha, "nmax": M + 1, "K_fft": K_fft, "N_moebius": N, "T_zeros": None,
        "method": f"exact towerCoeff_eq_alt, fixed point {info['P_bits']} bits (mpmath dps={dps}) checked at dps={2 * dps} with N0=1500, J=48",
        "gamma_fit": None, "gamma_pred": 2 * alpha - 1.5, "theta_hat": None, "A0_ratio": None, "C_emp": None,
        "runtime_s": round(time.time() - t0, 2), "git_sha": D.git_sha(),
        "real": chi is None or chi.is_real, "zeta_C": "C = 0 (see module doc)" if chi is None else "C = 1/L(1, chi)",
        "sampled_m": ms, "rows": rows, "max_rel_err": max(rel), "argmax_m": ms[worst],
        "max_err_vs_local_scale": max(loc), "done_1e-8_local_scale": bool(max(loc) <= 1e-8),
        "local_scale_note": "local_scale = max |c_fft| over m/2 <= m' <= 2m; guards against near-zeros of c_m",
        "max_rel_err_m_le_1000": max(r for m, r in zip(ms, rel) if m <= 1000),
        "max_dps_doubling_change": max(prec), "check_table": "2 dps, N0=1500, J=48", "max_cancellation_log10": max(e1[m][1] for m in ms),
        "gt_info": info, "gt_info_2dps": gt2[3], "done_1e-8": bool(max(rel) <= 1e-8),
    }


def jobs_for_label(label: str, alphas, M: int, dps: int = 60) -> list:
    gt, gt2 = gt_table(label, M, dps), gt_table(label, M, 2 * dps, N0=1500, J=48)
    out = []
    for a in alphas:
        rec = run_job(label, a, M, dps, gt=gt, gt2=gt2)
        out.append(D.write(rec, "wave2", f"crossval_{label}_a{a:.2f}"))
    return out


# ------------------------------------------------------------------ sensitivity of the FFT route
def _tn(c: np.ndarray, beyond: float, ns) -> np.ndarray:
    return S.tails(c, ns, beyond)


def sens_T(label: str, alpha: float, nmax: int = 2 ** 15, Mbig: int = 2 ** 17, Ts=(60.0, 200.0, 1000.0)) -> dict:
    """Zero cutoff T: c_m does not depend on T; T enters the singular expansion (tail beyond nmax) and the cleaned
    residual |c_clean - pred_alt(T)| / |pred_alt(T)| on dyadic blocks."""
    t0 = time.time()
    c = D.tower(label, alpha, nmax, 2 ** 21)
    cc = D.cleaned(label, alpha, c)
    m = np.arange(16, nmax)
    ns = [2 ** k for k in range(0, int(math.log2(nmax)))]
    out = {}
    for T in Ts:
        nt, tr = D.residue_terms(label, T)
        full = nt + [(s, d) for s, d in tr if s.real < 12]
        beyond = S.alt_tail_beyond(full, alpha, nmax, Mbig)
        zp = np.zeros(nmax, complex)
        zp[16:] = S.pred_alt(nt, alpha, m)
        res = np.abs(cc - zp)
        out[T] = {"n_terms": len(nt), "beyond": beyond, "T_n": _tn(c, beyond, ns),
                  "residual": {str(n): float(res[n:2 * n].max() / np.abs(zp[n:2 * n]).max()) for n in (2 ** k for k in range(8, int(math.log2(nmax))))},
                  "max_abs_residue_coef_above_60": float(max([abs(d) for s, d in nt if abs(s.imag) * 2 > 60] or [0.0]))}
    base = out[Ts[-1]]
    return {
        "label": label, "alpha": alpha, "nmax": nmax, "K_fft": 2 ** 21, "N_moebius": 3000, "T_zeros": list(Ts),
        "method": "sensitivity of FFT route to the zero cutoff T (singular expansion beyond nmax, cleaned residual)",
        "gamma_fit": None, "gamma_pred": 2 * alpha - 1.5, "theta_hat": None, "A0_ratio": None, "C_emp": None,
        "runtime_s": round(time.time() - t0, 2), "git_sha": D.git_sha(), "Mbig": Mbig,
        "c_m_depends_on_T": False,
        "per_T": {str(T): {"n_terms": v["n_terms"], "beyond_nmax": v["beyond"], "residual": v["residual"],
                           "max_abs_residue_coef_above_60": v["max_abs_residue_coef_above_60"],
                           "T_n": {str(n): float(x) for n, x in zip(ns, v["T_n"])}} for T, v in out.items()},
        "max_rel_change_T_n_vs_T1000": {str(T): float(np.max(np.abs(v["T_n"] / base["T_n"] - 1))) for T, v in out.items()},
        "rel_change_beyond_vs_T1000": {str(T): abs(v["beyond"] / base["beyond"] - 1) for T, v in out.items()},
        "max_abs_change_residual_vs_T1000": {str(T): max(abs(v["residual"][k] - base["residual"][k]) for k in base["residual"])
                                             for T, v in out.items()},
    }


def sens_NK(label: str, alpha: float, nmax: int = 2 ** 18, configs=((2 ** 21, 3000), (2 ** 21, 6000), (2 ** 20, 3000),
                                                                      (2 ** 22, 3000))) -> dict:
    """Moebius cutoff N and FFT size K: max relative change of c_m (m < nmax, and m in dyadic blocks) and of T_n
    against the reference (K, N) = (2^21, 3000)."""
    t0 = time.time()
    beyond = S.alt_tail_beyond(D.full_alt_terms(label), alpha, nmax, 2 ** 20)
    ns = [2 ** k for k in range(0, int(math.log2(nmax)))]
    cs = {cfg: D.tower(label, alpha, nmax, *cfg) for cfg in configs}
    ref = cs[configs[0]]
    Tref = _tn(ref, beyond, ns)
    per = {}
    for cfg, c in cs.items():
        d = np.abs(c - ref) / np.abs(ref)
        Tn = _tn(c, beyond, ns)
        per[f"K{cfg[0]}_N{cfg[1]}"] = {
            "max_rel_change_c": float(d[1:].max()),
            "max_block_normalised_change_c": float(max(np.abs(c - ref)[2 ** k:2 ** (k + 1)].max() / np.abs(ref)[2 ** k:2 ** (k + 1)].max()
                                                     for k in range(0, int(math.log2(nmax))))),
            "max_rel_change_c_by_block": {str(2 ** k): float(d[2 ** k:2 ** (k + 1)].max()) for k in range(0, int(math.log2(nmax)))},
            "max_rel_change_T_n": float(np.max(np.abs(Tn / Tref - 1))),
            "T_n": {str(n): float(x) for n, x in zip(ns, Tn)}}
    return {
        "label": label, "alpha": alpha, "nmax": nmax, "K_fft": [c[0] for c in configs], "N_moebius": [c[1] for c in configs],
        "T_zeros": 60.0, "method": "sensitivity of FFT route to Moebius N and FFT size K, reference K=2^21 N=3000",
        "gamma_fit": None, "gamma_pred": 2 * alpha - 1.5, "theta_hat": None, "A0_ratio": None, "C_emp": None,
        "runtime_s": round(time.time() - t0, 2), "git_sha": D.git_sha(), "per_config": per,
    }


if __name__ == "__main__":
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "job":
        alphas = [float(a) for a in args[1].split(",")]
        M = int(args[2]) if len(args) > 2 else 32768
        dps = int(args[3]) if len(args) > 3 else 60
        for p in jobs_for_label(args[0], alphas, M, dps):
            r = json.loads(p.read_text())
            print(p.name, "max_rel_err=%.2e at m=%d, dps-doubling %.1e, cancel 10^%.1f, %.0fs" % (
                r["max_rel_err"], r["argmax_m"], r["max_dps_doubling_change"], r["max_cancellation_log10"], r["runtime_s"]),
                flush=True)
    elif cmd == "sens_T":
        print(D.write(sens_T(args[0], float(args[1])), "wave2", f"sensT_{args[0]}_a{float(args[1]):.2f}"))
    elif cmd == "addscale":                   # add the local-scale error to records written before it existed
        for name in args:
            p = D.OUT / "wave2" / f"{name}.json"
            r = json.loads(p.read_text())
            c_fft = D.tower(r["label"], r["alpha"], r["nmax"], r["K_fft"], r["N_moebius"])
            M = r["nmax"] - 1
            for row in r["rows"]:
                m = row["m"]
                row["local_scale"] = float(np.abs(c_fft[max(1, m // 2):min(2 * m + 1, M + 1)]).max())
                d = abs(complex(float(row["exact_re"]), float(row["exact_im"])) - complex(row["fft_re"], row["fft_im"]))
                row["err_vs_local_scale"] = d / row["local_scale"]
            r["max_err_vs_local_scale"] = max(x["err_vs_local_scale"] for x in r["rows"])
            r["done_1e-8_local_scale"] = bool(r["max_err_vs_local_scale"] <= 1e-8)
            r["local_scale_note"] = "local_scale = max |c_fft| over m/2 <= m' <= 2m; guards against near-zeros of c_m"
            D.write(r, "wave2", name)
            print(name, r["max_err_vs_local_scale"])
    elif cmd == "cmp":                        # exact values of a crossval record versus the FFT route at other (K, N)
        name, K, N = args[0], int(args[1]), int(args[2])
        r = json.loads((D.OUT / "wave2" / f"{name}.json").read_text())
        c_fft = D.tower(r["label"], r["alpha"], r["nmax"], K, N)
        rows = []
        for row in r["rows"]:
            m, ce = row["m"], complex(float(row["exact_re"]), float(row["exact_im"]))
            rows.append({"m": m, "rel_err": abs(ce - c_fft[m]) / abs(ce), "rel_err_ref": row["rel_err"]})
        out = {k: r[k] for k in D.SCHEMA}
        out.update(K_fft=K, N_moebius=N, method="exact towerCoeff_eq_alt values of " + name + " vs FFT route at this K, N",
                   rows=rows, max_rel_err=max(x["rel_err"] for x in rows), runtime_s=0.0)
        print(D.write(out, "wave2", f"cmp_{name}_K{K}_N{N}"), out["max_rel_err"])
    elif cmd == "build":
        t = time.time()
        D.laplace_circle(args[0], int(args[1]), int(args[2]))
        print(args, round(time.time() - t, 1))
    elif cmd == "sens_NK":
        print(D.write(sens_NK(args[0], float(args[1])), "wave2", f"sensNK_{args[0]}_a{float(args[1]):.2f}"))
