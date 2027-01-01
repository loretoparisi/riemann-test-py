"""Step 5 boundary scout (numerical evidence only; all numbers are UNCERTIFIED double-precision floats unless marked mp).

    H(s) = Gamma(s+1) (phi(s) - phi(0))/s = Gamma(s) (1/D(1-2s) - 1/D(1)),   phi(s) = 1/D(1-2s),
    C(alpha) = (1/2pi) int_R |H(1-alpha+iy)|^2 dy,    line s = 1-alpha+iy  <->  w = 1-2s = (2alpha-1) - 2iy.

Models (helpers copied from step5-counterterm/{a1_residue_plancherel,a2_hardy,e1_davenport_heilbronn}.py and
riemann_lab/s33_gram.py; self-contained, no cross-worktree imports):
  T  D = L(w, chi_-4).
  P  a1 'fe' planting, beta0 = 0.8: D = L(w) R(w), R moves the genuine zeros rho1 = 1/2 + i g1 (g1 = 6.0209...) and
     rho2 = 1/2 + i g2 (g2 = 10.2437...) to the functional-equation quadruple rho0 = 0.8 + i g1, conj rho0, 1 - conj rho0,
     1 - rho0. Inside (3/4, 1) this gives one pole line alpha0 = (1 + 0.8)/2 = 0.9 (poles at y = -+ g1/2); the
     partner 1 - beta0 = 0.2 gives alpha = 0.6 < 3/4.
  D  Davenport-Heilbronn f = sum a(n) n^-w, a = (1, kappa, -kappa, -1, 0) mod 5 (e1). Off-line zeros found by e1:
     0.80852 + 85.699i (alpha0 = 0.90426, poles at y = -+42.85) and 0.65083 + 114.163i (alpha = 0.82542, y = -+57.08).

Quadrature: composite Gauss-Legendre on [-Y, Y] (base panels 0.25), graded geometrically towards every pole ordinate
y0 = -Im(rho)/2 of H (zeros rho of D: critical-line zeros found by a sign-change scan of the real function
Lambda/|Gamma factor| plus the off-line zeros), error = |GL24 - GL32|. Cutoff Y = 40 for T and P, Y = 60 for D (to
contain the D poles at |y| = 42.85, 57.08). Tail |y| > Y is ~ e^{-pi Y} relative.
Writes boundary_scout_results.json next to this file.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import loggamma

HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------- Hurwitz zeta (copied from riemann_lab/s33_gram.py)
_B2K = np.array([float(mp.bernoulli(2 * k) / mp.factorial(2 * k)) for k in range(1, 15)])


def hurwitz(w, a: float, N: int = 200, nb: int = 12):
    """zeta(w, a) by Euler-Maclaurin (~1e-15 relative for |Im w| <= ~120)."""
    w = np.asarray(w, dtype=complex)
    n = np.arange(N, dtype=float) + a
    tot = np.exp(-w[..., None] * np.log(n)).sum(axis=-1)
    A = N + a
    lA = math.log(A)
    tot = tot + np.exp((1 - w) * lA) / (w - 1) + 0.5 * np.exp(-w * lA)
    poch = w.copy()
    for k in range(1, nb + 1):
        tot = tot + _B2K[k - 1] * poch * np.exp((-w - 2 * k + 1) * lA)
        poch = poch * (w + 2 * k - 1) * (w + 2 * k)
    return tot


def _chunked(fun, w, chunk=8000):
    w = np.asarray(w, dtype=complex)
    flat = w.ravel()
    out = np.empty_like(flat)
    for i in range(0, flat.size, chunk):
        out[i:i + chunk] = fun(flat[i:i + chunk])
    return out.reshape(w.shape)


def _L4(w):
    with np.errstate(all="ignore"):
        v = np.exp(-w * math.log(4)) * (hurwitz(w, 0.25) - hurwitz(w, 0.75))
    return np.where(np.abs(w - 1) < 1e-12, math.pi / 4, v)


def L4(w):
    return _chunked(_L4, w)


KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)


def _fDH(w):
    with np.errstate(all="ignore"):
        return np.exp(-w * math.log(5)) * (hurwitz(w, .2) + KAPPA * hurwitz(w, .4) - KAPPA * hurwitz(w, .6)
                                            - hurwitz(w, .8))


def fDH(w):
    return _chunked(_fDH, w)


def f_mp(w):
    k = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
    return mp.dirichlet(w, [0, 1, k, -k, -1])


CHI4 = [0, 1, 0, -1]


# ---------------------------------------------------------------- critical-line zeros by sign changes
def critical_zeros(F, q: int, tmax: float, step: float = 0.004):
    """Ordinates t > 0 of the zeros 1/2 + it of F (odd gamma factor Gamma((s+1)/2), conductor q, Lambda real on the
    line). Z(t) = Re(e^{i theta(t)} F(1/2+it)); returns (zeros, max |Im|/|.| check)."""
    def Zc(t):
        t = np.atleast_1d(np.asarray(t, dtype=float))
        s = 0.5 + 1j * t
        th = np.imag((s + 1) / 2 * math.log(q / math.pi) + loggamma((s + 1) / 2))
        return np.exp(1j * th) * F(s)
    t = np.arange(0.01, tmax + step, step)
    z = Zc(t)
    im_rel = float(np.max(np.abs(z.imag) / (np.abs(z) + 1e-300)))
    r = z.real
    idx = np.nonzero(np.sign(r[:-1]) * np.sign(r[1:]) < 0)[0]
    zeros = [brentq(lambda x: float(Zc(x).real[0]), t[i], t[i + 1], xtol=1e-14) for i in idx]
    return np.array(zeros), im_rel, float(abs(Zc(0.0)[0]))


# ---------------------------------------------------------------- models
class Model:
    def __init__(self, name, Dfun, invD1, zeros, Y, offline):
        self.name, self.Dfun, self.invD1, self.Y = name, Dfun, complex(invD1), Y
        self.zeros = [complex(z) for z in zeros]          # all zeros of D relevant to pole grading
        self.offline = offline                            # [(rho, alpha*)] with 1/2 < Re rho < 1, Im rho > 0

    def D(self, w):
        return self.Dfun(np.asarray(w, dtype=complex))

    def Dprime(self, rho, r=1e-3, M=16):
        th = 2 * np.pi * np.arange(M) / M
        v = self.D(rho + r * np.exp(1j * th))
        return complex(np.mean(v * np.exp(-1j * th)) / r)

    def peaks(self, alpha):
        return [(-z.imag / 2, abs(alpha - (1 + z.real) / 2)) for z in self.zeros if abs(z.imag) / 2 < self.Y]


_GL = {n: np.polynomial.legendre.leggauss(n) for n in (16, 24, 32)}


def panels(model, alpha, width=0.25):
    Y = model.Y
    pts = set(np.round(np.arange(-Y, Y + 1e-12, width), 12).tolist())
    for y0, d in model.peaks(alpha):
        r = max(d, 1e-12) / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        if -Y < y0 < Y:
            pts.add(y0)
    return np.array(sorted(pts))


def C(model, alpha, n_gl=24, width=0.25):
    e = panels(model, alpha, width)
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    s = (1 - alpha) + 1j * y
    g = np.abs(np.exp(loggamma(s)) * (1 / model.D(1 - 2 * s) - model.invD1)) ** 2
    return float(np.sum((b - a) / 2 * (g @ wg)) / (2 * math.pi))


_cache = {}


def Ce(model, alpha):
    """(C, err) with err = |GL24 - GL32| + 1e-13 C."""
    key = (model.name, round(float(alpha), 14))
    if key not in _cache:
        c24, c32 = C(model, alpha, 24), C(model, alpha, 32)
        _cache[key] = (c32, abs(c24 - c32) + 1e-13 * abs(c32))
    return _cache[key]


def residue_amp(model, rho):
    """A = |R|^2, R = Res_{s0} H = -Gamma(s0)/(2 D'(rho)), s0 = (1 - rho)/2; a conjugate pair of poles gives
    C(alpha) = A/|alpha - alpha*| + O(1)."""
    s0 = (1 - rho) / 2
    return float(np.abs(np.exp(loggamma(s0))) ** 2 / (4 * abs(model.Dprime(rho)) ** 2))


def build_models(log):
    with mp.workdps(30):
        g1 = float(mp.findroot(lambda s: mp.dirichlet(s, CHI4), mp.mpc(0.5, 6.0209489)).imag)
        g2 = float(mp.findroot(lambda s: mp.dirichlet(s, CHI4), mp.mpc(0.5, 10.2437703)).imag)
        f1 = float(f_mp(1))
        rhoD1 = complex(mp.findroot(f_mp, mp.mpc("0.808517", "85.699348")))
        rhoD2 = complex(mp.findroot(f_mp, mp.mpc("0.650830", "114.163343")))
    info = {"g1": g1, "g2": g2, "f_DH_at_1": f1, "DH_offline_zeros": [str(rhoD1), str(rhoD2)]}

    zT, imT, z0T = critical_zeros(L4, 4, 80.0)
    zD, imD, z0D = critical_zeros(fDH, 5, 120.0)
    info["crit_zero_scan"] = {"T_count_t<=80": int(len(zT)), "T_first": float(zT[0]), "T_imag_rel_check": imT,
                              "T_abs_at_t0": z0T, "DH_count_t<=120": int(len(zD)), "DH_first": float(zD[0]),
                              "DH_imag_rel_check": imD, "DH_abs_at_t0": z0D}
    log(f"critical zeros: T {len(zT)} (first {zT[0]:.10f}), DH {len(zD)} (first {zD[0]:.6f})")

    critT = [0.5 + 1j * t for t in zT] + [0.5 - 1j * t for t in zT]
    T = Model("T", L4, 4 / math.pi, critT, 40.0, [])

    r0, r1, r2 = complex(0.8, g1), complex(0.5, g1), complex(0.5, g2)
    pz = [r0, r0.conjugate(), 1 - r0.conjugate(), 1 - r0]
    pp = [r1, r1.conjugate(), r2, r2.conjugate()]

    def Rfac(w):
        f = np.ones_like(w)
        for z in pz:
            f = f * (w - z)
        for p in pp:
            f = f / (w - p)
        return f

    def DP(w):
        return L4(w) * Rfac(w)

    critP = [z for z in critT if min(abs(z - p) for p in pp) > 1e-6]
    R1 = complex(Rfac(np.array([1.0 + 0j]))[0])
    P = Model("P", DP, 1 / (math.pi / 4 * R1), critP + pz, 40.0, [(r0, 0.9)])

    critD = [0.5 + 1j * t for t in zD] + [0.5 - 1j * t for t in zD]
    offD = []
    for r in (rhoD1, rhoD2):
        offD += [r, r.conjugate(), 1 - r.conjugate(), 1 - r]
    D = Model("D", fDH, 1 / f1, critD + offD, 60.0,
              [(rhoD1, (1 + rhoD1.real) / 2), (rhoD2, (1 + rhoD2.real) / 2)])
    return T, P, D, info


# ---------------------------------------------------------------- DH pole part in mpmath
def dh_pole_part(rho, alpha, f1, h=0.05, dps=25):
    """2 * (1/2pi) int_{|y - y0| <= h} |H|^2 dy (both conjugate poles), y0 = -Im rho / 2, in mpmath."""
    with mp.workdps(dps):
        alpha = mp.mpf(alpha)
        y0 = -mp.mpf(rho.imag) / 2
        inv1 = 1 / mp.mpf(f1)
        d = abs(alpha - (1 + mp.mpf(rho.real)) / 2)

        def F(y):
            s = (1 - alpha) + 1j * y
            return abs(mp.gamma(s) * (1 / f_mp(1 - 2 * s) - inv1)) ** 2
        W = mp.quad(F, [y0 - h, y0 - d, y0, y0 + d, y0 + h]) / (2 * mp.pi)
        return float(2 * W), float(d)


def second_diffs(model, grid):
    vals = [Ce(model, a) for a in grid]
    lc = np.log([v[0] for v in vals])
    rel = np.array([v[1] / v[0] for v in vals])
    d2 = lc[:-2] - 2 * lc[1:-1] + lc[2:]
    err = rel[:-2] + 2 * rel[1:-1] + rel[2:]
    i = int(np.argmin(d2))
    return {"grid": [float(a) for a in grid], "h": float(grid[1] - grid[0]), "C": [v[0] for v in vals],
            "min_second_diff_logC": float(d2[i]), "at_alpha": float(grid[i + 1]), "err_at_min": float(err[i]),
            "n_negative_beyond_err": int(np.sum(d2 < -err)), "max_err": float(err.max())}


DELTAS = (0.02, 0.01, 0.005, 0.0025)
POLE_D = (0.02, 0.01, 0.005)
DELTAS_EXT = (1e-3, 1e-4, 1e-5, 1e-6, 1e-7)
POLE_D_EXT = (1e-3, 1e-4, 1e-5, 1e-6)
RIGHT_EXT = (1e-3, 1e-4)


def main():
    t0 = time.time()
    log = lambda *a: print(f"[{time.time() - t0:7.1f}s]", *a, flush=True)
    T, P, D, info = build_models(log)
    out = {"note": "uncertified double-precision floats (D pole part: mpmath dps 25); C = (1/2pi) int_{-Y}^{Y}",
           "cutoff_Y": {"T": T.Y, "P": P.Y, "D": D.Y}, "info": info, "models": {}}
    for M in (T, P, D):
        r = {}
        # 1. alpha -> 3/4+
        pred = sum(float(np.abs(np.exp(loggamma((1 - z) / 2))) ** 2) / (8 * abs(M.Dprime(z)) ** 2)
                   for z in M.zeros if abs(z.real - 0.5) < 1e-12 and abs(z.imag) / 2 < M.Y)
        r["left"] = {"delta": list(DELTAS), "C": [], "err": [], "delta_C": [],
                     "predicted_limit_sum_residues": pred}
        for d in DELTAS:
            c, e = Ce(M, 0.75 + d)
            r["left"]["C"].append(c)
            r["left"]["err"].append(e)
            r["left"]["delta_C"].append(d * c)
        # 1b. smaller delta: delta*C = S + delta*C_reg(3/4) + O(delta^2); C - S/delta should converge
        r["left_extended"] = {"delta": list(DELTAS_EXT), "C": [], "err": [], "delta_C": [], "C_minus_S_over_delta": []}
        for d in DELTAS_EXT:
            c, e = Ce(M, 0.75 + d)
            r["left_extended"]["C"].append(c)
            r["left_extended"]["err"].append(e)
            r["left_extended"]["delta_C"].append(d * c)
            r["left_extended"]["C_minus_S_over_delta"].append(c - pred / d)
        dc = r["left_extended"]["delta_C"]
        r["left_extended"]["richardson_S_from_last_two"] = (dc[-1] * DELTAS_EXT[-2] - dc[-2] * DELTAS_EXT[-1]) / (
            DELTAS_EXT[-2] - DELTAS_EXT[-1])
        log(M.name, "left ext C - S/delta", r["left_extended"]["C_minus_S_over_delta"],
            "richardson S", r["left_extended"]["richardson_S_from_last_two"])
        log(M.name, "left delta*C", [f"{x:.6e}" for x in r["left"]["delta_C"]], "pred", f"{pred:.6e}")
        # 2. alpha -> 1-
        c1, e1 = Ce(M, 1.0)
        r["right"] = {"C1": c1, "err1": e1, "delta": list(DELTAS), "C": [], "C_minus_C1": []}
        for d in DELTAS:
            c, _ = Ce(M, 1 - d)
            r["right"]["C"].append(c)
            r["right"]["C_minus_C1"].append(c - c1)
        r["right"]["delta_ext"] = list(RIGHT_EXT)
        r["right"]["C_minus_C1_ext"] = [Ce(M, 1 - d)[0] - c1 for d in RIGHT_EXT]
        log(M.name, "right C(1)", c1, "C(1-d)-C(1)", r["right"]["C_minus_C1"])
        # 3. interior pole
        if M.offline:
            rho, a0 = M.offline[0]
            A = residue_amp(M, rho)
            pole = {"rho": str(rho), "alpha0": a0, "A_residue_amplitude": A, "sides": {}}
            for side in (-1, 1):
                rows = []
                for d in POLE_D:
                    a = a0 + side * d
                    c, e = Ce(M, a)
                    row = {"dist": d, "alpha": a, "C": c, "err": e, "dist_C": d * c, "dist_C_over_A": d * c / A}
                    if M.name == "D":
                        pp, dd = dh_pole_part(rho, a, info["f_DH_at_1"])
                        lor = A / dd * (2 / math.pi) * math.atan(0.05 / dd)
                        row.update({"pole_part_mp": pp, "dist_pole_part_over_A": dd * pp / A,
                                    "pole_part_over_lorentzian": pp / lor})
                    rows.append(row)
                pole["sides"]["left" if side < 0 else "right"] = rows
                ext = []
                for d in (POLE_D_EXT if M.name == "P" else ()):
                    c, e = Ce(M, a0 + side * d)
                    ext.append({"dist": d, "C": c, "err": e, "dist_C_over_A": d * c / A, "C_minus_A_over_dist": c - A / d})
                pole["sides_extended"] = pole.get("sides_extended", {})
                pole["sides_extended"]["left" if side < 0 else "right"] = ext
            r["pole"] = pole
            log(M.name, "pole", a0, "A", A, [(x["dist"], f"{x['dist_C_over_A']:.4g}")
                                              for s in pole["sides"].values() for x in s])
        # 4. discrete log-convexity
        if M.name == "T":
            r["convexity"] = {"(3/4,1)": second_diffs(M, np.linspace(0.76, 0.995, 16))}
        else:
            a0 = M.offline[0][1]
            r["convexity"] = {"(3/4,alpha0)": second_diffs(M, np.linspace(0.76, a0 - 0.01, 14)),
                              "(alpha0,1)": second_diffs(M, np.linspace(a0 + 0.01, 0.995, 14))}
            if M.name == "D":      # a grid straddling both (invisible) D poles
                r["convexity"]["(3/4,1)_straddling_invisible_poles"] = second_diffs(M, np.linspace(0.76, 0.995, 16))
        log(M.name, "convexity", {k: (v["min_second_diff_logC"], v["n_negative_beyond_err"])
                                  for k, v in r["convexity"].items()})
        # straddling midpoint test
        if M.offline:
            a0 = M.offline[0][1]
            a, b = a0 - 0.02, a0 + 0.0204
            m = (a + b) / 2
            ca, cb, cm = Ce(M, a)[0], Ce(M, b)[0], Ce(M, m)[0]
            r["straddle"] = {"a": a, "m": m, "b": b, "m_minus_alpha0": m - a0, "C_a": ca, "C_m": cm, "C_b": cb,
                             "Cm2_minus_CaCb": cm * cm - ca * cb, "violation": bool(cm * cm > ca * cb)}
            if M.name == "D":
                am = a0  # closest double to alpha0: pole part ~ A/1e-17 ~ 1e-43, still invisible
                cA, cB, cM = Ce(M, a0 - 0.01)[0], Ce(M, a0 + 0.01)[0], Ce(M, am)[0]
                r["straddle_double_at_alpha0"] = {
                    "a": a0 - 0.01, "m": am, "b": a0 + 0.01, "C_a": cA, "C_m": cM, "C_b": cB,
                    "violation": bool(cM * cM > cA * cB),
                    "comment": "double precision cannot resolve |m - alpha0| ~ A/C_reg ~ 6e-59; e1 (mpmath dps 110) "
                               "exhibits the violation there (e1_results.json pick_tests_f.wide)"}
            log(M.name, "straddle", r["straddle"]["violation"], r["straddle"]["Cm2_minus_CaCb"])
        out["models"][M.name] = r
    out["runtime_s"] = time.time() - t0
    (HERE / "boundary_scout_results.json").write_text(json.dumps(out, indent=1))
    log("done")


if __name__ == "__main__":
    sys.exit(main())
