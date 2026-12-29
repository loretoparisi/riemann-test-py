"""Step 4 Track 3: numerical sanity checks for the unconditional `FinAE` proof (numerical evidence, not proof).

Plan: docs/track3/finae_proof_plan.md.  Lean statements: lean/RiemannLab/FinAE/Interface.lean.

    H(s) = Gamma(s) (1/L(1 - 2s) - 1/L(1)),   s = (1 - alpha) + i y,   w = 1 - 2s = (2 alpha - 1) - 2 i y.

Checks (all with mpmath at the default 53-bit precision):

1. `HBound`: |H(1 - alpha + iy)| <= 2 (1 - alpha)^-1 e^(-pi|y|/2) (|1/L(w)| + |1/L(1)|) on a grid alpha in (3/4, 1),
   y in [-30, 30], for chi_-4 and for characters mod 5 and mod 8 (one of them imprimitive).  Reports the max ratio
   LHS/RHS (I8 gives at most 1/sqrt 2).
2. Local Jensen count (Lemma A(a), `J2`) for chi_-4 on windows c = 4 + i t0, t0 = 0, 10, ..., 100: the zeros of L in
   the closed disc |z - c| <= 37/10 are the critical-line zeros with |gamma - t0| <= sqrt(3.7^2 - 3.5^2) = 1.2
   (found by sign changes of the Hardy-type function Z(t) = Re(e^{i theta(t)} L(1/2 + it))), cross-checked with the
   argument principle on the circle |z - c| = 37/10.  With M = max |L| on |z - c| = 19/5 (sampled; sampling can only
   underestimate M, which makes the check harder) we check |L(c)| <= M (37/38)^m, i.e.
   m <= log(M/|L(c)|) / log(38/37), plus the inputs I1 (M <= 5N(|t0| + 8)) and I2 (|L(c)| >= 1/zeta(4)).
3. Window lower bound (Lemma B, `LBoundAt`): on 1/2 <= Re w <= 1, |Im w - t0| <= 1/4,
   A_emp = max (log(1/|L(w)|) - m log(1/delta(w))) / log(|t0| + 2), delta(w) = min(1, dist(w, Z(t0))).
   The windows are t0 = 0, 10, ..., 100 and the ordinates of a few zeros (so that zeros lie inside the window), with
   extra sample points at distance 1e-1 ... 1e-4 to the right of each zero.
4. Summability shape (`SumLemma`): log b_n, b_n = e^(-pi n/4) ((n+3)^A (n+2)^(3 B log(n+3)) + c)^2, A = 50, B = 40, c = 1:
   the threshold n* beyond which b_n < e^(-n/8) (checked up to 10^7), the peak of log b_n, and the slope -> -pi/4.

Run: python -m riemann_lab.t3_finae   (writes results/track3/finae_numerics.json)
"""
from __future__ import annotations

import json
import math
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np

OUT = Path("results/track3/finae_numerics.json")

# Dirichlet characters as value lists chi(0), ..., chi(q - 1) (mpmath.dirichlet convention).  N = modulus.
CHARS = {
    "chi_-4": (4, (0, 1, 0, -1)),                      # primitive, odd, real
    "chi5_real": (5, (0, 1, -1, -1, 1)),               # Legendre symbol mod 5, primitive, even
    "chi5_cplx": (5, (0, 1, 1j, -1j, -1)),             # chi(2) = i, primitive, odd, complex
    "chi_8": (8, (0, 1, 0, -1, 0, -1, 0, 1)),          # Kronecker (8/.), primitive, even
    "chi_-4_mod8": (8, (0, 1, 0, -1, 0, 1, 0, -1)),    # chi_-4 induced mod 8: imprimitive (same L, N = 8)
}

# Lemma A / B radii (plan, Step 2)
R2, R1, RR = 19 / 5, 37 / 10, 18 / 5
JENSEN_BASE = math.log(R2 / R1)          # log(38/37)
B_PLAN = 1 / JENSEN_BASE                 # < 38


def L(w, label: str = "chi_-4"):
    return mp.dirichlet(w, list(CHARS[label][1]))


# ---------------------------------------------------------------------------------------------------- 1. HBound
def H(s, label: str):
    return mp.gamma(s) * (1 / L(1 - 2 * s, label) - 1 / L(1, label))


def hbound_pair(alpha: float, y: float, label: str, L1=None):
    """(|H(1 - alpha + iy)|, RHS of HBound), with L(w) and L(1) evaluated once."""
    L1 = L(1, label) if L1 is None else L1
    s = mp.mpc(1 - alpha, y)
    Lw = L(1 - 2 * s, label)                       # = L((2 alpha - 1) - 2iy)
    lhs = abs(mp.gamma(s) * (1 / Lw - 1 / L1))
    rhs = 2 / (1 - alpha) * mp.exp(-mp.pi * abs(y) / 2) * (1 / abs(Lw) + 1 / abs(L1))
    return lhs, rhs


ALPHAS = (0.76, 0.8, 0.875, 0.95, 0.99)
YS = tuple(float(y) for y in np.linspace(-30, 30, 31)) + (-0.3, 0.3, 3.0105, -3.0105)  # +-3.0105 ~ gamma_1(chi_-4)/2


@lru_cache(maxsize=None)
def hbound_check(label: str, alphas=ALPHAS, ys=YS) -> dict:
    worst, rows, L1 = 0.0, [], L(1, label)
    for a in alphas:
        for y in ys:
            lhs, rhs = hbound_pair(a, y, label, L1)
            r = float(lhs / rhs)
            assert math.isfinite(r)
            if r > worst:
                worst, arg = r, (a, y)
            rows.append(r)
    return {"label": label, "N": CHARS[label][0], "n_points": len(rows), "max_ratio": worst,
            "argmax_alpha_y": list(arg), "min_ratio": min(rows), "gamma_bound_sqrt2_inv": 1 / math.sqrt(2)}


# ------------------------------------------------------------------------------------------- 2. zeros and Jensen
def hardy_Z(t: float) -> float:
    """Z(t) = Re(e^{i theta} L(1/2+it, chi_-4)); Lambda = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s) is real on the line."""
    t = mp.mpf(t)
    theta = t / 2 * mp.log(4 / mp.pi) + mp.im(mp.loggamma(mp.mpc(0.75, t / 2)))
    return float(mp.re(mp.expj(theta) * L(mp.mpc(0.5, t))))


@lru_cache(maxsize=None)
def zeros_near(t0: float, half: float = 1.6, step: float = 0.04) -> tuple:
    """Critical-line zeros gamma of L(s, chi_-4) with |gamma - t0| <= half (sign changes of Z, then bisection/secant)."""
    ts = np.arange(t0 - half, t0 + half + 1e-12, step)
    zs = [hardy_Z(t) for t in ts]
    out = []
    for a, b, za, zb in zip(ts[:-1], ts[1:], zs[:-1], zs[1:]):
        if za == 0 or za * zb < 0:
            g = mp.findroot(hardy_Z, (mp.mpf(a), mp.mpf(b)), solver="anderson", tol=1e-24)
            out.append(float(g))
    return tuple(out)


def _winding(f, c, r: float, n0: int = 96, max_step: float = 0.6, depth: int = 8) -> int:
    """Winding number of f on |z - c| = r (adaptive: subdivide while the arg increment exceeds max_step)."""
    def val(th):
        return complex(f(c + r * mp.expj(th)))
    total = 0.0
    ths = [2 * math.pi * k / n0 for k in range(n0 + 1)]
    vals = [val(th) for th in ths[:-1]]
    vals.append(vals[0])
    stack = list(zip(ths[:-1], ths[1:], vals[:-1], vals[1:], [0] * n0))
    while stack:
        a, b, fa, fb, d = stack.pop()
        da = math.remainder(np.angle(fb) - np.angle(fa), 2 * math.pi)
        if abs(da) > max_step and d < depth:
            m = (a + b) / 2
            fm = val(m)
            stack += [(a, m, fa, fm, d + 1), (m, b, fm, fb, d + 1)]
        else:
            total += da
    w = total / (2 * math.pi)
    assert abs(w - round(w)) < 1e-6, w
    return int(round(w))


T0S = tuple(float(10 * k) for k in range(11))


@lru_cache(maxsize=None)
def jensen_window(t0: float, n_circle: int = 96) -> dict:
    N = CHARS["chi_-4"][0]
    c = mp.mpc(4, t0)
    Lc = abs(L(c))
    gam = [g for g in zeros_near(t0) if abs(mp.mpc(0.5, g) - c) <= R1]
    m_line = len(gam)
    m_arg = _winding(L, c, R1)
    M = max(float(abs(L(c + R2 * mp.expj(2 * mp.pi * k / n_circle)))) for k in range(n_circle))
    lam = math.log(M / float(Lc))
    return {"t0": t0, "zeros_in_disc": gam, "m_line": m_line, "m_argument_principle": m_arg,
            "abs_L_c": float(Lc), "inv_zeta4": float(1 / mp.zeta(4)), "M_sampled": M, "M_I1": 5 * N * (abs(t0) + 8),
            "lambda_sampled": lam, "jensen_bound_m": lam / JENSEN_BASE,
            "jensen_lhs_over_rhs": float(Lc) / (M * (R1 / R2) ** m_line),
            "plan_bound_m": math.log(6 * N * (abs(t0) + 8)) / JENSEN_BASE,
            "B_emp": m_line / math.log(abs(t0) + 2)}


# ----------------------------------------------------------------------------------------------- 3. Lemma B shape
def window_check(t0: float, n_sig: int = 9, n_t: int = 9) -> dict:
    """max over the window of (log 1/|L(w)| - m log 1/delta) / log(|t0| + 2), plus near-zero probes."""
    zs = [mp.mpc(0.5, g) for g in zeros_near(t0) if abs(mp.mpc(0.5, g) - mp.mpc(4, t0)) <= R1]
    m = len(zs)
    pts = [mp.mpc(s, t) for s in np.linspace(0.5, 1.0, n_sig) for t in np.linspace(t0 - 0.25, t0 + 0.25, n_t)]
    probes = [z + d for z in zs if abs(z.imag - t0) <= 0.25 for d in (1e-1, 1e-2, 1e-3, 1e-4)]
    best, best_w, raw_max = -math.inf, None, -math.inf
    lg = math.log(abs(t0) + 2)
    for w in pts + probes:
        Lw = abs(L(w))
        if Lw == 0:
            continue
        delta = min([1.0] + [float(abs(w - z)) for z in zs])
        if delta <= 0:
            continue
        lhs = -math.log(float(Lw))
        raw_max = max(raw_max, lhs)
        a = (lhs - m * math.log(1 / delta)) / lg
        if a > best:
            best, best_w = a, (float(w.real), float(w.imag), delta)
    return {"t0": t0, "m": m, "n_points": len(pts) + len(probes), "n_probes": len(probes), "A_emp": best,
            "argmax_w_re_im_delta": list(best_w), "max_log_inv_L": raw_max}


def lemma_b_windows() -> tuple:
    """t0 = 0, 10, ..., 100 and a few zero ordinates (the first zero 6.0209..., and one zero found near 20, 50, 100)."""
    extra = []
    for t in (0.0, 20.0, 50.0, 100.0):
        gs = zeros_near(t) if t else zeros_near(6.0)
        if gs:
            extra.append(min(gs, key=lambda g: abs(g - (t or 6.0))))
    return T0S + tuple(extra)


# ------------------------------------------------------------------------------------------------- 4. summability
def log_b(n, A: float = 50.0, B: float = 40.0, c: float = 1.0):
    n = np.asarray(n, dtype=float)
    lp = A * np.log(n + 3) + 3 * B * np.log(n + 3) * np.log(n + 2)       # log of the polynomial-type factor
    return -math.pi * n / 4 + 2 * np.logaddexp(lp, math.log(c) if c > 0 else -np.inf)


def summability(A: float = 50.0, B: float = 40.0, c: float = 1.0, n_max: int = 10 ** 7) -> dict:
    n = np.arange(0, n_max + 1, dtype=float)
    lb = log_b(n, A, B, c)
    bad = np.nonzero(lb >= -n / 8)[0]
    n_star = int(bad[-1]) + 1 if bad.size else 0
    slope = lb[-1] - lb[-2]
    i_peak = int(np.argmax(lb))
    # tail sum of b_n beyond n* (all terms < e^{-n/8}); log10 of the head maximum shows the size of the constants
    tail_bound_log = -n_star / 8 - math.log1p(-math.exp(-1 / 8))
    # exceptional-set measure series sum B log(n+3)/(n+2)^3 over n in Z (partial sums converge)
    k = np.arange(1, 10 ** 6 + 1, dtype=float)
    meas = B * math.log(3) / 8 + 2 * float(np.sum(B * np.log(k + 3) / (k + 2) ** 3))
    return {"A": A, "B": B, "c": c, "n_star": n_star, "n_max_checked": n_max,
            "log_b_peak": float(lb[i_peak]), "log10_b_peak": float(lb[i_peak] / math.log(10)), "n_peak": i_peak,
            "slope_at_n_max": float(slope), "minus_pi_over_4": -math.pi / 4,
            "log_tail_sum_bound": tail_bound_log,
            "decreasing_beyond_n_peak": bool(np.all(np.diff(lb[i_peak:]) < 0)),
            "measure_series_sum": meas}


# ------------------------------------------------------------------------------------------------------- driver
def run_all() -> dict:
    res = {"hbound": [hbound_check(lab) for lab in CHARS],
           "jensen": [jensen_window(t) for t in T0S],
           "lemma_b": [window_check(t) for t in lemma_b_windows()],
           "summability": [summability(), summability(A=10.0, B=38.0)]}
    res["summary"] = {
        "hbound_max_ratio": max(r["max_ratio"] for r in res["hbound"]),
        "jensen_max_lhs_over_rhs": max(r["jensen_lhs_over_rhs"] for r in res["jensen"]),
        "jensen_max_m": max(r["m_line"] for r in res["jensen"]),
        "B_emp": max(r["B_emp"] for r in res["jensen"]),
        "A_emp": max(r["A_emp"] for r in res["lemma_b"]),
        "n_star_A50_B40": res["summability"][0]["n_star"],
    }
    return res


if __name__ == "__main__":
    res = run_all()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(res, indent=1))
    print(json.dumps(res["summary"], indent=1))
    for r in res["jensen"]:
        print(f"t0={r['t0']:6.1f} m={r['m_line']} (arg {r['m_argument_principle']}) M={r['M_sampled']:.3f} "
              f"|L(c)|={r['abs_L_c']:.5f} Jensen m-bound={r['jensen_bound_m']:.1f} plan={r['plan_bound_m']:.1f}")
    for r in res["lemma_b"]:
        print(f"t0={r['t0']:9.4f} m={r['m']} A_emp={r['A_emp']:.3f} max log1/|L|={r['max_log_inv_L']:.3f}")
    for r in res["hbound"]:
        print(f"{r['label']:12s} max ratio {r['max_ratio']:.4f} at {r['argmax_alpha_y']}")
    print(res["summability"])
