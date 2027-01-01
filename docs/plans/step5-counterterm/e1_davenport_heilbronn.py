"""Step 5 counterterm study, candidate E1: the Davenport-Heilbronn "analytic-data barrier" (numerical evidence only).

f(s) = ((1 - i kappa)/2) L(s, chi) + ((1 + i kappa)/2) L(s, chi-bar),  chi mod 5 with chi(2) = i (odd, chi(-1) = -1),
kappa = (sqrt(10 - 2 sqrt 5) - 2)/(sqrt 5 - 1)  (Titchmarsh, Theory of the Riemann zeta-function, S10.25).
Equivalently f(s) = sum_n a(n) n^-s with the 5-periodic real coefficients a = (1, kappa, -kappa, -1, 0).
f has the functional equation of an ODD primitive character mod 5 with root number +1:
    Lambda_f(s) = (5/pi)^((s+1)/2) Gamma((s+1)/2) f(s) = Lambda_f(1 - s),
i.e. the same gamma-factor shape Gamma((s+1)/2) as L(s, chi_-4) (conductor 5 instead of 4), but no Euler product,
and it has zeros off the critical line.

Counterterm (same normalisation as riemann_lab/t3_pick.py, with f in place of L):
    H_f(s) = Gamma(s) (1/f(1 - 2s) - 1/f(1)),   C_f(alpha) = (1/2pi) int_R |H_f(1 - alpha + iy)|^2 dy.
A zero rho = beta0 + i g of f with 1/2 < beta0 < 1 gives poles of H_f at s0 = (1 - rho)/2 and conj(s0) (f has real
coefficients, so H_f(conj s) = conj H_f(s)), on the line alpha* = (1 + beta0)/2, with residue
R = -Gamma(s0)/(2 f'(rho)) (the -1/f(1) term is regular there), so C_f(alpha) = C_reg(alpha) + |R|^2/|alpha - alpha*| + o(1).

Computation of C_f(alpha):
  * Q(alpha): composite Gauss-Legendre in double precision over |y| <= Y_MAX = 60 (uniform panels; the two spikes at
    y = -+g/2 ~ -+42.85 have height |R|^2/delta^2 but weight ~1e-59 at any node farther than 1e-9, so they are
    invisible to Q; Gamma decay makes the truncation |y| > 60 ~ e^{-60 pi} relative).
  * W(alpha): the spike window |y + g/2| <= h (h = 1e-3) in mpmath at dps 110, using the Taylor expansion of f at
    rho (Cauchy coefficients on a circle) and the substitution u = |delta| tan(theta), which makes the integrand smooth:
        W = (1/(2 pi |delta|)) int |Gamma(s)|^2 |1 - f(w)/f(1)|^2 / (4 |q(w)|^2) dtheta,  f(w) = (w - rho) q(w).
    C_f(alpha) = Q(alpha) + 2 W(alpha) (the window's non-spike part, < 1e-50, is counted twice; negligible).
Writes e1_results.json next to this file.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import loggamma

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from riemann_lab.s33_gram import hurwitz  # noqa: E402

DPS = 110
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
Y_MAX = 60.0
H_WIN = mp.mpf("1e-3")
GUESS = ("0.808517", "85.699348")          # lowest zero off the line (verified below by the argument principle)
GUESS2 = ("0.650830", "114.163343")


def kappa_mp():
    return (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)


def f_mp(w):
    k = kappa_mp()
    return mp.dirichlet(w, [0, 1, k, -k, -1])


def L5_mp(w, conj=False):
    i = mp.mpc(0, -1 if conj else 1)
    return mp.dirichlet(w, [0, 1, i, -i, -1])          # chi(1), chi(2)=i, chi(3)=-i, chi(4)=-1 (chi(3)=chi(2)^3)


# ---------------------------------------------------------------- double-precision f and chi mod 5
def f_d(w):
    w = np.asarray(w, dtype=complex)
    with np.errstate(all="ignore"):
        return np.exp(-w * math.log(5)) * (hurwitz(w, .2) + KAPPA * hurwitz(w, .4) - KAPPA * hurwitz(w, .6)
                                            - hurwitz(w, .8))


def L5_d(w):
    w = np.asarray(w, dtype=complex)
    return np.exp(-w * math.log(5)) * (hurwitz(w, .2) + 1j * hurwitz(w, .4) - 1j * hurwitz(w, .6) - hurwitz(w, .8))


_GL = np.polynomial.legendre.leggauss(24)


def Q(alpha: float, D, invD1: complex, Y: float = Y_MAX, width: float = 0.25) -> float:
    """(1/2pi) int_{-Y}^{Y} |Gamma(s)(1/D(1-2s) - invD1)|^2 dy, s = 1 - alpha + iy, composite GL (double)."""
    e = np.arange(-Y, Y + 1e-12, width)
    a, b = e[:-1], e[1:]
    y = ((b - a)[:, None] / 2) * _GL[0][None, :] + ((b + a)[:, None] / 2)
    s = (1 - alpha) + 1j * y
    g = np.abs(np.exp(loggamma(s)) * (1 / D(1 - 2 * s) - invD1)) ** 2
    return float(np.sum((b - a) / 2 * (g @ _GL[1])) / (2 * math.pi))


def Q_mp_check(alpha, Y=20, dps=20):
    with mp.workdps(dps):
        inv1 = 1 / f_mp(1)
        F = lambda y: abs(mp.gamma((1 - alpha) + 1j * y) * (1 / f_mp(1 - 2 * ((1 - alpha) + 1j * y)) - inv1)) ** 2
        return float(mp.quad(F, mp.linspace(-Y, Y, 41)) / (2 * mp.pi))


# ---------------------------------------------------------------- zeros
def winding(s0, s1, t0, t1, h):
    segs = [(complex(s0, t0), complex(s1, t0)), (complex(s1, t0), complex(s1, t1)),
            (complex(s1, t1), complex(s0, t1)), (complex(s0, t1), complex(s0, t0))]
    z = np.concatenate([np.linspace(a, b, int(abs(b - a) / h) + 2) for a, b in segs])
    v = f_d(z)
    bad = np.abs(z - 1) < 0.05                      # Hurwitz pieces have poles at w = 1 (f itself is entire)
    if bad.any():
        with mp.workdps(20):
            v[bad] = np.array([complex(f_mp(complex(x))) for x in z[bad]])
    ph = np.unwrap(np.angle(v))
    return round(float((ph[-1] - ph[0]) / (2 * np.pi)), 6), float(np.min(np.abs(v))), float(np.max(np.abs(np.diff(ph))))


def zero_scan():
    out = []
    for T0 in range(0, 120, 10):
        n, mn, jump = winding(0.501, 1.05, T0, T0 + 10, 1e-4)
        out.append({"t0": T0, "t1": T0 + 10, "count": n, "min_abs_f_on_boundary": mn, "max_phase_step": jump})
    return out


def refine(guess):
    rho = mp.findroot(f_mp, mp.mpc(*guess))
    return rho, abs(f_mp(rho))


# ---------------------------------------------------------------- spike window
class Spike:
    def __init__(self, rho):
        self.rho = rho
        self.f1 = f_mp(1)
        self.astar = (1 + mp.re(rho)) / 2
        self.s0 = (1 - rho) / 2
        r, M, N = mp.mpf("0.05"), 96, 40                     # nearest other zero is > 0.3 away
        vals = [f_mp(rho + r * mp.expjpi(2 * mp.mpf(j) / M)) for j in range(M)]
        self.c = [sum(vals[j] * mp.expjpi(-2 * mp.mpf(j * k) / M) for j in range(M)) / M / r ** k for k in range(N)]
        self.fprime = self.c[1]
        self.R = -mp.gamma(self.s0) / (2 * self.fprime)
        self.A = abs(self.R) ** 2

    def q(self, dw):
        return mp.polyval(self.c[:0:-1], dw)                # (f(rho+dw) - 0)/dw

    def W(self, alpha):
        """(1/2pi) int_{|y + g/2| <= h} |H_f(1 - alpha + iy)|^2 dy."""
        alpha = mp.mpf(alpha)
        d = alpha - self.astar
        ad = abs(d)
        y0 = -mp.im(self.rho) / 2

        def G(th):
            u = ad * mp.tan(th)
            s = (1 - alpha) + 1j * (y0 + u)
            dw = 2 * d - 2j * u                             # w - rho, w = 1 - 2s
            fw = dw * self.q(dw)
            return abs(mp.gamma(s)) ** 2 * abs(1 - fw / self.f1) ** 2 / (4 * abs(self.q(dw)) ** 2)
        Th = mp.atan(H_WIN / ad)
        return mp.quad(G, [-Th, 0, Th]) / (2 * mp.pi * ad)


def main():
    t_start = time.time()
    mp.mp.dps = DPS
    res = {"kappa": KAPPA, "coefficients_period5": [1, KAPPA, -KAPPA, -1, 0]}

    # functional equation and parity
    fe = []
    for s in (mp.mpc("0.3", "2"), mp.mpc("0.8", "7"), mp.mpc("0.2", "40")):
        lam = lambda z: (5 / mp.pi) ** ((z + 1) / 2) * mp.gamma((z + 1) / 2) * f_mp(z)
        lam_even = lambda z: (5 / mp.pi) ** (z / 2) * mp.gamma(z / 2) * f_mp(z)
        fe.append({"s": str(complex(s)), "odd_ratio_minus_1": float(abs(lam(s) / lam(1 - s) - 1)),
                   "even_ratio_minus_1": float(abs(lam_even(s) / lam_even(1 - s) - 1))})
    res["functional_equation"] = fe
    res["chi_parity"] = "odd (chi(-1) = chi(4) = -1); gamma factor Gamma((s+1)/2), root number +1"
    res["f_at_1"] = float(f_mp(1))
    res["f_is_combination_check"] = float(abs(f_mp(mp.mpc("0.7", "3"))
                                              - ((1 - 1j * kappa_mp()) / 2 * L5_mp(mp.mpc("0.7", "3"))
                                                 + (1 + 1j * kappa_mp()) / 2 * L5_mp(mp.mpc("0.7", "3"), True))))

    # zeros
    res["argument_principle_0.501<Re<1.05"] = zero_scan()
    rho, resid = refine(GUESS)
    rho2, resid2 = refine(GUESS2)
    res["zero1"] = {"beta": mp.nstr(mp.re(rho), 100), "gamma": mp.nstr(mp.im(rho), 100), "abs_f": float(resid)}
    res["zero2"] = {"beta": mp.nstr(mp.re(rho2), 30), "gamma": mp.nstr(mp.im(rho2), 30), "abs_f": float(resid2),
                    "alpha_star": float((1 + mp.re(rho2)) / 2)}

    sp = Spike(rho)
    astar = sp.astar
    res["alpha_star"] = mp.nstr(astar, 100)
    res["s0"] = str(complex(sp.s0))
    res["abs_gamma_s0_sq"] = mp.nstr(abs(mp.gamma(sp.s0)) ** 2, 15)
    res["abs_fprime_rho"] = mp.nstr(abs(sp.fprime), 15)
    res["fprime_check_vs_mp_diff"] = float(abs(sp.fprime - mp.diff(f_mp, rho)) / abs(sp.fprime))
    res["A_pole_amplitude"] = mp.nstr(sp.A, 15)

    inv1 = complex(1 / f_mp(1))
    Cq = lambda a: Q(float(a), f_d, inv1)
    Qstar = Cq(astar)
    res["Q_at_alpha_star"] = Qstar
    res["Q_mp_check"] = {"alpha": 0.9, "double_Y20": Q(0.9, f_d, inv1, Y=20.0), "mp_Y20": Q_mp_check(mp.mpf("0.9"))}
    res["Q_tail_20_to_60_rel"] = (Qstar - Q(float(astar), f_d, inv1, Y=20.0)) / Qstar

    # spike validation: W(alpha) * |delta| -> A/2, and the Lorentzian window formula
    val = []
    for dd in ("1e-6", "1e-20", "-1e-40", "1e-62"):
        d = mp.mpf(dd)
        w = sp.W(astar + d)
        lor = sp.A / (2 * abs(d)) * 2 * mp.atan(H_WIN / abs(d)) / mp.pi
        val.append({"delta": dd, "W": mp.nstr(w, 15), "W_over_lorentzian_minus_1": float(w / lor - 1)})
    res["spike_validation"] = val

    def C(alpha):
        alpha = mp.mpf(alpha)
        return mp.mpf(Cq(alpha)) + 2 * sp.W(alpha)

    eps = sp.A / mp.mpf(Qstar)                  # pole part = smooth part at the midpoint
    tests = {}

    def triple(name, a, b):
        m = (a + b) / 2
        ca, cb, cm = C(a), C(b), C(m)
        tests[name] = {"a": mp.nstr(a, 90), "b": mp.nstr(b, 90), "m": mp.nstr(m, 90),
                       "a_minus_astar": mp.nstr(a - astar, 6), "b_minus_astar": mp.nstr(b - astar, 6),
                       "m_minus_astar": mp.nstr(m - astar, 6),
                       "C_a": mp.nstr(ca, 15), "C_b": mp.nstr(cb, 15), "C_m": mp.nstr(cm, 15),
                       "defect_Cm2_minus_CaCb": mp.nstr(cm ** 2 - ca * cb, 15),
                       "pair_defect_1_minus_Cm2_over_CaCb": float(1 - cm ** 2 / (ca * cb)),
                       "violation": bool(cm ** 2 > ca * cb)}
        return ca, cb, cm

    ca, cb, _ = triple("wide", astar - mp.mpf("0.01"), astar + mp.mpf("0.01") + 2 * eps)
    triple("tight", astar - eps, astar + 3 * eps)
    triple("one_sided_control", astar + mp.mpf("0.001"), astar + mp.mpf("0.02"))
    triple("straddle_but_midpoint_far_control", astar - mp.mpf("0.01"), astar + mp.mpf("0.0102"))
    # critical distance for the wide pair: violation iff A/eps_m > sqrt(C(a)C(b)) - Q(m)
    gap = mp.sqrt(ca * cb) - mp.mpf(Qstar)
    res["wide_eps_critical"] = mp.nstr(sp.A / gap, 6)
    res["eps"] = mp.nstr(eps, 15)
    res["pick_tests_f"] = tests

    # control: the true L(s, chi) mod 5 (no zero off the line at this height), same wide nodes, double precision
    invL = complex(1 / L5_mp(1))
    aw, bw = float(astar) - 0.01, float(astar) + 0.01
    cl = [Q(x, L5_d, invL) for x in (aw, bw, (aw + bw) / 2)]
    res["control_true_L_chi5_wide"] = {"C_a": cl[0], "C_b": cl[1], "C_m": cl[2],
                                       "pair_defect": 1 - cl[2] ** 2 / (cl[0] * cl[1])}
    res["runtime_s"] = time.time() - t_start
    (HERE / "e1_results.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
