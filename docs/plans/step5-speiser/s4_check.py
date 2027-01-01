"""Step 5 Speiser scout, strand S4: Speiser-type and argument-type criteria on
planted controls.  Deterministic; uncertified floats (flint balls are used only
as fast float evaluators, their radii are not propagated).

Functions (all with an exact functional equation, FE):
  chi4 : L(s) = L(s, chi_-4),  Lam(s) = (4/pi)^{s/2} Gamma((s+1)/2) L(s),
         Lam(s) = Lam(1-s).
  o8c  : L_P = L * P, Lam_P = Lam * P, where
         P(s) = Q(s; rho0) / [(s-rho_a)(s-conj rho_a)(s-rho_b)(s-conj rho_b)],
         Q(s; rho0) = (s-rho0)(s-(1-rho0))(s-conj rho0)(s-(1-conj rho0)),
         rho0 = beta0 + i*gamma_a, rho_a = 1/2+i*gamma_a, rho_b = 1/2+i*gamma_b
         two CONSECUTIVE actual zeros.  P(1-s) = P(s), P -> 1 at infinity,
         so Lam_P is entire, order 1, same FE, and N(T) is unchanged for
         T > gamma_b (two zeros removed, two planted in the upper half-plane).
         NOTE: the literal recipe in the task (denominator with rho1, 1-rho1,
         conj rho1, 1-conj rho1) has a double pole since 1-conj(rho1) = rho1
         for an on-line zero; removing one zero would change N(T) by +1.
  ofe  : G = L(s) F(s), F(s) = (1+p^{b-s})(1+p^{1-b-s}), p = 5, b = 0.7,
         Lam_G = Lam(s) p^{s-1/2} F(s); F(1-s) = p^{2s-1} F(s) so Lam_G(1-s)=Lam_G(s).
         Zeros of F: s = b + i pi(2k+1)/log p and s = 1-b + i pi(2k+1)/log p.
"""
from __future__ import annotations

import math
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import cmath

import mpmath as mp
import numpy as np
from flint import acb, acb_series, dirichlet_char
from scipy.special import loggamma, psi

CHI = dirichlet_char(4, 3)  # chi_-4 (Conrey label 3)
Q = 4
P_OFE = 5
B_OFE = 0.7
BETAS = (0.55, 0.6, 0.75, 0.9)

# ---------------------------------------------------------------- zeros of L


def _hardy_mp(t):
    s = mp.mpc(0.5, t)
    lam = (mp.mpf(4) / mp.pi) ** (s / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1])
    return mp.re(lam)  # Lam(1/2+it) is real (real character, root number 1)


def chi4_zeros(tmax=45.0, dps=30):
    """Ordinates of zeros of L(s,chi_-4) on the critical line in (0, tmax), by sign
    changes of the real function Lam(1/2+it) on a 0.05 grid + refinement."""
    with mp.workdps(dps):
        ts = [0.05 * k for k in range(1, int(tmax / 0.05) + 1)]
        vals = [_hardy_mp(t) for t in ts]
        out = []
        for i in range(len(ts) - 1):
            if vals[i] * vals[i + 1] < 0:
                out.append(mp.findroot(_hardy_mp, (ts[i], ts[i + 1]), solver="anderson"))
        return out


def chi4_zero_near(t0, dps=30):
    """Refine a single zero ordinate near t0."""
    with mp.workdps(dps):
        return mp.findroot(_hardy_mp, mp.mpf(t0))


_ZCACHE = {}


def zeros_cached():
    if "z" not in _ZCACHE:
        _ZCACHE["z"] = chi4_zeros()
    return _ZCACHE["z"]


# ------------------------------------------------------- float evaluators


def L_jet(s: complex):
    """(L(s), L'(s)) for chi_-4 as Python complex, via flint."""
    c = acb_series.dirichlet_l(acb_series([acb(s.real, s.imag), 1], prec=2), CHI).coeffs()
    return complex(c[0]), complex(c[1])


def quad(rho0: complex):
    return [rho0, 1 - rho0, rho0.conjugate(), 1 - rho0.conjugate()]


class Model:
    """kind in {'chi4','o8c','ofe'}. f = uncompleted function, Lam = completed."""

    def __init__(self, kind, beta0=None, ia=0, zeros=None):
        self.kind = kind
        self.beta0 = beta0
        self.num, self.den = [], []
        if kind == "o8c":
            z = zeros if zeros is not None else [float(g) for g in zeros_cached()]
            ga, gb = z[ia], z[ia + 1]
            self.ga, self.gb = ga, gb
            self.num = quad(complex(beta0, ga))
            self.den = [complex(0.5, ga), complex(0.5, -ga), complex(0.5, gb), complex(0.5, -gb)]

    def name(self):
        if self.kind == "o8c":
            return f"o8c(b0={self.beta0},g={self.ga:.4f})"
        if self.kind == "ofe":
            return f"ofe(p={P_OFE},b={B_OFE})"
        return "chi4"

    # extra factor E (P or F) and its log-derivative
    def extra(self, s):
        if self.kind == "o8c":
            v = 1 + 0j
            ld = 0j
            for a in self.num:
                v *= s - a
                ld += 1 / (s - a)
            for b in self.den:
                v /= s - b
                ld -= 1 / (s - b)
            return v, ld
        if self.kind == "ofe":
            lp = math.log(P_OFE)
            u1 = P_OFE ** (B_OFE - s)
            u2 = P_OFE ** (1 - B_OFE - s)
            v = (1 + u1) * (1 + u2)
            ld = -lp * u1 / (1 + u1) - lp * u2 / (1 + u2)
            return v, ld
        return 1 + 0j, 0j

    def f_and_df(self, s):
        L, dL = L_jet(s)
        e, ld = self.extra(s)
        return L * e, (dL + L * ld) * e

    def df(self, s):
        return self.f_and_df(s)[1]

    def f(self, s):
        return self.f_and_df(s)[0]

    def loglam_deriv(self, s):
        """Lam'/Lam(s)."""
        L, dL = L_jet(s)
        _, ld = self.extra(s)
        g = 0.5 * math.log(Q / math.pi) + 0.5 * complex(psi((s + 1) / 2))
        if self.kind == "ofe":
            g += math.log(P_OFE)
        return g + dL / L + ld

    def log_abs_lam(self, s):
        L, _ = L_jet(s)
        e, _ = self.extra(s)
        v = 0.5 * s.real * math.log(Q / math.pi) + loggamma((s + 1) / 2).real + math.log(abs(L * e))
        if self.kind == "ofe":
            v += (s.real - 0.5) * math.log(P_OFE)
        return v


# ------------------------------------------------------------- FE (mpmath)


def fe_residual_mp(kind, s, beta0=0.75, ia=0, dps=40, zeros=None):
    """|Lam(s) - Lam(1-s)| / |Lam(s)| in mpmath at dps digits."""
    with mp.workdps(dps):
        z = zeros if zeros is not None else zeros_cached()
        s = mp.mpc(s)

        def lam(w):
            base = (mp.mpf(4) / mp.pi) ** (w / 2) * mp.gamma((w + 1) / 2) * mp.dirichlet(w, [0, 1, 0, -1])
            if kind == "o8c":
                ga, gb = z[ia], z[ia + 1]
                r0 = mp.mpc(beta0, ga)
                num = [r0, 1 - r0, mp.conj(r0), 1 - mp.conj(r0)]
                den = [mp.mpc(0.5, ga), mp.mpc(0.5, -ga), mp.mpc(0.5, gb), mp.mpc(0.5, -gb)]
                for a in num:
                    base *= w - a
                for b in den:
                    base /= w - b
            elif kind == "ofe":
                p, b = mp.mpf(P_OFE), mp.mpf(B_OFE)
                base *= p ** (w - mp.mpf(0.5)) * (1 + p ** (b - w)) * (1 + p ** (1 - b - w))
            return base

        a, b = lam(s), lam(1 - s)
        return float(abs(a - b) / abs(a))


# --------------------------------------------------- argument principle


def _seg_dphase(fun, z0, z1, n0, maxdepth=18):
    """Continuous change of arg fun along the segment z0->z1 (adaptive)."""
    total = 0.0
    zs = [z0 + (z1 - z0) * k / n0 for k in range(n0 + 1)]
    vs = [fun(z) for z in zs]

    def rec(za, va, zb, vb, depth):
        d = cmath.phase(vb / va)
        if abs(d) < 0.3 or depth >= maxdepth:
            if depth >= maxdepth:
                raise RuntimeError("phase refinement failed near %r" % za)
            return d
        zm = 0.5 * (za + zb)
        vm = fun(zm)
        return rec(za, va, zm, vm, depth + 1) + rec(zm, vm, zb, vb, depth + 1)

    for k in range(n0):
        total += rec(zs[k], vs[k], zs[k + 1], vs[k + 1], 0)
    return total


def winding(fun, s0, s1, t0, t1, step=0.02):
    corners = [complex(s0, t0), complex(s1, t0), complex(s1, t1), complex(s0, t1), complex(s0, t0)]
    tot = 0.0
    for a, b in zip(corners[:-1], corners[1:]):
        n0 = max(4, int(abs(b - a) / step))
        tot += _seg_dphase(fun, a, b, n0)
    w = tot / (2 * math.pi)
    return int(round(w)), abs(w - round(w))


def locate(fun, s0, s1, t0, t1, tol=2e-3):
    """Locate zeros of fun in a box: recursive bisection on winding numbers down to
    width tol, then a secant polish that is accepted only if it stays in the box."""
    n, _ = winding(fun, s0, s1, t0, t1, step=min(0.01, (s1 - s0) / 4))
    if n == 0:
        return []
    if max(s1 - s0, t1 - t0) < tol:
        z0 = complex(0.5 * (s0 + s1), 0.5 * (t0 + t1))
        try:
            r = complex(mp.findroot(lambda w: fun(complex(w)), mp.mpc(z0), tol=1e-24))
            if not (s0 - tol <= r.real <= s1 + tol and t0 - tol <= r.imag <= t1 + tol):
                r = z0
        except Exception:
            r = z0
        return [(r, n)]
    sm, tm = 0.5 * (s0 + s1), 0.5 * (t0 + t1)
    if s1 - s0 >= t1 - t0:
        halves = ((s0, sm, t0, t1), (sm, s1, t0, t1))
    else:
        halves = ((s0, s1, t0, tm), (s0, s1, tm, t1))
    out = []
    for a, b, c, d in halves:
        out += locate(fun, a, b, c, d, tol)
    return out


def speiser_scan(model, tmax=40.0, s0=0.02, s1=0.49, h=1.0, t_start=0.25, which="df"):
    """Counts of zeros of model.df (or model.f) in [s0,s1]x[t_start, t_start+k h]."""
    fun = model.df if which == "df" else model.f
    boxes = []
    t = t_start
    while t < tmax - 1e-12:
        n, err = winding(fun, s0, s1, t, t + h)
        boxes.append((t, n, err))
        t += h
    return boxes


def real_axis_sign_changes(model, s0=0.02, s1=0.49, n=200):
    """Sign changes of the (real) derivative on the real segment [s0,s1]."""
    xs = np.linspace(s0, s1, n)
    v = [model.df(complex(x, 0)).real for x in xs]
    return sum(1 for a, b in zip(v[:-1], v[1:]) if a * b < 0)


# ------------------------------------------- Lagarias / Sondow-Dumitrescu


def sigma_grid(d=0.01, off=0.005):
    return [0.5 + off + d * k for k in range(int((0.5 - off) / d))]


def lagarias_min(model, sigmas, ts):
    """min over grid of Re Lam'/Lam and its argmin."""
    best = (math.inf, None)
    for t in ts:
        for sg in sigmas:
            v = model.loglam_deriv(complex(sg, t)).real
            if v < best[0]:
                best = (v, (sg, t))
    return best


def sondow_min(model, sigmas, ts):
    """min over grid of the forward difference of log|Lam| in sigma (divided by dsigma)."""
    best = (math.inf, None)
    for t in ts:
        vals = [model.log_abs_lam(complex(sg, t)) for sg in sigmas]
        for i in range(len(sigmas) - 1):
            d = (vals[i + 1] - vals[i]) / (sigmas[i + 1] - sigmas[i])
            if d < best[0]:
                best = (d, (sigmas[i], t))
    return best


def min_detected_eps(eps_list, sigmas, ts, ia=0):
    """Smallest eps = beta0-1/2 with min Re Lam_P'/Lam_P < 0 on the grid."""
    res = []
    for e in eps_list:
        m = Model("o8c", beta0=0.5 + e, ia=ia)
        v, _ = lagarias_min(m, sigmas, ts)
        res.append((e, v))
    det = [e for e, v in res if v < 0]
    return (min(det) if det else None), res


# ----------------------------------------------------------------- S(T)


def arg_path(fun, T, s_right=3.0, s_end=0.5):
    """Continuous arg of fun along 3 -> 3+iT -> 1/2+iT; fun(3) real > 0 assumed."""
    a = _seg_dphase(fun, complex(s_right, 0), complex(s_right, T), max(8, int(T / 0.05)))
    a += _seg_dphase(fun, complex(s_right, T), complex(s_end, T), 60)
    return a


def theta(T, kind):
    th = 0.5 * T * math.log(Q / math.pi) + loggamma(complex(0.75, 0.5 * T)).imag - loggamma(2.0).imag
    if kind == "ofe":
        th += T * math.log(P_OFE)
    return th


def S_and_N(model, T):
    S = arg_path(model.f, T) / math.pi
    N = theta(T, model.kind) / math.pi + S
    return S, N


# ------------------------------------------------------------------ main


def main():
    import time

    t_start = time.time()
    np.random.seed(0)
    z = [float(g) for g in zeros_cached()]
    print("chi_-4 zeros (first 12):", ", ".join(f"{g:.7f}" for g in z[:12]))
    print("number of zeros in (0,45):", len(z))

    # FE
    print("\n[FE] relative |Lam(s)-Lam(1-s)|/|Lam(s)| at dps 40")
    for kind, b in (("chi4", None), ("o8c", 0.75), ("o8c", 0.9), ("ofe", None)):
        r = max(fe_residual_mp(kind, s, beta0=b or 0.75) for s in (complex(0.3, 7.1), complex(0.8, 5.3), complex(2.2, 11.7)))
        print(f"  {kind:5s} b0={b}: {r:.2e}")

    models = [Model("chi4")] + [Model("o8c", beta0=b) for b in BETAS] + [Model("o8c", beta0=0.75, ia=5)] + [Model("ofe")]

    # 1. Speiser
    for s1 in (0.49, 0.4999):
        print(f"\n[1] Speiser: zeros of f' (uncompleted) in [0.02,{s1}] x [0.25,40.25] (t>0)")
        for m in models:
            boxes = speiser_scan(m, tmax=40.25, s1=s1)
            nz = sum(n for _, n, _ in boxes)
            nzf = sum(n for _, n, _ in speiser_scan(m, tmax=40.25, s1=s1, which="f"))
            err = max(e for _, _, e in boxes)
            rs = real_axis_sign_changes(m, s1=s1)
            print(f"  {m.name():28s} #zeros f'={nz:3d}  #zeros f={nzf:3d}  real-axis f' sign changes={rs}  max|w-round|={err:.1e}")
            if s1 == 0.4999:
                for t0, n, _ in boxes:
                    if n:
                        for r, k in locate(m.df, 0.02, s1, t0, t0 + 1.0):
                            print(f"      f' zero at {r.real:.6f} + {r.imag:.6f} i (mult {k})")
    print("  chi4 box [0.02,0.4999]x[1e-9,0.25] winding of L':", winding(Model("chi4").df, 0.02, 0.4999, 1e-9, 0.25)[0])
    # displacement law of the L_P' zero created by the planted pair (o8c, height gamma_a)
    for e in (0.01, 0.02, 0.05, 0.1, 0.25, 0.4):
        m = Model("o8c", beta0=0.5 + e)
        g = z[0]
        rs = locate(m.df, 0.02, 0.4999, g - 1.0, g + 1.0, tol=1e-3)
        for r, _ in rs:
            print(f"  eps={e:<5} L_P' zero {r.real:.6f}+{r.imag:.6f}i  (1/2-sigma')/eps^2 = {(0.5-r.real)/e**2:.4f}")
    # right half near the planted height (f' zeros to the right of 1/2), for comparison
    for m in models[:5]:
        g = z[0]
        print(f"  {m.name():28s} #zeros f' in [0.5001,0.99]x[{g-1.5:.2f},{g+1.5:.2f}] =",
              winding(m.df, 0.5001, 0.99, g - 1.5, g + 1.5)[0])

    # 2. Lagarias / Sondow-Dumitrescu
    sig = sigma_grid()
    ts = [0.05 + 0.1 * k for k in range(400)]  # 0.05..39.95, not aligned with gamma_a
    print("\n[2] min over sigma in {0.505..0.995 step .01}, t in {0.05..39.95 step .1}")
    for m in models:
        v, at = lagarias_min(m, sig, ts)
        d, at2 = sondow_min(m, sig, ts)
        print(f"  {m.name():28s} min Re Lam'/Lam = {v:+.4e} at {at}; min d/dsigma log|Lam| = {d:+.4e} at {at2}")
    # fine grid near planted height
    ga = z[0]
    ts_f = [ga + 0.002 * k for k in range(-25, 26)]
    print(f"  fine grid t = gamma_a +/- 0.05 step 0.002 (includes gamma_a={ga:.6f}):")
    eps = [0.001, 0.002, 0.004, 0.006, 0.008, 0.01, 0.02, 0.05]
    for label, sg in (("coarse sigma .01 (off .005)", sig), ("fine sigma .001 (off .0005)", sigma_grid(0.001, 0.0005))):
        mind, res = min_detected_eps(eps, sg, ts_f)
        print(f"   {label}: min detected beta0-1/2 = {mind};  " + ", ".join(f"{e}:{v:+.2e}" for e, v in res))
    mind, res = min_detected_eps(eps, sig, ts)
    print(f"   global coarse grid (t step .1): min detected beta0-1/2 = {mind};  " + ", ".join(f"{e}:{v:+.2e}" for e, v in res))

    # 3. S(T)
    print("\n[3] S(T) and N(T) on T = 1.0,1.5,..,40.0")
    Ts = [1.0 + 0.5 * k for k in range(79)]
    base = {}
    for m in (Model("chi4"), Model("o8c", beta0=0.75), Model("o8c", beta0=0.9), Model("ofe")):
        Ss, Ns, frac = [], [], 0.0
        for T in Ts:
            S, N = S_and_N(m, T)
            Ss.append(S)
            Ns.append(N)
            frac = max(frac, abs(N - round(N)))
        if m.kind == "chi4":
            base["S"], base["N"] = Ss, Ns
            direct = [sum(1 for g in z if g < T) for T in Ts]
            agree = all(round(N) == d for N, d in zip(Ns, direct))
            extra = f" N matches direct zero count: {agree}"
        else:
            dS = [abs(a - b) for a, b, T in zip(Ss, base["S"], Ts) if T > 11.0]
            dN = [round(a) - round(b) for a, b in zip(Ns, base["N"])]
            extra = f" max|S-S_chi4| (T>11) = {max(dS):.3f}; N-N_chi4 at T=40: {dN[-1]}"
        print(f"  {m.name():28s} max|S|={max(abs(x) for x in Ss):.3f} max|S|/log T={max(abs(x)/math.log(T) for x, T in zip(Ss, Ts) if T > 3):.3f}"
              f" max|N-round N|={frac:.1e};{extra}")
    nF = sum(1 for k in range(100) if math.pi * (2 * k + 1) / math.log(P_OFE) < 40.0)
    print(f"  ofe: expected extra zeros of F with 0<t<40: 2*{nF} = {2*nF}")
    print(f"\nelapsed {time.time()-t_start:.1f}s")


if __name__ == "__main__":
    main()
