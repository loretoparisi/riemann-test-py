"""Step 4 Track 3, task `kernel2`: search for a "second positive kernel" (numerical evidence, not proof).

Question. Is there a positivity statement built from the counterterm C(alpha) or from f_chi whose positivity is NOT
derived from GRH (ideally: proved unconditionally) and which is nevertheless violated by planted off-line zeros?

Notation (`t3_pick`). H(s) = Gamma(s)(1/D(1-2s) - 1/D(1)); C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy.
f = inverse Mellin transform of H from the line Re s = c0 = 0.03 (left of every pole of H):
    f(x) = (1/2pi) int H(c0+iy) x^(-c0-iy) dy,
which for a genuine L-function is f_chi(x) = sum mu chi(n)/n e^(-x/n^2) - e^(-x)/L(1) (cross-checked below); for a
planted model D it is the same analytic object (D is not a Dirichlet series, so there is no Moebius formula).
A zero rho of D with Re rho = beta gives a pole of H at s_rho = (1-rho)/2 with residue r_rho = -Gamma(s_rho)/(2 D'(rho)).
Contour shift (unconditional): for alpha < alpha* = (1+beta)/2 the line Re s = 1-alpha lies to the right of s_rho, and
    C(alpha) = int_0^oo |g|^2 x^(1-2alpha) dx,   g = f + R,   R(x) = sum_rho r_rho x^(-s_rho),
while for alpha > alpha*: C(alpha) = int_0^oo |f|^2 x^(1-2alpha) dx. Near alpha*: C ~ sum |r_rho|^2 / (2|alpha-alpha*|).

Candidates (see results/track3/kernel2.md for the verdicts).
 K1  N_T(alpha) = int_0^T |f|^2 x^(1-2alpha) dx. Laplace transform of the positive density |f(e^u)|^2 e^(2u) 1_{u<log T}
     in the variable 2alpha: Pick PSD on every node set, for every model. Unconditional, and therefore blind.
 K2  Delta_T = C - N_T. Under GRH Delta_T = int_T^oo |f|^2 x^(1-2alpha) (Laplace of a positive density: Pick PSD).
     Planted: on alpha > alpha* still int_T^oo |f|^2 (blind there); on alpha < alpha* Delta_T is the Laplace transform of
     |g|^2 - |f|^2 1_{x<T}, which is a positive density iff |g| >= |f| on (0, T). By uniqueness of the bilateral Laplace
     transform (and Bernstein-Widder for exponentially convex functions), Delta_T is exponentially convex on the left
     side iff T <= T_crit := inf{x : |g(x)| < |f(x)|}. So K2 detects zeros on one side only once T > T_crit, and its
     1 x 1 version (Delta_T >= 0 for all T) is exactly the Lean criterion `grh_iff_counterterm`: GRH-equivalent.
 K3  (a) Hankel of (forward differences of) C at a single alpha = Pick matrix on a small equally spaced cluster: inside a
     zero-free interval C is unconditionally Laplace there, so blind. (b) Two-variable Gram kernel
     N_T((a+b)/2 + i(s-t)/2) = <x^(-a-is) f, x^(-b-it) f>: Gram matrix, unconditional, blind.
 K4  E(alpha) = C(alpha) - sum_{|gamma|<=Tz} |r_gamma|^2 / (2(alpha - 3/4)) (residue sum of the on-line zeros) and the
     planted analogue that also removes the planted singular part.
 K5  (a) Lagarias-type Loewner kernel of F(z) = xi'/xi(1/2 + z, chi) on real nodes x_j > 1/2 (absolutely convergent
     Dirichlet-series region): L_jk = (F(x_j) + F(x_k))/(x_j + x_k). GRH => F is positive real => L PSD; conversely PSD on
     all finite subsets of an interval => (Pick + analytic continuation) F positive real => GRH. GRH-equivalent.
     (b) Euler-product (Bochner) kernel K((chi,t),(chi',t')) = -(L'/L)(sigma + i(t-t'), chi conj chi') for sigma > 1:
     a Gram matrix of Lambda(n) n^-sigma, PROVED unconditionally (uses the Euler product). Planted models are not Euler
     products, so their failure is tested against an on-line planted control (beta0 = 1/2).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.special import digamma, loggamma

from . import t3_pick as P

OUT = Path(__file__).resolve().parents[1] / "results" / "track3"
C0 = 0.03
PLANTED = [(0.8, 0.0), (0.6, 0.0), (0.7, 6.0), (0.55, 10.0)]
CONTROL = (0.5, 8.0)                 # planted ON the line: GRH-compatible control (not an L-function either)
TS = (10.0, 100.0, 1000.0)


def models():
    out = {"chi4": P.Model("chi4")}
    for b, g in PLANTED:
        m = P.Model("chi4", [(b, g)])
        out[m.name] = m
    m = P.Model("chi4", [CONTROL])
    out[m.name] = m
    return out


def alpha_star(model):
    return min(((1 + b) / 2 for b, _ in model.planted if b > 0.5), default=None)


# ------------------------------------------------------------------ f by inverse Mellin, residues, g = f + R
def _yquad(model, c0=C0, Y=45.0, width=0.5, n_gl=24):
    e = P._panels(1 - c0, model, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = P._GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    w = (((b - a)[:, None] / 2) * wg[None, :]).ravel()
    return y, w


def f_values(model, x, c0=C0, Y=45.0, n_gl=24, chunk=256):
    """f(x) = (1/2pi) int H(c0+iy) x^(-c0-iy) dy (composite Gauss-Legendre)."""
    y, w = _yquad(model, c0, Y, n_gl=n_gl)
    s = c0 + 1j * y
    hw = model.H(s) * w / (2 * math.pi)
    lx = np.log(np.asarray(x, float))
    out = np.empty(len(lx), complex)
    for i in range(0, len(lx), chunk):
        out[i:i + chunk] = np.exp(-np.outer(lx[i:i + chunk], s)) @ hw
    return out


def Dprime(model, rho, h=1e-3):
    """D'(rho) by a 4-point central difference (error ~ h^4)."""
    w = np.array([rho - 2 * h, rho - h, rho + h, rho + 2 * h])
    v = model.D(w)
    return complex((v[0] - 8 * v[1] + 8 * v[2] - v[3]) / (12 * h))


def planted_poles(model):
    """[(rho, s_rho, r_rho)] for the planted zeros (both rho and conj rho when gamma > 0)."""
    out = []
    for b, g in model.planted:
        rhos = [complex(b, 0)] if g == 0 else [complex(b, g), complex(b, -g)]
        for rho in rhos:
            s = (1 - rho) / 2
            Lr = complex(P.L_values(model.label, np.array([rho]))[0])
            fac = P.Model(model.label, [(bb, gg) for bb, gg in model.planted if (bb, gg) != (b, g)]).factor(
                np.array([rho]))[0]
            if g == 0:
                dfac = 1 / (b - 3.0)
            else:
                r0, a = complex(b, g), complex(3.0, g)
                other = r0.conjugate() if abs(rho - r0) < 1e-12 else r0
                dfac = (rho - other) / ((rho - a) * (rho - a.conjugate()))
            Dp = Lr * complex(fac) * dfac
            out.append((rho, s, complex(-np.exp(loggamma(s)) / (2 * Dp))))
    return out


def online_residues(model, T=60.0):
    """[(gamma, r_gamma)] for the true zeros 1/2 + i gamma of L, |gamma| <= T: residue of H at s = 1/4 - i gamma/2."""
    out = []
    for g in P.true_zeros(model.label, T):
        rho = complex(0.5, g)
        s = (1 - rho) / 2
        out.append((g, complex(-np.exp(loggamma(s)) / (2 * Dprime(model, rho)))))
    return out


def R_values(model, x):
    x = np.asarray(x, float)
    tot = np.zeros(len(x), complex)
    for _, s, r in planted_poles(model):
        tot += r * np.exp(-s * np.log(x))
    return tot


# ------------------------------------------------------------------ u-grid for N_T
def u_grid(Ts=TS, u0=-12.0, width=0.2, n=16):
    edges = set(np.arange(u0, math.log(max(Ts)) + 1e-12, width).round(12).tolist())
    edges |= {math.log(T) for T in Ts}
    e = np.array(sorted(edges))
    xg, wg = np.polynomial.legendre.leggauss(n)
    a, b = e[:-1], e[1:]
    u = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    w = (((b - a)[:, None] / 2) * wg[None, :]).ravel()
    return u, w


class Trunc:
    """N_T(alpha) = int_{u < log T} |f(e^u)|^2 e^((2-2alpha)u) du on a fixed Gauss-Legendre u-grid."""

    def __init__(self, model, Ts=TS, **kw):
        self.u, self.w = u_grid(Ts)
        self.f = f_values(model, np.exp(self.u), **kw)
        self.f2 = np.abs(self.f) ** 2

    def N(self, alpha, T):
        m = self.u < math.log(T) + 1e-12
        return float(np.sum(self.w[m] * self.f2[m] * np.exp((2 - 2 * alpha) * self.u[m])))

    def Nc(self, z, T):
        """complex argument z = alpha + i tau (two-variable kernel K3b)."""
        m = self.u < math.log(T) + 1e-12
        return complex(np.sum(self.w[m] * self.f2[m] * np.exp((2 - 2 * z) * self.u[m])))


# ------------------------------------------------------------------ helpers
_CC: dict = {}


def Cval(model, a):
    k = (model.name, round(float(a), 13))
    if k not in _CC:
        _CC[k] = P.counterterm(model, float(a))
    return _CC[k]


def verdict(lmin, err):
    if lmin >= err:
        return "PSD within error"
    if lmin <= -err:
        return "negative beyond error"
    return "inconclusive"


def pick_report(F, nodes, rel_err):
    """scaled lambda_min and verdict; error level = n * (relative entry error) (perturbation of D^-1/2 P D^-1/2)."""
    Pm = P.pick(F, nodes)
    d = np.diag(Pm)
    if np.any(d <= 0):
        return {"lmin": None, "diag_min": float(d.min()), "verdict": "negative beyond error (diagonal <= 0)"}
    lm = float(P.scaled_eigs(Pm)[0])
    err = len(nodes) * rel_err
    return {"lmin": lm, "err": err, "verdict": verdict(lm, err) if lm < err else "PSD within error"}


def node_sets(model):
    s = {"straddle": P.u_nodes(0.755, 0.985, 8)}
    a = alpha_star(model)
    if a is not None:
        s["left"] = P.u_nodes(0.7505 + 0.25 * (a - 0.75), a - 0.15 * (a - 0.75), 6)
        s["right"] = P.u_nodes(a + 0.1 * (1 - a), 0.985, 6)
    return s


# ------------------------------------------------------------------ K5: Lagarias Loewner and Euler-product kernels
def xi_log_deriv(model, z, h=1e-4):
    """F(z) = xi'/xi(1/2 + z) for chi4 (odd, q = 4), plus 1/(s - rho') over the symmetric planted quadruple."""
    s = 0.5 + np.asarray(z, complex)
    Lp = (P.L_values("chi4", s + h) - P.L_values("chi4", s - h)) / (2 * h)
    F = 0.5 * math.log(4 / math.pi) + 0.5 * digamma((s + 1) / 2) + Lp / P.L_values("chi4", s)
    for b, g in model.planted:
        for rho in {complex(b, g), complex(b, -g), complex(1 - b, g), complex(1 - b, -g)}:
            F = F + 1 / (s - rho)
    return F


def loewner(model, xs):
    F = np.real(xi_log_deriv(model, np.asarray(xs, float)))
    xs = np.asarray(xs, float)
    return (F[:, None] + F[None, :]) / (xs[:, None] + xs[None, :])


def euler_kernel(model, sigma, ts):
    """Block matrix [[Z, P], [P^*, Z]] with Z = -zeta_2'/zeta_2, P = -D'/D at sigma + i(t_j - t_k); zeta_2 = L(chi_0 mod 4)."""
    ts = np.asarray(ts, float)
    dt = ts[:, None] - ts[None, :]
    w = sigma + 1j * dt
    h = 1e-5

    def logd(Df):
        return -(Df(w + h) - Df(w - h)) / (2 * h) / Df(w)
    z2 = lambda v: P.L_values("zeta", v.ravel()).reshape(v.shape) * (1 - 2.0 ** (-v))
    Dm = lambda v: model.D(v.ravel()).reshape(v.shape)
    Z, Pm = logd(z2), logd(Dm)
    return np.block([[Z, Pm], [Pm.conj().T, Z]])


# ------------------------------------------------------------------ main
def run():
    t0 = time.time()
    res = {"C0": C0, "Ts": TS, "planted": PLANTED, "control": CONTROL, "models": {}}
    # f cross-check against the Moebius sum (chi4) and quadrature/line stability
    from . import s34_constants as S
    xs = np.array([0.5, 3.0, 20.0, 150.0])
    m0 = P.Model("chi4")
    fm = f_values(m0, xs)
    fmob = S.f_values("chi4", xs)
    res["f_check"] = {"x": xs.tolist(), "inverse_mellin": fm.real.tolist(), "mobius": np.real(fmob).tolist(),
                      "max_abs_diff": float(np.max(np.abs(fm - fmob)))}
    ms = models()
    xs2 = np.exp(np.linspace(-6, math.log(1000), 40))
    for name, m in ms.items():
        r = {"alpha_star": alpha_star(m)}
        print(name, time.time() - t0, flush=True)
        fa = f_values(m, xs2)
        fb = f_values(m, xs2, c0=0.06, Y=55.0, n_gl=32)
        r["f_err"] = float(np.max(np.abs(fa - fb) / np.maximum(np.abs(fa), 1e-3)))
        tr = Trunc(m)
        # C error estimate at two nodes
        errs = []
        for a in (0.76, 0.93):
            c1 = Cval(m, a)
            c2 = P.counterterm(m, a, Y=55.0, n_gl=32)
            errs.append(abs(c2 / c1 - 1))
        rel = max(max(errs), 1e-14) * 10 + 1e-13
        r["C_rel_err"] = rel
        # residues of planted zeros, and their check against the 1/|alpha - alpha*| singularity
        pp = planted_poles(m)
        r["planted_residues"] = [[str(rho), abs(rr)] for rho, _, rr in pp]
        if pp and alpha_star(m):
            a = alpha_star(m)
            A = sum(abs(rr) ** 2 for _, _, rr in pp) / 2
            sc = {}
            for sgn in (-1, 1):          # C = A/|d| + B + O(d): fit A from |d| = 1e-4, 2e-4
                d1, d2 = 1e-4, 2e-4
                c1_, c2_ = Cval(m, a + sgn * d1), Cval(m, a + sgn * d2)
                B = (c1_ * d1 - c2_ * d2) / (d1 - d2)
                sc["left" if sgn < 0 else "right"] = (c1_ - B) * d1 / A
            r["singular_check"] = sc            # fitted residue / predicted sum |r_rho|^2 / 2
            # g = f + R: check against a direct inverse Mellin from a line right of s_rho
            c1 = (1 - (a - 0.15 * (a - 0.75)))     # Re s of a left-side alpha
            gx = np.array([0.7, 5.0, 40.0])
            gd = f_values(m, gx, c0=c1)
            gc = f_values(m, gx) + R_values(m, gx)
            r["g_check_max_rel"] = float(np.max(np.abs(gd - gc) / np.abs(gd)))
        # K1, K2 Pick
        sets = node_sets(m)
        r["nodes"] = {k: v.tolist() for k, v in sets.items()}
        r["K1"], r["K2"], r["C_pick"] = {}, {}, {}
        for k, nodes in sets.items():
            r["C_pick"][k] = pick_report(lambda a: Cval(m, a), nodes, rel)
            for T in TS:
                r["K1"][f"{k}_T{T:g}"] = pick_report(lambda a: tr.N(a, T), nodes, 1e-13)
                # Delta_T error: abs error of C and N relative to Delta
                F = lambda a: Cval(m, a) - tr.N(a, T)
                vals = [F(a) for a in nodes]
                rel_d = max(rel * Cval(m, a) / abs(v) for a, v in zip(nodes, vals))
                r["K2"][f"{k}_T{T:g}"] = pick_report(F, nodes, rel_d)
        # K2: sign of Delta_T on the left side, T_crit from the densities
        if alpha_star(m) and pp:
            a = alpha_star(m)
            ug = np.linspace(-6, math.log(1e6), 6000)
            xg = np.exp(ug)
            fx = f_values(m, xg)
            gx = fx + R_values(m, xg)
            bad = np.abs(gx) < np.abs(fx)
            r["K2_Tcrit"] = float(xg[np.argmax(bad)]) if bad.any() else None
            # T_sign(alpha) = first T with N_T(alpha) > C(alpha), alpha on the left side
            w_u = np.gradient(ug)
            tsg = {}
            for al in np.linspace(0.752, a - 0.01, 4):
                cum = np.cumsum(w_u * np.abs(fx) ** 2 * np.exp((2 - 2 * al) * ug))
                c = Cval(m, al)
                idx = np.argmax(cum > c)
                tsg[f"{al:.4f}"] = float(xg[idx]) if cum[-1] > c else f"> 1e6 (N_1e6/C = {cum[-1] / c:.3f})"
            r["K2_Tsign"] = tsg
        # K3a: Pick on a small cluster (Hankel of forward differences), one cluster on each side of alpha*
        r["K3a"] = {}
        a = alpha_star(m) or 0.9
        for side, a0 in (("left", 0.75 + 0.6 * (a - 0.75)), ("right", a + 0.4 * (0.99 - a))):
            h = min(0.004, (a0 - 0.75) / 12)
            r["K3a"][side] = pick_report(lambda t: Cval(m, t), a0 + h * np.arange(5), rel)
        # K3b: two-variable Gram kernel at T = 100
        pts = [(al, s) for al in (0.76, 0.85, 0.95) for s in (0.0, 1.0, 3.0)]
        K = np.array([[tr.Nc((p[0] + q[0]) / 2 + 1j * (p[1] - q[1]) / 2, 100.0) for q in pts] for p in pts])
        d = 1 / np.sqrt(np.real(np.diag(K)))
        r["K3b_lmin"] = float(np.linalg.eigvalsh(K * d[:, None] * d[None, :])[0])
        # K4: C minus residue sums
        on = online_residues(m)
        A_on = sum(abs(rr) ** 2 for _, rr in on) / 2
        A_on += sum(abs(rr) ** 2 for rho, _, rr in pp if abs(rho.real - 0.5) < 1e-12) / 2   # on-line control
        A_pl = [(alpha_star(m), sum(abs(rr) ** 2 for _, _, rr in pp) / 2)] if pp and alpha_star(m) else []
        al4 = np.concatenate([P.u_nodes(0.7505, 0.99, 14)])
        E = []
        for al in al4:
            e1 = Cval(m, al) - A_on / (al - 0.75)
            e2 = e1 - sum(A / abs(al - s) for s, A in A_pl)
            E.append([float(al), e1, e2])
        r["K4"] = {"A_online": A_on, "n_zeros": len(on), "E": E}
        en = P.u_nodes(0.7505, 0.99, 8)
        Ef = lambda al: Cval(m, al) - A_on / (al - 0.75) - sum(A / abs(al - s) for s, A in A_pl)
        try:
            r["K4"]["pick_full_subtraction"] = pick_report(Ef, en, rel * 1e3)
        except Exception as ex:      # noqa: BLE001
            r["K4"]["pick_full_subtraction"] = str(ex)
        # K5a Lagarias Loewner on real nodes
        r["K5a"] = {}
        for lab, xs_ in (("sigma>1", np.linspace(0.55, 3.0, 8)), ("sigma>1_n12", np.linspace(0.55, 3.0, 12)),
                         ("near_line", np.linspace(0.05, 1.0, 10))):
            Lm = loewner(m, xs_)
            if np.any(np.diag(Lm) <= 0):
                r["K5a"][lab] = f"diagonal <= 0 (min {np.diag(Lm).min():.3g})"
                continue
            d = 1 / np.sqrt(np.diag(Lm))
            r["K5a"][lab] = float(np.linalg.eigvalsh(Lm * d[:, None] * d[None, :])[0])
        # K5b Euler-product kernel
        r["K5b"] = {}
        for sig in (1.05, 1.2):
            for tmax, n in ((20.0, 21), (40.0, 41)):
                Km = euler_kernel(m, sig, np.linspace(0, tmax, n))
                Km = (Km + Km.conj().T) / 2
                d = 1 / np.sqrt(np.real(np.diag(Km)))
                r["K5b"][f"sigma{sig}_t{tmax:g}"] = float(np.linalg.eigvalsh(Km * d[:, None] * d[None, :])[0])
        res["models"][name] = r
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "kernel2.json").write_text(json.dumps(res, indent=1, default=str))
    res["seconds"] = time.time() - t0
    (OUT / "kernel2.json").write_text(json.dumps(res, indent=1, default=str))
    return res


def run_small():
    """Well-conditioned (few-node) versions of K1, K3a, K5a, whose 6-8 node lambda_min sit at round-off in double
    for every model (in mpmath the K5a pair plant chi4 + (0.7,6) is genuinely negative, -6.7e-13 at 8 nodes; see
    tests/test_t3_kernel2.py):
    4 straddling nodes for N_T, 3-node clusters for C, 4 real nodes for the Loewner matrix."""
    res = {}
    for name, m in models().items():
        r = {}
        tr = Trunc(m)
        nodes = P.u_nodes(0.755, 0.985, 4)
        r["K1_straddle4"] = {f"T{T:g}": pick_report(lambda a: tr.N(a, T), nodes, 1e-13) for T in TS}
        a = alpha_star(m) or 0.9
        r["K3a_3"] = {}
        for side, a0 in (("left", 0.75 + 0.6 * (a - 0.75)), ("right", a + 0.4 * (0.99 - a))):
            h = min(0.004, (a0 - 0.75) / 12)
            r["K3a_3"][side] = pick_report(lambda t: Cval(m, t), a0 + h * np.arange(3), 2e-12)
        r["K5a_4"] = {}
        for lab, xs_ in (("sigma>1", np.linspace(0.55, 3.0, 4)), ("sigma>1_wide", np.array([0.6, 1.2, 2.5, 5.0]))):
            Lm = loewner(m, xs_)
            d = 1 / np.sqrt(np.diag(Lm))
            r["K5a_4"][lab] = float(np.linalg.eigvalsh(Lm * d[:, None] * d[None, :])[0])
        res[name] = r
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "kernel2_small.json").write_text(json.dumps(res, indent=1, default=str))
    return res



# ------------------------------------------------------------------ cross-check of the remote candidates (run_extra)
TS_BIG = (1e3, 1e6, 1e9, 1e12)


def extra_models():
    out = {}
    for lab in ("chi4", "zeta"):
        out[lab] = P.Model(lab)
        for pl in ((0.8, 0.0), (0.7, 6.0)):
            m = P.Model(lab, [pl])
            out[m.name] = m
    for pl in ((0.6, 0.0), (0.55, 10.0)):
        m = P.Model("chi4", [pl])
        out[m.name] = m
    return out


def k1_onesided(model, xmax=1e12, n=3000):
    """Remote K1: Re f(x) >= -K x^(-1/4) for all x >= 1. Returns sup_x (-Re f) x^(1/4), sup_x |f| x^(1/4) on
    [1, xmax], A = sum_{|gamma|<=60} |r_gamma| (on-line residues: f = sum r_gamma x^(-1/4 + i gamma/2) + o(x^-1/4)
    under GRH), and the sign of the planted real residues (f ~ -R at infinity on the planted models)."""
    x = np.exp(np.linspace(0, math.log(xmax), n))
    f = f_values(model, x)
    w = x ** 0.25
    A = sum(abs(r) for _, r in online_residues(model))
    A += sum(abs(r) for rho, _, r in planted_poles(model) if abs(rho.real - 0.5) < 1e-12)
    neg = -f.real * w
    i = int(np.argmax(neg))
    out = {"A": A, "sup_neg": float(neg[i]), "x_at_sup_neg": float(x[i]), "sup_abs": float(np.max(np.abs(f) * w)),
           "ratio_sup_neg_over_A": float(neg[i] / A),
           "planted_real_residue_signs": [float(np.sign(r.real)) for rho, _, r in planted_poles(model)
                                          if abs(rho.imag) < 1e-12]}
    # the same statement for -D (same C, same zeros): f -> -f
    out["sup_neg_for_minus_D"] = float(np.max(f.real * w))
    # windowed sups in units of A: the x^(-1/4) regime (K ~ A) is reached only for large x
    win = {}
    for lo, hi in ((1.0, 1e3), (1e3, 1e6), (1e6, 1e9), (1e9, xmax)):
        mk = (x >= lo) & (x <= hi)
        if not mk.any():
            continue
        win[f"{lo:g}-{hi:g}"] = {"sup_neg/A": float(np.max(neg[mk]) / A), "sup_abs/A": float(np.max(np.abs(f[mk]) * w[mk]) / A),
                                 "sup_neg_minus_D/A": float(np.max(f.real[mk] * w[mk]) / A)}
    out["windows"] = win
    return out


def k2_bigT(model, nodes, Ts=TS_BIG, rel=None):
    """Remote K2 (= local K2): Pick(C) - Pick(N_T) = Pick(Delta_T) PSD, for T up to 1e12."""
    tr = Trunc(model, Ts=Ts)
    if rel is None:
        rel = 2e-12
    out = {}
    for T in Ts:
        F = lambda a: Cval(model, a) - tr.N(a, T)
        vals = [F(a) for a in nodes]
        rel_d = max(rel * Cval(model, a) / max(abs(v), 1e-300) for a, v in zip(nodes, vals))
        rep = pick_report(F, nodes, rel_d)
        rep["Delta_over_C_min"] = float(min(v / Cval(model, a) for a, v in zip(nodes, vals)))
        out[f"T{T:g}"] = rep
    return out


def neg_count(Cf, nodes, rel):
    """Remote K3: number of eigenvalues of the scaled Pick matrix below -(error level)."""
    ev = P.scaled_eigs(P.pick(Cf, nodes))
    return int(np.sum(ev < -len(nodes) * rel)), ev.tolist()


def run_extra():
    t0 = time.time()
    res = {"Ts": TS_BIG, "models": {}}
    for name, m in extra_models().items():
        print(name, round(time.time() - t0), flush=True)
        r = {"alpha_star": alpha_star(m)}
        errs = [abs(P.counterterm(m, a, Y=55.0, n_gl=32) / Cval(m, a) - 1) for a in (0.76, 0.93)]
        rel = max(max(errs), 1e-14) * 10 + 1e-13
        r["C_rel_err"] = rel
        r["K1_onesided"] = k1_onesided(m)
        sets = node_sets(m)
        r["K2_bigT"] = {k: k2_bigT(m, v, rel=rel) for k, v in sets.items() if k != "right"}
        nc, ev = neg_count(lambda a: Cval(m, a), sets["straddle"], rel)
        r["K3_negcount_straddle"] = {"n_neg": nc, "eigs": ev}
        res["models"][name] = r
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "kernel2_extra.json").write_text(json.dumps(res, indent=1, default=str))
    res["seconds"] = time.time() - t0
    (OUT / "kernel2_extra.json").write_text(json.dumps(res, indent=1, default=str))
    return res

if __name__ == "__main__":
    import sys
    a = sys.argv[1:]
    run_small() if "small" in a else run_extra() if "extra" in a else run()
