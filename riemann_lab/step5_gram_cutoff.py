"""Step 5: truncated (Dirichlet-cutoff) Gram matrices versus the Pick matrix of the counterterm, L(s, chi_{-4}).

Numerical evidence only (no proof). Notation:

    H(s) = Gamma(s) (1/D(1 - 2s) - 1/D(1)),   C(alpha) = (1/2pi) int |H(1 - alpha + iy)|^2 dy,
    nodes a_j in (3/4, 1), c_j = 1 - a_j in (0, 1/4),
    Pick  P_jk = C((a_j + a_k)/2)             (a function of sigma = c_j + c_k only: a Hankel matrix),
    Gram  G_jk = (1/2pi) int H(c_j + iy) conj H(c_k + iy) dy   (PSD by construction).

D = L(., chi_{-4}) (true model) or D = L * R with a rational planted factor R (zeros rho0, conj rho0, optionally the
functional-equation mirror 1 - rho0, 1 - conj rho0; poles of R at Re w = 3 or Re w = -2, i.e. zeros of 1/D far
outside the strip 0 < Re s < 1/2, so they never matter).

Key identities (checked numerically below):

  (i)  Mellin-Parseval:  (1/2pi) int Gamma(c + iy) Gamma(c' - iy) x^{-iy} dy = Gamma(c + c') x^c / (1 + x)^{c + c'}.
  (ii) Truncated Gram.  H_N(s) = Gamma(s) (sum_{n <= N} b_n n^{-(1-2s)} - 1/L(1)), b_n = mu(n) chi(n) [e^{-n t}].
       Absorbing -1/L(1) into b_1, (i) gives the closed Hankel form
           G_N[j, k] = g_N(c_j + c_k),   g_N(sigma) = Gamma(sigma) sum_{m, n <= N} (b_m/m)(b_n/n) r_mn^sigma = Gamma(sigma) sum b_m b_n (mn)^{2 sigma - 1} / (m^2 + n^2)^sigma,
           r_mn = (mn)^2 / (m^2 + n^2).
       So G_N is PSD AND Hankel; if g_N(sigma) -> C(1 - sigma/2) then G_N -> P.
  (iii) Contour shift. G_jk - P_jk = -/+ sum of residues of F(s) = H(s) H(sigma - s) between Re s = c_j and
       Re s = (c_j + c_k)/2. With no pole of H in 0 < Re s < 1/4 (true L under GRH; all zeros of L(chi_{-4}) below
       height 120 are on the line) G = P exactly. A planted zero beta0 + i gamma0 gives a pole at
       s0 = (1 - rho0)/2, Re s0 = 1 - alpha*, alpha* = (1 + beta0)/2; then P - G is supported on the pairs that
       straddle alpha*, with (P - G)_jk = -/+ 2 Re(R0 H(sigma - s0)) (R0 = Res_{s0} H).
  (iv) Functional equation. Lambda(w) = (4/pi)^{(w+1)/2} Gamma((w+1)/2) L(w, chi_{-4}) = Lambda(1 - w) (chi_{-4} odd,
       root number 1). In s (w = 1 - 2s), w -> 1 - w is s -> 1/2 - s (not s -> -s): the mirror of the line
       Re s = c is Re s = 1/2 - c in (1/4, 1/2), i.e. alpha = 1/2 + c in (1/2, 3/4).
"""
from __future__ import annotations

import math
from functools import lru_cache

import mpmath as mp
import numpy as np
from scipy.special import loggamma, gamma as Gamma

from . import t3_pick as T

K_TRUE = float(T.inv_L1("chi4").real)       # 1/L(1, chi_{-4}) = 4/pi
Y_DEFAULT = 45.0
_GL = {n: np.polynomial.legendre.leggauss(n) for n in (16, 24, 32)}


# ------------------------------------------------------------------ (i) Mellin-Parseval closed form
def parseval_closed(c: float, c2: float, x: float) -> float:
    return float(Gamma(c + c2) * x ** c / (1 + x) ** (c + c2))


def parseval_quad(c: float, c2: float, x: float, Y: float = 60.0, width: float = 0.25) -> complex:
    """Composite 24-point Gauss-Legendre on [-Y, Y] with panels graded towards y = 0 (poles of Gamma at distance c)."""
    y, wt = _nodes([(0.0, min(c, c2))], Y, width=width)
    f = np.exp(loggamma(c + 1j * y) + loggamma(c2 - 1j * y) - 1j * y * math.log(x))
    return complex(np.sum(wt * f) / (2 * math.pi))


# ------------------------------------------------------------------ (iv) functional equation
def fe_defect(w: complex) -> float:
    with mp.workdps(25):
        L = lambda z: mp.dirichlet(z, [0, 1, 0, -1])
        lam = lambda z: (4 / mp.pi) ** ((z + 1) / 2) * mp.gamma((z + 1) / 2) * L(z)
        a, b = lam(mp.mpc(w)), lam(1 - mp.mpc(w))
        return float(abs(a - b) / abs(a))


# ------------------------------------------------------------------ coefficients mu(n) chi_{-4}(n)
@lru_cache(maxsize=None)
def mobius_chi4(N: int) -> np.ndarray:
    """b[n] = mu(n) chi_{-4}(n) for 0 <= n <= N (b[0] = 0)."""
    mu = np.ones(N + 1, dtype=np.int64)
    mu[0] = 0
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    for p in np.nonzero(sieve)[0]:
        mu[p::p] *= -1
        mu[p * p::p * p] = 0
    chi = np.zeros(N + 1, dtype=np.int64)
    n = np.arange(N + 1)
    chi[n % 4 == 1] = 1
    chi[n % 4 == 3] = -1
    return (mu * chi).astype(float)


def coeffs(N: int, t: float = 0.0, K: float = K_TRUE):
    """(n, v_n = btilde_n / n) over the support, btilde_1 = b_1 e^{-t} - K (the constant term absorbed)."""
    b = mobius_chi4(N).copy()
    if t:
        b = b * np.exp(-t * np.arange(N + 1))
    b[1] -= K
    n = np.nonzero(b)[0]
    return n.astype(float), b[n] / n


def g_trunc(sigmas, Ns, t: float = 0.0, chunk: int = 256) -> np.ndarray:
    """g_N(sigma) for every sigma in `sigmas` and every N in `Ns` (ascending), in one pass:
    S(N) = sum_{m <= N} v_m (v_m r_mm^s + 2 sum_{n < m} v_n r_mn^s). Returns array [len(Ns), len(sigmas)]."""
    sig = np.asarray(sigmas, dtype=float)
    Ns = sorted(int(x) for x in Ns)
    n, v = coeffs(Ns[-1], t)
    T_m = np.zeros((len(n), len(sig)))
    for i0 in range(0, len(n), chunk):
        i1 = min(i0 + chunk, len(n))
        m, vm = n[i0:i1], v[i0:i1]
        nn, vn = n[:i1], v[:i1]
        lr = 2 * np.log(m[:, None] * nn[None, :]) - np.log(m[:, None] ** 2 + nn[None, :] ** 2)
        wgt = np.where(np.arange(i1)[None, :] < np.arange(i0, i1)[:, None], 2.0,
                       np.where(np.arange(i1)[None, :] == np.arange(i0, i1)[:, None], 1.0, 0.0))
        A = wgt * vn[None, :]
        for k, s in enumerate(sig):
            T_m[i0:i1, k] = vm * np.sum(A * np.exp(s * lr), axis=1)
    cum = np.cumsum(T_m, axis=0)
    idx = [np.searchsorted(n, N, side="right") - 1 for N in Ns]
    return Gamma(sig)[None, :] * cum[idx]


def hankel(fun_sigma, cs) -> np.ndarray:
    """M_jk = fun(c_j + c_k) with exact keys."""
    cs = np.asarray(cs, dtype=float)
    S = cs[:, None] + cs[None, :]
    keys = sorted({float(x) for x in S.ravel()})
    val = dict(zip(keys, fun_sigma(keys)))
    return np.vectorize(lambda x: val[float(x)])(S)


# ------------------------------------------------------------------ models
class GModel:
    """D = L(chi_{-4}) R; planted zeros rho0 = beta0 +- i gamma0 (and the FE mirror 1 - beta0 +- i gamma0)."""

    def __init__(self, beta0: float | None = None, gamma0: float = 8.0, mirror: bool = False):
        self.beta0, self.gamma0, self.mirror = beta0, gamma0, mirror
        self.zeros, self.rpoles = [], []
        if beta0 is not None:
            zs = [complex(beta0, gamma0), complex(beta0, -gamma0)]
            if mirror:
                zs += [1 - zs[0], 1 - zs[1]]
            for z in zs:
                self.zeros.append(z)
                self.rpoles.append(complex(3.0 if z.real > 0.5 else -2.0, z.imag))
        self.name = "true" if beta0 is None else f"planted({beta0:g}{',mirror' if mirror else ''})"
        self.astar = None if beta0 is None else (1 + beta0) / 2
        self.K = K_TRUE / complex(self.R(np.array([1.0 + 0j]))[0]).real

    def R(self, w):
        w = np.asarray(w, dtype=complex)
        f = np.ones_like(w)
        for z, p in zip(self.zeros, self.rpoles):
            f = f * (w - z) / (w - p)
        return f

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        w = 1 - 2 * s
        return np.exp(loggamma(s)) * (1 / (T.L_values("chi4", w) * self.R(w)) - self.K)

    def H_trunc(self, s, N: int, t: float = 0.0, chunk: int = 256):
        """Gamma(s) (sum_{n<=N} b_n e^{-nt} n^{-w} / R(w) - K): the true-L Dirichlet cutoff times the planted 1/R."""
        s = np.asarray(s, dtype=complex).ravel()
        w = 1 - 2 * s
        b = mobius_chi4(N)
        if t:
            b = b * np.exp(-t * np.arange(N + 1))
        n = np.nonzero(b)[0]
        ln, bn = np.log(n.astype(float)), b[n]
        out = np.zeros(len(s), dtype=complex)
        for i in range(0, len(s), chunk):
            out[i:i + chunk] = np.exp(-w[i:i + chunk, None] * ln[None, :]) @ bn
        return np.exp(loggamma(s)) * (out / self.R(w) - self.K)

    def poles(self):
        """Poles p of H in 0 < Re s < 1/2: planted (1 - z)/2 and genuine 1/4 - i gamma/2 (|gamma| <= 120)."""
        ps = [(1 - z) / 2 for z in self.zeros]
        ps += [complex(0.25, -g / 2) for g in T.true_zeros("chi4")]
        return ps

    def peaks(self, c: float, Y: float):
        return [(p.imag, abs(c - p.real)) for p in self.poles() if abs(p.imag) < Y]

    def residue(self, p: complex, r: float = 1e-3, n: int = 64) -> complex:
        th = 2 * math.pi * np.arange(n) / n
        z = p + r * np.exp(1j * th)
        return complex(np.mean(self.H(z) * r * np.exp(1j * th)))


def _nodes(peaks, Y: float = Y_DEFAULT, width: float = 0.5, n_gl: int = 24):
    pts = set(np.arange(-Y, Y + 1e-12, width).round(12).tolist())
    for y0, d in peaks:
        d = max(d, 1e-9)
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        if -Y < y0 < Y:
            pts.add(y0)
    e = np.array(sorted(pts))
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    wt = ((b - a)[:, None] / 2 * wg[None, :]).ravel()
    return y, wt


def line_inner(Hf, peaks_f, c1: float, c2: float, Y: float = Y_DEFAULT, n_gl: int = 24) -> float:
    """(1/2pi) int H(c1 + iy) conj H(c2 + iy) dy (real for real-coefficient H)."""
    y, wt = _nodes(peaks_f(c1, Y) + peaks_f(c2, Y), Y, n_gl=n_gl)
    v = Hf(c1 + 1j * y) * np.conj(Hf(c2 + 1j * y))
    return float(np.sum(wt * v).real / (2 * math.pi))


def C_line(model: GModel, c: float, **kw) -> float:
    """C at alpha = 1 - c, i.e. (1/2pi) int |H(c + iy)|^2 dy."""
    return line_inner(model.H, model.peaks, c, c, **kw)


def pick_matrix(model: GModel, cs) -> np.ndarray:
    return hankel(lambda ks: [C_line(model, k / 2) for k in ks], cs)


def gram_matrix(model: GModel, cs, Hf=None, Y: float = Y_DEFAULT, n_gl: int = 24) -> np.ndarray:
    """G_jk = (1/2pi) int Hf(c_j + iy) conj Hf(c_k + iy) dy on one common graded node set (PSD up to rounding)."""
    Hf = model.H if Hf is None else Hf
    cs = list(map(float, cs))
    best: dict = {}
    for c in cs:                                  # one graded cluster per pole, at the smallest line distance
        for y0, d in model.peaks(c, Y):
            best[y0] = min(d, best.get(y0, math.inf))
    y, wt = _nodes(list(best.items()), Y, n_gl=n_gl)
    V = np.array([Hf(c + 1j * y) for c in cs])
    return ((V * wt[None, :]) @ np.conj(V).T).real / (2 * math.pi)


def residue_prediction(model: GModel, cj: float, ck: float) -> float:
    """Predicted G_jk - P_jk from (iii): poles of F(s) = H(s) H(sigma - s) strictly between Re s = cj and cbar."""
    sig = cj + ck
    cb = sig / 2
    lo, hi = min(cj, cb), max(cj, cb)
    orient = 1.0 if cj < cb else -1.0
    tot = 0j
    for p in model.poles():
        Rp = None
        for q, sgn in ((p, 1.0), (sig - p, -1.0)):
            if lo < q.real < hi:
                Rp = model.residue(p) if Rp is None else Rp
                tot += sgn * Rp * complex(model.H(np.array([sig - p]))[0])
    return float(-orient * tot.real)


def min_scaled_eig(M: np.ndarray) -> float:
    d = 1 / np.sqrt(np.abs(np.diag(M)))
    return float(np.linalg.eigvalsh(M * d[:, None] * d[None, :])[0])


# ------------------------------------------------------------------ experiment driver (docs/plans/step5-gram-cutoff)
NODE_SETS = {
    "lin(0.80..0.98,7)": np.linspace(0.80, 0.98, 7),
    "u(0.77..0.98,8)": T.u_nodes(0.77, 0.98, 8),
    "u(0.751..0.95,8)": T.u_nodes(0.751, 0.95, 8),
    "straddle0.9(+-.004,.012,.035)": 0.9 + np.array([-0.035, -0.012, -0.004, 0.005, 0.013, 0.036]),
    "straddle0.85(+-.004,.012,.035)": 0.85 + np.array([-0.035, -0.012, -0.004, 0.005, 0.013, 0.036]),
}


def _relerr(A, B):
    return float(np.max(np.abs(A - B)) / np.max(np.abs(B)))


def run(stages=("checks", "conv", "matrices", "scan", "mirror"), N_max: int = 100000):
    """Each stage writes docs/plans/step5-gram-cutoff/results_<stage>.json."""
    import json
    import time
    from pathlib import Path
    t0 = time.time()
    log = lambda msg: print(f"{msg} [{time.time() - t0:.0f}s]", flush=True)
    d = Path(__file__).resolve().parents[1] / "docs" / "plans" / "step5-gram-cutoff"
    d.mkdir(parents=True, exist_ok=True)

    def save(stage, obj):
        (d / f"results_{stage}.json").write_text(json.dumps(obj, indent=1, default=lambda o: o.tolist()
                                                           if hasattr(o, "tolist") else str(o)))
    true = GModel()
    models = [true, GModel(0.8), GModel(0.7)]
    if "checks" in stages:
        out = {"parseval": [(c, c2, x, parseval_closed(c, c2, x), parseval_quad(c, c2, x).real)
                            for c, c2, x in [(0.1, 0.2, 0.5), (0.05, 0.15, 3.0), (0.2, 0.24, 1.0), (0.02, 0.2, 10.0)]],
               "fe_defect": [fe_defect(w) for w in (0.3 + 5j, 0.8 - 2j, 0.6 + 20j)]}
        save("checks", out)
        log("checks done")
    if "conv" in stages:                 # g_N(sigma) -> C(1 - sigma/2), sharp and Abel cutoffs
        sig = [0.1, 0.2, 0.3, 0.4, 0.46, 0.49]
        Cs = np.array([C_line(true, s / 2) for s in sig])
        Ns = [100, 300, 1000, 3000, 10000, 30000, N_max]
        g = g_trunc(sig, Ns)
        out = {"sigma": sig, "C": Cs, "N": Ns, "sharp_err": g - Cs[None, :]}
        log("sharp done")
        ab = []
        for t in (1e-2, 3e-3, 1e-3, 3e-4):
            Nt = int(min(N_max, math.ceil(36 / t)))
            ab.append((t, Nt, g_trunc(sig, [Nt], t=t)[0] - Cs))
        out["abel"] = ab
        save("conv", out)
        log("abel done")
    if "matrices" in stages:
        mats = {}
        for name, a in NODE_SETS.items():
            cs = 1 - np.asarray(a)
            e = {"alpha": a}
            GN = {N: hankel(lambda ks, N=N: g_trunc(ks, [N])[0], cs) for N in (1000, 10000, 30000)}
            GA = hankel(lambda ks: g_trunc(ks, [36000], t=1e-3)[0], cs)
            for m in models:
                P = pick_matrix(m, cs)
                G = gram_matrix(m, cs)
                r = {"minEig_P": min_scaled_eig(P), "minEig_G": min_scaled_eig(G), "relerr_G_vs_P": _relerr(G, P)}
                if m.beta0 is not None:
                    D = np.array([[residue_prediction(m, cj, ck) for ck in cs] for cj in cs])
                    r["relerr_(G-P)_vs_residue"] = float(np.max(np.abs((G - P) - D)) /
                                                         max(np.max(np.abs(G - P)), 1e-300))
                    strad = [(j, k) for j in range(len(cs)) for k in range(j + 1, len(cs))
                             if (a[j] - m.astar) * (a[k] - m.astar) < 0]
                    r["n_straddling"] = len(strad)
                    r["P-G_straddling_scaled"] = [float((P - G)[j, k] / math.sqrt(P[j, j] * P[k, k]))
                                                  for j, k in strad]
                    Ht = {N: gram_matrix(m, cs, Hf=lambda s, N=N: m.H_trunc(s, N)) for N in (1000, 10000)}
                    r["multiplier_trunc"] = {N: {"minEig": min_scaled_eig(M), "relerr_vs_G": _relerr(M, G),
                                                 "relerr_vs_P": _relerr(M, P)} for N, M in Ht.items()}
                r["dirichlet_trunc"] = {N: {"minEig": min_scaled_eig(M), "relerr_vs_P": _relerr(M, P)}
                                        for N, M in GN.items()}
                r["abel_t1e-3_N36000"] = {"minEig": min_scaled_eig(GA), "relerr_vs_P": _relerr(GA, P)}
                e[m.name] = r
                log(f"{name} {m.name}: {r}")
            mats[name] = e
            save("matrices", mats)
    if "scan" in stages:                 # sign of P - G on straddling pairs via the (validated) residue formula
        scan = {}
        for m in models[1:]:
            vals = []
            for d1 in np.geomspace(0.002, 0.12, 14):
                for d2 in np.geomspace(0.002, 0.08, 14):
                    aj, ak = m.astar + d1, m.astar - d2
                    if not (0.7505 < ak and aj < 0.9995) or abs(d1 - d2) < 1e-4:
                        continue
                    D = -residue_prediction(m, 1 - aj, 1 - ak)
                    scale = math.sqrt(C_line(m, 1 - aj) * C_line(m, 1 - ak))
                    vals.append((float(aj), float(ak), D, D / scale))
            scan[m.name] = {"pairs": len(vals), "P-G>0": int(sum(v[2] > 0 for v in vals)),
                            "min_scaled": min(v[3] for v in vals), "max_scaled": max(v[3] for v in vals),
                            "neg_examples": [v for v in vals if v[2] < 0][:6], "all": vals}
            log(f"scan {m.name}: {scan[m.name]['pairs']} pairs, {scan[m.name]['P-G>0']} positive")
        save("scan", scan)
    if "mirror" in stages:               # task 2: FE-mirror lines c and 1/2 - c
        cs0 = [0.05, 0.08, 0.15, 0.2]       # avoid Re s = 0.1, 0.4 (planted poles for beta0 = 0.8)
        allc = cs0 + [0.5 - c for c in cs0]
        mir = {}
        for m in (true, GModel(0.8, mirror=True)):
            G = gram_matrix(m, allc)
            rows = []
            for j in range(8):
                for k in range(j + 1, 8):
                    cj, ck = allc[j], allc[k]
                    if (cj < 0.25) == (ck < 0.25):
                        continue
                    sg = cj + ck
                    if abs(sg - 0.5) < 1e-12:
                        rows.append((cj, ck, float(G[j, k]), None, None, None))
                        continue
                    Pjk = C_line(m, sg / 2)
                    rows.append((cj, ck, float(G[j, k]), Pjk, Pjk - float(G[j, k]), -residue_prediction(m, cj, ck)))
            mir[m.name] = {"minEig_G8": min_scaled_eig(G), "rows": rows}
            log(f"mirror {m.name}: minEig {mir[m.name]['minEig_G8']}")
        save("mirror", mir)


if __name__ == "__main__":
    import sys
    run(tuple(sys.argv[1:]) if len(sys.argv) > 1 else ("checks", "conv", "matrices", "scan", "mirror"))
