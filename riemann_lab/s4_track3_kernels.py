"""Step 4 Track 3: numerical tests of the candidate "second kernels" K1, K1', K2, K3 (numerical evidence, not proof).

Notation (docs/TESTS.md S3.3/S3.4, Track 3 literature notes). For a primitive chi (None = zeta) and a Dirichlet series
D(w) = L(w, chi) P(w), P(w) = prod_i (1 - 2^(a_i - w)) (P = 1: the true L; planted factors move zeros off the line),

    M_D(x) = sum_k (-x)^k / (k! D(2k+1)),   f_D(x) = M_D(x) - e^(-x)/D(1),
    H_D(s) = Gamma(s) (1/D(1 - 2s) - 1/D(1))   (Mellin transform of f_D on -1 < Re s < 0, unconditionally).

Zero (residue) expansion at large x: f_D(x) = sum_w c_w x^(-s_w) + O(e^-x), s_w = (1 - w)/2, c_w = Gamma(s_w)/(2 D'(w)),
over the zeros w of D (nontrivial zeros of L from the S3.4 cache, trivial zeros, zeros a_i + 2 pi i k/log 2 of P).

K1  (one-sided Landau-Ingham): Re f_chi(x) >= -K x^(-1/4) for x >= x0. Computed: m(X) = min_(x <= X) x^(1/4) Re f(x),
    the max, sign changes, for X up to 1e11, 12 characters (Re and Im for complex chi), planted controls on chi_-4.
K1' (Pick form): Psi_K(sigma) = Re H(sigma) + K Gamma(1/4 - sigma) + K' Gamma(1 + sigma) is the Mellin transform of
    g = Re f + K x^(-1/4) e^(-1/x) + K' x e^(-x); exponentially convex on (-1, 1/4) iff g >= 0 (Bernstein + uniqueness).
    Pick matrices [Psi_K((s_j + s_k)/2)] on nodes in (-1, 1/4), true vs planted.
K2  (cutoff domination): P - P^T >= 0 (Loewner) for every T, P_jk = C((a_j+a_k)/2), P^T_jk = N_T((a_j+a_k)/2),
    C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy, N_T(alpha) = int_0^T |f|^2 x^(1-2alpha) dx, nodes in (3/4, 1).
K3  (count): number of negative eigenvalues of diag-scaled Pick matrices of C vs the number of planted pole lines
    alpha* = (1 + Re a_i)/2 crossed by the node set.

Run:  python -m riemann_lab s4-track3-kernels [--quick]
      writes results/s4_track3/kernels.json and results/s4_track3_kernels_report.txt
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import time
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from . import hlr, s33_gram as G, s34_decay as Z
from .criteria import mobius_array

ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "results" / "s4_track3" / "kernels.json"
OUT_TXT = ROOT / "results" / "s4_track3_kernels_report.txt"
LOG2 = math.log(2.0)
XMAX = 1e11
XS = 60.0                 # power series below XS, zero expansion above
KMAX_P = 10               # planted zeros a + 2 pi i k / log 2, |k| <= KMAX_P (|Gamma| ~ e^(-pi |Im s|/2) beyond)

# planted controls on chi_-4
BETA_PAIR, TAU_PAIR = 0.7, 3.0             # pair factor: zeros 0.7 +- 3i (+ 2 pi i k / log 2), no real zero
BETA_REAL = 0.7                            # real factor: zero at 0.7 (+ 2 pi i k / log 2)
PLANTS = {
    "true": (),
    "pair_b0.7_t3": (complex(BETA_PAIR, TAU_PAIR), complex(BETA_PAIR, -TAU_PAIR)),
    "pair_b0.6_t3": (complex(0.6, TAU_PAIR), complex(0.6, -TAU_PAIR)),
    "real_b0.7": (complex(BETA_REAL, 0),),
}


def git_sha() -> str:
    try:
        return subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    except Exception:
        return "?"


# ====================================================================== the model D = L * P
class Model:
    """D(w) = L(w, chi) prod (1 - 2^(a - w)) in mpmath; zero expansion (s, c) arrays; exact small-x power series."""

    def __init__(self, label: str, factors=(), T: float = 200.0, n_trivial: int = 10, dps: int = 20,
                 refine_below: float = 0.0):
        self.label, self.factors, self.T, self.dps = label, tuple(complex(a) for a in factors), T, dps
        self.chi = Z.character(label)
        self.Lf, self.Ldf = hlr.L_of(self.chi), hlr.Ld_of(self.chi)
        with mp.workdps(dps):
            self.inv1 = mp.mpc(0) if self.chi is None and not self.factors else 1 / self.D(1)
            pos, neg = Z.zeros(label, T)
            rhos = [mp.mpc(0.5, g) for g in pos] + [mp.mpc(0.5, -g) for g in neg]
            if refine_below > 0:          # high-precision recompute: refine the low zeros at the working precision
                rhos = [mp.findroot(self.Lf, r) if abs(r.imag) < refine_below else r for r in rhos]
            s, c = [], []
            for r in rhos:
                sr = (1 - r) / 2
                s.append(sr)
                c.append(mp.gamma(sr) / (2 * self.Ldf(r) * self.P(r)))
            a0, m0 = (0, 1) if self.chi is None else (self.chi.parity, 0)
            for m in range(m0, m0 + n_trivial):
                w = mp.mpf(-a0 - 2 * m)
                sr = (1 - w) / 2
                s.append(sr)
                c.append(mp.gamma(sr) / (2 * self.Ldf(w) * self.P(w)))
            self.n_triv = n_trivial
            self.triv_start = len(s) - n_trivial
            self.planted_terms = []
            for i, a in enumerate(self.factors):
                for k in range(-KMAX_P, KMAX_P + 1):
                    w = mp.mpc(a) + 2j * mp.pi * k / mp.log(2)
                    dP = mp.log(2) * mp.fprod([1 - mp.mpf(2) ** (mp.mpc(b) - w) for j, b in enumerate(self.factors) if j != i])
                    sr = (1 - w) / 2
                    cc = mp.gamma(sr) / (2 * self.Lf(w) * dP)
                    s.append(sr)
                    c.append(cc)
                    self.planted_terms.append((sr, cc))
            self.s_mp, self.c_mp = s, c
        self.s = np.array([complex(v) for v in s])
        self.c = np.array([complex(v) for v in c])
        self.is_triv = np.zeros(len(s), bool)
        self.is_triv[self.triv_start:self.triv_start + n_trivial] = True
        self._series = None

    def P(self, w):
        return mp.fprod([1 - mp.mpf(2) ** (mp.mpc(a) - w) for a in self.factors]) if self.factors else mp.mpf(1)

    def D(self, w):
        if self.chi is None and w == 1:
            raise ZeroDivisionError
        return self.Lf(w) * self.P(w)

    def H(self, s):
        """Gamma(s)(1/D(1-2s) - 1/D(1)) at the current mp precision (s = 0: limit)."""
        s = mp.mpmathify(s)
        if s == 0:                       # removable singularity: symmetric average, error O(eps^2)
            eps = mp.mpf(10) ** (-(mp.mp.dps // 3))
            return (self.H(eps) + self.H(-eps)) / 2
        if self.chi is None and not self.factors:
            return mp.gamma(s) / mp.zeta(1 - 2 * s)
        inv1 = 1 / self.D(1)
        return mp.gamma(s) * (1 / self.D(1 - 2 * s) - inv1)

    # ---------------- small x: power series
    def series(self, xmax: float = XS):
        if self._series is None or self._series[0] < xmax:
            dps = int(25 + xmax / 2.3)
            kmax = int(3 * xmax + 60)
            with mp.workdps(dps):
                inv = []
                for k in range(kmax + 1):
                    w = 2 * k + 1
                    inv.append(mp.mpf(0) if (self.chi is None and w == 1 and not self.factors) else 1 / self.D(w))
                inv1 = mp.mpc(0) if (self.chi is None and not self.factors) else 1 / self.D(1)
            self._series = (xmax, dps, kmax, inv, inv1)
        return self._series

    def f_series(self, x: float) -> complex:
        xmax, dps, kmax, inv, inv1 = self.series()
        with mp.workdps(dps):
            x = mp.mpf(x)
            tot, term = mp.mpc(0), mp.mpf(1)
            for k in range(kmax + 1):
                tot += term * inv[k]
                term *= -x / (k + 1)
            return complex(tot - mp.exp(-x) * inv1)

    def f_exp(self, x) -> np.ndarray:
        """Zero expansion (vectorised, double); valid for x >> 1 (e^-x dropped)."""
        x = np.atleast_1d(np.asarray(x, float))
        lx = np.log(x)
        out = np.zeros(x.shape, complex)
        for i in range(0, len(x), 4096):
            out[i:i + 4096] = np.exp(-np.outer(lx[i:i + 4096], self.s)) @ self.c
        return out

    def f_osc(self, x) -> np.ndarray:
        """Zero expansion without the trivial-zero terms (nontrivial + planted): x^(1/4) times it is the
        almost-periodic part, bounded by A under GRH."""
        x = np.atleast_1d(np.asarray(x, float))
        lx = np.log(x)
        s, c = self.s[~self.is_triv], self.c[~self.is_triv]
        out = np.zeros(x.shape, complex)
        for i in range(0, len(x), 4096):
            out[i:i + 4096] = np.exp(-np.outer(lx[i:i + 4096], s)) @ c
        return out

    def f_exp_mp(self, x) -> mp.mpc:
        x = mp.mpf(x)
        return mp.fsum(c * x ** (-s) for s, c in zip(self.s_mp, self.c_mp))

    @property
    def amplitude(self) -> float:
        """sum |c| over nontrivial and planted terms with Re s = 1/4 (the GRH bound for x^(1/4)|f - trivial|)."""
        m = np.abs(self.s.real - 0.25) < 1e-12
        return float(np.sum(np.abs(self.c[m])))


# ====================================================================== Moebius-type sums (cross-check)
def dirichlet_coeffs(chi, factors, N: int) -> np.ndarray:
    """a(n), n <= N, of 1/D = (1/L) prod 1/(1 - 2^(a - w)): mu chi convolved with the 2-power geometric series."""
    mu = mobius_array(N).astype(float)
    n = np.arange(N + 1)
    base = mu.astype(complex) if chi is None else mu * np.array(chi.values, complex)[n % chi.q]
    if not factors:
        return base
    jmax = int(math.log2(N)) + 1
    b = np.zeros(jmax + 1, complex)
    b[0] = 1.0
    for a in factors:                         # multiply by sum_j 2^(j a) 2^(-j w)
        g = np.array([2.0 ** (j * a) for j in range(jmax + 1)], complex)
        b = np.convolve(b, g)[:jmax + 1]
    out = np.zeros(N + 1, complex)
    for j in range(jmax + 1):
        step = 2 ** j
        if step > N:
            break
        idx = np.arange(1, N // step + 1)
        out[idx * step] += b[j] * base[idx]
    return out


class MobiusD:
    """M_D(x) = sum_(n <= N) a(n)/n e^(-x/n^2) + sum_(j <= J) (-x)^j/j! T_(2j+1), T_m = 1/D(m) - sum_(n<=N) a(n) n^-m,
    remainder <= x^(J+1) sum_(n>N)|a(n)| n^(-2J-3)/(J+1)!; f = M - e^-x/D(1). Head of T_m in mpmath."""

    def __init__(self, model: Model, N: int, J: int = 3, K: int = 20000):
        self.N, self.J = N, J
        a = dirichlet_coeffs(model.chi, model.factors, N)
        self.a, self.n = a, np.arange(N + 1, dtype=float)
        self.T = []
        with mp.workdps(40):
            for j in range(J + 1):
                m = 2 * j + 1
                Dinv = model.inv1 if m == 1 else 1 / model.D(m)
                Km = min(N, K)
                head = self._head(model, m, Km)
                rest = complex(np.sum(a[Km + 1:] / self.n[Km + 1:] ** m))
                self.T.append(complex(mp.mpc(Dinv) - head - rest))
        self.inv1 = complex(model.inv1)
        self.amax = float(np.max(np.abs(a[1:])))

    @staticmethod
    def _head(model: Model, m: int, K: int):
        """sum_(n <= K) a(n) n^-m exactly at the working precision: sum_j b_j 2^(-jm) S_m(K / 2^j), S_m(Y) the partial
        sums of mu chi(d) d^-m (float a(n) carry 1e-16 errors that x^3 T_7 amplifies)."""
        mu = mobius_array(K)
        ev = None if model.chi is None else hlr.exact_values(model.chi)
        S, tot = [mp.mpc(0)], mp.mpc(0)
        for d in range(1, K + 1):
            if mu[d]:
                tot += int(mu[d]) * (1 if ev is None else ev[d % model.chi.q]) * mp.mpf(d) ** (-m)
            S.append(tot)
        b = [mp.mpc(1)]
        jmax = int(math.log2(K))
        for a in model.factors:
            g = [mp.mpf(2) ** (j * mp.mpc(a)) for j in range(jmax + 1)]
            b = [mp.fsum(b[i] * g[j - i] for i in range(min(j, len(b) - 1) + 1)) for j in range(jmax + 1)]
        if not model.factors:
            return S[K]
        return mp.fsum(b[j] * mp.mpf(2) ** (-j * m) * S[K // 2 ** j] for j in range(jmax + 1))

    def __call__(self, x: float) -> complex:
        val = np.sum(self.a[1:] / self.n[1:] * np.exp(-x / self.n[1:] ** 2))
        fact = 1.0
        for j in range(self.J + 1):
            if j:
                fact *= j
            val += (-x) ** j / fact * self.T[j]
        return complex(val - math.exp(-x) * self.inv1)


# ====================================================================== K1: one-sided bound
def _local_extrema(u, v):
    i = np.arange(1, len(v) - 1)
    mins = i[(v[i] <= v[i - 1]) & (v[i] <= v[i + 1])]
    maxs = i[(v[i] >= v[i - 1]) & (v[i] >= v[i + 1])]
    return mins, maxs


def _refine(F, u0, du, sign):
    """Golden-section refinement of a local min (sign = +1) or max (-1) of F on [u0 - du, u0 + du]."""
    a, b = u0 - du, u0 + du
    gr = (math.sqrt(5) - 1) / 2
    c, d = b - gr * (b - a), a + gr * (b - a)
    fc, fd = sign * F(c), sign * F(d)
    for _ in range(50):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = sign * F(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = sign * F(d)
    um = (a + b) / 2
    return um, F(um)


def k1_profile(model: Model, part: str = "re", du: float = 0.002, n_small: int = 900) -> dict:
    """x^(1/4) part(f)(x) on (0, XMAX]: series on [1e-4, XS], zero expansion on [XS, XMAX]; running min/max by decade,
    refined extrema, sign changes."""
    pick = (lambda z: np.real(z)) if part == "re" else (lambda z: np.imag(z))
    us = np.linspace(math.log(1e-4), math.log(XS), n_small)
    vs = np.array([pick(model.f_series(math.exp(u))) for u in us]) * np.exp(us / 4)
    ul = np.arange(math.log(XS), math.log(XMAX) + du / 2, du)
    vl = pick(model.f_exp(np.exp(ul))) * np.exp(ul / 4)
    Fl = lambda u: float(pick(model.f_exp(np.array([math.exp(u)]))[0]) * math.exp(u / 4))
    # overlap check series vs expansion at x in [30, XS]
    ov = [abs(model.f_series(x) - model.f_exp(np.array([x]))[0]) * x ** 0.25 for x in (30.0, 45.0, XS)]
    mins, maxs = _local_extrema(ul, vl)
    rmins = [_refine(Fl, ul[i], du, +1) for i in mins]
    rmaxs = [_refine(Fl, ul[i], du, -1) for i in maxs]
    # running extremes by decade
    dec = []
    for e in range(0, 12):
        X = 10.0 ** e
        if X > XMAX * 1.0001:
            break
        gl = vl[ul <= math.log(X)]
        cand_min = [v for u, v in zip(us, vs) if u <= math.log(X)] + [v for u, v in rmins if u <= math.log(X)]
        cand_max = [v for u, v in zip(us, vs) if u <= math.log(X)] + [v for u, v in rmaxs if u <= math.log(X)]
        if len(gl):                       # grid values too (a monotone planted term has no interior extremum)
            cand_min.append(float(gl.min()))
            cand_max.append(float(gl.max()))
        if not cand_min:
            continue
        dec.append({"X": X, "m": float(min(cand_min)), "max": float(max(cand_max))})
    allv = np.concatenate([vs, vl])
    allu = np.concatenate([us, ul])
    sc = np.nonzero(np.sign(allv[:-1]) * np.sign(allv[1:]) < 0)[0]
    gmin = min(rmins, key=lambda t: t[1]) if rmins else (float(allu[np.argmin(allv)]), float(allv.min()))
    gmax = max(rmaxs, key=lambda t: t[1]) if rmaxs else (float(allu[np.argmax(allv)]), float(allv.max()))
    gmin = min([gmin, (float(us[np.argmin(vs)]), float(vs.min()))], key=lambda t: t[1])
    gmax = max([gmax, (float(us[np.argmax(vs)]), float(vs.max()))], key=lambda t: t[1])
    vo = pick(model.f_osc(np.exp(ul))) * np.exp(ul / 4)
    Fo = lambda u: float(pick(model.f_osc(np.array([math.exp(u)]))[0]) * math.exp(u / 4))
    io, jo = int(np.argmin(vo)), int(np.argmax(vo))
    omin, omax = _refine(Fo, ul[io], du, +1), _refine(Fo, ul[jo], du, -1)
    lm = [t for t in rmins if t[0] >= math.log(1e3)]
    lM = [t for t in rmaxs if t[0] >= math.log(1e3)]
    big = ul >= math.log(1e3)
    gmn, gmx = int(np.argmin(np.where(big, vl, np.inf))), int(np.argmax(np.where(big, vl, -np.inf)))
    lm.append((float(ul[gmn]), float(vl[gmn])))          # grid values: endpoints of a monotone profile
    lM.append((float(ul[gmx]), float(vl[gmx])))
    lmin = min(lm, key=lambda t: t[1])
    lmax = max(lM, key=lambda t: t[1])
    return {"part": part, "decades": dec,
            "osc_min": {"x": math.exp(omin[0]), "v": float(omin[1])}, "osc_max": {"x": math.exp(omax[0]), "v": float(omax[1])},
            "min_large": {"x": math.exp(lmin[0]), "v": float(lmin[1])}, "max_large": {"x": math.exp(lmax[0]), "v": float(lmax[1])}, "min": {"x": math.exp(gmin[0]), "v": float(gmin[1])},
            "max": {"x": math.exp(gmax[0]), "v": float(gmax[1])}, "sign_changes": int(len(sc)),
            "first_sign_change_x": float(math.exp(allu[sc[0]])) if len(sc) else None,
            "sign_changes_x_ge_1e6": int(np.sum(allu[sc] >= math.log(1e6))),
            "overlap_series_vs_zeros": float(max(ov)), "_rmins": rmins, "_rmaxs": rmaxs}


def k1_precision(label: str, factors, prof: dict, part: str, T_lo: float = 100.0) -> dict:
    """Recompute the extreme values: (a) zeros to T_lo instead of 200, (b) mpmath at 30 digits with the low zeros
    refined at 30 digits (true L) / planted terms at 30 digits, (c) Moebius-type sum at the extrema with x <= 1e9."""
    pick = (lambda z: z.real) if part == "re" else (lambda z: z.imag)
    pts = [prof["min"]["x"], prof["max"]["x"]] + [math.exp(u) for u, _ in sorted(prof["_rmins"], key=lambda t: t[1])[:3]]
    pts = sorted(set(p for p in pts if p >= XS))
    base = Model(label, factors)
    lo = Model(label, factors, T=T_lo)
    with mp.workdps(30):
        hi = Model(label, factors, T=120.0, dps=30, refine_below=60.0)
    d_T, d_mp = 0.0, 0.0
    for x in pts:
        v0 = pick(base.f_exp(np.array([x]))[0]) * x ** 0.25
        d_T = max(d_T, abs(pick(lo.f_exp(np.array([x]))[0]) * x ** 0.25 - v0))
        with mp.workdps(30):
            vh = float(pick(hi.f_exp_mp(x)) * mp.mpf(x) ** 0.25)
        d_mp = max(d_mp, abs(vh - v0))
    return {"points": pts, "dT_200_vs_100": d_T, "d_double_vs_mp30": d_mp}


@lru_cache(maxsize=None)
def _mobius(label: str, factors: tuple, N: int):
    return MobiusD(Model(label, factors), N)


def k1_mobius_check(label: str, factors, prof: dict, part: str, N: int = 10 ** 6) -> dict:
    """|Moebius - zero expansion| x^(1/4) at the decade points 1e2..1e8 and the extrema below 1e8 (N = 1e6:
    the e^(-x/n^2) tail is carried by T_1..T_7, remainder ~ x^4 N^-8 / 192 < 1e-15 at x = 1e8)."""
    m = Model(label, factors)
    ms = MobiusD(m, N)
    pick = (lambda z: z.real) if part == "re" else (lambda z: z.imag)
    xs = [10.0 ** e for e in range(2, 9)] + [p for p in (prof["min"]["x"], prof["max"]["x"]) if p <= 1e8 and p >= XS]
    xs += [math.exp(u) for u, _ in prof["_rmins"] if math.exp(u) <= 1e8][:5]
    dif = []
    for x in xs:
        a = pick(ms(x))
        b = pick(m.f_exp(np.array([x]))[0]) if x >= XS else pick(m.f_series(x))
        dif.append(abs(a - b) * x ** 0.25)
    sm = [abs(pick(ms(x)) - pick(m.f_series(x))) * x ** 0.25 for x in (0.5, 3.0, 20.0)]
    return {"N": N, "max_dev_x14_large": float(max(dif)), "max_dev_x14_small": float(max(sm)), "n_points": len(xs) + 3}


def _k1_job(args):
    label, plant, quick = args
    factors = PLANTS[plant]
    t0 = time.time()
    m = Model(label, factors)
    parts = ["re"] if (m.chi is None or m.chi.is_real) else ["re", "im"]
    rec = {"label": label, "plant": plant, "amplitude_A": m.amplitude,
           "real": m.chi is None or m.chi.is_real, "parts": {}}
    for p in parts:
        prof = k1_profile(m, p, du=0.004 if quick else 0.002, n_small=300 if quick else 900)
        prof["precision"] = k1_precision(label, factors, prof, p)
        if not quick:
            prof["mobius"] = k1_mobius_check(label, factors, prof, p)
        prof.pop("_rmins")
        prof.pop("_rmaxs")
        rec["parts"][p] = prof
    rec["runtime_s"] = time.time() - t0
    return rec


def envelope_slope(dec: list, key: str, lo: float = 1e5) -> float:
    """log-log slope of |running extreme| over the decades X >= lo (planted: (beta0 - 1/2)/2 predicted)."""
    pts = [(math.log(d["X"]), math.log(abs(d[key]))) for d in dec if d["X"] >= lo and d[key] != 0]
    if len(pts) < 3:
        return float("nan")
    a = np.array(pts)
    return float(np.polyfit(a[:, 0], a[:, 1], 1)[0])


# ====================================================================== K1': Pick form of K1
def psi(model: Model, sig, K: float, Kp: float):
    sig = mp.mpf(sig)
    return mp.re(model.H(sig)) + K * mp.gamma(mp.mpf(1) / 4 - sig) + Kp * mp.gamma(1 + sig)


def hankel_pick(Fvals, n):
    """Pick matrix on n equally spaced nodes from the 2n - 1 midpoint values F(s_0 + l h/2)."""
    return mp.matrix([[Fvals[i + j] for j in range(n)] for i in range(n)])


def scaled_eigs_mp(Pm):
    n = Pm.rows
    d = [1 / mp.sqrt(Pm[i, i]) if Pm[i, i] > 0 else mp.mpf(1) for i in range(n)]
    S = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            S[i, j] = Pm[i, j] * d[i] * d[j]
    E = mp.eigsy(S, eigvals_only=True)
    return sorted([E[i] for i in range(n)])


def g_min_check(model: Model, K: float, Kp: float, prof_small=None) -> dict:
    """min over a grid of g(x) = Re f + K x^(-1/4) e^(-1/x) + K' x e^(-x) on [1e-4, XMAX] (series / zero expansion)."""
    us = np.linspace(math.log(1e-4), math.log(XS), 500)
    gs = [model.f_series(math.exp(u)).real + K * math.exp(-u / 4 - math.exp(-u)) + Kp * math.exp(u - math.exp(u)) for u in us]
    ul = np.arange(math.log(XS), math.log(XMAX), 0.002)
    x = np.exp(ul)
    gl = model.f_exp(x).real + K * x ** -0.25 * np.exp(-1 / x)
    allg = np.concatenate([np.array(gs) * np.exp(us / 4), gl * x ** 0.25])
    allu = np.concatenate([us, ul])
    i = int(np.argmin(allg))
    return {"min_x14_g": float(allg[i]), "at_x": float(math.exp(allu[i])), "negative": bool(allg[i] < 0)}


def kp_required(model: Model, K: float) -> float:
    """Smallest K' with Re f + K x^(-1/4) e^(-1/x) + K' x e^(-x) >= 0 on the small-x grid [1e-4, XS]."""
    us = np.linspace(math.log(1e-4), math.log(XS), 500)
    need = 0.0
    for u in us:
        x = math.exp(u)
        v = model.f_series(x).real + K * x ** -0.25 * math.exp(-1 / x)
        if v < 0:
            need = max(need, -v / (x * math.exp(-x)))
    return need


def k1p_pick(model: Model, K: float, Kp: float, lo: float, hi: float, n: int, dps: int) -> dict:
    with mp.workdps(dps):
        h = (mp.mpf(hi) - mp.mpf(lo)) / (n - 1)
        vals = [psi(model, mp.mpf(lo) + l * h / 2, K, Kp) for l in range(2 * n - 1)]
        P = hankel_pick(vals, n)
        ev = scaled_eigs_mp(P)
        diag_neg = any(P[i, i] <= 0 for i in range(n))
        return {"lambda_min": float(ev[0]), "n_neg": int(sum(1 for e in ev if e < 0)), "diag_nonpos": diag_neg,
                "lambda": [float(e) for e in ev]}


def k1p_scan(model: Model, K: float, Kp: float, step: float = 0.005, lo: float = -0.95, hi: float = 0.245,
             ns=(2, 3, 4, 5, 6), dps: int = 60) -> dict:
    """Exhaustive scan of lattice Pick windows: Psi on the grid lo + l step/2 (dps digits), every window of n nodes
    with spacing h = 2k step/2 ... ; the most negative diag-scaled lambda_min (float screen), rechecked in mpmath at
    dps and 2 dps."""
    with mp.workdps(dps):
        Lg = int(round((hi - lo) / (step / 2)))
        grid = [mp.mpf(lo) + l * mp.mpf(step) / 2 for l in range(Lg + 1)]
        vals = [psi(model, g, K, Kp) for g in grid]
    fv = np.array([float(v) for v in vals])
    best = (np.inf, None)
    n_neg = 0
    n_win = 0
    for n in ns:
        for k in range(1, Lg // (2 * (n - 1)) + 1):         # node spacing h = k * step, i.e. 2k grid steps
            for i0 in range(0, Lg - 2 * k * (n - 1) + 1):
                idx = i0 + k * (np.arange(n)[:, None] + np.arange(n)[None, :])
                Pm = fv[idx]
                d = np.diag(Pm)
                n_win += 1
                if np.any(d <= 0):
                    lam = -np.inf
                else:
                    sc = 1 / np.sqrt(d)
                    lam = float(np.linalg.eigvalsh(Pm * sc[:, None] * sc[None, :])[0])
                if lam < -1e-10:
                    n_neg += 1
                if lam < best[0]:
                    best = (lam, (n, k, i0))
    out = {"windows": n_win, "n_negative_screen": n_neg, "lambda_min_screen": best[0]}
    if best[1] is not None:
        n, k, i0 = best[1]
        nodes = [lo + (i0 + 2 * k * j) * step / 2 for j in range(n)]
        out["worst_nodes"] = nodes
        chk = {}
        for dd in (dps, 2 * dps):
            with mp.workdps(dd):
                v = [psi(model, mp.mpf(lo) + (i0 + k * l) * mp.mpf(step) / 2, K, Kp) for l in range(2 * n - 1)]
                Pm = hankel_pick(v, n)
                if any(Pm[i, i] <= 0 for i in range(n)):
                    chk[dd] = "diag<=0"
                else:
                    chk[dd] = float(scaled_eigs_mp(Pm)[0])
        out["recheck"] = chk
    return out


def k1p_mellin_check(model: Model, sig: float, X0: float = 40.0) -> dict:
    """Re H(sigma), 0 < sigma < 1/4 (true L): equal to int_0^oo Re f x^(sigma-1) dx (series quadrature on [0, X0] +
    closed-form zero-expansion tail). This is what makes Psi_K a Laplace transform of g."""
    with mp.workdps(25):
        s = mp.mpf(sig)
        head = mp.quad(lambda x: mp.re(model.f_series(float(x))) * x ** (s - 1), [0, 1, 5, 15, X0])
        tail = mp.re(mp.fsum(c * mp.mpf(X0) ** (s - sk) / (sk - s) for sk, c in zip(model.s_mp, model.c_mp)))
        exact = mp.re(model.H(s))
        return {"sigma": sig, "integral": float(head + tail), "H": float(exact), "rel": float(abs(head + tail - exact) / abs(exact))}


# ====================================================================== C(alpha) on the Mellin side (chi_-4, numpy)
class PModel(G.Model):
    """s33_gram.Model with any list of planted factors (1 - 2^(a - w)), conjugate-closed (real coefficients)."""

    def __init__(self, factors=(), gammas=None):
        super().__init__(False, gammas=gammas)
        self.factors = tuple(complex(a) for a in factors)
        with mp.workdps(25):
            D1 = hlr.L_of(G.cv.chi4())(1) * mp.fprod([1 - mp.mpf(2) ** (mp.mpc(a) - 1) for a in self.factors] or [1])
            self.inv1 = float(mp.re(1 / D1))
        self.name = "planted " + ",".join(f"{a.real:g}{a.imag:+g}i" for a in self.factors) if self.factors else "chi4"

    def D(self, w):
        v = G.L4(w)
        for a in self.factors:
            v = v * (1 - np.exp((a - w) * LOG2))
        return v

    def peaks(self, alpha: float, Y: float):
        out = [(g / 2, abs(alpha - 0.75)) for g in self.gammas if g / 2 < Y] if len(self.gammas) else []
        for a in self.factors:
            d = abs(alpha - (1 + a.real) / 2)
            for k in range(-int(Y * LOG2 / math.pi) - 2, int(Y * LOG2 / math.pi) + 3):
                y0 = abs(a.imag + 2 * math.pi * k / LOG2) / 2
                if y0 < Y:
                    out.append((y0, d))
        return out

    @property
    def alpha_stars(self):
        return sorted(set(round((1 + a.real) / 2, 12) for a in self.factors))


@lru_cache(maxsize=None)
def _chi4_gammas():
    return tuple(Z.zeros("chi4", 90.0)[0])


@lru_cache(maxsize=None)
def pmodel(factors: tuple) -> PModel:
    return PModel(factors, gammas=_chi4_gammas())


@lru_cache(maxsize=None)
def C_num(factors: tuple, alpha: float, n_gl: int = 16, width: float = 0.5) -> float:
    return G.counterterm(pmodel(factors), alpha, Y=45.0, width=width, n_gl=n_gl)


def C_mp(factors: tuple, alpha: float, dps: int = 30) -> float:
    """Independent C(alpha) at dps digits: mpmath L (mp.dirichlet), mp.quad on panels through the pole ordinates."""
    chi = G.cv.chi4()
    Lf = hlr.L_of(chi)
    m = pmodel(factors)
    with mp.workdps(dps):
        Pf = lambda w: mp.fprod([1 - mp.mpf(2) ** (mp.mpc(a) - w) for a in factors] or [1])
        inv1 = 1 / (Lf(1) * Pf(1))
        c = 1 - mp.mpf(alpha)
        f = lambda y: abs(mp.gamma(mp.mpc(c, y)) * (1 / (Lf(1 - 2 * mp.mpc(c, y)) * Pf(1 - 2 * mp.mpc(c, y))) - inv1)) ** 2
        pts = sorted(set([0.0] + [y0 for y0, _ in m.peaks(alpha, 45.0)] + list(np.arange(0, 45.01, 1.0))))
        return float(mp.quad(f, [mp.mpf(p) for p in pts]) / mp.pi)


def pick_C(factors: tuple, nodes, n_gl: int = 16) -> np.ndarray:
    return G.pick(lambda a: C_num(factors, round(float(a), 12), n_gl, 0.5 if n_gl == 16 else 0.25), nodes)


def neg_count(P: np.ndarray, tol: float) -> tuple:
    ev = G.scaled_eigs(P)
    return int(np.sum(ev < -tol)), ev


# ====================================================================== x side: N_T(alpha) (chi_-4 models)
class XSide:
    """N_T(alpha) = int_0^T |f|^2 x^(1-2alpha) dx: Gauss-Legendre in u = log x on [1e-10, X0] with the exact series,
    closed form sum c_j conj c_k (T^E - X0^E)/E, E = 2 - 2alpha - s_j - conj s_k, on [X0, T]."""

    def __init__(self, factors=(), X0: float = 40.0, h: float = 0.25):
        self.m = Model("chi4", factors, T=120.0)
        self.X0 = X0
        xg, wg = np.polynomial.legendre.leggauss(20)
        u0, u1 = math.log(1e-10), math.log(X0)
        edges = np.arange(u0, u1, h).tolist() + [u1]
        U, W = [], []
        for a, b in zip(edges[:-1], edges[1:]):
            U += list((b - a) / 2 * xg + (b + a) / 2)
            W += list((b - a) / 2 * wg)
        self.U, self.W = np.array(U), np.array(W)
        self.F2 = np.array([abs(self.m.f_series(math.exp(u))) ** 2 for u in self.U])
        keep = np.abs(self.m.c) > 1e-22
        self.s, self.c = self.m.s[keep], self.m.c[keep]

    def head(self, alpha: float) -> float:
        return float(np.sum(self.W * self.F2 * np.exp((2 - 2 * alpha) * self.U)))

    def tail(self, alpha: float, T: float, T0: float | None = None) -> float:
        T0 = self.X0 if T0 is None else T0
        E = 2 - 2 * alpha - self.s[:, None] - np.conj(self.s)[None, :]
        cc = self.c[:, None] * np.conj(self.c)[None, :]
        with np.errstate(all="ignore"):
            if math.isinf(T):
                val = np.where(E.real < 0, -np.exp(E * math.log(T0)) / E, np.inf)
            else:
                val = (np.exp(E * math.log(T)) - np.exp(E * math.log(T0))) / E
        return float(np.sum(cc * val).real)

    def N(self, alpha: float, T: float) -> float:
        if T <= self.X0:
            raise ValueError("T must exceed X0")
        return self.head(alpha) + self.tail(alpha, T)


# ====================================================================== drivers
def run_k1(quick: bool, log) -> dict:
    labels = Z.LABELS
    jobs = [(l, "true", quick) for l in labels] + [("chi4", p, quick) for p in PLANTS if p != "true"]
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        recs = pool.map(_k1_job, jobs)
    for r in recs:
        for p, pr in r["parts"].items():
            pr["slope_min"] = envelope_slope(pr["decades"], "m")
            pr["slope_max"] = envelope_slope(pr["decades"], "max")
        log(f"  K1 {r['label']:8s} {r['plant']:13s} done in {r['runtime_s']:.0f}s")
    return {"records": recs}


def _k1p_model_job(args):
    lab, plant, A_l, K_emp, quick = args
    m = Model(lab, PLANTS[plant])
    if lab == "chi4":
        Kc = {"K=1.05A": 1.05 * A_l, "K=Kemp": K_emp, "K=Kemp/2": K_emp / 2, "K=0": 0.0}
    else:
        Kc = {"K=1.05A": 1.05 * A_l, "K=0": 0.0}
    node_sets = [(-0.9, 0.24, 6), (-0.9, 0.24, 10), (-0.9, 0.12, 8), (0.16, 0.245, 6), (0.003, 0.245, 20),
                 (-0.9, 0.245, 30), (-0.95, 0.245, 40)]
    if quick:
        node_sets = node_sets[:2]
    cases, scans, sweep = [], [], []
    for kname, K in Kc.items():
        Kp = 1.5 * kp_required(m, K) + 0.01
        gchk = g_min_check(m, K, Kp)
        for lo, hi, n in node_sets:
            r1 = k1p_pick(m, K, Kp, lo, hi, n, 100)
            r2 = k1p_pick(m, K, Kp, lo, hi, n, 200)
            cases.append({"label": lab, "plant": plant, "K_name": kname, "K": K, "Kp": Kp, "g_check": gchk,
                          "nodes": [lo, hi, n], "lambda_min_dps100": r1["lambda_min"],
                          "lambda_min_dps200": r2["lambda_min"], "n_neg_dps100": r1["n_neg"],
                          "n_neg_dps200": r2["n_neg"], "diag_nonpos": r2["diag_nonpos"]})
        if lab == "chi4" and kname in ("K=1.05A", "K=0") and not quick:
            sc = k1p_scan(m, K, Kp)
            sc.update({"label": lab, "plant": plant, "K_name": kname})
            scans.append(sc)
    if lab == "chi4" and not quick:            # K sweep on 30 nodes [-0.9, 0.245]
        for K in (0.0, 1e-4, 1e-3, 3e-3, 0.5 * A_l if plant == "true" else 0.0066, 0.0138):
            Kp = 1.5 * kp_required(m, K) + 0.01
            r1 = k1p_pick(m, K, Kp, -0.9, 0.245, 30, 100)
            r2 = k1p_pick(m, K, Kp, -0.9, 0.245, 30, 200)
            sweep.append({"plant": plant, "K": K, "Kp": Kp, "lambda_min_dps100": r1["lambda_min"],
                          "lambda_min_dps200": r2["lambda_min"], "n_neg_dps200": r2["n_neg"],
                          "g_min_x14": g_min_check(m, K, Kp)["min_x14_g"]})
    return cases, scans, sweep


def run_k1p(k1: dict, quick: bool, log) -> dict:
    """Pick tests of Psi_K for chi_-4 (true, pair plants, real plant), and for chi_3, zeta (true)."""
    out = {"cases": [], "scans": [], "sweep": [], "mellin_check": []}
    byk = {(r["label"], r["plant"]): r for r in k1["records"]}
    true4 = byk[("chi4", "true")]
    K_emp = -true4["parts"]["re"]["min_large"]["v"]
    A = true4["amplitude_A"]
    out["K_emp"], out["A"] = K_emp, A
    m4 = Model("chi4")
    for sig in (-0.5, 0.1, 0.2):
        out["mellin_check"].append(k1p_mellin_check(m4, sig))
    models = [("chi4", "true"), ("chi4", "pair_b0.7_t3"), ("chi4", "pair_b0.6_t3"), ("chi4", "real_b0.7")]
    if not quick:
        models += [("chi3_1", "true"), ("zeta", "true")]
    jobs = [(lab, plant, byk[(lab, "true")]["amplitude_A"], K_emp, quick) for lab, plant in models]
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        for c, sc, sw in pool.map(_k1p_model_job, jobs):
            out["cases"] += c
            out["scans"] += sc
            out["sweep"] += sw
    log("  K1' done")
    return out


def _k3_config(args):
    name, fac, node_specs = args
    stars = pmodel(fac).alpha_stars
    rows = []
    for lo, hi, n in node_specs:
        nodes = np.linspace(lo, hi, n)
        mids = (nodes[:, None] + nodes[None, :]) / 2
        if any(np.min(np.abs(mids - a)) < 2e-3 for a in stars):
            nodes = nodes + 1.7e-3          # keep every midpoint off a pole line
        crossed = sum(1 for a in stars if nodes[0] < a < nodes[-1])
        left = [int(np.sum(nodes < a)) for a in stars]
        P16 = pick_C(fac, nodes, 16)
        P32 = pick_C(fac, nodes, 32)
        dev = float(np.max(np.abs(P16 / P32 - 1)))
        tol = max(1e-9, 1e3 * dev * n)
        c16, ev16 = neg_count(P16, tol)
        c32, ev32 = neg_count(P32, tol)
        rows.append({"config": name, "alpha_stars": stars, "nodes": [float(nodes[0]), float(nodes[-1]), n],
                     "nodes_left_of_each_line": left, "crossed": crossed, "neg_ngl16": c16, "neg_ngl32": c32,
                     "tol": tol, "rel_dev_16_32": dev, "eigs": [float(e) for e in ev32], "match": c32 == crossed,
                     "sum_min_side": int(sum(min(l, n - l) for l in left))})
    return rows


def _cmp_job(args):
    fac, a = args
    return a, C_mp(fac, a, 25)


def run_k3(quick: bool, log) -> dict:
    """Negative eigenvalues of diag-scaled Pick matrices of C vs crossed planted pole lines (chi_-4)."""
    configs = {
        "one_b0.8": ((0.8 + 0j),),
        "two_b0.62_0.84": ((0.62 + 0j), (0.84 + 0j)),
        "three_b0.6_0.72_0.88": ((0.60 + 0j), (0.72 + 0j), (0.88 + 0j)),
        "pair_b0.7_t3": (complex(0.7, 3.0), complex(0.7, -3.0)),
        "pair+real": (complex(0.66, 3.0), complex(0.66, -3.0), 0.9 + 0j),
    }
    if quick:
        configs = {k: configs[k] for k in ("one_b0.8", "two_b0.62_0.84")}
    node_specs = [(0.76, 0.99, n) for n in ((4, 6, 8) if quick else (4, 6, 8, 10, 12))]
    node_specs += [(0.76, 0.83, 6), (0.83, 0.90, 6), (0.86, 0.99, 6), (0.79, 0.95, 8), (0.765, 0.875, 8)]
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        parts = pool.map(_k3_config, [(name, fac, node_specs) for name, fac in configs.items()])
    rows = [r for part in parts for r in part]
    log("  K3 rows done")
    # high-precision recheck of a few Pick matrices (mpmath C at 30 digits, eigenvalues at 30 digits)
    hp = []
    chk = [("two_b0.62_0.84", (0.76, 0.99, 4))]
    if not quick:
        chk.append(("one_b0.8", (0.76, 0.99, 4)))
    for name, (lo, hi, n) in chk:
        fac = configs[name]
        nodes = np.linspace(lo, hi, n)
        mids = sorted(set(float(v) for v in np.round((nodes[:, None] + nodes[None, :]).ravel() / 2, 12)))
        with Pool(min(4, os.cpu_count() or 1)) as pool:
            vals_mp = dict(pool.map(_cmp_job, [(fac, a) for a in mids]))
        vals_np = {a: C_num(fac, a) for a in mids}
        rel = max(abs(vals_mp[a] / vals_np[a] - 1) for a in mids)
        with mp.workdps(25):
            Pm = mp.matrix([[mp.mpf(vals_mp[round((x + y) / 2, 12)]) for y in nodes] for x in nodes])
            ev = scaled_eigs_mp(Pm)
        hp.append({"config": name, "nodes": [lo, hi, n], "rel_C_mp25_vs_numpy": float(rel),
                   "eigs_mp": [float(e) for e in ev], "n_neg_mp": int(sum(1 for e in ev if e < 0))})
    return {"rows": rows, "high_precision": hp}


def run_k2(quick: bool, log) -> dict:
    """P - P^T on nodes in (3/4, 1) for chi_-4: true, real plant beta0 = 0.8, pair plant (0.7 +- 3i)."""
    models = {"true": (), "real_b0.8": (0.8 + 0j,), "pair_b0.7_t3": PLANTS["pair_b0.7_t3"]}
    node_sets = [(0.78, 0.98, 5), (0.86, 0.94, 5), (0.91, 0.99, 4), (0.76, 0.84, 4), (0.76, 0.88, 5)]
    if quick:
        node_sets = node_sets[:1]
    Ts = [10.0 ** (e / 4) for e in range(7, 4 * 16 + 1)]       # 56 .. 1e16 (T > X0 = 40)
    out = {"models": {}, "checks": {}}
    for name, fac in models.items():
        xs = XSide(fac)
        stars = pmodel(fac).alpha_stars if fac else []
        res = []
        for lo, hi, n in node_sets:
            nodes = np.linspace(lo, hi, n)
            if any(np.min(np.abs((nodes[:, None] + nodes[None, :]) / 2 - a)) < 2e-3 for a in stars):
                nodes = nodes + 1.7e-3          # keep every midpoint off a pole line
            mids = sorted(set(np.round((nodes[:, None] + nodes[None, :]).ravel() / 2, 12)))
            Cv = {a: C_num(fac, float(a)) for a in mids}
            Cv32 = {a: C_num(fac, float(a), 32, 0.25) for a in mids}
            cdev = max(abs(Cv[a] / Cv32[a] - 1) for a in mids)
            P = np.array([[Cv[round((x + y) / 2, 12)] for y in nodes] for x in nodes])
            first_psd_fail, first_diag_fail, lam = None, None, []
            for T in Ts:
                PT = np.array([[xs.N((x + y) / 2, T) for y in nodes] for x in nodes])
                Dm = P - PT
                d = np.sqrt(np.abs(np.diag(P)))
                ev = np.linalg.eigvalsh(Dm / d[:, None] / d[None, :])
                tol = 1e3 * max(cdev, 1e-15) * n
                lam.append(float(ev[0]))
                if first_psd_fail is None and ev[0] < -tol:
                    first_psd_fail = T
                if first_diag_fail is None and np.min(np.diag(Dm) / np.diag(P)) < -tol:
                    first_diag_fail = T
            # x-side vs Mellin-side consistency where both are finite (alpha > all alpha*): C = N_oo
            cons = [abs(xs.head(a) + xs.tail(a, math.inf) - Cv[a]) / Cv[a] for a in mids if all(a > s for s in stars)]
            res.append({"nodes": [float(nodes[0]), float(nodes[-1]), n], "crossed_or_left": sum(1 for s in stars if nodes[0] < s),
                        "first_T_psd_fail": first_psd_fail, "first_T_diag_fail": first_diag_fail,
                        "lambda_min_scaled": lam, "C_rel_dev_16_32": cdev,
                        "C_vs_Noo_rel": float(max(cons)) if cons else None})
        out["models"][name] = {"factors": [[a.real, a.imag] for a in fac], "alpha_stars": stars, "node_sets": res}
        log(f"  K2 {name} done")
    out["T_grid"] = Ts
    return out


def k2_band_check(log) -> dict:
    """Planted real beta0 = 0.8 left of alpha* = 0.9: the Mellin value C(alpha) against the x-side norm of
    g_B = f - sum_k r_k x^(-s_k) (the crossed residue terms subtracted on all of (0, oo))."""
    fac = (0.8 + 0j,)
    xs = XSide(fac)
    pt = [(complex(s), complex(c)) for s, c in xs.m.planted_terms if abs(complex(c)) > 1e-22]
    ps, pc = np.array([p[0] for p in pt]), np.array([p[1] for p in pt])
    out = []
    for alpha in (0.8, 0.85, 0.88):
        # head on [1e-10, X0] of |f - sum r x^-s|^2 (quadrature) + [0, 1e-10] of |sum r x^-s|^2 (closed form)
        x = np.exp(xs.U)
        fv = np.array([xs.m.f_series(v) for v in x])
        gv = fv - np.exp(-np.outer(xs.U, ps)) @ pc
        head = float(np.sum(xs.W * np.abs(gv) ** 2 * np.exp((2 - 2 * alpha) * xs.U)))
        E0 = 2 - 2 * alpha - ps[:, None] - np.conj(ps)[None, :]
        head0 = float(np.sum(pc[:, None] * np.conj(pc)[None, :] * np.exp(E0 * math.log(1e-10)) / E0).real)
        # tail on [X0, oo): expansion terms without the planted ones
        mask = ~np.isin(np.round(xs.s, 12), np.round(ps, 12))
        s2, c2 = xs.s[mask], xs.c[mask]
        E = 2 - 2 * alpha - s2[:, None] - np.conj(s2)[None, :]
        tail = float(np.sum(c2[:, None] * np.conj(c2)[None, :] * (-np.exp(E * math.log(xs.X0)) / E)).real)
        Cm = C_num(fac, alpha)
        out.append({"alpha": alpha, "x_side": head + head0 + tail, "C_mellin": Cm,
                    "rel": abs(head + head0 + tail - Cm) / Cm})
    log("  K2 band check done")
    return {"rows": out}


# ====================================================================== report
def _f(v, p=3):
    return "None" if v is None else (f"{v:.{p}e}" if isinstance(v, float) else str(v))


def report(res: dict) -> str:
    L = ["== riemann-lab Step 4 Track 3: second-kernel candidates K1, K1', K2, K3 (numerical evidence, not proof) ==",
         f"   git {res['git_sha']}, runtime {res['runtime_s']:.0f}s; planted controls on chi_-4: D = L P, "
         "P = prod (1 - 2^(a - w))", ""]
    L.append("[K1] one-sided bound: m(X) = min_(x<=X) x^(1/4) Re f(x), Max(X) = max; x <= 1e11 (series x <= 60, zeros above)")
    L.append("     (all x: m and Max over (0, 1e11]; large x: extremes over [1e3, 1e11]; osc: extremes of x^(1/4)(f - trivial-zero"
             " terms) on [60, 1e11] in units of A, the almost-periodic part, |osc| <= A under GRH + simple zeros)")
    L.append("     label    plant         part  A=sum|c|   m(1e11)      at x      Max(1e11)    at x    | m large     at x      "
             "Max large    at x    | osc min/A max/A | #sign ch. first  series-vs-zeros dT(200/100) dbl-vs-mp30 Moebius(<=1e8)")
    for r in res["K1"]["records"]:
        for p, pr in r["parts"].items():
            mob = pr.get("mobius", {}).get("max_dev_x14_large")
            L.append(f"     {r['label']:8s} {r['plant']:13s} {p:4s} {r['amplitude_A']:.4e} {pr['min']['v']:+.5e} "
                     f"{pr['min']['x']:.2e} {pr['max']['v']:+.5e} {pr['max']['x']:.2e} | {pr['min_large']['v']:+.5e} "
                     f"{pr['min_large']['x']:.2e} {pr['max_large']['v']:+.5e} {pr['max_large']['x']:.2e} | "
                     f"{pr['osc_min']['v'] / r['amplitude_A']:+.4f} {pr['osc_max']['v'] / r['amplitude_A']:+.4f} | {pr['sign_changes']:6d}  "
                     f"{_f(pr['first_sign_change_x'], 2)}  {pr['overlap_series_vs_zeros']:.1e}  "
                     f"{pr['precision']['dT_200_vs_100']:.1e}  {pr['precision']['d_double_vs_mp30']:.1e}  {_f(mob, 1)}")
    L.append("     running extremes by decade (X = 1e5 .. 1e11), and log-log envelope slopes over X >= 1e5:")
    for r in res["K1"]["records"]:
        if r["label"] != "chi4" and r["plant"] == "true" and r["label"] not in ("zeta", "chi3_1"):
            continue
        for p, pr in r["parts"].items():
            ds = [d for d in pr["decades"] if d["X"] >= 1e5]
            L.append(f"     {r['label']:6s} {r['plant']:13s} {p}: m = " + " ".join(f"{d['m']:+.3e}" for d in ds)
                     + "; Max = " + " ".join(f"{d['max']:+.3e}" for d in ds)
                     + f"; slopes m {pr['slope_min']:+.3f}, Max {pr['slope_max']:+.3f}")
    L.append("     (prediction for a planted zero at beta0: |extreme| ~ X^((beta0 - 1/2)/2) on the side(s) it pushes: 0.05 at"
             " beta0 = 0.6, 0.10 at beta0 = 0.7; true L: bounded, slope ~ 0)")
    L.append("")
    k1p = res["K1p"]
    L.append("[K1'] Pick matrices of Psi_K(sigma) = Re H(sigma) + K Gamma(1/4 - sigma) + K' Gamma(1 + sigma), nodes in (-1, 1/4)")
    for mc in k1p["mellin_check"]:
        L.append(f"     chi4 Re H({mc['sigma']}) = {mc['H']:+.12f} vs int_0^oo Re f x^(s-1) dx = {mc['integral']:+.12f}"
                 f" (rel {mc['rel']:.1e})")
    L.append(f"     K choices: A = sum|c_rho| = {k1p['A']:.5e} (chi4), K_emp = -min_(1e3<=x<=1e11) x^(1/4) f = {k1p['K_emp']:.5e};"
             " K' = 1.5 x (smallest K' making g >= 0 on [1e-4, 60]) + 0.01")
    L.append("     label  plant         K-choice    K          K'       min x^(1/4)g (x<=1e11)  nodes [lo,hi,n]        "
             "lmin dps100   lmin dps200  #neg(100/200)")
    for c in k1p["cases"]:
        L.append(f"     {c['label']:6s} {c['plant']:13s} {c['K_name']:9s} {c['K']:.3e} {c['Kp']:.2e}  "
                 f"{c['g_check']['min_x14_g']:+.3e} at {c['g_check']['at_x']:.1e}   {str(c['nodes']):22s} "
                 f"{c['lambda_min_dps100']:+.3e} {c['lambda_min_dps200']:+.3e}  {c['n_neg_dps100']}/{c['n_neg_dps200']}"
                 + ("  diag<=0" if c["diag_nonpos"] else ""))
    L.append("     exhaustive lattice scan (grid step 0.0025 in sigma on [-0.95, 0.245], n = 2..6 nodes, every spacing and"
             " offset; float screen, worst window rechecked at dps 60/120):")
    for sc in k1p["scans"]:
        L.append(f"     {sc['plant']:13s} {sc['K_name']:8s} windows {sc['windows']}, screened negative (< -1e-10)"
                 f" {sc['n_negative_screen']}, worst screen {sc['lambda_min_screen']:+.1e}, recheck {sc.get('recheck')}")
    L.append("     K sweep, 30 nodes on [-0.9, 0.245]:")
    for sw in k1p["sweep"]:
        L.append(f"     {sw['plant']:13s} K = {sw['K']:.2e}: min x^(1/4) g = {sw['g_min_x14']:+.3e}; lambda_min dps100"
                 f" {sw['lambda_min_dps100']:+.4e}, dps200 {sw['lambda_min_dps200']:+.4e}, #neg {sw['n_neg_dps200']}")
    L.append("")
    k3 = res["K3"]
    L.append("[K3] negative eigenvalues of diag-scaled Pick matrices of C (chi_-4 x planted factors) vs crossed lines alpha*")
    L.append("     config                 alpha*              nodes [lo, hi, n]          crossed  #neg(16) #neg(32)  "
             "match  sum_i min(left_i, right_i)  tol      eigs (n_gl 32)")
    for r in k3["rows"]:
        L.append(f"     {r['config']:22s} {str(r['alpha_stars']):19s} [{r['nodes'][0]:.4f}, {r['nodes'][1]:.4f}, {r['nodes'][2]:2d}]"
                 f"   {r['crossed']:3d}     {r['neg_ngl16']:3d}      {r['neg_ngl32']:3d}     {str(r['match']):5s}  "
                 f"{r['sum_min_side']:3d}                        {r['tol']:.0e}  " + " ".join(f"{e:+.1e}" for e in r["eigs"][:4]))
    nm = sum(r["match"] for r in k3["rows"])
    L.append(f"     count = crossed in {nm} of {len(k3['rows'])} rows; count = sum_i min(left_i, right_i) in "
             f"{sum(r['neg_ngl32'] == r['sum_min_side'] for r in k3['rows'])} of {len(k3['rows'])} rows")
    for h in k3["high_precision"]:
        L.append(f"     mp25 recheck {h['config']} nodes {h['nodes']}: max rel C(mp25)/C(numpy) - 1 = {h['rel_C_mp25_vs_numpy']:.1e};"
                 f" eigs " + " ".join(f"{e:+.4e}" for e in h["eigs_mp"]) + f"; #neg {h['n_neg_mp']}")
    L.append("")
    k2 = res["K2"]
    L.append("[K2] P - P^T (Loewner), P = Pick of C (Mellin side), P^T = Pick of N_T (x side), chi_-4, T = 56 .. 1e16"
             " (fail = scaled lambda_min < -1e3 n x (C quadrature deviation n_gl 16 vs 32); true-L values below ~1e-13 are"
             " at that floor)")
    for name, d in k2["models"].items():
        for r in d["node_sets"]:
            lam = r["lambda_min_scaled"]
            sel = [lam[i] for i in range(0, len(lam), 8)]
            L.append(f"     {name:12s} alpha* {str(d['alpha_stars']):10s} nodes {str(r['nodes']):18s} first T: PSD fail "
                     f"{_f(r['first_T_psd_fail'], 2)}, diagonal fail {_f(r['first_T_diag_fail'], 2)}; C dev 16/32 "
                     f"{r['C_rel_dev_16_32']:.0e}; C vs N_oo {_f(r['C_vs_Noo_rel'], 1)}; lmin at T = 10^1.75, 10^3.75, ..: "
                     + " ".join(f"{v:+.1e}" for v in sel))
    for r in res["K2_band"]["rows"]:
        L.append(f"     band check real_b0.8 alpha {r['alpha']}: C (Mellin) {r['C_mellin']:.10f} vs x-side ||f - crossed||^2 "
                 f"{r['x_side']:.10f} (rel {r['rel']:.1e})")
    L.append("")
    L.append("[verdict]")
    L += res["verdict"]
    return "\n".join(L)


def verdict(res: dict) -> list:
    v = []
    recs = {(r["label"], r["plant"]): r for r in res["K1"]["records"]}
    true = [r for r in res["K1"]["records"] if r["plant"] == "true"]
    w_lo = max((-pr["osc_min"]["v"] / r["amplitude_A"], r["label"], p) for r in true for p, pr in r["parts"].items())
    w_hi = max((pr["osc_max"]["v"] / r["amplitude_A"], r["label"], p) for r in true for p, pr in r["parts"].items())
    m_lo = min((-pr["osc_min"]["v"] / r["amplitude_A"], r["label"], p) for r in true for p, pr in r["parts"].items())
    allsc = min(pr["sign_changes_x_ge_1e6"] for r in true for pr in r["parts"].values())
    v.append(f"K1 true data: the almost-periodic part x^(1/4)(f - trivial) on [60, 1e11] stays within +-A = sum|c_rho| for"
             f" all 12 characters (largest -min/A = {w_lo[0]:.4f} at {w_lo[1]} {w_lo[2]}, smallest {m_lo[0]:.4f} at {m_lo[1]}"
             f" {m_lo[2]}; largest max/A = {w_hi[0]:.4f} at {w_hi[1]} {w_hi[2]}); every"
             f" part changes sign (>= {allsc} sign changes in [1e6, 1e11]): the one-sided bound holds with K ~ A, not K = 0.")
    for p in ("pair_b0.7_t3", "pair_b0.6_t3", "real_b0.7"):
        pr = recs[("chi4", p)]["parts"]["re"]
        v.append(f"K1 planted {p}: m(1e11) = {pr['min_large']['v']:+.3e}, Max(1e11) = {pr['max_large']['v']:+.3e} "
                 f"(true chi4: +-{recs[('chi4', 'true')]['amplitude_A']:.3e}), envelope slopes m {pr['slope_min']:+.3f}, "
                 f"Max {pr['slope_max']:+.3f}, sign changes {pr['sign_changes']}.")
    k3 = res["K3"]["rows"]
    v.append(f"K3: #neg = #crossed lines in {sum(r['match'] for r in k3)} of {len(k3)} Pick matrices; #neg = sum over lines"
             f" of min(#nodes left, #nodes right) in {sum(r['neg_ngl32'] == r['sum_min_side'] for r in k3)} of {len(k3)}.")
    return v


def run(quick: bool = False, verbose: bool = True, out_json: Path = OUT_JSON, out_txt: Path = OUT_TXT) -> dict:
    t0 = time.time()
    log = print if verbose else (lambda *a: None)
    res = {"git_sha": git_sha(), "quick": quick}
    res["K1"] = run_k1(quick, log)
    res["K1p"] = run_k1p(res["K1"], quick, log)
    res["K3"] = run_k3(quick, log)
    res["K2"] = run_k2(quick, log)
    res["K2_band"] = k2_band_check(log)
    res["runtime_s"] = time.time() - t0
    res["verdict"] = verdict(res)
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(res, indent=1, default=lambda o: o.real if isinstance(o, complex) else str(o)) + "\n")
    txt = report(res)
    out_txt.parent.mkdir(parents=True, exist_ok=True)
    out_txt.write_text(txt + "\n")
    if verbose:
        print(txt)
    return res


def rerun_k1(labels_plants, out_json: Path = OUT_JSON, out_txt: Path = OUT_TXT) -> dict:
    """Recompute selected K1 records into an existing results file and rewrite the report (K1', K2, K3 kept)."""
    res = json.loads(out_json.read_text())
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        new = pool.map(_k1_job, [(l, p, False) for l, p in labels_plants])
    for r in new:
        for p, pr in r["parts"].items():
            pr["slope_min"] = envelope_slope(pr["decades"], "m")
            pr["slope_max"] = envelope_slope(pr["decades"], "max")
        res["K1"]["records"] = [r if (o["label"], o["plant"]) == (r["label"], r["plant"]) else o for o in res["K1"]["records"]]
    res["verdict"] = verdict(res)
    res["git_sha"] = git_sha()
    out_json.write_text(json.dumps(res, indent=1, default=lambda o: o.real if isinstance(o, complex) else str(o)) + "\n")
    out_txt.write_text(report(res) + "\n")
    return res


if __name__ == "__main__":
    import sys
    run(quick="--quick" in sys.argv)
