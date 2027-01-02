"""Step 5 value-distribution scout, strand V6 (numerics on controls).

Question: do the standard value-distribution statistics of F(sigma+it) in the
strip (distribution of log|F| and arg F, small-value frequency, Bohr-Jessen
comparison, Bagchi-type self-approximation) distinguish L(s, chi_-4) from
controls that have off-line zeros?

Functions (all uncertified floats; flint balls are used only as fast float
evaluators, their radii are not propagated):
  chi4 : L(s) = L(s, chi_-4)   (flint dirichlet_char(4, 3)).
  ofe  : G(s) = L(s) (1 + p^{b-s}) (1 + p^{1-b-s}),  p = 5, b = 0.7.
         Exact FE for (4/pi)^{s/2} Gamma((s+1)/2) p^{s-1/2} G(s); zeros of the
         extra factor at s = b + i pi(2k+1)/log p and 1-b + i pi(2k+1)/log p.
  o8c  : L(s) P(s), P = (s-r0)(s-1+r0)(s-conj r0)(s-1+conj r0) /
         [(s-1/2-i ga)(s-1/2+i ga)(s-1/2-i gb)(s-1/2+i gb)], r0 = b0 + i ga,
         ga < gb consecutive zeros of L (planted FE-symmetric pair).
  dh   : f(s) = 1/2 (1 - i kappa) L(s, chi) + 1/2 (1 + i kappa) L(s, conj chi),
         chi mod 5 with chi(2) = i (flint dirichlet_char(5, 2)),
         kappa = (sqrt(10 - 2 sqrt 5) - 2) / (sqrt 5 - 1);
         (5/pi)^{s/2} Gamma((s+1)/2) f(s) is invariant under s -> 1-s;
         off-line zero near 0.808517 + 85.699348 i.
Random models (Bohr-Jessen): p^{-it} -> X_p i.i.d. uniform on the unit
circle, primes p <= P_MODEL, plus a Gaussian proxy for the tail p > P_MODEL.
"""
from __future__ import annotations

import math
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import mpmath as mp
import numpy as np
from flint import acb, dirichlet_char
from scipy.special import exp1, loggamma
from scipy.stats import ks_2samp

CHI4 = dirichlet_char(4, 3)
CHI5 = dirichlet_char(5, 2)  # chi(2) = i
CHI5B = dirichlet_char(5, 3)  # conj chi
P_OFE = 5
B_OFE = 0.7
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
DH_ZERO_APPROX = complex(0.808517, 85.699348)
LOG_EPS = (0.05, 0.1)

# ------------------------------------------------------------ evaluators


def L4(s: complex) -> complex:
    return complex(acb.dirichlet_l(acb(s.real, s.imag), CHI4))


def L5(s: complex) -> complex:
    return complex(acb.dirichlet_l(acb(s.real, s.imag), CHI5))


def L5b(s: complex) -> complex:
    return complex(acb.dirichlet_l(acb(s.real, s.imag), CHI5B))


def ofe_factor(s: complex, p: float = P_OFE, b: float = B_OFE) -> complex:
    return (1 + p ** (b - s)) * (1 + p ** (1 - b - s))


def G(s: complex) -> complex:
    return L4(s) * ofe_factor(s)


def dh(s: complex) -> complex:
    return 0.5 * (1 - 1j * KAPPA) * L5(s) + 0.5 * (1 + 1j * KAPPA) * L5b(s)


def o8c_factor(s: complex, ga: float, gb: float, beta0: float = 0.75) -> complex:
    r0 = complex(beta0, ga)
    v = (s - r0) * (s - 1 + r0) * (s - r0.conjugate()) * (s - 1 + r0.conjugate())
    for g in (ga, -ga, gb, -gb):
        v /= s - complex(0.5, g)
    return v


def ofe_zero(k: int) -> complex:
    """k-th zero of the O-FE extra factor on Re s = b."""
    return complex(B_OFE, math.pi * (2 * k + 1) / math.log(P_OFE))


# ---------------------------------------------------- FE residuals (mpmath)


def _mp_L(w, coeffs):
    return mp.dirichlet(w, coeffs)


def fe_residual(kind: str, s: complex, dps: int = 30) -> float:
    """|Lam(s) - Lam(1-s)| / |Lam(s)| for kind in {'chi4','ofe','dh'}."""
    with mp.workdps(dps):
        kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
        i = mp.mpc(0, 1)

        def lam(w):
            if kind == "dh":
                f = (1 - i * kap) / 2 * _mp_L(w, [0, 1, i, -i, -1]) + (1 + i * kap) / 2 * _mp_L(w, [0, 1, -i, i, -1])
                return (mp.mpf(5) / mp.pi) ** (w / 2) * mp.gamma((w + 1) / 2) * f
            base = (mp.mpf(4) / mp.pi) ** (w / 2) * mp.gamma((w + 1) / 2) * _mp_L(w, [0, 1, 0, -1])
            if kind == "ofe":
                p, b = mp.mpf(P_OFE), mp.mpf(B_OFE)
                base *= p ** (w - mp.mpf(0.5)) * (1 + p ** (b - w)) * (1 + p ** (1 - b - w))
            return base

        s = mp.mpc(s.real, s.imag)
        a, c = lam(s), lam(1 - s)
        return float(abs(a - c) / abs(a))


def refine_dh_zero(s0: complex = DH_ZERO_APPROX, dps: int = 25) -> complex:
    with mp.workdps(dps):
        kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
        i = mp.mpc(0, 1)

        def f(w):
            return (1 - i * kap) / 2 * _mp_L(w, [0, 1, i, -i, -1]) + (1 + i * kap) / 2 * _mp_L(w, [0, 1, -i, i, -1])

        return complex(mp.findroot(f, mp.mpc(s0.real, s0.imag)))


# ------------------------------------------------------ zeros of chi_-4


def hardy_z4(t: float) -> float:
    """Real function Lam(1/2+it) e^{...} normalised: L(1/2+it) e^{i theta(t)}."""
    s = complex(0.5, t)
    th = (0.5 * s * math.log(4 / math.pi) + loggamma((s + 1) / 2)).imag
    return (L4(s) * complex(math.cos(th), math.sin(th))).real


def chi4_zeros_in(t1: float, t2: float, h: float = 0.02):
    ts = np.arange(t1, t2, h)
    v = [hardy_z4(t) for t in ts]
    out = []
    for k in range(len(ts) - 1):
        if v[k] * v[k + 1] < 0:
            a, b, fa = ts[k], ts[k + 1], v[k]
            for _ in range(50):
                m = 0.5 * (a + b)
                fm = hardy_z4(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            out.append(0.5 * (a + b))
    return out


# --------------------------------------------------------- statistics


def ks(a, b) -> float:
    return float(ks_2samp(np.asarray(a), np.asarray(b)).statistic)


def summary(vals: np.ndarray) -> dict:
    """Statistics of complex values F (array)."""
    la = np.log(np.abs(vals))
    ar = np.angle(vals)
    q = np.quantile(la, [0.05, 0.25, 0.5, 0.75, 0.95])
    return {
        "mean": float(la.mean()),
        "var": float(la.var()),
        "q05": q[0], "q25": q[1], "q50": q[2], "q75": q[3], "q95": q[4],
        "R_arg": float(abs(np.exp(1j * ar).mean())),  # mean resultant length
        "f05": float(np.mean(np.abs(vals) < 0.05)),
        "f10": float(np.mean(np.abs(vals) < 0.1)),
        "min": float(np.abs(vals).min()),
    }


def ks_pair(u: np.ndarray, v: np.ndarray):
    """(KS on log|F|, KS on principal arg F)."""
    return ks(np.log(np.abs(u)), np.log(np.abs(v))), ks(np.angle(u), np.angle(v))


def arg_drift(vals: np.ndarray, h: float) -> float:
    """Slope (per unit t) of the unwrapped arg of F along the vertical line."""
    ph = np.unwrap(np.angle(vals))
    return float((ph[-1] - ph[0]) / (h * (len(ph) - 1)))


# ------------------------------------------------------ random models


def primes_upto(n: int) -> np.ndarray:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for k in range(2, int(n ** 0.5) + 1):
        if s[k]:
            s[k * k :: k] = False
    return np.nonzero(s)[0]


def _chi5_of(p: np.ndarray) -> np.ndarray:
    table = np.array([0, 1, 1j, -1j, -1], dtype=complex)
    return table[p % 5]


def tail_var(sigma: float, P: float) -> float:
    """Approx. sum_{p>P} p^{-2 sigma} ~ E1((2 sigma - 1) log P)."""
    return float(exp1((2 * sigma - 1) * math.log(P)))


def bj_sample(kind: str, sigma: float, n: int = 20000, P: int = 100000, seed: int = 1,
              chunk: int = 400, tail: bool = True) -> np.ndarray:
    """Samples of the random-model VALUE F_X(sigma) (complex array).

    chi4: exp(-sum_{p odd} log(1 - X_p p^{-sigma}))  (chi(p) X_p is uniform);
    ofe : chi4-model * (1 + 5^{b-sigma} X_5)(1 + 5^{1-b-sigma} X_5) with the same X_5;
    dh  : 1/2(1-i k) L_X(chi) + 1/2(1+i k) L_X(conj chi), same X_p in both.
    Tail p > P: independent complex Gaussian(s) with E|Z|^2 = sum_{p>P} p^{-2 sigma}.
    """
    rng = np.random.default_rng(seed)
    pr = primes_upto(P)
    if kind in ("chi4", "ofe"):
        pr = pr[pr != 2]
    else:
        pr = pr[pr != 5]
    a = pr.astype(float) ** (-sigma)
    c5 = _chi5_of(pr)
    i5 = int(np.nonzero(pr == 5)[0][0]) if kind == "ofe" else -1
    tv = tail_var(sigma, P) if tail else 0.0
    out = np.empty(n, dtype=complex)
    for j0 in range(0, n, chunk):
        m = min(chunk, n - j0)
        X = np.exp(2j * math.pi * rng.random((m, len(pr))))
        Z1 = (rng.normal(size=m) + 1j * rng.normal(size=m)) * math.sqrt(tv / 2)
        Z2 = (rng.normal(size=m) + 1j * rng.normal(size=m)) * math.sqrt(tv / 2)
        if kind in ("chi4", "ofe"):
            lg = -np.log1p(-X * a).sum(axis=1) + Z1
            v = np.exp(lg)
            if kind == "ofe":
                x5 = X[:, i5]
                v = v * (1 + P_OFE ** (B_OFE - sigma) * x5) * (1 + P_OFE ** (1 - B_OFE - sigma) * x5)
        else:
            l1 = -np.log1p(-X * (c5 * a)).sum(axis=1) + Z1
            l2 = -np.log1p(-X * (np.conj(c5) * a)).sum(axis=1) + Z2
            v = 0.5 * (1 - 1j * KAPPA) * np.exp(l1) + 0.5 * (1 + 1j * KAPPA) * np.exp(l2)
        out[j0 : j0 + m] = v
    return out


def bj_var_exact(sigma: float, P: int = 100000) -> float:
    """Var Re log L_X = 1/2 sum_{p odd <= P} Li2(p^{-2 sigma})."""
    pr = primes_upto(P)
    pr = pr[pr != 2]
    x = pr.astype(float) ** (-2 * sigma)
    li2 = x + x ** 2 / 4 + x ** 3 / 9 + x ** 4 / 16 + x ** 5 / 25 + x ** 6 / 36
    return 0.5 * float(li2.sum())


# ---------------------------------------------------- self-approximation


def disk_points(s0: complex, r: float, nb: int = 16):
    return [s0 + r * complex(math.cos(2 * math.pi * k / nb), math.sin(2 * math.pi * k / nb)) for k in range(nb)]


def recurrence_profile(fun, s0: complex, r: float, taus: np.ndarray, nb: int = 16) -> np.ndarray:
    """d(tau) = max over nb boundary points z of |fun(z + i tau) - fun(z)|.
    (max principle: the max over the closed disk is on the boundary; sampled.)"""
    pts = disk_points(s0, r, nb)
    base = np.array([fun(z) for z in pts])
    d = np.empty(len(taus))
    for j, tau in enumerate(taus):
        vals = np.array([fun(z + 1j * tau) for z in pts])
        d[j] = np.abs(vals - base).max()
    return d


def rouche_margin(fun, s0: complex, r: float, nb: int = 64) -> float:
    """min_{|z-s0|=r} |fun(z)| (sampled)."""
    return float(min(abs(fun(z)) for z in disk_points(s0, r, nb)))


# ------------------------------------------------------------------ main


def _fmt(d: dict) -> str:
    return ("mean={mean:+.3f} var={var:.3f} q05={q05:+.2f} q50={q50:+.2f} q95={q95:+.2f} "
            "R_arg={R_arg:.3f} f(<.05)={f05:.4f} f(<.1)={f10:.4f} min={min:.2e}").format(**d)


def main(out=sys.stdout):
    def pr(*a):
        print(*a, file=out, flush=True)

    t_start = time.time()
    T0, H, h = 100.0, 300.0, 0.05
    ts = T0 + h * np.arange(int(round(H / h)) + 1)
    ts_b = 400.0 + h * np.arange(int(round(H / h)) + 1)  # baseline window [400, 700]
    pr(f"V6 numerics: T0={T0} H={H} step={h} (N={len(ts)}); baseline window [400,700]")
    pr(f"kappa={KAPPA:.12f}")

    # sanity: FE residuals and zeros
    for kind in ("chi4", "ofe", "dh"):
        pr(f"FE residual {kind} at 0.8+5.3i: {fe_residual(kind, complex(0.8, 5.3)):.2e}")
    rho_dh = refine_dh_zero()
    pr(f"DH zero refined: {rho_dh.real:.9f}{rho_dh.imag:+.9f}i  |f(rho)| float={abs(dh(rho_dh)):.2e}")
    k25 = ofe_zero(25)
    pr(f"O-FE zero k=25: {k25}  |G|={abs(G(k25)):.2e}")
    zs = chi4_zeros_in(250.0, 252.5)
    ga, gb = zs[0], zs[1]
    pr(f"chi4 zeros used for O8c: ga={ga:.6f} gb={gb:.6f}  (beta0=0.75)")

    results = {}
    for sigma in (0.6, 0.75):
        pr(f"\n=== sigma = {sigma} ===")
        Lv = np.array([L4(complex(sigma, t)) for t in ts])
        Lb = np.array([L4(complex(sigma, t)) for t in ts_b])
        Gv = Lv * np.array([ofe_factor(complex(sigma, t)) for t in ts])
        Ov = Lv * np.array([o8c_factor(complex(sigma, t), ga, gb) for t in ts])
        Dv = np.array([dh(complex(sigma, t)) for t in ts])
        Db = np.array([dh(complex(sigma, t)) for t in ts_b])
        Gb = Lb * np.array([ofe_factor(complex(sigma, t)) for t in ts_b])
        M4 = bj_sample("chi4", sigma, seed=11)
        MG = bj_sample("ofe", sigma, seed=12)
        MD = bj_sample("dh", sigma, seed=13)
        M4b = bj_sample("chi4", sigma, seed=21)
        pr(f"BJ model chi4: Var Re log exact(P=1e5)={bj_var_exact(sigma):.4f} + tail {tail_var(sigma, 1e5) / 2:.4f}; "
           f"sample var={np.log(np.abs(M4)).var():.4f}")
        for name, v in (("chi4[100,400]", Lv), ("chi4[400,700]", Lb), ("O-FE G", Gv), ("O-FE G[400,700]", Gb),
                        ("O8c", Ov), ("DH", Dv), ("DH[400,700]", Db),
                        ("BJ chi4", M4), ("BJ G", MG), ("BJ DH", MD)):
            pr(f"{name:16s} {_fmt(summary(v))}")
        half = len(ts) // 2
        rows = {
            "chi4 half1 vs half2 (noise)": ks_pair(Lv[:half], Lv[half:]),
            "chi4 [100,400] vs [400,700] (noise)": ks_pair(Lv, Lb),
            "BJ chi4 seed11 vs seed21 (noise)": ks_pair(M4, M4b),
            "chi4 vs BJ chi4": ks_pair(Lv, M4),
            "G vs chi4 (same t)": ks_pair(Gv, Lv),
            "G vs BJ chi4": ks_pair(Gv, M4),
            "G vs BJ G": ks_pair(Gv, MG),
            "G[100,400] vs G[400,700]": ks_pair(Gv, Gb),
            "DH vs chi4": ks_pair(Dv, Lv),
            "DH vs BJ chi4": ks_pair(Dv, M4),
            "DH vs BJ DH": ks_pair(Dv, MD),
            "DH[100,400] vs DH[400,700]": ks_pair(Dv, Db),
            "O8c vs chi4 (full window)": ks_pair(Ov, Lv),
        }
        win_in = (ts > ga - 10) & (ts < ga + 10)
        win_out = (ts > ga + 40) & (ts < ga + 60)
        rows["O8c vs chi4 in W_in=[ga-10,ga+10]"] = ks_pair(Ov[win_in], Lv[win_in])
        rows["O8c vs chi4 in W_out=[ga+40,ga+60]"] = ks_pair(Ov[win_out], Lv[win_out])
        rows["chi4 W_in vs chi4 W_out (noise, n=400)"] = ks_pair(Lv[win_in], Lv[win_out])
        for k, (a, b) in rows.items():
            pr(f"KS {k:42s} log|F|: {a:.4f}   arg: {b:.4f}")
        pr(f"O8c W_in : {_fmt(summary(Ov[win_in]))}")
        pr(f"chi4 W_in: {_fmt(summary(Lv[win_in]))}")
        pr(f"O8c W_out: {_fmt(summary(Ov[win_out]))}")
        for name, v in (("chi4", Lv), ("G", Gv), ("O8c", Ov), ("DH", Dv)):
            pr(f"unwrapped-arg drift {name:5s}: {arg_drift(v, h):+.4f} rad per unit t"
               f"  (2pi x zero density of extra factor to the right for G at sigma<0.7: {2 * math.pi / (2 * math.pi / math.log(5)):.4f})")
        results[sigma] = rows
    pr(f"\n[part 1-2 elapsed {time.time() - t_start:.0f}s]")

    # part 3: self-approximation
    pr("\n=== self-approximation (Bagchi-type recurrence), radius 0.05, 16 boundary points ===")
    r = 0.05
    taus = 0.05 * np.arange(1, 6001)  # (0, 300]
    eps_list = (0.05, 0.1, 0.25, 0.5)
    cases = [
        ("chi4 @0.75+100i", L4, complex(0.75, 100.0)),
        ("chi4 @G-zero pt", L4, k25),
        ("G @ its zero 0.7+i*99.55", G, k25),
        ("DH @ its zero", dh, rho_dh),
        ("DH @0.75+100i", dh, complex(0.75, 100.0)),
    ]
    for name, fun, s0 in cases:
        t1 = time.time()
        d = recurrence_profile(fun, s0, r, taus)
        m = rouche_margin(fun, s0, r)
        fr = {e: float(np.mean(d < e)) for e in eps_list}
        j = int(np.argmin(d))
        nr = float(np.mean(d < m))
        pr(f"{name:26s} |F(s0)|={abs(fun(s0)):.3e} min_bd|F|={m:.3e} min_tau d={d[j]:.4f} at tau={taus[j]:.2f} "
           + " ".join(f"frac(d<{e})={fr[e]:.4f}" for e in eps_list)
           + f" frac(d<min_bd|F|)={nr:.5f} [Rouche: shifted disk has the same zero count as D] ({time.time() - t1:.0f}s)")
        if name.startswith("G @"):
            per = 2 * math.pi / math.log(P_OFE)
            ph = np.abs(((taus / per) + 0.5) % 1 - 0.5)
            pr(f"   G: among tau with d<0.5, median distance of tau/period to an integer: "
               f"{float(np.median(ph[d < 0.5])) if np.any(d < 0.5) else float('nan'):.3f} (uniform would be 0.25)")
    pr(f"\n[total elapsed {time.time() - t_start:.0f}s]")
    return results


if __name__ == "__main__":
    main()
