"""Track 3: independent cross-check of the double-precision counterterm (numerical evidence only, not a proof).

    C(alpha) = (1/2pi) int_R |Gamma(s) (1/L(1-2s, chi) - 1/L(1, chi))|^2 dy,   s = 1 - alpha + i y.

Independent of `t3_pick` in every ingredient:
  * L(w, chi) from mpmath (`mp.zeta`, `mp.dirichlet`) and, as a third implementation, Arb (python-flint
    `acb.dirichlet_l` / `acb.zeta`) at a few points (PARI/GP is not installed on this box);
  * 1/L(1, chi) from the digamma formula L(1, chi) = -(1/q) sum_a chi(a) psi(a/q);
  * the ordinates of the critical zeros from our own Hardy-Z sign-change search (mpmath), not `s34_decay.zeros`;
  * quadrature: mpmath tanh-sinh (`mp.quad`) on [-Y, Y], Y = 20, split at the pole ordinates y0 = -gamma/2 with
    geometric grading y0 +- d 4^k (d = alpha - 3/4), plus unit panels; the tail |y| > Y is bounded from the decay
    |Gamma(sigma + iy)|^2 ~ 2 pi |y|^(2 sigma - 1) e^(-pi |y|).

Run:  python -m riemann_lab.t3_crosscheck  (writes results/track3/crosscheck.json and crosscheck.md).
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import mpmath as mp
import numpy as np

CHARS = {"zeta": None, "chi4": (4, (0, 1, 0, -1)), "chi3_1": (3, (0, 1, -1))}
PARITY = {"chi4": 1, "chi3_1": 1}        # both odd real primitive characters
OUT = Path(__file__).resolve().parent.parent / "results" / "track3"
Y_DEFAULT = 20.0


def Lmp(label, w):
    if CHARS[label] is None:
        return mp.zeta(w)
    return mp.dirichlet(w, list(CHARS[label][1]))


def L1(label):
    """L(1, chi) = -(1/q) sum chi(a) psi(a/q)  (chi non-principal)."""
    q, v = CHARS[label]
    return -mp.fsum(v[a] * mp.digamma(mp.mpf(a) / q) for a in range(1, q)) / q


def zero_ordinates(label, T, step=0.04):
    """Positive ordinates gamma <= T of zeros 1/2 + i gamma, by sign changes of a real Hardy function.
    For real characters the zeros are symmetric, for zeta too, so signed ordinates are +-gamma."""
    if CHARS[label] is None:
        out, n = [], 1
        while True:
            g = mp.im(mp.zetazero(n))
            if g > T:
                return out
            out.append(g)
            n += 1
    q, _ = CHARS[label]
    a = PARITY[label]

    # Z is real up to a constant phase; fix the phase from one sample
    t0 = mp.mpf("0.37")
    s0 = mp.mpc(0.5, t0)
    v0 = mp.exp(1j * (mp.im(mp.loggamma((s0 + a) / 2)) + t0 / 2 * mp.log(q / mp.pi))) * Lmp(label, s0)
    ph = v0 / abs(v0)
    ph = ph if mp.re(ph) >= 0 else -ph

    def Zr(t):
        s = mp.mpc(0.5, t)
        v = mp.exp(1j * (mp.im(mp.loggamma((s + a) / 2)) + t / 2 * mp.log(q / mp.pi))) * Lmp(label, s) / ph
        return mp.re(v)
    ts = np.arange(step, T + step, step)
    zs = [Zr(t) for t in ts]
    out = []
    for i in range(len(ts) - 1):
        if zs[i] * zs[i + 1] < 0:
            out.append(mp.findroot(Zr, (ts[i], ts[i + 1]), solver="anderson"))
    return out


class Counterterm:
    def __init__(self, label, dps=22, Y=Y_DEFAULT):
        self.label, self.dps, self.Y = label, dps, Y
        with mp.workdps(dps + 5):
            self.inv1 = mp.mpf(0) if CHARS[label] is None else 1 / L1(label)
            self.gam = [float(g) for g in zero_ordinates(label, 2 * Y + 1)]
        self.y0 = sorted({-g / 2 for g in self.gam} | {g / 2 for g in self.gam})

    def g(self, alpha, y):
        s = (1 - alpha) + 1j * y
        return abs(mp.gamma(s) * (1 / Lmp(self.label, 1 - 2 * s) - self.inv1)) ** 2

    def breaks(self, alpha):
        Y, d = self.Y, float(alpha) - 0.75
        pts = set(np.arange(-Y, Y + 1e-9, 1.0).round(9).tolist())
        for y0 in self.y0:
            if abs(y0) < Y:
                pts.add(y0)
                r = d
                while r < 1.0:
                    pts.update(x for x in (y0 - r, y0 + r) if -Y < x < Y)
                    r *= 4
        return sorted(pts)

    def __call__(self, alpha, error=False):
        with mp.workdps(self.dps):
            a = mp.mpf(alpha)
            br = [mp.mpf(x) for x in self.breaks(alpha)]
            val, err = mp.quad(lambda y: self.g(a, y), br, error=True)
            val, err = val / (2 * mp.pi), err / (2 * mp.pi)
            return (val, err) if error else val

    def tail(self, alpha):
        """Relative bound for the omitted |y| > Y: int_Y^inf g ~ g(Y)/pi (exponential decay rate pi)."""
        with mp.workdps(self.dps):
            a = mp.mpf(alpha)
            t = (self.g(a, self.Y) + self.g(a, -self.Y)) / mp.pi / (2 * mp.pi)
            return t


def arb_vs_mpmath(points):
    """|L_mpmath - L_arb| / |L| at the given (label, w) points."""
    from flint import acb, ctx, dirichlet_char
    ctx.prec = 120
    out = []
    for label, w in points:
        wa = acb(w.real, w.imag)
        if label == "zeta":
            la = wa.zeta()
        else:
            q = CHARS[label][0]
            la = acb.dirichlet_l(wa, dirichlet_char(q, q - 1))   # Conrey index q-1: the real odd character
        with mp.workdps(30):
            la = mp.mpc(mp.mpf(la.real.mid().str(34, radius=False)), mp.mpf(la.imag.mid().str(34, radius=False)))
            lm = Lmp(label, mp.mpc(w.real, w.imag))
            out.append({"label": label, "w": [w.real, w.imag], "L_mpmath": mp.nstr(lm, 25), "L_arb": mp.nstr(la, 25),
                        "rel_diff": float(abs(lm - la) / abs(la))})
    return out


def pick_nodes(n=6, lo=0.755, hi=0.985):
    u = np.linspace(-math.log(hi - 0.75), -math.log(lo - 0.75), n)
    return np.sort(0.75 + np.exp(-u))


def scaled_lmin(P, dps=None):
    if dps is None:
        P = np.asarray(P, float)
        d = 1 / np.sqrt(np.diag(P))
        return float(np.linalg.eigvalsh(P * d[:, None] * d[None, :])[0])
    with mp.workdps(dps):
        M = mp.matrix(P)
        n = M.rows
        S = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                S[i, j] = M[i, j] / mp.sqrt(M[i, i] * M[j, j])
        ev = mp.eigsy(S, eigvals_only=True)
        return min(ev)


ALPHAS = (0.751, 0.76, 0.8, 0.85, 0.9, 0.99)


def run(labels=("zeta", "chi4", "chi3_1"), dps=22):
    from . import t3_pick as T
    res = {"dps": dps, "Y": Y_DEFAULT, "labels": {}}
    for label in labels:
        t0 = time.time()
        C = Counterterm(label, dps)
        alphas = list(ALPHAS)
        nodes = mid = None
        if label == "chi4":
            nodes = pick_nodes()
            mid = sorted({round(float((x + y) / 2), 13) for x in nodes for y in nodes})
            alphas = sorted(set(alphas) | set(mid))
        rows = []
        for a in alphas:
            v, e = C(a, error=True)
            tl = C.tail(a)
            vd = T.counterterm(T.Model(label), a)
            vY = None
            if a in (0.751, 0.9):                      # truncation check: Y = 16 vs Y = 20
                vY = float(Counterterm.__call__(_withY(C, 16.0), a))
            rows.append({"alpha": a, "C_mp": mp.nstr(v, 20), "quad_err": float(e), "tail_rel": float(tl / v),
                         "C_double": vd, "rel_diff": abs(vd - float(v)) / float(v),
                         "C_mp_Y16": vY, "rel_Y16_vs_Y20": None if vY is None else abs(vY - float(v)) / float(v)})
            print(label, a, rows[-1]["C_mp"], f"{rows[-1]['rel_diff']:.2e}", f"{time.time() - t0:.0f}s", flush=True)
        ent = {"n_zeros_pos": len(C.gam), "rows": rows, "max_rel_diff": max(r["rel_diff"] for r in rows),
               "max_tail_rel": max(r["tail_rel"] for r in rows), "max_quad_err_rel": max(r["quad_err"] / float(r["C_mp"]) for r in rows),
               "runtime_s": time.time() - t0}
        if label == "chi4":
            vals = {round(r["alpha"], 13): r for r in rows}
            n = len(nodes)
            with mp.workdps(25):
                Pm = [[mp.mpf(vals[round(float((nodes[i] + nodes[j]) / 2), 13)]["C_mp"]) for j in range(n)] for i in range(n)]
                lm = scaled_lmin(Pm, 25)
            Pd = [[vals[round(float((nodes[i] + nodes[j]) / 2), 13)]["C_double"] for j in range(n)] for i in range(n)]
            ld = scaled_lmin(Pd)
            Pmd = [[float(x) for x in row] for row in Pm]
            ent["pick"] = {"nodes": nodes.tolist(), "lmin_mp_dps25": mp.nstr(lm, 15), "lmin_double_from_double_C": ld,
                           "lmin_double_from_mp_C": scaled_lmin(Pmd), "lmin_rel_diff": abs(ld - float(lm)) / abs(float(lm)),
                           "lmin_t3_pick": T.lambda_min(T.Model("chi4"), nodes)}
        res["labels"][label] = ent
    pts = [("chi4", 0.7 - 3j), ("chi3_1", 0.55 + 14.5j), ("zeta", 0.6 + 20j), ("chi4", 0.502 - 30j)]
    res["arb_check"] = arb_vs_mpmath(pts)
    with mp.workdps(30):
        res["L1_check"] = {"chi4": mp.nstr(L1("chi4") - mp.pi / 4, 5), "chi3_1": mp.nstr(L1("chi3_1") - mp.pi / mp.sqrt(27), 5)}
    return res


def _withY(C, Y):
    D = Counterterm.__new__(Counterterm)
    D.__dict__.update(C.__dict__)
    D.Y = Y
    return D


def write_md(res):
    L = ["# Track 3 cross-check: independent mpmath counterterm vs t3_pick (numerical evidence only)", "",
         f"mpmath dps {res['dps']}, tanh-sinh on [-{res['Y']:g}, {res['Y']:g}] split at our own zero ordinates "
         "(Hardy-Z sign changes) with graded breakpoints; 1/L(1) by digamma; L values cross-checked with Arb.", "",
         "| label | #alphas | max rel diff vs t3_pick.counterterm | max quad err (rel) | max tail |y|>Y (rel) |",
         "|---|---|---|---|---|"]
    for lab, e in res["labels"].items():
        L.append(f"| {lab} | {len(e['rows'])} | {e['max_rel_diff']:.2e} | {e['max_quad_err_rel']:.1e} | {e['max_tail_rel']:.1e} |")
    L += ["", "Per-value rows (C_mp, rel diff):", ""]
    for lab, e in res["labels"].items():
        for r in e["rows"]:
            ex = "" if r["rel_Y16_vs_Y20"] is None else (f", |C(Y=16)-C(Y=20)|/C = {r['rel_Y16_vs_Y20']:.1e}" if r["rel_Y16_vs_Y20"] else ", |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)")
            L.append(f"- {lab} alpha={r['alpha']:.6f}: C = {r['C_mp']}, rel diff {r['rel_diff']:.1e}{ex}")
    p = res["labels"].get("chi4", {}).get("pick")
    if p:
        L += ["", "## chi4 6-node Pick matrix (u-nodes on [0.755, 0.985], all 21 node/midpoint values recomputed)", "",
              f"- scaled lambda_min, mpmath values, dps 25: {p['lmin_mp_dps25']}",
              f"- scaled lambda_min, double eigvalsh of t3_pick double values: {p['lmin_double_from_double_C']:.6e}",
              f"- scaled lambda_min, double eigvalsh of mpmath values: {p['lmin_double_from_mp_C']:.6e}",
              f"- t3_pick.lambda_min: {p['lmin_t3_pick']:.6e}; relative difference double vs dps 25: {p['lmin_rel_diff']:.1e}"]
    L += ["", "## L values: mpmath vs Arb (python-flint); PARI/GP not installed on this box", ""]
    for r in res["arb_check"]:
        L.append(f"- {r['label']} w = {r['w'][0]:g}{r['w'][1]:+g}i: rel diff {r['rel_diff']:.1e}")
    L += [f"- L(1) digamma vs closed form: chi4 {res['L1_check']['chi4']}, chi3_1 {res['L1_check']['chi3_1']}", "",
          "Nothing here proves GRH."]
    (OUT / "crosscheck.md").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    labs = tuple(sys.argv[1:]) or ("chi4", "zeta", "chi3_1")
    jp = OUT / "crosscheck.json"
    res = json.loads(jp.read_text()) if jp.exists() else None
    for lab in labs:
        r = run((lab,))
        if res is None:
            res = r
        else:
            res["labels"][lab] = r["labels"][lab]
            res["arb_check"], res["L1_check"] = r["arb_check"], r["L1_check"]
        jp.write_text(json.dumps(res, indent=1, default=str))
        write_md(res)
