"""Step 4 Track 3, task `planted`: Pick positivity margin and minimal detectable beta0 - 1/2 for planted off-line zeros.

Numerical evidence only (nothing here proves GRH). For a planted zero rho = beta0 + i gamma the counterterm C(alpha)
has a 1/|alpha - alpha*| singularity at alpha* = (1 + beta0)/2 and is a Laplace transform of a positive density on
each side of alpha*. We measure

  (1) the most negative scaled lambda_min of u-node Pick matrices on [lo, 0.99] (n = 4, 6, 8), per (beta0, gamma, lo);
  (2) the minimal detectable beta0 - 1/2 vs lo (fine scan alpha* = lo + delta);
  (3) the 2-node / 3-node detection distance d_max(gamma): the largest distance d of the nearest midpoint from alpha*
      at which some straddling pair (resp. equally spaced triple) centred at alpha* +- d is negative beyond error;
  (4) one-sided controls (all nodes left or right of alpha*), which must be PSD within error.

Speed: all models of one label are evaluated together at each alpha on the union of their quadrature panels (L and
Gamma once per alpha; the planted rational factor per model). `batch_C` agrees with `t3_pick.counterterm` (checked
in the tests). Every C value is computed twice, (n_gl, Y) = (24, 45) and (32, 45); the per-value error estimate is
|difference| + 1e-14 C. A scaled lambda_min is "negative beyond error" if lambda < -err, "PSD within error" if
lambda > err, else "inconclusive", where err is a Weyl bound ||E||_F on the scaled-matrix perturbation.

Run: python -m riemann_lab.t3_planted [compute|report|all|supp|mp]
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.special import loggamma

from . import t3_pick as T

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results" / "track3"
RES = ((24, 45.0), (32, 45.0))          # (n_gl, Y): primary, check (Y = 45 vs 55 checked separately: `y_check`)
REL_FLOOR = 1e-14
HI = 0.99

BETAS = (0.52, 0.55, 0.6, 0.7, 0.8, 0.9, 0.95)
GAMMAS = (0.0, 3.0, 6.0, 10.0, 15.0)
LOS = (0.751, 0.755, 0.76, 0.77, 0.78, 0.8, 0.85, 0.9)
NS = (4, 6, 8)
FINE_DELTAS = (-0.005, -0.001, 0.0005, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05)   # alpha* = lo + delta
DMAX_BETAS = (0.6, 0.8)
DMAX_DS = tuple(float(10 ** (-8 + k / 2)) for k in range(15))                    # 1e-8 .. 1e-1, half-decades
PAIR_H = (1.5, 2.0, 4.0, 8.0, 16.0)                                         # half-width h = factor * d
TRIPLE_H = (4.0, 8.0, 16.0)                                                # triple spacing h (needs c +- h/2)
SIDE_GAP = 0.002
SIDE_NS = (4, 6)

SECONDARY = {"labels": ("chi3_1", "zeta"), "betas": (0.52, 0.6, 0.8, 0.95), "gammas": (0.0, 6.0, 10.0),
             "los": (0.751, 0.76, 0.8, 0.9), "ns": (4, 8)}


def key(a: float) -> float:
    return round(float(a), 13)


def astar(beta0: float) -> float:
    return (1 + beta0) / 2


# ------------------------------------------------------------------ batched counterterm
def _union_panels(alpha: float, label: str, models, Y: float, width: float) -> np.ndarray:
    pts = set(T._panels(alpha, T.Model(label), Y, width).tolist())
    dmin: dict = {}
    for m in models:
        for y0, d in m.peaks(alpha, Y)[len(T.Model(label).peaks(alpha, Y)):]:
            dmin[y0] = min(dmin.get(y0, 1.0), max(d, 1e-9))
    for y0, d in dmin.items():
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if -Y < y < Y:
                    pts.add(y)
            r *= 2
        if -Y < y0 < Y:
            pts.add(y0)
    return np.array(sorted(pts))


def batch_C(label: str, models, alpha: float, Y: float = 45.0, width: float = 0.5, n_gl: int = 24) -> np.ndarray:
    """C(alpha) for every model (all of `label`) on the union of their graded panels (finer than each model's own)."""
    e = _union_panels(alpha, label, models, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = T._GL[n_gl]
    y = (((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)).ravel()
    wts = ((b - a)[:, None] / 2 * wg[None, :]).ravel()
    s = (1 - alpha) + 1j * y
    w = 1 - 2 * s
    G = np.exp(loggamma(s))
    invL = 1 / T.L_values(label, w)
    inv1 = 0j if label == "zeta" else T.inv_L1(label)
    out = np.empty(len(models))
    for i, m in enumerate(models):
        f = m.factor(w)
        c1 = 0j if label == "zeta" else inv1 / complex(m.factor(np.array([1.0 + 0j]))[0])
        out[i] = float(np.sum(wts * np.abs(G * (invL / f - c1)) ** 2) / (2 * math.pi))
    return out


class Store:
    """C values {model name: {alpha key: (C_primary, C_check)}} for one label, cached in planted_values_<label>.json."""

    def __init__(self, label: str, path: Path | None = None):
        self.label = label
        self.path = path or OUT / f"planted_values_{label}.json"
        self.v: dict = {}
        if self.path.exists():
            raw = json.loads(self.path.read_text())
            self.v = {n: {float(k): tuple(x) for k, x in d.items()} for n, d in raw.items()}

    def save(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(json.dumps({n: {repr(k): list(x) for k, x in sorted(d.items())}
                                         for n, d in self.v.items()}))

    def compute(self, requests: dict, models: dict, log=print, save_every: int = 50):
        """requests: {alpha key: set of model names}. Computes the missing values, grouped by alpha."""
        todo = {}
        for a, names in requests.items():
            miss = [n for n in names if a not in self.v.get(n, {})]
            if miss:
                todo[a] = miss
        t0 = time.time()
        for i, (a, names) in enumerate(sorted(todo.items())):
            ms = [models[n] for n in sorted(names)]
            vals = [batch_C(self.label, ms, a, Y=Y, n_gl=n) for n, Y in RES]
            for j, m in enumerate(ms):
                self.v.setdefault(m.name, {})[a] = (float(vals[0][j]), float(vals[1][j]))
            if (i + 1) % save_every == 0:
                self.save()
                log(f"  {self.label}: {i + 1}/{len(todo)} alphas, {time.time() - t0:.0f} s")
        self.save()
        return len(todo)

    def Cf(self, model):
        d = self.v[model.name]
        return lambda a: d[key(a)][0]

    def Ef(self, model):
        d = self.v[model.name]
        return lambda a: abs(d[key(a)][0] - d[key(a)][1]) + REL_FLOOR * abs(d[key(a)][0])


# ------------------------------------------------------------------ Pick with error bound
def midpoints(nodes) -> list:
    nodes = np.asarray(nodes, float)
    return sorted({key((x + y) / 2) for x in nodes for y in nodes})


def pick_err(Cf, Ef, nodes, poles=()):
    """(scaled lambda_min, err, status). err = ||E||_F + 1e-15 n, E_ij = |S_ij| (r_ij + (r_i + r_j)/2), r = E/C.
    If a node or midpoint sits on a pole alpha* (C = +infinity there) the status is 'singular' (not a valid test)."""
    nodes = np.asarray(nodes, float)
    n = len(nodes)
    M = (nodes[:, None] + nodes[None, :]) / 2
    if any(np.min(np.abs(M - p)) < 1e-10 for p in poles):
        return float("nan"), float("nan"), "singular"
    P = np.vectorize(lambda a: Cf(key(a)))(M)
    R = np.vectorize(lambda a: Ef(key(a)) / Cf(key(a)))(M)
    d = 1 / np.sqrt(np.diag(P))
    S = P * d[:, None] * d[None, :]
    lam = float(np.linalg.eigvalsh(S)[0])
    rd = np.diag(R)
    err = float(np.linalg.norm(np.abs(S) * (R + (rd[:, None] + rd[None, :]) / 2))) + 1e-15 * n * float(np.abs(S).max())
    return lam, err, status(lam, err)


def status(lam, err):
    return "negative beyond error" if lam < -err else ("PSD within error" if lam > err else "inconclusive")


# ------------------------------------------------------------------ experiment design
def planted_models(label, betas, gammas):
    return {(b, g): T.Model(label, [(b, g)]) for b in betas for g in gammas}


def node_sets(los, ns):
    return {(lo, n): T.u_nodes(lo, HI, n) for lo in los for n in ns}


def fine_models(label, los, gammas):
    out = {}
    for lo in los:
        for dl in FINE_DELTAS:
            b = 2 * (lo + dl) - 1
            if 0.5 < b < 2 * HI - 1:
                for g in gammas:
                    out[(lo, dl, g)] = T.Model(label, [(round(b, 12), g)])
    return out


def dmax_alphas(beta0, d, side):
    """Nodes for the pair / triple tests centred at c = alpha* + side d. Returns {('pair'|'triple', fac): nodes}."""
    a0 = astar(beta0)
    c = a0 + side * d
    out = {}
    for f in PAIR_H:
        nd = (c - f * d, c + f * d)
        if T_lo() <= nd[0] and nd[1] <= HI:
            out[("pair", f)] = nd
    for f in TRIPLE_H:
        nd = (c - f * d, c, c + f * d)
        if T_lo() <= nd[0] and nd[2] <= HI:
            out[("triple", f)] = nd
    return out


def T_lo():
    return 0.751


def side_sets(beta0):
    a0 = astar(beta0)
    out = {}
    if a0 - SIDE_GAP > 0.7515:
        for n in SIDE_NS:
            out[("left", n)] = T.u_nodes(0.751, a0 - SIDE_GAP, n)
    for n in SIDE_NS:
        out[("right", n)] = T.u_nodes(a0 + SIDE_GAP, HI, n)
    return out


def build(label, main=True):
    """All models and alpha requests for a label. main=True: chi4 full design; else the coarse secondary design."""
    if main:
        betas, gammas, los, ns = BETAS, GAMMAS, LOS, NS
    else:
        betas, gammas, los, ns = SECONDARY["betas"], SECONDARY["gammas"], SECONDARY["los"], SECONDARY["ns"]
    b0 = T.Model(label)
    models = {b0.name: b0}
    pm = planted_models(label, betas, gammas)
    fm = fine_models(label, los, gammas) if main else {}
    req: dict = {}

    def add(alphas, ms):
        for a in alphas:
            req.setdefault(key(a), set()).update(m.name for m in ms)

    for m in list(pm.values()) + list(fm.values()):
        models[m.name] = m
    for (lo, n), nd in node_sets(los, ns).items():
        add(midpoints(nd), [models[label]] + list(pm.values()) + [m for (l2, _, _), m in fm.items() if l2 == lo])
    for b in betas:
        ms = [pm[(b, g)] for g in gammas]
        for nd in side_sets(b).values():
            add(midpoints(nd), ms + [models[label]])
        if main and b in DMAX_BETAS:
            for d in DMAX_DS:
                for side in (1, -1):
                    for nd in dmax_alphas(b, d, side).values():
                        add(midpoints(nd), ms)
    return models, pm, fm, req


# ------------------------------------------------------------------ analysis
def analyse(label, store: Store, main=True):
    models, pm, fm, _ = build(label, main)
    if main:
        betas, gammas, los, ns = BETAS, GAMMAS, LOS, NS
    else:
        betas, gammas, los, ns = SECONDARY["betas"], SECONDARY["gammas"], SECONDARY["los"], SECONDARY["ns"]
    sets = node_sets(los, ns)
    res = {"label": label, "res": RES, "hi": HI}

    def pk(m, nd):
        return pick_err(store.Cf(m), store.Ef(m), nd, [astar(b) for b, _ in m.planted])

    base = {f"{lo}/{n}": dict(zip(("lam", "err", "status"), pk(models[label], nd))) for (lo, n), nd in sets.items()}
    res["base"] = base
    table = []
    for (b, g), m in pm.items():
        for lo in los:
            rows = [(n,) + pk(m, sets[(lo, n)]) for n in ns]
            ok = [r for r in rows if r[3] != "singular"] or rows
            n, lam, err, st = min(ok, key=lambda r: (r[1] if r[1] == r[1] else 0.0))
            table.append({"beta0": b, "gamma": g, "alpha_star": astar(b), "lo": lo, "n_best": n, "lam": lam,
                          "err": err, "status": st, "straddles": lo < astar(b) < HI,
                          "per_n": {str(r[0]): [r[1], r[2], r[3]] for r in rows}})
    res["table"] = table

    # (2) minimal detectable beta0 - 1/2 vs lo
    thr = []
    for lo in los:
        for g in gammas:
            coarse = [r["beta0"] for r in table if r["lo"] == lo and r["gamma"] == g and r["status"] == "negative beyond error"]
            row = {"lo": lo, "gamma": g, "expected": 2 * (lo - 0.75),
                   "coarse_min": (min(coarse) - 0.5) if coarse else None}
            if fm:
                det = {}
                for dl in FINE_DELTAS:
                    if (lo, dl, g) in fm:
                        rows = [pk(fm[(lo, dl, g)], sets[(lo, n)]) for n in ns]
                        rows = [r for r in rows if r[2] != "singular"]
                        if not rows:
                            continue
                        lam, err, st = min(rows, key=lambda r: r[0])
                        det[str(dl)] = [lam, err, st]
                row["fine"] = det
                pos = [float(dl) for dl, v in det.items() if v[2] == "negative beyond error" and float(dl) > 0]
                row["delta_min"] = min(pos) if pos else None
                row["fine_min"] = (2 * (lo + min(pos)) - 1.5) if pos else None
                row["below_lo_detected"] = any(v[2] == "negative beyond error" for dl, v in det.items() if float(dl) < 0)
            thr.append(row)
    res["threshold"] = thr

    # (3) detection distance d_max(gamma)
    if main:
        dm = []
        for b in DMAX_BETAS:
            for g in gammas:
                m = pm[(b, g)]
                C, E = store.Cf(m), store.Ef(m)
                per_d = []
                for d in DMAX_DS:
                    best = {"pair": None, "triple": None}
                    for side in (1, -1):
                        for (kind, f), nd in dmax_alphas(b, d, side).items():
                            if kind == "pair":
                                lam, err, st = pick_err(C, E, nd)
                                val = (-T.pair_defect(lambda a: C(key(a)), nd[0], nd[1]), lam, err, st, side, f)
                            else:
                                lam, err, st = pick_err(C, E, nd)
                                val = (-lam, lam, err, st, side, f)
                            if best[kind] is None or val[1] / max(val[2], 1e-300) < best[kind][1] / max(best[kind][2], 1e-300):
                                best[kind] = val
                    per_d.append({"d": d, **{k: (list(v) if v else None) for k, v in best.items()}})
                out = {"beta0": b, "gamma": g, "per_d": per_d}
                for kind in ("pair", "triple"):
                    det = [r["d"] for r in per_d if r[kind] and r[kind][3] == "negative beyond error"]
                    out[f"dmax_{kind}"] = max(det) if det else None
                    # contiguity: every smaller d also detected?
                    out[f"contiguous_{kind}"] = bool(det) and all(
                        r[kind] and r[kind][3] == "negative beyond error" for r in per_d if r["d"] <= max(det) and r[kind])
                dm.append(out)
        res["dmax"] = dm
        fits = {}
        for b in DMAX_BETAS:
            for kind in ("pair", "triple"):
                pts = [(r["gamma"], math.log(r[f"dmax_{kind}"])) for r in dm if r["beta0"] == b and r[f"dmax_{kind}"]]
                if len(pts) >= 3:
                    x, yv = np.array(pts).T
                    sl, ic = np.polyfit(x, yv, 1)
                    fits[f"{b}/{kind}"] = {"slope": float(sl), "intercept": float(ic), "n": len(pts),
                                           "slope_over_pi": float(sl / math.pi)}
        res["dmax_fit"] = fits

    # (4) one-sided controls
    ctrl = []
    for (b, g), m in pm.items():
        for (side, n), nd in side_sets(b).items():
            lam, err, st = pk(m, nd)
            ctrl.append({"beta0": b, "gamma": g, "side": side, "n": n, "span": [float(nd[0]), float(nd[-1])],
                         "lam": lam, "err": err, "status": st})
    for r in table:
        if r["lo"] > r["alpha_star"]:
            for n, v in r["per_n"].items():
                ctrl.append({"beta0": r["beta0"], "gamma": r["gamma"], "side": "right(main grid)", "n": int(n),
                             "span": [r["lo"], HI], "lam": v[0], "err": v[1], "status": v[2]})
    res["controls"] = ctrl
    res["controls_summary"] = {st: sum(c["status"] == st for c in ctrl)
                               for st in ("PSD within error", "inconclusive", "negative beyond error")}
    return res


# ------------------------------------------------------------------ supplementary design (all three labels)
SUPP = {"labels": ("chi4", "zeta", "chi3_1"), "betas": (0.51, 0.52, 0.55, 0.6, 0.7, 0.8, 0.9),
        "gammas": (0.0, 5.0, 10.0, 13.0, 16.3, 18.3, 20.0), "los": (0.751, 0.76, 0.8, 0.9), "ns": (4, 8)}
CM_ALPHAS = tuple(round(0.752 + 0.008 * k, 6) for k in range(30))       # 0.752 .. 0.984, forward window 3 h
CM_H, CM_K = 2e-3, 3
LOCAL_H = (1e-4, 1e-3, 1e-2)                                            # local straddling sets around alpha*


def local_sets(beta0):
    """Asymmetric straddling sets (no midpoint at alpha*): pair (a*-h, a*+2h), quad (a*-3h, a*-h, a*+2h, a*+4h)."""
    a0 = astar(beta0)
    out = {}
    for h in LOCAL_H:
        for kind, offs in (("pair", (-1, 2)), ("quad", (-3, -1, 2, 4))):
            nd = tuple(a0 + o * h for o in offs)
            if nd[0] >= 0.7505 and nd[-1] <= HI:
                out[(kind, h)] = nd
    return out


def supp_store(label):
    return Store(label, OUT / f"planted_supp_values_{label}.json")


def supp_build(label):
    b0 = T.Model(label)
    pm = planted_models(label, SUPP["betas"], SUPP["gammas"])
    models = {b0.name: b0, **{m.name: m for m in pm.values()}}
    allm = list(models.values())
    req: dict = {}

    def add(alphas, ms):
        for a in alphas:
            req.setdefault(key(a), set()).update(m.name for m in ms)

    for nd in node_sets(SUPP["los"], SUPP["ns"]).values():
        add(midpoints(nd), allm)
    for b in SUPP["betas"]:
        for nd in side_sets(b).values():
            add(midpoints(nd), [b0] + [pm[(b, g)] for g in SUPP["gammas"]])
        for nd in local_sets(b).values():
            add(midpoints(nd), [pm[(b, g)] for g in SUPP["gammas"]])
    add([a + i * CM_H for a in CM_ALPHAS for i in range(CM_K + 1)], allm)
    return models, pm, req


def cm_err(Cf, Ef, alpha, poles=()):
    """[(k, value, err, status)] for (-1)^k Delta_h^k C / h^k, k = 1..CM_K; None if the window hits a pole."""
    pts = [key(alpha + i * CM_H) for i in range(CM_K + 1)]
    if any(abs(x - p) < 1e-10 for x in pts for p in poles):
        return None
    vals = T.cm_signs(lambda a: Cf(key(a)), alpha, CM_H, CM_K)
    out = []
    for k, v in enumerate(vals, 1):
        e = sum(math.comb(k, i) * Ef(pts[i]) for i in range(k + 1)) / CM_H ** k
        out.append((k, v, e, status(v, e)))
    return out


def supp_analyse(label, store):
    models, pm, _ = supp_build(label)
    b0 = models[label]
    sets = node_sets(SUPP["los"], SUPP["ns"])
    res = {"label": label, "res": RES, "hi": HI, "design": SUPP}

    def pk(m, nd):
        return pick_err(store.Cf(m), store.Ef(m), nd, [astar(b) for b, _ in m.planted])

    res["base"] = {f"{lo}/{n}": dict(zip(("lam", "err", "status"), pk(b0, nd))) for (lo, n), nd in sets.items()}
    table = []
    for (b, g), m in pm.items():
        for (lo, n), nd in sets.items():
            lam, err, st = pk(m, nd)
            table.append({"beta0": b, "gamma": g, "alpha_star": astar(b), "lo": lo, "n": n, "lam": lam, "err": err,
                          "status": st, "straddles": lo < astar(b) < HI})
    res["table"] = table
    neg = lambda r: r["status"] == "negative beyond error"
    thr = []
    for lo in SUPP["los"]:
        for n in SUPP["ns"] + ("any",):
            for g in SUPP["gammas"]:
                det = [r["beta0"] for r in table if r["lo"] == lo and r["gamma"] == g and neg(r)
                       and (n == "any" or r["n"] == n)]
                thr.append({"lo": lo, "n": n, "gamma": g, "expected": 2 * (lo - 0.75),
                            "min_detected": (min(det) - 0.5) if det else None})
    res["threshold"] = thr
    res["detect_any"] = {f"{b}/{g}": any(neg(r) for r in table if r["beta0"] == b and r["gamma"] == g)
                         for (b, g) in pm}
    loc = []
    for (b, g), m in pm.items():
        for (kind, h), nd in local_sets(b).items():
            lam, err, st = pk(m, nd)
            loc.append({"beta0": b, "gamma": g, "kind": kind, "h": h, "lam": lam, "err": err, "status": st})
    res["local"] = loc
    res["detect_local"] = {str(g): min([r["beta0"] - 0.5 for r in loc if r["gamma"] == g and neg(r)], default=None)
                           for g in SUPP["gammas"]}
    res["detect_all"] = {str(g): min([r["beta0"] - 0.5 for r in table + loc if r["gamma"] == g and neg(r)],
                                     default=None) for g in SUPP["gammas"]}
    fits = {}
    for b in (0.6, 0.7, 0.8):
        pts = [(r["gamma"], math.log(-r["lam"])) for r in table
               if r["beta0"] == b and r["lo"] == 0.751 and r["n"] == 8 and neg(r)]
        if len(pts) >= 3:
            x, yv = np.array(pts).T
            sl, ic = np.polyfit(x, yv, 1)
            fits[str(b)] = {"slope": float(sl), "slope_over_pi": float(sl / math.pi), "n": len(pts)}
    res["lam_gamma_fit"] = fits
    ctrl = []
    for (b, g), m in pm.items():
        for (side, n), nd in side_sets(b).items():
            lam, err, st = pk(m, nd)
            ctrl.append({"beta0": b, "gamma": g, "side": side, "n": n, "span": [float(nd[0]), float(nd[-1])],
                         "lam": lam, "err": err, "status": st})
    res["controls"] = ctrl
    res["controls_summary"] = {st: sum(c["status"] == st for c in ctrl)
                               for st in ("PSD within error", "inconclusive", "negative beyond error")}
    cm = {}
    for m in [b0] + list(pm.values()):
        poles = [astar(b) for b, _ in m.planted]
        fails, tot, inc = [], 0, 0
        for a in CM_ALPHAS:
            r = cm_err(store.Cf(m), store.Ef(m), a, poles)
            if r is None:
                continue
            for k, v, e, st in r:
                tot += 1
                inc += st == "inconclusive"
                if st == "negative beyond error":
                    fails.append([a, k, v, e])
        cm[m.name] = {"planted": [list(p) for p in m.planted], "n_tests": tot, "n_fail": len(fails),
                      "n_inconclusive": inc, "fail_alpha_range": [min(f[0] for f in fails), max(f[0] for f in fails)]
                      if fails else None, "fails": fails}
    res["cm"] = cm
    return res


def supp(labels=SUPP["labels"], log=print):
    out = {}
    for lab in labels:
        models, _, req = supp_build(lab)
        st = supp_store(lab)
        log(f"supp {lab}: {len(models)} models, {len(req)} alphas")
        st.compute(req, models, log=log)
        r = supp_analyse(lab, st)
        (OUT / f"planted_supp_{lab}.json").write_text(json.dumps(r, indent=1))
        out[lab] = r
    return out


# ------------------------------------------------------------------ markdown summary
FINDINGS = """## Findings (numerical evidence only; nothing here proves GRH)

1. Unperturbed chi4, zeta, chi3_1: no Pick set and no CM test is negative beyond error. Every 4-node u-set is
   PSD within error; several 8-node sets on narrow spans have lambda_min below the ~2e-13 error level and are
   reported "inconclusive", not PSD.
2. Every planted zero with beta0 - 1/2 >= 0.01 and gamma <= 20 is detected (negative beyond error) by some
   straddling set, for all three labels. Fixed u-node sets on [0.751, 0.99] stop detecting small beta0 - 1/2
   (0.01-0.05) from gamma ~ 13-16.3 on (zeta 0.05: 20); larger beta0 (>= 0.6) persists to gamma 16.3-20. Local
   straddling sets with spacing h = 1e-4 .. 1e-2 around alpha* recover all (lambda -2e-10 .. -2e-9 at gamma = 20,
   err ~ 1e-13).
3. Straddling is necessary: no set lying on one side of alpha* is ever negative (one-sided controls: 0 NEG for all
   labels) and no fine-scan plant with alpha* < lo is detected. The minimal detectable beta0 - 1/2 tracks the
   straddling bound 2 (lo - 3/4): chi4 fine scan 0.003 / 0.022 / 0.102-0.104 / 0.302 at lo = 0.751 / 0.76 / 0.8 / 0.9
   (bounds 0.002 / 0.02 / 0.1 / 0.3) for gamma <= 10, slightly higher or lost at gamma = 15 (see 4b).
4. Height dependence: at fixed nodes the negative lambda_min decays like e^{c gamma} with c/pi = -0.51 .. -0.66,
   consistent with the e^{-pi gamma/2} size of the residue |Gamma((1 - rho)/2)|^2. The detection distance d_max
   decays more slowly (overall slope/pi ~ -0.1, about -0.22 between gamma 10 and 15), consistent with the
   heuristic d_max^3 ~ residue (singular term A/d against curvature ~ d^2), i.e. slope/pi -> -1/6.
5. CM signs (forward differences, h = 0.002): unperturbed labels 0 failures; planted models fail only on windows
   left of (or straddling) alpha*, where the singular term 1/(alpha* - alpha) increases; failures vanish for
   gamma >= 13-16.3 at this h (the CM test is much weaker than the Pick test at large gamma).

Comparison with the remote Claude (independent code): minimal detectable beta0 - 1/2 at lo = 0.751 / 0.76 / 0.8 /
0.9 was 0.005-0.002 / 0.03-0.02 / 0.15-0.1 / 0.45-0.3; ours 0.003 / 0.022 / 0.102-0.104 / 0.302 (fine scan): agreement,
ours at the lower end of each range (both are the straddling bound plus a grid step). Pair plants: remote detected
from beta0 - 1/2 = 0.025 for gamma <= 13, partially at 16.3, nothing for gamma >= 18.3. With fixed u-node sets we
agree (small beta0 - 1/2 detected up to gamma ~ 13, partial at 16.3-18.3, absent at 20 except large beta0). We
disagree that gamma >= 18.3 is an intrinsic limit: node sets within ~1e-4 of alpha* still detect beta0 - 1/2 = 0.01
at gamma = 20 in double precision, so the cutoff is a node-placement effect (it will bite at larger gamma, where
the residue e^{-pi gamma/2} falls below the 1e-14 relative error floor).
"""


def _f(x, nd=1):
    return "-" if x is None else (f"{x:.{nd}e}" if isinstance(x, float) and (abs(x) < 1e-2 or abs(x) >= 1e3) and x != 0
                                  else (f"{x:.3g}" if isinstance(x, float) else str(x)))


ST = {"negative beyond error": "NEG", "PSD within error": "PSD", "inconclusive": "inc", "singular": "sing"}


def write_md(labels=SUPP["labels"]):
    L = []
    sp = {lab: json.loads((OUT / f"planted_supp_{lab}.json").read_text()) for lab in labels
          if (OUT / f"planted_supp_{lab}.json").exists()}
    main = json.loads((OUT / "planted_chi4.json").read_text()) if (OUT / "planted_chi4.json").exists() else None
    L.append("# Track 3: planted off-line zero controls (numerical evidence, not a proof of GRH)\n")
    L.append("Generated by `python -m riemann_lab.t3_planted md` from `planted_supp_<label>.json` (supplementary "
             "design, all three labels) and `planted_chi4.json` (main chi4 design with the fine threshold scan and "
             "the detection distance d_max). A planted zero beta0 + i gamma (with its conjugate) puts a "
             "1/|alpha - alpha*| singularity at alpha* = (1 + beta0)/2. Every C value is computed with (n_gl, Y) = "
             "(24, 45) and (32, 45); err is a Weyl bound on the scaled Pick matrix built from |difference| + 1e-14 C. "
             "NEG = negative beyond error, PSD = PSD within error, inc = inconclusive (|lambda| <= err), "
             "sing = a node midpoint sits on alpha*. u-node sets: n nodes equally spaced in u = -log(alpha - 3/4) on "
             f"[lo, {HI}].\n")
    if sp:
        L.append("## 1. Unperturbed labels: scaled lambda_min (err) on the u-node sets\n")
        keys = list(next(iter(sp.values()))["base"])
        L.append("| label | " + " | ".join(keys) + " |")
        L.append("|---" * (len(keys) + 1) + "|")
        for lab, r in sp.items():
            L.append(f"| {lab} | " + " | ".join(f"{_f(v['lam'])} ({_f(v['err'])}) {ST[v['status']]}"
                                               for v in r["base"].values()) + " |")
        L.append("")
        L.append("## 2. Positivity margin: most negative scaled lambda_min over the straddling u-node sets\n")
        L.append("Cell: min over (lo, n) of scaled lambda_min, its err and verdict; `L:` = best local straddling "
                 "set (pair (a*-h, a*+2h) or quad, h = 1e-4..1e-2) when no u-node set detects.\n")
        for lab, r in sp.items():
            gs, bs = r["design"]["gammas"], r["design"]["betas"]
            L.append(f"**{lab}**\n")
            L.append("| beta0 \\ gamma | " + " | ".join(_f(g) for g in gs) + " |")
            L.append("|---" * (len(gs) + 1) + "|")
            for b in bs:
                cells = []
                for g in gs:
                    rows = [t for t in r["table"] if t["beta0"] == b and t["gamma"] == g and t["status"] != "singular"]
                    t = min(rows, key=lambda t: t["lam"])
                    c = f"{_f(t['lam'])} ({_f(t['err'])}) {ST[t['status']]}"
                    if t["status"] != "negative beyond error":
                        lr = [x for x in r["local"] if x["beta0"] == b and x["gamma"] == g and x["status"] != "singular"]
                        if lr:
                            x = min(lr, key=lambda x: x["lam"] / max(x["err"], 1e-300))
                            c += f"; L: {_f(x['lam'])} ({_f(x['err'])}) {ST[x['status']]}"
                    cells.append(c)
                L.append(f"| {b} | " + " | ".join(cells) + " |")
            L.append("")
        L.append("## 3. One-sided controls (all nodes on one side of alpha*, gap 0.002)\n")
        L.append("| label | PSD within error | inconclusive | negative beyond error |")
        L.append("|---|---|---|---|")
        for lab, r in sp.items():
            c = r["controls_summary"]
            L.append(f"| {lab} | {c['PSD within error']} | {c['inconclusive']} | {c['negative beyond error']} |")
        if main:
            c = main["controls_summary"]
            L.append(f"| chi4 (main design) | {c['PSD within error']} | {c['inconclusive']} | "
                     f"{c['negative beyond error']} |")
        L.append("")
        L.append("## 4. Minimal detectable beta0 - 1/2 vs lo and n (u-node sets, coarse beta0 grid "
                 f"{list(next(iter(sp.values()))['design']['betas'])})\n")
        L.append("Straddling bound: detection needs alpha* > lo, i.e. beta0 - 1/2 > 2 (lo - 3/4).\n")
        gs = next(iter(sp.values()))["design"]["gammas"]
        L.append("| label | lo | n | bound | " + " | ".join(f"g={_f(g)}" for g in gs) + " |")
        L.append("|---" * (4 + len(gs)) + "|")
        for lab, r in sp.items():
            for lo in r["design"]["los"]:
                for n in list(r["design"]["ns"]) + ["any"]:
                    rows = {t["gamma"]: t for t in r["threshold"] if t["lo"] == lo and t["n"] == n}
                    L.append(f"| {lab} | {lo} | {n} | {_f(2 * (lo - 0.75))} | " +
                             " | ".join(_f(rows[g]["min_detected"]) for g in gs) + " |")
        L.append("")
    if main:
        L.append("### 4b. chi4 fine scan (main design): alpha* = lo + delta, best of n = 4, 6, 8\n")
        gs = sorted({t["gamma"] for t in main["threshold"]})
        L.append("| lo | bound 2(lo-3/4) | " + " | ".join(f"g={_f(g)}" for g in gs) + " |")
        L.append("|---" * (2 + len(gs)) + "|")
        for lo in sorted({t["lo"] for t in main["threshold"]}):
            rows = {t["gamma"]: t for t in main["threshold"] if t["lo"] == lo}
            L.append(f"| {lo} | {_f(2 * (lo - 0.75))} | " + " | ".join(
                _f(rows[g].get("fine_min")) for g in gs) + " |")
        L.append("\nNo fine-scan plant with alpha* < lo (delta < 0) was ever detected: "
                 f"{not any(t.get('below_lo_detected') for t in main['threshold'])}.\n")
    if sp:
        L.append("## 5. Height dependence\n")
        L.append("Smallest detected beta0 - 1/2 by any set (u-node or local) per gamma:\n")
        gs = next(iter(sp.values()))["design"]["gammas"]
        L.append("| label | " + " | ".join(f"g={_f(g)}" for g in gs) + " | fit slope/pi of log(-lambda) vs gamma "
                 "(lo 0.751, n 8) |")
        L.append("|---" * (len(gs) + 2) + "|")
        for lab, r in sp.items():
            fits = ", ".join(f"b={b}: {v['slope_over_pi']:.3f} ({v['n']} pts)" for b, v in r["lam_gamma_fit"].items())
            L.append(f"| {lab} | " + " | ".join(_f(r["detect_all"][str(g)]) for g in gs) + f" | {fits or '-'} |")
        L.append("")
    if main and main.get("dmax"):
        L.append("chi4 detection distance d_max (largest distance of the nearest node from alpha* still detected), "
                 "main design:\n")
        gs = sorted({t["gamma"] for t in main["dmax"]})
        L.append("| beta0 | kind | " + " | ".join(f"g={_f(g)}" for g in gs) + " | slope/pi of log d_max |")
        L.append("|---" * (3 + len(gs)) + "|")
        for b in DMAX_BETAS:
            for kind in ("pair", "triple"):
                rows = {t["gamma"]: t for t in main["dmax"] if t["beta0"] == b}
                ft = main["dmax_fit"].get(f"{b}/{kind}")
                L.append(f"| {b} | {kind} | " + " | ".join(_f(rows[g][f"dmax_{kind}"]) for g in gs) +
                         (f" | {ft['slope_over_pi']:.3f} |" if ft else " | - |"))
        L.append("")
    if sp:
        L.append(f"## 6. Complete-monotonicity sign failures (forward differences, h = {CM_H}, k = 1..{CM_K}, "
                 f"{len(CM_ALPHAS)} base points in [{CM_ALPHAS[0]}, {CM_ALPHAS[-1]}])\n")
        L.append("Cell: failures beyond error / tests (alpha range of the failures). Windows touching alpha* "
                 "are skipped.\n")
        for lab, r in sp.items():
            gs, bs = r["design"]["gammas"], r["design"]["betas"]
            bm = r["cm"][lab]
            L.append(f"**{lab}** (unperturbed: {bm['n_fail']}/{bm['n_tests']} failures, "
                     f"{bm['n_inconclusive']} inconclusive)\n")
            L.append("| beta0 \\ gamma | " + " | ".join(_f(g) for g in gs) + " |")
            L.append("|---" * (len(gs) + 1) + "|")
            for b in bs:
                cells = []
                for g in gs:
                    c = r["cm"][T.Model(lab, [(b, g)]).name]
                    rg = c["fail_alpha_range"]
                    cells.append(f"{c['n_fail']}/{c['n_tests']}" + (f" [{rg[0]:.3f},{rg[1]:.3f}]" if rg else ""))
                L.append(f"| {b} | " + " | ".join(cells) + " |")
            L.append("")
    mpf = OUT / "planted_mpcheck.json"
    if mpf.exists():
        mc = json.loads(mpf.read_text())
        L.append("## 7. Precision cross-checks\n")
        for x in mc["mp"]:
            L.append(f"- mpmath (dps 20) vs double, {x['label']} planted {x['planted']} at alpha = {x['alpha']}: "
                     f"relative difference {x['rel']:.1e}.")
        L.append("- Y = 45 vs 55, max relative change of C over the 35 main chi4 planted models: " +
                 ", ".join(f"alpha {y['alpha']}: {y['max_rel']:.1e}" for y in mc["Y45_vs_55"]) + ".")
        L.append("")
    L.append(FINDINGS)
    (OUT / "planted.md").write_text("\n".join(L) + "\n")
    return "\n".join(L)


# ------------------------------------------------------------------ driver
def compute(labels=("chi4", "chi3_1", "zeta"), log=print):
    for lab in labels:
        main = lab == "chi4"
        models, _, _, req = build(lab, main)
        st = Store(lab)
        log(f"{lab}: {len(models)} models, {len(req)} alphas")
        st.compute(req, models, log=log)


def report(labels=("chi4", "chi3_1", "zeta")):
    allres = {}
    for lab in labels:
        st = Store(lab)
        r = analyse(lab, st, main=(lab == "chi4"))
        (OUT / f"planted_{lab}.json").write_text(json.dumps(r, indent=1))
        allres[lab] = r
    return allres


def mp_check(pairs=(("chi4", (0.8, 0.0), 0.88), ("chi4", (0.6, 6.0), 0.85)), dps=20):
    """mpmath cross-check of a few planted values against the primary double value."""
    out = []
    for lab, pz, a in pairs:
        m = T.Model(lab, [pz])
        c = float(batch_C(lab, [m], a)[0])
        cm = float(T.counterterm_mp(m, a, dps=dps))
        out.append({"label": lab, "planted": list(pz), "alpha": a, "double": c, "mp": cm, "rel": abs(c / cm - 1)})
    ych = y_check()
    (OUT / "planted_mpcheck.json").write_text(json.dumps({"mp": out, "Y45_vs_55": ych}, indent=1))
    return out, ych


def y_check(label="chi4", alphas=(0.7601, 0.8, 0.9001, 0.98)):
    """Max relative change of C between Y = 45 and Y = 55 over the 35 main planted models at a few alphas."""
    ms = [T.Model(label, [(b, g)]) for b in BETAS for g in GAMMAS]
    out = []
    for a in alphas:
        v1, v2 = batch_C(label, ms, a, Y=45.0), batch_C(label, ms, a, Y=55.0)
        ok = np.array([min(abs(a - astar(b)) for b, _ in m.planted) > 1e-10 for m in ms])
        out.append({"alpha": a, "max_rel": float(np.max(np.abs(v2[ok] / v1[ok] - 1)))})
    return out


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "all"
    labs = tuple(sys.argv[2:]) or ("chi4", "chi3_1", "zeta")
    if cmd in ("compute", "all"):
        compute(labs)
    if cmd in ("report", "all"):
        report(labs)
    if cmd == "md":
        print(write_md())
    if cmd == "supp":
        supp(tuple(sys.argv[2:]) or SUPP["labels"])
    if cmd == "mp":
        print(mp_check())
