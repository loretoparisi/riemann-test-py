"""Track 3: Arb (python-flint) certificates of positive definiteness of *truncated* Pick matrices of the counterterm.

FINITE EVIDENCE ONLY. Nothing here proves or certifies anything about GRH or RH.

For a label of `t3_pick.LABELS` (Dirichlet L(w, chi), or zeta) put

    H_chi(s) = Gamma(s) (1/L(1-2s, chi) - 1/L(1, chi))     (the 1/L(1) term is 0 for zeta, as in `t3_pick`),
    C_Y(alpha) = (1/2pi) int_{-Y}^{Y} |H_chi(1-alpha+iy)|^2 dy.

Rigorous part. On the real y-axis, with c = 1 - alpha,

    |H_chi(c+iy)|^2 = G(y) := H_chi(c+iy) * H_chibar(c-iy),

because conj Gamma(s) = Gamma(conj s), conj L(w, chi) = L(conj w, chibar) and conj(1/L(1,chi)) = 1/L(1,chibar). G is
meromorphic in y, so `acb.integral` (Petras' algorithm in Arb: Gauss-Legendre with error bounds from the size of G on
ellipses; poles make the bound infinite and force bisection) gives a rigorous enclosure of C_Y(alpha) on [-Y, Y].
Midpoints m_jk = (a_j + a_k)/2 of the dyadic nodes a_j are exact in Arb. The truncated Pick matrix
P_Y = [C_Y(m_jk)] is then certified positive definite by an Arb LDL^T factorisation whose pivots are all balls
contained in (0, inf); and a lower bound lambda_min(A_Y) >= sigma for the diagonally scaled matrix
A_Y = D^-1/2 P_Y D^-1/2 (D = diag P_Y) is certified by the Arb LDL^T of A_Y - sigma I.

Non-rigorous part. The tail C(alpha) - C_Y(alpha) = (1/2pi) int_{|y|>Y} |H|^2 dy is NOT bounded here: an unconditional
bound needs a bound for 1/L(w, chi) on Re w = 2 alpha - 1 in (1/2, 1), i.e. a zero-free region there, which is what is
not known. We only report the double-precision estimate of the tail on Y < |y| < Y_tail (`t3_pick.Model.H`, graded
Gauss-Legendre), and the resulting Weyl margin sigma - n max_jk |T_jk| / sqrt(P_jj P_kk), so a reader can judge that
the tail does not change the sign.

Run:  OMP_NUM_THREADS=1 python -m riemann_lab.t3_arb   (writes results/track3/arb_evidence.json and .md)
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from flint import acb, arb, ctx, dirichlet_char

from . import t3_pick as P

OUT = Path(__file__).resolve().parent.parent / "results" / "track3"
DYADIC = 2.0 ** -20


# ------------------------------------------------------------------ characters in Arb
@lru_cache(maxsize=None)
def conrey_index(label: str, conj: bool = False):
    """(q, l) with dirichlet_char(q, l) equal to the character of `label` (or its conjugate); None for zeta."""
    chi = P.D34.character(label)
    if chi is None:
        return None
    q = chi.q
    want = [complex(v).conjugate() if conj else complex(v) for v in chi.values]
    for l in range(1, q):
        if math.gcd(l, q) != 1:
            continue
        c = dirichlet_char(q, l)
        if all(abs(complex(c(n)) - want[n]) < 1e-9 for n in range(q)):
            return (q, l)
    raise ValueError(f"no Conrey index for {label}")


def _L(label: str, conj: bool = False):
    ql = conrey_index(label, conj)
    if ql is None:
        return lambda w: w.zeta()
    c = dirichlet_char(*ql)
    return lambda w: acb.dirichlet_l(w, c)


def integrand(label: str, alpha):
    """G(y) = H_chi(c+iy) H_chibar(c-iy), c = 1 - alpha (alpha an exact arb); G(y) = |H(c+iy)|^2 for real y."""
    L, Lb = _L(label), _L(label, conj=True)
    if P.D34.character(label) is None:
        inv1 = inv1b = acb(0)
    else:
        inv1, inv1b = 1 / L(acb(1)), 1 / Lb(acb(1))
    c = 1 - alpha
    I = acb(0, 1)

    def G(y, _analytic):  # meromorphic in y: the analytic flag can be ignored (poles give non-finite balls)
        s1 = c + I * y
        s2 = c - I * y
        return s1.gamma() * (1 / L(1 - 2 * s1) - inv1) * s2.gamma() * (1 / Lb(1 - 2 * s2) - inv1b)
    return G


def breakpoints(label: str, alpha: float, Y: float) -> list:
    """Split points: 0, +-Y and the near-pole ordinates -gamma/2 (any partition is rigorous; this only saves time)."""
    m = P.Model(label)
    pts = {-Y, 0.0, Y} | {float(y0) for y0, _ in m.peaks(alpha, Y) if -Y < y0 < Y}
    return sorted(pts)


def C_Y_arb(label: str, alpha: float, Y: float = 20.0, prec: int = 96, tol_bits: int | None = None):
    """Rigorous Arb enclosure of C_Y(alpha) (alpha an exact double, Y an exact double)."""
    old = ctx.prec
    ctx.prec = prec
    try:
        tol = arb(2) ** (-(tol_bits if tol_bits is not None else prec - 16))
        a = arb(alpha)
        G = integrand(label, a)
        brk = breakpoints(label, alpha, Y)
        tot = acb(0)
        for x0, x1 in zip(brk[:-1], brk[1:]):
            tot += acb.integral(G, arb(x0), arb(x1), rel_tol=tol, eval_limit=10 ** 8)
        val = tot / (2 * arb.pi())
        if not (val.imag.contains(0) and val.real.is_finite()):
            raise ArithmeticError(f"bad enclosure {val}")
        return val.real
    finally:
        ctx.prec = old


# ------------------------------------------------------------------ serialisation across processes (exact)
def _ser(x: arb):
    m, e = x.mid().man_exp()
    rm, re = x.rad().mid().man_exp()
    return (int(m), int(e), int(rm), int(re))


def _deser(t, prec: int = 256) -> arb:
    m, e, rm, re = t
    old = ctx.prec
    ctx.prec = prec
    try:
        mid = arb(m) * arb(2) ** e
        rad = arb(rm) * arb(2) ** re
        return mid + arb(0, 1) * rad  # [mid +/- rad], rounded outwards
    finally:
        ctx.prec = old


def _task(args):
    label, alpha, Y, prec, tol_bits = args
    t0 = time.process_time()   # CPU time: wall time is unreliable on the shared, oversubscribed box
    v = C_Y_arb(label, alpha, Y, prec, tol_bits)
    return (label, alpha, Y, prec, tol_bits), _ser(v), time.process_time() - t0


# ------------------------------------------------------------------ nodes, matrices
def dyadic(x) -> np.ndarray:
    """Round nodes to multiples of 2^-20, so every midpoint (a_j + a_k)/2 is exact in double and in Arb."""
    return np.round(np.asarray(x, float) / DYADIC) * DYADIC


def dyadic_grid(lo: float, hi: float, n: int) -> np.ndarray:
    """Arithmetic progression lo' + j h' (j < n) with lo', h' multiples of 2^-20 (close to linspace(lo, hi, n)):
    exact dyadic nodes whose n^2 midpoints take only 2n - 1 distinct values."""
    lo_d = round(lo / DYADIC) * DYADIC
    h = round((hi - lo) / (n - 1) / DYADIC) * DYADIC
    return np.array([lo_d + j * h for j in range(n)])


def midpoints(nodes) -> list:
    nodes = [float(a) for a in nodes]
    return sorted({(a + b) / 2 for a in nodes for b in nodes})


def pick_arb(nodes, values: dict) -> list:
    nodes = [float(a) for a in nodes]
    return [[values[(a + b) / 2] for b in nodes] for a in nodes]


def ldlt_pivots(M: list) -> list:
    """Pivots d_k of the Arb LDL^T factorisation (no pivoting) of the symmetric matrix M. All d_k > 0 (as balls)
    certifies M positive definite (Sylvester: d_1...d_k are the ratios of the leading principal minors)."""
    n = len(M)
    A = [row[:] for row in M]
    d = []
    for k in range(n):
        dk = A[k][k]
        d.append(dk)
        if not dk > 0:
            return d  # certification fails; remaining pivots meaningless
        for i in range(k + 1, n):
            lik = A[i][k] / dk
            for j in range(k + 1, i + 1):
                A[i][j] = A[i][j] - lik * A[j][k]
                A[j][i] = A[i][j]
    return d


def scaled(M: list) -> list:
    r = [M[i][i].sqrt() for i in range(len(M))]
    return [[M[i][j] / (r[i] * r[j]) for j in range(len(M))] for i in range(len(M))]


def certify(M: list, lam_hint: float) -> dict:
    """PD certificate of M (pivots) and a certified lower bound sigma <= lambda_min(D^-1/2 M D^-1/2)."""
    piv = ldlt_pivots(M)
    pd = len(piv) == len(M) and all(p > 0 for p in piv)
    A = scaled(M) if pd else None
    sigma, piv_s = None, None
    if pd:
        for frac in (0.9, 0.5, 0.1, 0.01, 0.0):
            s = float(f"{frac * lam_hint:.3g}") if lam_hint > 0 else 0.0
            As = [[A[i][j] - (arb(s) if i == j else 0) for j in range(len(A))] for i in range(len(A))]
            ps = ldlt_pivots(As)
            if len(ps) == len(A) and all(p > 0 for p in ps):
                sigma, piv_s = s, ps
                break
    return {"pd": pd, "pivots": piv, "sigma": sigma, "pivots_shifted": piv_s}


# ------------------------------------------------------------------ double-precision tail estimate (NOT rigorous)
def tail_double(label: str, alpha: float, Y: float, Ytail: float = 50.0, width: float = 0.5) -> float:
    """(1/2pi) int_{Y<|y|<Ytail} |H|^2 dy in double precision (t3_pick.Model.H). Not a bound: see module docstring."""
    model = P.Model(label)
    e = P._panels(alpha, model, Ytail, width)
    e = np.array(sorted(set(e.tolist()) | {-Y, Y}))
    a, b = e[:-1], e[1:]
    keep = (a >= Y) | (b <= -Y)
    a, b = a[keep], b[keep]
    xg, wg = P._GL[24]
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    g = np.abs(model.H((1 - alpha) + 1j * y)) ** 2
    return float(np.sum((b - a) / 2 * (g @ wg)) / (2 * math.pi))


# ------------------------------------------------------------------ campaign
def compute_values(label: str, nodes, Y: float, prec: int, tol_bits=None, procs: int | None = None,
                   cache: dict | None = None) -> tuple:
    """Arb enclosures of C_Y at every midpoint of `nodes` (multiprocessing over midpoints)."""
    cache = {} if cache is None else cache
    ms = midpoints(nodes)
    todo = [(label, m, Y, prec, tol_bits) for m in ms if (label, m, Y, prec, tol_bits) not in cache]
    secs = 0.0
    if todo:
        procs = procs or min(len(todo), os.cpu_count() or 1)
        if procs > 1:
            with Pool(procs) as pool:
                res = pool.map(_task, todo, chunksize=1)
        else:
            res = [_task(t) for t in todo]
        for key, ser, dt in res:
            cache[key] = ser
            secs += dt
    vals = {m: _deser(cache[(label, m, Y, prec, tol_bits)]) for m in ms}
    return vals, secs


def run_set(label: str, nodes, Y: float = 20.0, prec: int = 96, tol_bits=None, procs=None, cache=None,
            Ytail: float = 50.0) -> dict:
    nodes = dyadic(nodes)
    vals, secs = compute_values(label, nodes, Y, prec, tol_bits, procs, cache)
    old_prec = ctx.prec
    ctx.prec = 2 * max(prec, 64)   # the LDL^T is done in ball arithmetic: rigorous at any precision, sharp only here
    try:
        return _assemble(label, nodes, Y, prec, tol_bits, vals, secs, Ytail)
    finally:
        ctx.prec = old_prec


def _assemble(label, nodes, Y, prec, tol_bits, vals, secs, Ytail):
    M = pick_arb(nodes, vals)
    model = P.Model(label)
    Pd = P.pick(lambda a: P.counterterm(model, a, Y=Y), nodes)          # double, same truncation
    lam_d = float(P.scaled_eigs(Pd)[0])
    cert = certify(M, lam_d)
    ms = midpoints(nodes)
    dev = max(abs(float(vals[m].mid()) - P.counterterm(model, m, Y=Y)) / float(vals[m].mid()) for m in ms)
    relrad = max(float(vals[m].rad()) / float(vals[m].mid()) for m in ms)
    tails = {m: tail_double(label, m, Y, Ytail) for m in ms}
    n = len(nodes)
    diag = [float(vals[float(a)].mid()) for a in nodes]
    Tsc = max(tails[(a + b) / 2] / math.sqrt(diag[i] * diag[j]) for i, a in enumerate(nodes)
              for j, b in enumerate(nodes))
    tail_rel = max(tails[m] / float(vals[m].mid()) for m in ms)
    return {
        "label": label, "nodes": [float(a) for a in nodes], "Y": Y, "prec": prec, "tol_bits": tol_bits,
        "n_entries": len(ms), "cpu_s": round(secs, 1),
        "pd_certified": cert["pd"],
        "pivots": [p.str(5, radius=False) for p in cert["pivots"]],
        "min_pivot_lower": min(float(p.lower()) for p in cert["pivots"]),
        "sigma_certified": cert["sigma"],
        "pivots_shifted_min_lower": (min(float(p.lower()) for p in cert["pivots_shifted"])
                                     if cert["pivots_shifted"] else None),
        "lambda_min_double": lam_d,
        "max_rel_radius": relrad, "max_rel_dev_double": dev,
        "tail_rel_max": tail_rel, "tail_scaled_max": Tsc, "weyl_tail": n * Tsc,
        "margin_after_tail": (cert["sigma"] - n * Tsc) if cert["sigma"] is not None else None,
        "values": {repr(m): vals[m].str(25, radius=True) for m in ms},
        "values_exact": {repr(m): _ser(vals[m]) for m in ms},   # (man, exp, rad_man, rad_exp): [man 2^exp +/- ...]
    }


CAMPAIGN = [  # (label, nodes, prec) in priority order; sets on [0.755, 0.985] straddle every alpha* in (0.755, 0.985)
    ("chi4", dyadic_grid(0.755, 0.985, 4), 64),
    ("zeta", dyadic_grid(0.755, 0.985, 4), 64),
    ("chi3_1", dyadic_grid(0.755, 0.985, 4), 64),
    ("chi4", dyadic_grid(0.755, 0.985, 6), 64),
    ("chi5_1", dyadic_grid(0.755, 0.985, 4), 64),
    ("zeta", dyadic_grid(0.755, 0.985, 6), 64),      # not certified at 64 bits (lambda_min ~ 1.5e-11): redone at 128
    ("chi8b", dyadic_grid(0.755, 0.985, 4), 64),
    ("zeta", dyadic_grid(0.755, 0.985, 6), 128),
    ("chi4", dyadic_grid(0.755, 0.985, 8), 128),     # close to Hexley's linspace(0.755, 0.985, 8)
    ("chi7_2", dyadic_grid(0.755, 0.985, 4), 64),
    ("chi13_6", dyadic_grid(0.755, 0.985, 4), 64),
    ("chi4", dyadic(P.u_nodes(0.752, 0.985, 5)), 64),  # u = -log(alpha - 3/4) grid, dense near 3/4
    ("zeta", dyadic_grid(0.755, 0.985, 8), 192),
]


def main(argv=None):
    """Whole campaign through one process pool (tasks in set-priority order); each set is assembled, certified and
    written as soon as all its entries are available. Existing rows of results/track3/arb_evidence.json are kept."""
    argv = sys.argv[1:] if argv is None else argv
    Y = float(os.environ.get("T3ARB_Y", 16.0))
    procs = int(os.environ.get("T3ARB_PROCS", os.cpu_count() or 1))
    OUT.mkdir(parents=True, exist_ok=True)
    jp = OUT / "arb_evidence.json"
    rows = json.loads(jp.read_text())["rows"] if jp.exists() and "--fresh" not in argv else []
    done = {(r["label"], tuple(r["nodes"]), r["Y"], r["prec"]) for r in rows}
    sets = [(lab, dyadic(nd), pr) for lab, nd, pr in CAMPAIGN
            if (lab, tuple(float(a) for a in dyadic(nd)), Y, pr) not in done]
    tasks = []
    for lab, nd, pr in sets:
        for m in midpoints(nd):
            t = (lab, m, Y, pr, None)
            if t not in tasks:
                tasks.append(t)
    cache: dict = {}
    secs: dict = {}
    pending = list(sets)
    with Pool(procs) as pool:
        for key, ser, dt in pool.imap_unordered(_task, tasks, chunksize=1):
            cache[key] = ser
            secs[key] = dt
            print(f"  entry {key[0]} alpha={key[1]:.6f} prec={key[3]} cpu {dt:.0f}s", flush=True)
            for item in list(pending):
                lab, nd, pr = item
                if all((lab, m, Y, pr, None) in cache for m in midpoints(nd)):
                    pending.remove(item)
                    r = run_set(lab, nd, Y=Y, prec=pr, cache=cache, procs=1)
                    r["cpu_s"] = round(sum(secs[(lab, m, Y, pr, None)] for m in midpoints(nd)), 1)
                    rows.append(r)
                    print(f"{lab} n={len(nd)} prec={pr} pd={r['pd_certified']} sigma={r['sigma_certified']} "
                          f"lam_d={r['lambda_min_double']:.3e} tail={r['tail_rel_max']:.1e} cpu={r['cpu_s']}s",
                          flush=True)
                    jp.write_text(json.dumps({"rows": rows}, indent=1))
                    write_md(rows)
    write_md(rows)


def _sci(x, digits, up):
    """`x` in scientific notation with `digits` decimals, rounded towards +oo (`up`) or -oo, so bounds stay bounds."""
    d = Decimal(x)
    if d == 0:
        return f"{0:.{digits}e}"
    q = Decimal(1).scaleb(d.adjusted() - digits)
    return f"{float(d.quantize(q, rounding=ROUND_CEILING if up else ROUND_FLOOR)):.{digits}e}"


def write_md(rows):
    lines = ["# Track 3: Arb certificates for truncated Pick matrices (finite evidence, not a proof)", "",
             "Generated by `python -m riemann_lab.t3_arb`. See `docs/track3/arb_evidence.md` for the statement.", "",
             "| label | n | nodes | Y | prec | PD (Arb LDLt) | min pivot (lower) | certified sigma <= lambda_min(A_Y) |"
             " double lambda_min | max rel radius | max tail/C (double) | n max T' | sigma - n max T' | cpu s |",
             "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        nd = ", ".join(f"{a:.6f}" for a in r["nodes"])
        mg = r["margin_after_tail"]
        lines.append(f"| {r['label']} | {len(r['nodes'])} | {nd} | {r['Y']:g} | {r['prec']} | {r['pd_certified']} | "
                     f"{_sci(r['min_pivot_lower'], 3, False)} | {r['sigma_certified']} | {r['lambda_min_double']:.4e} | "
                     f"{_sci(r['max_rel_radius'], 1, True)} | {_sci(r['tail_rel_max'], 1, True)} | {_sci(r['weyl_tail'], 1, True)} | "
                     f"{'' if mg is None else _sci(mg, 3, False)} | {r['cpu_s']} |")
    lines += ["", "cpu s: summed worker time (wall-clock in older rows). PD = False means the Arb LDL^T could not "
              "certify at that precision (a pivot ball contains 0); it is NOT evidence of a negative eigenvalue."]
    (OUT / "arb_evidence.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
