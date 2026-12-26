"""Track 3: like-with-like comparison of PR #74 (remote Claude) and PR #76 (box loop) numerics (evidence, not proof).

Both codes compute C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy, H(s) = Gamma(s)(1/D(1-2s) - 1/D(1)), but they share no
quadrature or L-function code:

- PR #74: `s4_track3_pick` (Euler-Maclaurin L with double-double log n, graded Gauss-Legendre, two discretisations
  "a"/"b") and `s4_track3_kernels` (K2: x-side N_T by a zero expansion, `XSide`).
- PR #76: `t3_pick` (Hurwitz-sum L, graded Gauss-Legendre with 24 points) and `t3_kernel2` (K2: N_T by inverse Mellin,
  `Trunc`, `k2_bigT`).

The two PRs also use different PLANTED MODELS, so their published numbers are not directly comparable:

- PR #74 "planted beta0": D = L (1 - 2^(beta0 - w)), a tower of zeros beta0 + 2 pi i k / log 2 (a real zero plus pairs at
  heights 9.06 k). "moved (k, beta)": the k-th on-line pair 1/2 +- i gamma_k is replaced by beta +- i gamma_k and
  1 - beta +- i gamma_k (rational factor). K2 plants: real tower beta0 = 0.8 and the pair tower (1 - 2^(a-w))(1 - 2^(abar-w)),
  a = 0.7 + 3i.
- PR #76 "planted (beta0, gamma)": D = L (w - rho)(w - rhobar) / ((w - a)(w - abar)), a = 3 + i gamma: exactly one zero
  (gamma = 0) or one conjugate pair, nothing else.

This module wraps each PR's code so that it can evaluate the OTHER PR's model, and recomputes the comparable quantities
on the same inputs with both codes. `run()` fills `results/track3/compare.json` (resumable cache, about 18 min CPU on
one core with OMP_NUM_THREADS=1, dominated by the #76 Hurwitz L-values); `md()` renders the comparison table from it.

Error models (each code keeps its own):
- #74 code: lambda from discretisation "a"; floor = 3 ||A_a - A_b||_F + 10 n eps ||A_a||_F (its `pick_result`).
- #76 code: lambda with n_gl = 24; err = n * BOX_REL + 2 n eps lambda_max, BOX_REL = 2.5e-12 = 10 x the worst deviation of
  `t3_pick.counterterm` from mpmath reported in `crosscheck.md` (a Weyl-type bound on the diagonally scaled matrix).
Verdicts: "+" (PSD beyond error), "-" (negative beyond error), "0" (inconclusive).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

from . import s4_track3_pick as R      # PR #74
from . import t3_pick as B             # PR #76

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results" / "track3" / "compare.json"
LOG2 = math.log(2.0)
EPS = np.finfo(float).eps
BOX_REL = 2.5e-12

HEX_NODES = tuple(float(x) for x in np.linspace(0.755, 0.985, 8))
HEX_RIGHT = tuple(float(x) for x in np.linspace(0.905, 0.985, 8))
HEX_LEFT = tuple(float(x) for x in np.linspace(0.755, 0.895, 8))

# Hexley's independent Arb values (python-flint, 30 digits), G1 review 2026-12-25 section 2, linspace nodes above.
HEXLEY_ARB = {
    ("true", "chi4", "hex"): 6.4529e-11,
    ("tower", "chi4", 0.8, "hex"): -32.2245,
    ("tower", "chi4", 0.7, "hex"): -31.9452,
    ("tower", "chi4", 0.6, "hex"): -11.4969,
    ("tower", "chi4", 0.55, "hex"): -3.8801,
    ("tower", "chi4", 0.8, "right"): 1.5442e-9,
    ("tower", "chi4", 0.8, "left"): 3.2977e-8,
    ("true", "zeta", "hex"): 4.33e-15,
    ("true", "chi3_1", "hex"): 3.054e-12,
    ("true", "chi5_2", "hex"): 4.812e-12,
}
HEXLEY_C087_CHI4 = 0.0945487014094719841


# ====================================================================== model adapters
def _rational_factor(planted, w):
    """PR #76 planted factor: prod (w - rho)(w - rhobar)/((w - a)(w - abar)), a = 3 + i gamma ((w - b)/(w - 3) if gamma = 0)."""
    w = np.asarray(w, dtype=complex)
    f = np.ones_like(w)
    for b, g in planted:
        if g == 0:
            f = f * (w - b) / (w - 3.0)
        else:
            rho, a = complex(b, g), complex(3.0, g)
            f = f * (w - rho) * (w - rho.conjugate()) / ((w - a) * (w - a.conjugate()))
    return f


def _moved_factor(gamma, beta, w):
    """PR #74 moved factor (copied from `s4_track3_pick.Model.factor`)."""
    w = np.asarray(w, dtype=complex)
    g, b = gamma, beta
    num = (w - (b + 1j * g)) * (w - (1 - b + 1j * g)) * (w - (b - 1j * g)) * (w - (1 - b - 1j * g))
    return num / ((w - (0.5 + 1j * g)) ** 2 * (w - (0.5 - 1j * g)) ** 2)


class BoxTower(B.Model):
    """PR #76 code evaluating PR #74's tower model D = L prod_a (1 - 2^(a - w)) (a real, or a conjugate pair)."""

    def __init__(self, label: str, factors):
        super().__init__(label, ())
        self.tower = tuple(complex(a) for a in factors)
        self.name = label + "+tower(" + ",".join(f"{a.real:g}{a.imag:+g}i" for a in self.tower) + ")"

    def factor(self, w):
        w = np.asarray(w, dtype=complex)
        f = np.ones_like(w)
        for a in self.tower:
            f = f * (1 - np.exp((a - w) * LOG2))
        return f

    def peaks(self, alpha: float, Y: float):
        out = super().peaks(alpha, Y)
        K = int(2 * Y * LOG2 / (2 * math.pi)) + 3
        for a in self.tower:
            d = abs(alpha - (1 + a.real) / 2)
            for k in range(-K, K + 1):
                y0 = -(a.imag + 2 * math.pi * k / LOG2) / 2
                if abs(y0) < Y:
                    out.append((y0, d))
        return out


class BoxMoved(B.Model):
    """PR #76 code evaluating PR #74's moved model (k-th on-line pair moved to beta +- i gamma_k, 1 - beta +- i gamma_k)."""

    def __init__(self, label: str, k: int, beta: float):
        super().__init__(label, ())
        self.gamma = R.zeros(label, 60.0)[0][k - 1]
        self.beta = float(beta)
        self.name = f"{label}+moved({k},{beta:g})"

    def factor(self, w):
        return _moved_factor(self.gamma, self.beta, w)

    def peaks(self, alpha: float, Y: float):
        out = [(-g / 2, abs(alpha - 0.75)) for g in B.true_zeros(self.label)
               if abs(g) / 2 < Y and abs(abs(g) - self.gamma) > 1e-6]
        for b in (self.beta, 1 - self.beta):
            d = abs(alpha - (1 + b) / 2)
            out += [(-self.gamma / 2, d), (self.gamma / 2, d)]
        return out


class RemoteRational(R.Model):
    """PR #74 code evaluating PR #76's rational planted model."""

    def __init__(self, label: str, planted):
        super().__init__(label, "true", None)
        self.planted = tuple((float(b), float(g)) for b, g in planted)
        for b, g in self.planted:
            self.poles += [((1 - b) / 2, 0.0)] if g == 0 else [((1 - b) / 2, -g / 2), ((1 - b) / 2, g / 2)]
        self.pole_lines = sorted(set(self.pole_lines) | {round((1 - b) / 2, 12) for b, _ in self.planted})
        self.alpha_star = min((1 + b) / 2 for b, _ in self.planted)
        self.inv1 = self.inv1 / complex(_rational_factor(self.planted, np.array([1.0 + 0j]))[0])

    def factor(self, w):
        return _rational_factor(self.planted, w)


def box_model(spec):
    kind, label = spec[0], spec[1]
    if kind == "true":
        return B.Model(label)
    if kind == "rat":
        return B.Model(label, spec[2])
    if kind == "tower":
        return BoxTower(label, spec[2])
    if kind == "moved":
        return BoxMoved(label, spec[2], spec[3])
    raise ValueError(spec)


def remote_model(spec):
    kind, label = spec[0], spec[1]
    if kind == "true":
        return R.Model(label, "true", None)
    if kind == "rat":
        return RemoteRational(label, spec[2])
    if kind == "tower":
        (a,) = spec[2]
        assert a.imag == 0, "PR #74 Pick code plants one real tower factor"
        return R.Model(label, "planted", float(a.real))
    if kind == "moved":
        return R.Model(label, "moved", (spec[2], spec[3]))
    raise ValueError(spec)


def spec_name(spec) -> str:
    kind, label = spec[0], spec[1]
    if kind == "true":
        return f"{label} true"
    if kind == "rat":
        return f"{label} rational " + ",".join(f"({b:g},{g:g})" for b, g in spec[2])
    if kind == "tower":
        return f"{label} tower " + ",".join(f"{a.real:g}{a.imag:+g}i" for a in spec[2])
    return f"{label} moved k={spec[2]} beta={spec[3]:g}"


def tower(label, beta0):
    return ("tower", label, (complex(beta0, 0.0),))


def rat(label, *planted):
    return ("rat", label, tuple(planted))


# ====================================================================== C values, Pick lambda_min, CM signs (both codes)
class Values:
    """C values per (code, model, alpha, variant), cached in a JSON file (repr keys: exact floats)."""

    def __init__(self, path: Path | None = OUT):
        self.path = path
        self.v: dict = {}
        if path is not None and path.exists():
            self.v = json.loads(path.read_text()).get("values", {})
        self._models: dict = {}

    def model(self, code, spec):
        k = (code, repr(spec))
        if k not in self._models:
            self._models[k] = box_model(spec) if code == "box" else remote_model(spec)
        return self._models[k]

    def C(self, code: str, spec, alpha: float, variant: str = "a") -> float:
        k = f"{code}|{spec!r}|{float(alpha)!r}|{variant}"
        if k not in self.v:
            m = self.model(code, spec)
            if code == "box":
                self.v[k] = B.counterterm(m, float(alpha), n_gl=24 if variant == "a" else 32)
            else:
                self.v[k] = R.counterterm(m, float(alpha), variant)
        return self.v[k]

    def Cz(self, spec, cr: float, ci: float, variant: str) -> complex:
        """PR #74 C at complex alpha (1 - cr - i ci), for its Cauchy-circle CM derivatives."""
        k = f"remote|{spec!r}|z{float(cr)!r},{float(ci)!r}|{variant}"
        if k not in self.v:
            v = R.pair_integral(self.model("remote", spec), cr, cr, ci, -ci, variant)
            self.v[k] = [v.real, v.imag]
        return complex(*self.v[k])


def verdict(lam: float, err: float) -> str:
    return "+" if lam > err else ("-" if lam < -err else "0")


def pick_box(V: Values, spec, nodes) -> dict:
    nodes = np.asarray(nodes, float)
    n = len(nodes)
    P = B.pick(lambda a: V.C("box", spec, a), nodes)
    ev = B.scaled_eigs(P)
    err = n * BOX_REL + 2 * n * EPS * float(ev[-1])
    return {"lam": float(ev[0]), "err": float(err), "verdict": verdict(float(ev[0]), err)}


def pick_remote(V: Values, spec, nodes) -> dict:
    nodes = np.asarray(nodes, float)
    n = len(nodes)
    M = (nodes[:, None] + nodes[None, :]) / 2
    Pa = np.vectorize(lambda a: V.C("remote", spec, float(a), "a"))(M)
    Pb = np.vectorize(lambda a: V.C("remote", spec, float(a), "b"))(M)
    A, Bm = R.rescaled(Pa), R.rescaled(Pb)
    lam = float(np.linalg.eigvalsh(A)[0])
    floor = 3 * float(np.linalg.norm(A - Bm)) + 10 * n * EPS * float(np.linalg.norm(A))
    return {"lam": lam, "err": floor, "verdict": verdict(lam, floor)}


def k3_remote(V: Values, spec, nodes) -> dict:
    """Number of scaled Pick eigenvalues below -floor (PR #74 code, its two-discretisation floor)."""
    nodes = np.asarray(nodes, float)
    M = (nodes[:, None] + nodes[None, :]) / 2
    A = R.rescaled(np.vectorize(lambda a: V.C("remote", spec, float(a), "a"))(M))
    Bm = R.rescaled(np.vectorize(lambda a: V.C("remote", spec, float(a), "b"))(M))
    n = len(nodes)
    floor = 3 * float(np.linalg.norm(A - Bm)) + 10 * n * EPS * float(np.linalg.norm(A))
    ev = np.linalg.eigvalsh(A)
    return {"n_neg": int(np.sum(ev < -floor)), "eigs": [float(x) for x in ev[:4]], "floor": floor}


def cm_box(V: Values, spec, alpha: float, h: float = 2e-3, kmax: int = 3) -> dict:
    """PR #76 forward differences s_k = (-1)^k Delta_h^k C / h^k (k = 1..kmax)."""
    vals = [V.C("box", spec, alpha + i * h) for i in range(kmax + 1)]
    s = B.cm_signs(lambda a: vals[int(round((a - alpha) / h))], alpha, h, kmax)
    err = [2 ** k * BOX_REL * max(abs(x) for x in vals) / h ** k for k in range(1, kmax + 1)]
    return {"s": [float(x) for x in s], "err": err, "signs": [verdict(x, e) for x, e in zip(s, err)]}


def cm_remote(V: Values, spec, alpha: float, kmax: int = 4) -> dict:
    """PR #74 Cauchy-circle derivatives (main circle 0.35, check circle 0.2; its `cm_signs` / `cm_entry` logic)."""
    m = V.model("remote", spec)
    out = []
    for frac in (0.35, 0.2):
        r = R.cm_radius(m, alpha, frac)
        c = 1 - alpha
        th = 2 * math.pi * np.arange(R.CM_M // 2 + 1) / R.CM_M
        F = np.array([V.Cz(spec, c + r * math.cos(t), r * math.sin(t), "a") for t in th])
        full = np.concatenate([F, np.conj(F[1:-1][::-1])])
        tt = 2 * math.pi * np.arange(R.CM_M) / R.CM_M
        out.append([float((math.factorial(k) / (R.CM_M * r ** k) * np.sum(full * np.exp(-1j * k * tt))).real)
                    for k in range(1, kmax + 1)])
    s, s2 = out
    err = [3 * abs(x - y) + 1e-12 * abs(x) for x, y in zip(s, s2)]
    return {"s": s, "err": err, "signs": [verdict(x, e) for x, e in zip(s, err)]}


# ====================================================================== K2 with both codes on PR #74's plants
K2_TS = tuple(10.0 ** (e / 4) for e in range(7, 17))          # 56 .. 1e4, the start of PR #74's T grid


def k2_remote(fac, nodes, Ts=K2_TS) -> dict:
    """PR #74 `run_k2` loop (same tolerance 1e3 * C-deviation * n, same scaling by diag C) for one node set."""
    from . import s4_track3_kernels as KR
    xs = KR.XSide(fac)
    nodes = np.asarray(nodes, float)
    n = len(nodes)
    mids = sorted(set(np.round((nodes[:, None] + nodes[None, :]).ravel() / 2, 12)))
    Cv = {a: KR.C_num(fac, float(a)) for a in mids}
    Cv32 = {a: KR.C_num(fac, float(a), 32, 0.25) for a in mids}
    cdev = max(abs(Cv[a] / Cv32[a] - 1) for a in mids)
    P = np.array([[Cv[round((x + y) / 2, 12)] for y in nodes] for x in nodes])
    tol = 1e3 * max(cdev, 1e-15) * n
    rows = {}
    for T in Ts:
        Dm = P - np.array([[xs.N((x + y) / 2, T) for y in nodes] for x in nodes])
        d = np.sqrt(np.abs(np.diag(P)))
        lam = float(np.linalg.eigvalsh(Dm / d[:, None] / d[None, :])[0])
        diag = float(np.min(np.diag(Dm) / np.diag(P)))
        rows[f"{T:.4g}"] = {"lam": lam, "tol": tol, "diag_min": diag, "pick_neg": lam < -tol, "diag_neg": diag < -tol}
    return _k2_summary(rows)


def k2_box(fac, nodes, Ts=K2_TS) -> dict:
    """PR #76 `k2_bigT` (Pick of Delta_T with its error model) on the tower model."""
    from . import t3_kernel2 as KB
    m = BoxTower("chi4", fac)
    errs = [abs(B.counterterm(m, a, Y=55.0, n_gl=32) / KB.Cval(m, a) - 1) for a in (0.76, 0.93)]
    rel = max(max(errs), 1e-14) * 10 + 1e-13
    res = KB.k2_bigT(m, np.asarray(nodes, float), Ts=Ts, rel=rel)
    rows = {}
    for T, (key, r) in zip(Ts, res.items()):
        neg = r["verdict"].startswith("negative")
        rows[f"{T:.4g}"] = {"lam": r["lmin"], "tol": r.get("err"), "diag_min": r["Delta_over_C_min"],
                            "pick_neg": neg, "diag_neg": r["lmin"] is None, "verdict": r["verdict"]}
    return _k2_summary(rows)


def _k2_summary(rows) -> dict:
    first = next((T for T, r in rows.items() if r["pick_neg"]), None)
    first_diag = next((T for T, r in rows.items() if r["diag_neg"]), None)
    return {"rows": rows, "first_T_neg": first, "first_T_diag_neg": first_diag}


# ====================================================================== the comparison plan
def _local_quad(astar: float, h: float):
    return tuple(astar + o * h for o in (-3, -1, 2, 4))


def plan():
    """[(row id, quantity, inputs, kind, args)]: kind in {"pick", "cm", "k2"} (computed with both codes)."""
    P = []
    for lab in ("chi4", "zeta", "chi3_1", "chi5_2"):
        P.append((f"pick-true-{lab}-hex", "Pick lambda_min, true L", f"{lab}, linspace(0.755,0.985,8)", "pick",
                  (("true", lab), HEX_NODES, ("true", lab, "hex"))))
    P.append(("pick-true-chi4-u8", "Pick lambda_min, true L", "chi4, u-nodes(0.755,0.985,8) (#76 kernel2 'straddle')",
              "pick", (("true", "chi4"), tuple(B.u_nodes(0.755, 0.985, 8)), None)))
    for b in (0.55, 0.6, 0.7, 0.8):
        P.append((f"pick-tower-{b}-hex", "Pick lambda_min, #74 planted (tower)", f"chi4 tower beta0={b}, linspace(0.755,0.985,8)",
                  "pick", (tower("chi4", b), HEX_NODES, ("tower", "chi4", b, "hex"))))
    P.append(("pick-tower-0.8-right", "one-sided blindness", "chi4 tower 0.8, linspace(0.905,0.985,8) (right of 0.9)", "pick",
              (tower("chi4", 0.8), HEX_RIGHT, ("tower", "chi4", 0.8, "right"))))
    P.append(("pick-tower-0.8-left", "one-sided blindness", "chi4 tower 0.8, linspace(0.755,0.895,8) (left of 0.9)", "pick",
              (tower("chi4", 0.8), HEX_LEFT, ("tower", "chi4", 0.8, "left"))))
    # planted-zero detection signs for (beta0, gamma) pairs of PR #76, recomputed with the PR #74 code
    for (b, g) in ((0.6, 0.0), (0.55, 10.0), (0.51, 13.0), (0.8, 16.3)):
        P.append((f"pick-rat-{b}-{g}-u", "planted (beta0,gamma) sign", f"chi4 rational ({b},{g}), u-nodes(0.751,0.99,8)",
                  "pick", (rat("chi4", (b, g)), tuple(B.u_nodes(0.751, 0.99, 8)), ("pub76", b, g, 0.751, 8))))
    # minimal detectable beta0 - 1/2 at lo = 0.76 (bound 0.02): 0.022 (alpha* = 0.761) with both codes and both models
    P.append(("thr-tower-0.522", "minimal detectable beta0-1/2 (lo=0.76, n=4)", "chi4 tower 0.522, u-nodes(0.76,0.99,4)", "pick",
              (tower("chi4", 0.522), tuple(B.u_nodes(0.76, 0.99, 4)), None)))
    P.append(("thr-rat-0.522", "minimal detectable beta0-1/2 (lo=0.76, n=4)", "chi4 rational (0.522,0), u-nodes(0.76,0.99,4)", "pick",
              (rat("chi4", (0.522, 0.0)), tuple(B.u_nodes(0.76, 0.99, 4)), "remote-only")))
    P.append(("thr-tower-0.518", "below the bound (alpha* < lo)", "chi4 tower 0.518, u-nodes(0.76,0.99,4)", "pick",
              (tower("chi4", 0.518), tuple(B.u_nodes(0.76, 0.99, 4)), "remote-only")))
    for n in (6, 8):
        P.append((f"thr-tower-0.522-n{n}", "minimal detectable beta0-1/2 (lo=0.76)", f"chi4 tower 0.522, u-nodes(0.76,0.99,{n})",
                  "pick", (tower("chi4", 0.522), tuple(B.u_nodes(0.76, 0.99, n)), "remote-only")))
        P.append((f"thr-rat-0.522-n{n}", "minimal detectable beta0-1/2 (lo=0.76)", f"chi4 rational (0.522,0), u-nodes(0.76,0.99,{n})"
                  + (" [#76: min over n=4,6,8]" if n == 8 else ""),
                  "pick", (rat("chi4", (0.522, 0.0)), tuple(B.u_nodes(0.76, 0.99, n)),
                           ("pub76fine", 0.76, 0.001, 0.0) if n == 8 else "remote-only")))
        P.append((f"thr-tower-0.518-n{n}", "below the bound (alpha* < lo)", f"chi4 tower 0.518, u-nodes(0.76,0.99,{n})",
                  "pick", (tower("chi4", 0.518), tuple(B.u_nodes(0.76, 0.99, n)), "remote-only")))
    # detection horizon: local straddling quads beyond the fixed-node horizon
    P.append(("hor-moved5-quad", "horizon: local quad, #74 moved k=5", "chi4 moved k=5 (gamma=18.29) beta=0.55, quad h=1e-4 at alpha*=0.775",
              "pick", (("moved", "chi4", 5, 0.55), _local_quad(0.775, 1e-4), None)))
    P.append(("hor-moved5-u16", "horizon: fixed u-nodes, #74 moved k=5", "chi4 moved k=5 beta=0.55, u-nodes(0.751,0.99,16)",
              "pick", (("moved", "chi4", 5, 0.55), tuple(B.u_nodes(0.751, 0.99, 16)), "remote-only")))
    for (b, g) in ((0.51, 20.0), (0.55, 18.3)):
        P.append((f"hor-rat-{b}-{g}-quad", "horizon: local quad, #76 plant", f"chi4 rational ({b},{g}), quad h=1e-4 at alpha*={(1 + b) / 2:g}",
                  "pick", (rat("chi4", (b, g)), _local_quad((1 + b) / 2, 1e-4), ("pub76local", b, g, "quad", 1e-4))))
    # CM signs
    for a in (0.76, 0.8436363636363636, 0.8854545454545455, 0.9272727272727272):
        P.append((f"cm-tower-0.8-{a:.4f}", "CM signs k=1..3", f"chi4 tower 0.8, alpha={a:.4f}", "cm", (tower("chi4", 0.8), a)))
    for a in (0.752, 0.776, 0.784, 0.792, 0.816, 0.856, 0.904, 0.952):
        P.append((f"cm-rat-0.6-{a:.3f}", "CM signs k=1..3", f"chi4 rational (0.6,0), alpha={a:.3f}", "cm-remote",
                  (rat("chi4", (0.6, 0.0)), a)))
    # K3 (number of negative eigenvalues vs crossed lines) on finite-zero (in-scope) rational plants, #74 code;
    # the #76 count for the first row is its published kernel2_extra.json value (3 negatives, eigs -15.6, -2.37, -7.9e-4)
    P.append(("k3-rat-0.6-u8", "K3 count (1 zero, 1 line)", "chi4 rational (0.6,0), u-nodes(0.755,0.985,8)", "k3",
              (rat("chi4", (0.6, 0.0)), tuple(B.u_nodes(0.755, 0.985, 8)), 3)))
    for n in (4, 6, 8, 10, 12):
        P.append((f"k3-rat-0.8-lin{n}", "K3 count (1 zero, 1 line)", f"chi4 rational (0.8,0), linspace(0.76,0.99,{n})", "k3",
                  (rat("chi4", (0.8, 0.0)), tuple(float(x) for x in np.linspace(0.76, 0.99, n)), None)))
    # K2 on PR #74's plants and left-only node sets
    P.append(("k2-tower-0.8-left5", "K2 one-sided (left)", "chi4 tower 0.8 (alpha*=0.9), linspace(0.76,0.88,5)", "k2",
              ((0.8 + 0j,), tuple(float(x) for x in np.linspace(0.76, 0.88, 5)))))
    P.append(("k2-tower-0.8-left4", "K2 one-sided (left)", "chi4 tower 0.8 (alpha*=0.9), linspace(0.76,0.84,4)", "k2",
              ((0.8 + 0j,), tuple(float(x) for x in np.linspace(0.76, 0.84, 4)))))
    P.append(("k2-pair-0.7-3-left4", "K2 one-sided (left)", "chi4 pair tower 0.7+-3i (alpha*=0.85), linspace(0.76,0.84,4)", "k2",
              ((0.7 + 3j, 0.7 - 3j), tuple(float(x) for x in np.linspace(0.76, 0.84, 4)))))
    return P


def run(only=None, out: Path = OUT, log=print) -> dict:
    data = json.loads(out.read_text()) if out.exists() else {}
    V = Values(None)
    V.v = data.get("values", {})
    rows = data.get("rows", {})
    t0 = time.time()
    for rid, qty, inputs, kind, args in plan():
        if only is not None and rid not in only:
            continue
        if rid in rows:
            continue
        r = {"quantity": qty, "inputs": inputs, "kind": kind}
        if kind == "pick":
            spec, nodes, tag = args
            r["remote"] = pick_remote(V, spec, nodes)
            if isinstance(tag, tuple) and tag[0] == "pub76":
                r["box"] = published_planted(*tag[1:])
            elif isinstance(tag, tuple) and tag[0] == "pub76fine":
                r["box"] = published_fine(*tag[1:])
            elif isinstance(tag, tuple) and tag[0] == "pub76local":
                r["box"] = published_local(*tag[1:])
            elif tag != "remote-only":
                r["box"] = pick_box(V, spec, nodes)
            if isinstance(tag, tuple) and not str(tag[0]).startswith("pub76"):
                r["hexley"] = HEXLEY_ARB.get(tag)
        elif kind in ("cm", "cm-remote"):
            spec, a = args
            r["remote"] = cm_remote(V, spec, a)
            if kind == "cm":
                r["box"] = cm_box(V, spec, a)
            else:
                r["box_published_fail_k"] = published_cm_fails(spec[2][0], a)
        elif kind == "k2":
            fac, nodes = args
            r["remote"] = k2_remote(fac, nodes)
            r["box"] = k2_box(fac, nodes)
        elif kind == "k3":
            spec, nodes, box_pub = args
            r["remote"] = k3_remote(V, spec, nodes)
            r["box_published"] = box_pub
        rows[rid] = r
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps({"values": V.v, "rows": rows}, indent=0, default=str))
        log(f"{rid}: {time.time() - t0:.0f} s")
    return {"values": V.v, "rows": rows}


# ====================================================================== published numbers (no recomputation)
def published() -> dict:
    """Numbers each PR reports for comparable inputs, read from the committed result files."""
    out = {}
    pc = json.loads((ROOT / "results" / "s4_track3" / "pick_campaign.json").read_text())
    for p in pc["pick"]:
        if p["tag"] == "span" and p["model"].endswith("true") and p["n"] in (4, 8):
            lo = round(p["nodes"][0], 3)
            if lo in (0.751, 0.9) and abs(p["nodes"][-1] - 0.99) < 1e-9:
                out[("74", p["model"].split()[0], lo, p["n"])] = (p["lam_min"], p["floor"], p["sign"])
    for f in sorted((ROOT / "results" / "track3").glob("chars_*.json")):
        if f.stem.endswith("_mp"):
            continue
        d = json.loads(f.read_text())
        for p in d["pick"]:
            lo = round(p["span"][0], 3)
            if lo in (0.751, 0.9) and p["n"] in (4, 8) and abs(p["span"][1] - 0.99) < 1e-9:
                out[("76", d["label"], lo, p["n"])] = (p["lambda_min_scaled"], p["err_bound"], p["verdict"])
    for f in sorted((ROOT / "results" / "track3").glob("planted_supp_*.json")):
        if "values" in f.stem:
            continue
        d = json.loads(f.read_text())
        for k, p in d["base"].items():                   # unperturbed label on u(lo, 0.99, n) (planted.md table 1)
            lo, n = float(k.split("/")[0]), int(k.split("/")[1])
            out.setdefault(("76", d["label"], lo, n), (p["lam"], p["err"], p["status"]))
    return out


def published_planted(beta0, gamma, lo, n) -> dict:
    """PR #76 published scaled lambda_min (its own code and error model) for a rational plant on u(lo, 0.99, n)."""
    d = json.loads((ROOT / "results" / "track3" / "planted_supp_chi4.json").read_text())
    for r in d["table"]:
        if (r["beta0"], r["gamma"], r["lo"], r["n"]) == (beta0, gamma, lo, n):
            v = {"PSD within error": "+", "negative beyond error": "-"}.get(r["status"], "0")
            return {"lam": r["lam"], "err": r["err"], "verdict": v, "published": True}
    raise KeyError((beta0, gamma, lo, n))


def published_local(beta0, gamma, kind, h) -> dict:
    """PR #76 published local straddling set (pair / quad around alpha*) for a rational chi4 plant."""
    d = json.loads((ROOT / "results" / "track3" / "planted_supp_chi4.json").read_text())
    for r in d["local"]:
        if (r["beta0"], r["gamma"], r["kind"], r["h"]) == (beta0, gamma, kind, h):
            v = {"PSD within error": "+", "negative beyond error": "-"}.get(r["status"], "0")
            return {"lam": r["lam"], "err": r["err"], "verdict": v, "published": True}
    raise KeyError((beta0, gamma, kind, h))


def published_fine(lo, delta, gamma) -> dict:
    """PR #76 fine threshold scan (alpha* = lo + delta, best of n = 4, 6, 8 on u(lo, 0.99, n)), chi4 main design."""
    d = json.loads((ROOT / "results" / "track3" / "planted_chi4.json").read_text())
    for r in d["threshold"]:
        if r["lo"] == lo and r["gamma"] == gamma:
            lam, err, st = r["fine"][str(delta)]
            v = {"PSD within error": "+", "negative beyond error": "-"}.get(st, "0")
            return {"lam": lam, "err": err, "verdict": v, "published": True}
    raise KeyError((lo, delta, gamma))


def published_cm_fails(planted, alpha) -> list:
    """Orders k of the PR #76 forward-difference CM failures beyond error at base point alpha (chi4 rational plant)."""
    d = json.loads((ROOT / "results" / "track3" / "planted_supp_chi4.json").read_text())
    b, g = planted
    rec = d["cm"][f"chi4+planted({b:g},{g:g})"]
    return sorted(int(k) for a, k, *_ in rec["fails"] if abs(a - alpha) < 1e-9)


def published_table() -> list:
    pub = published()
    labels = sorted({k[1] for k in pub})
    rows = []
    for lab in labels:
        for lo, n in ((0.751, 4), (0.751, 8), (0.9, 4), (0.9, 8)):
            a, b = pub.get(("74", lab, lo, n)), pub.get(("76", lab, lo, n))
            if a and b:
                sa = a[2] if a[2] in "+-" else "0"
                sb = {"PSD within error": "+", "negative beyond error": "-"}.get(b[2], "0")
                rows.append((lab, lo, n, a, b, sa, sb))
    return rows


# ====================================================================== rendering
def _fmt(x, p=4):
    if x is None:
        return "-"
    if isinstance(x, str):
        return x
    return f"{x:.{p}g}"


def agree_pick(r) -> str:
    vs = [r["remote"]["verdict"]] + ([r["box"]["verdict"]] if "box" in r else [])
    h = r.get("hexley")
    if h is not None:
        vs.append("+" if h > 1e-12 else ("-" if h < -1e-12 else "0"))
    definite = {v for v in vs if v != "0"}
    if len(definite) > 1:
        return "**no**"
    if "0" in vs and definite:
        return "yes (one side inconclusive)"
    return "yes"


def table_md(rows: dict) -> str:
    L = ["| # | quantity | inputs | #74 code | #76 code | Hexley Arb | agree? |", "|---|---|---|---|---|---|---|"]
    for i, (rid, r) in enumerate(rows.items(), 1):
        if r["kind"] == "pick":
            a = r["remote"]
            sa = f"{_fmt(a['lam'])} ({_fmt(a['err'], 2)}) {a['verdict']}"
            if "box" in r:
                b = r["box"]
                sb = f"{_fmt(b['lam'])} ({_fmt(b['err'], 2)}) {b['verdict']}" + (" [published]" if b.get("published") else "")
                if a["verdict"] == b["verdict"] == "-" or (abs(a["lam"]) > 1e-9 and abs(b["lam"]) > 1e-9):
                    sb += f"; rel. diff {abs(a['lam'] - b['lam']) / abs(a['lam']):.1e}"
            else:
                sb = "not run (#74 code only)"
            sh = _fmt(r.get("hexley")) if r.get("hexley") is not None else "-"
            L.append(f"| {i} | {r['quantity']} | {r['inputs']} | {sa} | {sb} | {sh} | {agree_pick(r)} |")
        elif r["kind"] in ("cm", "cm-remote"):
            a = r["remote"]
            sa = " ".join(a["signs"][:3]) + f" (s_1 = {_fmt(a['s'][0])})"
            if "box" in r:
                b = r["box"]
                sb = " ".join(b["signs"]) + f" (s_1 = {_fmt(b['s'][0])})"
                ok = "yes" if all(x == y or "0" in (x, y) for x, y in zip(a["signs"][:3], b["signs"])) else "**no**"
            else:
                fk = r.get("box_published_fail_k", [])
                sb = "published: fails at k = " + (",".join(map(str, fk)) if fk else "none")
                neg = [k for k, x in enumerate(a["signs"][:3], 1) if x == "-"]
                ok = "yes" if neg == fk else "**no**"
            L.append(f"| {i} | {r['quantity']} | {r['inputs']} | {sa} | {sb} | - | {ok} |")
        elif r["kind"] == "k2":
            a, b = r["remote"], r["box"]
            fa = f"first Pick-neg T = {a['first_T_neg']}, first diag-neg T = {a['first_T_diag_neg']}"
            fb = f"first neg T = {b['first_T_neg']}, first diag-neg T = {b['first_T_diag_neg']}"
            ok = "yes" if (a["first_T_neg"] is None) == (b["first_T_neg"] is None) else "**no**"
            L.append(f"| {i} | {r['quantity']} | {r['inputs']} | {fa} | {fb} | - | {ok} |")
        elif r["kind"] == "k3":
            a = r["remote"]
            sa = f"{a['n_neg']} negative (lowest {', '.join(_fmt(x, 3) for x in a['eigs'][:3])})"
            bp = r.get("box_published")
            sb = f"{bp} negative (published)" if bp is not None else "-"
            ok = ("yes" if a["n_neg"] == bp else "**no**") if bp is not None else "-"
            L.append(f"| {i} | {r['quantity']} | {r['inputs']} | {sa} | {sb} | - | {ok} |")
    return "\n".join(L)


def published_md() -> str:
    L = ["| label | node set | #74 published lambda_min (floor) | #76 published lambda_min (err) | verdicts | rel. diff |",
         "|---|---|---|---|---|---|"]
    for lab, lo, n, a, b, sa, sb in published_table():
        rel = abs(a[0] - b[0]) / abs(b[0]) if abs(b[0]) > 1e-12 else None
        ok = "agree" if sa == sb or "0" in (sa, sb) else "**disagree**"
        L.append(f"| {lab} | u({lo},0.99,{n}) | {a[0]:.4g} ({a[1]:.1g}) | {b[0]:.4g} ({b[1]:.1g}) | {sa} / {sb}: {ok} | "
                 f"{'-' if rel is None else f'{rel:.1e}'} |")
    return "\n".join(L)


def md(out: Path = OUT) -> str:
    rows = json.loads(out.read_text())["rows"]
    order = [p[0] for p in plan() if p[0] in rows]
    rows = {k: rows[k] for k in order + [k for k in rows if k not in order]}
    return table_md(rows) + "\n\nPublished numbers on identical node sets:\n\n" + published_md()


if __name__ == "__main__":
    import sys
    if "md" in sys.argv[1:]:
        print(md())
    else:
        run()
