"""Step 5, FDG Direction 2: the variance form of the log-convexity defect of the counterterm (evidence, not proof).

On any alpha-window J whose lines meet no zero of L, C(alpha) = int e^{-2 alpha t} w_J(t) dt with w_J >= 0
(Plancherel on each line, minus the residues crossed), so

    g(alpha) = (log C)''(alpha) = C''/C - (C'/C)^2 = 4 Var_{p_alpha}(t),   p_alpha = e^{-2 alpha t} w_J / C(alpha),

is a variance, hence > 0, whether or not GRH holds. `PickHypF` is the finite-step (midpoint) version
C(m)^2 <= C(m-h) C(m+h); its infinitesimal limit h -> 0 is g(m) >= 0. This module measures both:
`variance` (local, from exact derivatives of |H|^2 on the line) and `midpoint_defect(m, h)`
= log C(m) - (log C(m-h) + log C(m+h))/2 (> 0 means PickHypF fails on the nodes m +- h).
A planted zero at beta0 > 1/2 is invisible to g (g > 0 on both sides of alpha* = (1+beta0)/2) and is seen
only by midpoint_defect with m - h < alpha* < m + h.
"""
from __future__ import annotations

from . import step5_pick_curvature as P
from . import t3_pick as T

FAST = dict(Y=12.0, width=0.5, n_gl=12)


def variance(probe: P.Probe, alpha: float, **kw) -> float:
    """g(alpha) = (log C)'' = 4 Var(t) under the window Laplace density."""
    kw = {**FAST, **kw}
    return P.curvature_from_C(P.moments(probe, alpha, **kw)["C"])["g"]


def logC(probe: P.Probe, alpha: float) -> float:
    import math
    return math.log(T.counterterm(probe.model, alpha))


def midpoint_defect(probe: P.Probe, m: float, h: float) -> float:
    return logC(probe, m) - 0.5 * (logC(probe, m - h) + logC(probe, m + h))


def scan(probe: P.Probe, m: float, hs) -> list[tuple[float, float]]:
    return [(h, midpoint_defect(probe, m, h)) for h in hs]


def run(log=print) -> dict:
    out = {}
    for name, pr in (("chi4", P.Probe("chi4")), ("chi4_b0.8", P.Probe("chi4", [(0.8, 8.0)]))):
        gs = {a: variance(pr, a) for a in (0.78, 0.85, 0.89, 0.8999, 0.9001, 0.91, 0.95, 0.98)}
        sc = {m: scan(pr, m, (0.002, 0.004, 0.007, 0.01, 0.02, 0.04)) for m in (0.9 + 2e-4, 0.9 + 1e-3, 0.9 + 5e-3)}
        out[name] = {"g": gs, "defect": sc}
        log(name, "g:", {a: f"{v:.4g}" for a, v in gs.items()})
        for m, rows in sc.items():
            log(f"  m={m:.4f}", [(h, f"{d:+.4g}") for h, d in rows])
    return out


if __name__ == "__main__":
    run()
