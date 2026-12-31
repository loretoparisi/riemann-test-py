"""Numerical companion of ``lean/RiemannLab/Chi4PickTruncAllHeights.lean`` (evidence, not proof).

The Lean theorem ``countertermTrunc_pick_ge_chi4_all_heights`` gives, for every height ``Y``
(up to a shift of at most 1/4), the truncated Pick inequality for ``L(s, chi_{-4})`` on nodes with
``2 a_j - 1 > 1 - 1 / (40000 log(2Y + 3))``, i.e. ``a_j > 1 - w(Y)`` with
``w(Y) = 1 / (80000 log(2Y + 3))``. This module samples the ingredients:

* the node window ``w(Y)`` and the threshold ``> 1/4`` (``explicit_threshold_gt_quarter``);
* conjugate symmetry of ``|1/L|`` on the two edges (``chi4_edge_bound_of_good_height``);
* the truncated Pick matrix on nodes inside the window, against the explicit edge bound.

Everything here is sampled floating point; the Lean file is the proof.
"""

from __future__ import annotations

import math

import mpmath
import numpy as np

from riemann_lab.step5_omega import L_chi4_fp, counterterm_Y_mp, edge_M, edge_bound


def node_window(Y: float) -> float:
    """w(Y) = 1 / (80000 log(2Y + 3)): admissible nodes are a in (1 - w(Y), 1)."""
    return 1.0 / (80000.0 * math.log(2.0 * Y + 3.0))


def zfr_threshold(T: float) -> float:
    """1 - 1 / (40000 log(T + 3)), the explicit chi_{-4} zero-free threshold at height T."""
    return 1.0 - 1.0 / (40000.0 * math.log(T + 3.0))


def edge_inv_max(tau: float, n_sigma: int = 23) -> tuple[float, float]:
    """Sampled max of |1/L(sigma +- i tau, chi_{-4})| over sigma in [1/4, 3], upper and lower edge."""
    up = max(abs(1 / L_chi4_fp(complex(s, tau))) for s in np.linspace(0.25, 3.0, n_sigma))
    lo = max(abs(1 / L_chi4_fp(complex(s, -tau))) for s in np.linspace(0.25, 3.0, n_sigma))
    return up, lo


def pick_matrix(nodes, Y: float, dps: int = 20) -> np.ndarray:
    """P_jk = C_Y((a_j + a_k)/2), the truncated counterterm Pick matrix (mpmath quadrature)."""
    a = list(nodes)
    n = len(a)
    P = np.zeros((n, n))
    for j in range(n):
        for k in range(j, n):
            P[j, k] = P[k, j] = float(counterterm_Y_mp((a[j] + a[k]) / 2, Y, dps=dps))
    return P


def pick_check(Y: float, fracs=(0.9, 0.5, 0.1), dps: int = 20) -> dict:
    """Nodes a_j = 1 - f_j w(Y) inside the window; lambda_min(P_Y) against the edge bound."""
    w = node_window(Y)
    nodes = [1 - f * w for f in fracs]
    P = pick_matrix(nodes, Y, dps=dps)
    lam = float(np.linalg.eigvalsh(P).min())
    M = edge_M(nodes, Y)
    eb = edge_bound(nodes, Y, M)
    return {"Y": Y, "w": w, "nodes": nodes, "lambda_min": lam, "edge_bound": eb, "M": M,
            "diag": np.diag(P).tolist()}


if __name__ == "__main__":  # pragma: no cover
    for Y in (4.0, 8.0):
        print(pick_check(Y))
    for tau in (10.0, 50.0, 200.0):
        print(tau, edge_inv_max(tau))
