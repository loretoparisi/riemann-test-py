"""Step 5 numerics for ``OmegaPsiOrder.lean``: Landau-Ingham oscillation with multiplicity.

Honesty label: numerical evidence and sanity checks, NOT proof. Nothing here is imported by Lean.

Lean statement (``frequently_psi_rpow_of_zero_order``): if zeta(rho) = 0 with Re rho > 0, the
zero has order m and C < m/|rho|, then psi(n) > n + C n^{Re rho} and psi(n) < n - C n^{Re rho}
each hold infinitely often. In the explicit formula a zero of order m contributes
m x^rho / rho (the residue of -zeta'/zeta(s) x^s/s at rho), so a planted conjugate pair of order m
gives (psi(x) - x)/x^{beta0} an amplitude of about 2m/|rho0|, twice the Lean level m/|rho0|.

The conditional bridge ``re_eq_and_order_le_of_psi_le`` says that under psi(n) <= n + C n^beta + K
every zero with Re rho >= beta lies on Re rho = beta and has order m(rho) <= C |rho|; in
particular it is simple when C |rho| < 2 (``analyticOrderNatAt_riemannZeta_eq_one_of_psi_le``).
The companion check ``first_zeros_simple`` confirms numerically that the first zeros of zeta are
simple (|zeta'(rho)| bounded away from 0), consistent with, but not implied by, that statement.
"""

from __future__ import annotations

import mpmath as mp
import numpy as np

from riemann_lab.step5_omega_zero import psi_model, zeta_zeros


def planted_ratio_order(beta0: float, gamma0: float, m: int, lo: float, hi: float,
                        npts: int, gammas: np.ndarray) -> np.ndarray:
    """(psi_model(x) - x)/x^{beta0} with a planted pair beta0 +- i gamma0 of order m."""
    x = np.logspace(lo, hi, npts)
    base = psi_model(x, gammas, None)
    r = complex(beta0, gamma0)
    planted = -2.0 * m * np.real(np.exp(r * np.log(x)) / r)
    return (base + planted - x) / x ** beta0


def lean_level_order(beta0: float, gamma0: float, m: int) -> float:
    """The Lean constant m/|rho0|."""
    return m / abs(complex(beta0, gamma0))


def first_zeros_simple(K: int = 20, dps: int = 25) -> np.ndarray:
    """|zeta'(rho_k)| for the first K zeros (all simple iff every value is nonzero)."""
    mp.mp.dps = dps
    return np.array([float(abs(mp.zeta(mp.zetazero(k), derivative=1))) for k in range(1, K + 1)])


def report() -> None:  # pragma: no cover
    g = zeta_zeros(30)
    for b, t in ((0.75, 25.0), (0.9, 100.0)):
        for m in (1, 2, 3):
            rr = planted_ratio_order(b, t, m, 18, 22, 100_000, g)
            lvl = lean_level_order(b, t, m)
            print(f"beta0={b} gamma0={t} m={m}: level={lvl:.6f} max/lvl={rr.max()/lvl:.4f} "
                  f"min/lvl={rr.min()/lvl:.4f}")
    d = first_zeros_simple()
    print(f"min |zeta'(rho_k)|, k <= 20: {d.min():.6f}")


if __name__ == "__main__":  # pragma: no cover
    report()
