"""Step 5 numerics for ``OmegaPsiZero.lean``: Landau-Ingham oscillation at the real part of a zero.

Honesty label: numerical evidence and sanity checks, NOT proof. Nothing here is imported by Lean.

Lean statement (``frequently_psi_rpow_of_zero``): if zeta(rho) = 0 with Re rho > 0 and
C < 1/|rho|, then psi(n) > n + C n^{Re rho} and psi(n) < n - C n^{Re rho} each hold infinitely
often. The constant 1/|rho| comes from the one-sided Landau argument with |D(s)| <= D(Re s); a
conjugate pair rho, conj(rho) contributes -2 Re(x^rho / rho) to psi(x) - x, whose natural
amplitude is 2/|rho|, so the Lean constant is at most half the true oscillation constant.

Since RH-violating zeros are not known, the check uses a *planted* model: the truncated explicit
formula

    psi_K(x) = x - sum_{k <= K} 2 Re(x^{rho_k}/rho_k) - log(2 pi) - (1/2) log(1 - x^{-2})

with the first K zeta zeros rho_k = 1/2 + i gamma_k, plus a planted pair beta0 +- i gamma0. The
ratio (psi_model(x) - x)/x^{beta0} on a log grid then oscillates between about -2/|rho0| and
+2/|rho0| (on-line zeros contribute O(x^{1/2 - beta0}) to the ratio), so it exceeds the Lean
level 1/|rho0| on both sides, as the theorem predicts.

Measured 2026-12-31 (``report()``; K = 30 zeros, x in [10^4, 10^14], 200000 log-spaced points):
see the constants pinned in tests/test_step5_omega_zero.py.
"""

from __future__ import annotations

import mpmath as mp
import numpy as np


def zeta_zeros(K: int) -> np.ndarray:
    """Imaginary parts of the first K zeros of zeta (mpmath)."""
    mp.mp.dps = 20
    return np.array([float(mp.zetazero(k).imag) for k in range(1, K + 1)])


def psi_model(x: np.ndarray, gammas: np.ndarray, planted: tuple[float, float] | None) -> np.ndarray:
    """Truncated explicit formula, on-line zeros 1/2 + i gamma plus an optional planted pair."""
    lx = np.log(x)
    out = x - np.log(2 * np.pi) - 0.5 * np.log1p(-x ** -2.0)
    rhos = [complex(0.5, g) for g in gammas]
    if planted is not None:
        rhos.append(complex(*planted))
    for r in rhos:
        out = out - 2.0 * np.real(np.exp(r * lx) / r)
    return out


def planted_ratio(beta0: float, gamma0: float, K: int = 30, lo: float = 4.0, hi: float = 14.0,
                  npts: int = 200_000, gammas: np.ndarray | None = None) -> np.ndarray:
    """(psi_model(x) - x)/x^{beta0} on a log grid x = 10^lo .. 10^hi."""
    if gammas is None:
        gammas = zeta_zeros(K)
    x = np.logspace(lo, hi, npts)
    return (psi_model(x, gammas, (beta0, gamma0)) - x) / x ** beta0


def lean_level(beta0: float, gamma0: float) -> float:
    """The Lean constant 1/|rho0| (any C below it is admissible)."""
    return 1.0 / abs(complex(beta0, gamma0))


def report(cases=((0.75, 25.0), (0.6, 40.0), (0.9, 100.0))) -> None:  # pragma: no cover
    g = zeta_zeros(30)
    for b, t in cases:
        r = planted_ratio(b, t, gammas=g)
        lvl = lean_level(b, t)
        print(f"beta0={b} gamma0={t}: 1/|rho0|={lvl:.6f} max={r.max():.6f} min={r.min():.6f} "
              f"max/lvl={r.max()/lvl:.4f} min/lvl={r.min()/lvl:.4f}")


if __name__ == "__main__":  # pragma: no cover
    report()
