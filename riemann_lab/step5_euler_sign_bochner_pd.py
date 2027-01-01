"""Step 5 / O6 candidate `bochner_pd`: Bochner positive-definiteness in t of Euler-product functions (numerics only).

For sigma > 1, with zeta_K = zeta * L(., chi_{-4}) (the Dedekind zeta of Q(i)),

    phi_sigma(t)  = Re log zeta_K(sigma + it)      = sum_n (Lambda_K(n)/log n) n^-sigma cos(t log n),
    psi_sigma(t)  = Re (-zeta_K'/zeta_K)(sigma+it) = sum_n  Lambda_K(n)         n^-sigma cos(t log n),

with Lambda_K = Lambda * (1 + chi_{-4}) >= 0, are positive-definite (absolutely convergent cosine series with
nonnegative coefficients), so every Toeplitz matrix [phi(t_j - t_k)] is PSD.  For L(., chi_{-4}) alone the
coefficient of cos(t log 3) is -3^-sigma/1 < 0, so PD already fails at sigma > 1.

This module measures  lambda_min / max abs(lambda) of [f(t_j - t_k)]  on a uniform grid t_j = j h, j < n, for
  f = Re log |F(sigma+it)| ('log')  or  Re(-F'/F)(sigma+it) ('dlog'),
and F one of
  'zetaK'     zeta * L(chi_{-4})
  'zetaK1'    (s - 1) zeta * L(chi_{-4})          (pole removed)
  'chi4'      L(chi_{-4})
  'chi4p'     L(chi_{-4}) with planted off-line zeros (t3_pick.Model), parameter planted=[(beta0, gamma)]
  'zetaKp'    zeta * (planted L(chi_{-4}))
  'zetaK1p'   (s - 1) zeta * (planted L(chi_{-4}))
  'dh'        Davenport-Heilbronn f (converse.dh_f; off-line zero near 0.8085 + 85.699 i).
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from . import t3_pick as T3
from .converse import dh_f


def F_values(kind: str, w: np.ndarray, planted=()) -> np.ndarray:
    w = np.asarray(w, dtype=complex)
    if kind == "dh":
        with mp.workdps(20):
            return np.array([complex(dh_f(mp.mpc(z.real, z.imag))) for z in w])
    if kind == "chi4":
        return T3.L_values("chi4", w)
    if kind == "chi4p":
        return T3.Model("chi4", planted=planted).D(w)
    Lpart = T3.Model("chi4", planted=planted).D(w) if kind in ("zetaKp", "zetaK1p") else T3.L_values("chi4", w)
    Z = T3.L_values("zeta", w) * Lpart
    if kind in ("zetaK", "zetaKp"):
        return Z
    if kind in ("zetaK1", "zetaK1p"):
        return (w - 1) * Z
    raise ValueError(kind)


def f_values(kind: str, quantity: str, sigma: float, t: np.ndarray, planted=(), h: float = 1e-5) -> np.ndarray:
    """Re log|F| or Re(-F'/F) on the line sigma + i t."""
    w = sigma + 1j * np.asarray(t, dtype=float)
    F0 = F_values(kind, w, planted)
    if quantity == "log":
        return np.log(np.abs(F0))
    dF = (F_values(kind, w + h, planted) - F_values(kind, w - h, planted)) / (2 * h)
    return np.real(-dF / F0)


def toeplitz(vals: np.ndarray) -> np.ndarray:
    n = len(vals)
    idx = np.abs(np.arange(n)[:, None] - np.arange(n)[None, :])
    return vals[idx]


def lam_min_ratio(kind: str, quantity: str, sigma: float, n: int = 201, h: float = 0.5, planted=()) -> float:
    """lambda_min(T) / lambda_max(T) for the Toeplitz matrix T_jk = f((j - k) h) (f even: real coefficients)."""
    t = h * np.arange(n)
    v = f_values(kind, quantity, sigma, t, planted)
    e = np.linalg.eigvalsh(toeplitz(v))
    return float(e[0] / np.max(np.abs(e)))


def sup_ratio(kind: str, quantity: str, sigma: float, T: float = 100.0, h: float = 0.05, planted=()) -> float:
    """max_{0<=t<=T} |f(t)| / f(0); a PD function has |f(t)| <= f(0), so a value > 1 (or f(0) < 0) refutes PD."""
    t = np.arange(0.0, T + 1e-12, h)
    v = f_values(kind, quantity, sigma, t, planted)
    return float(np.max(np.abs(v)) / v[0])
