"""Numerical companion of ``lean/RiemannLab/FiniteSpectrumLandau.lean`` (evidence, not proof).

Lean theorem ``finSpec_landau_norm_le``: for a finite family alpha_i in C and R > 0, if
Re sum_i alpha_i^m <= C R^m for every m >= 1, then |alpha_i| <= R for every i.
This is the finite-spectrum Landau lemma (the amplification step of the function-field RH
proof). CLASSICAL; it is not progress on RH or GRH.
"""

from __future__ import annotations

import numpy as np


def power_sums(alpha, M: int) -> np.ndarray:
    """Re sum_i alpha_i^m for m = 1..M."""
    a = np.asarray(alpha, dtype=complex)
    m = np.arange(1, M + 1)[:, None]
    return np.real(np.sum(a[None, :] ** m, axis=1))


def one_sided_ratio(alpha, R: float, M: int) -> float:
    """max_{m<=M} Re S_m / R^m: bounded in M iff max |alpha_i| <= R (by the Lean theorem)."""
    m = np.arange(1, M + 1)
    return float(np.max(power_sums(alpha, M) / float(R) ** m))


def genfun_closed_form(alpha, R: float, C: float, z: complex) -> complex:
    """C/(1-Rz) - (1/2) sum_i [1/(1-alpha_i z) + 1/(1-conj(alpha_i) z)] (lemma finSpec_hasSum_genfun)."""
    a = np.asarray(alpha, dtype=complex)
    return C / (1 - R * z) - 0.5 * np.sum(1 / (1 - a * z) + 1 / (1 - np.conj(a) * z))


def genfun_series(alpha, R: float, C: float, z: complex, M: int = 4000) -> complex:
    a = np.asarray(alpha, dtype=complex)
    m = np.arange(0, M)
    S = np.real(np.sum(a[None, :] ** m[:, None], axis=1))
    return complex(np.sum((C * float(R) ** m - S) * z ** m))
