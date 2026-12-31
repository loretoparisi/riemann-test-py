"""Step 5 numerics: Schmidt's Omega_pm(sqrt n) for psi and the split chi_{-4} sum, with an
explicit constant.

Honesty label: everything in this module is numerical evidence or a sanity check, NOT proof.
The proof is the Lean theorem (Schmidt / Landau with the first zero rho_1 = 1/2 + i gamma_1 of
zeta). Nothing here is imported by Lean.

Lean statement being formalised: if rho = 1/2 + i gamma is a zero of zeta, then for every
C < 1/|rho|,

    psi(n) > n + C sqrt(n)   for infinitely many n,
    psi(n) < n - C sqrt(n)   for infinitely many n,

and the same for the split sum S(n) = psi(n) + psi(n, chi_{-4}) = sum_{k <= n} Lambda(k)
(1 + chi_{-4}(k)) (the zero rho_1 of zeta is not cancelled since L(rho_1, chi_{-4}) != 0).
With gamma_1 = 14.134725..., 1/|rho_1| = 0.070724...; the Lean statement uses C = 1/15
(1/15 < 1/|rho_1| <=> |rho_1| < 15).

Landau limit (illustration of where 1/|rho| comes from): near rho, zeta'/zeta(s) ~ 1/(s - rho),
so for s = rho + h (h -> 0+)

    h |zeta'/zeta(1/2 + h + i gamma)| / |1/2 + h + i gamma|  ->  1/|rho|.

Objects:

* ``psi_and_split(N)``: (psi[n], split[n]) for 0 <= n <= N (numpy sieve).
* ``sqrt_ratio(S)``: (S(n) - n)/sqrt(n) for 1 <= n <= N (index 0 <-> n = 1).
* ``extremes(S, n0)``: max/min of the ratio over n0 <= n <= N with argmax/argmin.
* ``first_upper(S, C)`` / ``first_lower(S, C)``: smallest n >= 1 with S(n) > n + C sqrt n,
  resp. S(n) < n - C sqrt n; ``count_upper`` / ``count_lower`` count such n <= N.
* ``landau_quantity(h)``: h |zeta'/zeta(rho_1 + h)| / |rho_1 + h|.

Measured on 2026-12-31 (venv python, numpy sieve, mpmath dps = 30; ``report()`` reproduces
these; N = 10^6 constants are pinned in tests/test_step5_omega_half.py):

    1/|rho_1| = 0.0707035277318 (|rho_1| = 14.1435658457), C = 1/15 = 0.0666667
    (S(n) - n)/sqrt(n), 100 <= n <= N, N = 10^3 .. 10^7:
    psi   max 0.50656@199 0.54980@1627 0.71016@24137 (unchanged to 10^7)
          min -0.70487@222 -0.77700@1422 (unchanged to 10^7)
    split max 1.23693@461 1.23693 1.45598@26893 1.73346@617537 (unchanged to 10^7)
          min -1.35143@228 -1.46926@1596 (unchanged to 10^7)
    C = 1/15, N = 10^7: first upper witness psi 31, split 17 (lower: n = 1 trivially, then 2);
    count upper / lower: psi 4000672 / 3782795, split 3757294 / 4980668;
    last upper witness psi 9841852, split 9870065; n = 10^7 is a lower witness for both.
    Landau quantity h = 0.1, 0.03, 0.01: 0.0678633, 0.0698425, 0.0704156 (-> 0.0707035, O(h)).
"""

from __future__ import annotations

import math
from fractions import Fraction

import mpmath
import numpy as np

from riemann_lab.step5_mellin import von_mangoldt_sieve

CHI4 = np.array([0, 1, 0, -1], dtype=np.int64)
C_LEAN = Fraction(1, 15)  # constant used in the Lean statement


def psi_and_split(N: int, lam: np.ndarray | None = None) -> tuple[np.ndarray, np.ndarray]:
    """(psi[n], split[n]) for 0 <= n <= N, split = sum_{k<=n} Lambda(k)(1 + chi_{-4}(k))."""
    if lam is None:
        lam = von_mangoldt_sieve(N)
    lam = lam[: N + 1]
    chi = CHI4[np.arange(N + 1) % 4]
    return np.cumsum(lam), np.cumsum(lam * (1 + chi))


def sqrt_ratio(S: np.ndarray) -> np.ndarray:
    """(S(n) - n)/sqrt(n) for 1 <= n <= len(S) - 1 (entry i <-> n = i + 1)."""
    n = np.arange(1, len(S), dtype=np.float64)
    return (S[1:] - n) / np.sqrt(n)


def extremes(S: np.ndarray, n0: int = 1, N: int | None = None) -> dict[str, float]:
    """max / min of (S(n) - n)/sqrt(n) over n0 <= n <= N with the attaining n."""
    if N is None:
        N = len(S) - 1
    r = sqrt_ratio(S[: N + 1])[n0 - 1 :]
    i_max, i_min = int(np.argmax(r)), int(np.argmin(r))
    return {"max": float(r[i_max]), "argmax": i_max + n0, "min": float(r[i_min]), "argmin": i_min + n0}


def _upper_mask(S: np.ndarray, C: float) -> np.ndarray:
    n = np.arange(1, len(S), dtype=np.float64)
    return S[1:] > n + C * np.sqrt(n)


def _lower_mask(S: np.ndarray, C: float) -> np.ndarray:
    n = np.arange(1, len(S), dtype=np.float64)
    return S[1:] < n - C * np.sqrt(n)


def _first(mask: np.ndarray, n0: int = 1) -> int | None:
    hit = np.nonzero(mask[n0 - 1 :])[0]
    return int(hit[0]) + n0 if len(hit) else None


def first_upper(S: np.ndarray, C: float, n0: int = 1) -> int | None:
    """Smallest n >= n0 with S(n) > n + C sqrt(n), or None."""
    return _first(_upper_mask(S, C), n0)


def first_lower(S: np.ndarray, C: float, n0: int = 1) -> int | None:
    """Smallest n >= n0 with S(n) < n - C sqrt(n), or None."""
    return _first(_lower_mask(S, C), n0)


def count_upper(S: np.ndarray, C: float) -> int:
    return int(np.count_nonzero(_upper_mask(S, C)))


def count_lower(S: np.ndarray, C: float) -> int:
    return int(np.count_nonzero(_lower_mask(S, C)))


def last_upper(S: np.ndarray, C: float) -> int | None:
    hit = np.nonzero(_upper_mask(S, C))[0]
    return int(hit[-1]) + 1 if len(hit) else None


def last_lower(S: np.ndarray, C: float) -> int | None:
    hit = np.nonzero(_lower_mask(S, C))[0]
    return int(hit[-1]) + 1 if len(hit) else None


def rho1(dps: int = 30):
    """First nontrivial zero 1/2 + i gamma_1 of zeta (mpmath.zetazero)."""
    with mpmath.workdps(dps):
        return mpmath.zetazero(1)


def inv_abs_rho1(dps: int = 30):
    with mpmath.workdps(dps):
        return 1 / abs(rho1(dps))


def landau_quantity(h: float, dps: int = 30):
    """h |zeta'/zeta(1/2 + h + i gamma_1)| / |1/2 + h + i gamma_1| (-> 1/|rho_1| as h -> 0+)."""
    with mpmath.workdps(dps):
        s = rho1(dps) + mpmath.mpf(h)
        ld = mpmath.zeta(s, derivative=1) / mpmath.zeta(s)
        return mpmath.mpf(h) * abs(ld) / abs(s)


def report(N: int = 10**7) -> None:  # pragma: no cover - manual report
    C = float(C_LEAN)
    psi, split = psi_and_split(N)
    print(f"N = {N}, C = 1/15 = {C:.6f}, 1/|rho_1| = {mpmath.nstr(inv_abs_rho1(), 12)}")
    for name, S in (("psi", psi), ("split", split)):
        for M in [10**k for k in range(3, int(round(math.log10(N))) + 1)]:
            e = extremes(S, 1, M)
            e100 = extremes(S, 100, M)
            print(f"{name:5s} N={M:>9d} max={e['max']:+.5f}@{e['argmax']} "
                  f"min={e['min']:+.5f}@{e['argmin']}  (n>=100: min={e100['min']:+.5f}@{e100['argmin']})")
        print(f"{name:5s} first upper {first_upper(S, C)} first lower {first_lower(S, C)} "
              f"first lower n>=100 {first_lower(S, C, 100)}")
        print(f"{name:5s} count upper {count_upper(S, C)} count lower {count_lower(S, C)} "
              f"last upper {last_upper(S, C)} last lower {last_lower(S, C)}")
    for h in (0.1, 0.03, 0.01):
        print("Landau h =", h, mpmath.nstr(landau_quantity(h), 12))


if __name__ == "__main__":  # pragma: no cover
    import sys

    report(int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7)
