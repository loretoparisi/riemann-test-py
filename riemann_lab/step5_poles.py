"""Step 5 numerics: Landau's theorem with poles (non-split sum S = psi - psi_chi).

Companion of ``lean/RiemannLab/LandauMellinPoles.lean`` and ``LandauMellinNonsplit.lean``.
Lean statement (to be proved there): if ``chi`` is a real Dirichlet character and

    S(n) = sum_{k <= n} Lambda(k) (1 - chi(k)) <= n + C n^beta   for all n >= 1,

then ``(s - 1) zeta(s)`` and ``L(s, chi)`` have the same zero orders on ``Re s > beta``.
Everything here is numerical evidence or a sanity check of a mechanism, NOT proof.

Objects:

* ``nonsplit_sums(N, chi)``: ``S(n) = psi(n) - psi_chi(n)`` for ``0 <= n <= N``.
* ``sup_nonsplit_ratio(N, beta, chi)``: ``max_{1 <= n <= N} (S(n) - n) / n^beta``.
* Sign lemma (``not_eventually_nonneg_sub_logDeriv``): for ``E(s) = (s - x0)^m h(s)`` and ``K``
  continuous at ``x0``, ``(x - x0) (K(x) - E'(x)/E(x)) -> -m`` as ``x -> x0+``
  (``sign_lemma_limit``).
* Siegel-zero mechanism: a real zero ``x0`` of ``L(s, chi)`` contributes ``+x^{x0}/x0`` to
  ``S(x) - x`` (since ``-psi_chi(x) = sum_rho x^rho/rho + ...``), so the ratio grows like
  ``N^{x0 - beta}/x0`` (``planted_siegel_sup``).
* First zeros ``zeta: 14.134725...``, ``L(s, chi_{-4}): 6.020949...`` differ, so the conclusion
  (shared zeros) fails on ``Re s > beta`` for every ``beta < 1/2``; the hypothesis must then fail
  for every ``C`` (no contradiction for ``beta >= 1/2``, as both zeros lie on ``Re s = 1/2``).

Measured on 2026-12-31 (``N = 10^6``), ``sup_{1 <= n <= N} (S(n) - n)/n^beta``:

    chi        beta=0.5   beta=0.6   beta=0.75
    chi_{-4}    1.5788     0.7873     0.4058
    chi_3       1.2800     0.5978     0.3286
    chi_5       1.5267     0.9342     0.5195
    chi_8       1.8072     1.1868     0.6458
    chi_{-8}    1.7832     0.8291     0.3867

Growth with N at beta = 0.5, full sup over n <= N (N = 10^4, 10^5, 10^6):

    chi_{-4}  1.5053, 1.5053, 1.5788     chi_3  1.2517, 1.2800, 1.2800
    chi_5     1.5267, 1.5267, 1.5267     chi_8  1.8072, 1.8072, 1.8072
    chi_{-8}  1.7832, 1.7832, 1.7832

and restricted to the top decade N/10 < n <= N (``window_sup_nonsplit_ratio``):

    chi_{-4}  1.5053, 1.3628, 1.5788     chi_3  1.2517, 1.2800, 1.1601
    chi_5     1.5267, 1.2129, 1.2487     chi_8  1.5423, 1.7498, 1.5220
    chi_{-8}  1.7832, 1.6565, 1.5080

No visible growth at beta = 1/2 up to 10^6: the sup is attained at small or moderate n
(argmax 359327 for chi_{-4}, 67 for chi_8). Under GRH one expects (S(n) - n)/sqrt(n) to be
unbounded but only through very slow (log log log type) growth, so finite data cannot decide.

Planted Siegel zero (synthetic, S_syn = S_{chi_{-4}} + n^{x0}/x0, beta = 0.6), sup over
n <= 10^3, 10^4, 10^5, 10^6: x0 = 0.8: 5.20, 8.02, 12.57, 19.97; x0 = 0.9: 9.03, 17.72, 35.11,
70.23; x0 = 0.95: 12.00, 26.52, 59.16, 132.63 (factor ~10^{x0 - beta} per decade).

First zeros on Re s = 1/2: zeta 14.1347251417, L(s, chi_{-4}) 6.0209489047, L(s, chi_3)
8.0397371557. Sign lemma (x0 = 0.8, m = 2, h = e^s + 1, K = cos, eps = 1e-8): -1.9999999999.
"""

from __future__ import annotations

import mpmath
import numpy as np

from riemann_lab.step5_mellin import von_mangoldt_sieve

# chi[k % q] tables (real primitive characters)
CHARACTERS = {
    "chi_-4": np.array([0, 1, 0, -1], dtype=np.int64),
    "chi_3": np.array([0, 1, -1], dtype=np.int64),
    "chi_5": np.array([0, 1, -1, -1, 1], dtype=np.int64),
    "chi_8": np.array([0, 1, 0, -1, 0, -1, 0, 1], dtype=np.int64),
    "chi_-8": np.array([0, 1, 0, 1, 0, -1, 0, -1], dtype=np.int64),
}

# Kronecker discriminants of the characters above (for cross-checks)
DISCRIMINANTS = {"chi_-4": -4, "chi_3": -3, "chi_5": 5, "chi_8": 8, "chi_-8": -8}


def char_values(name: str, n) -> np.ndarray:
    """chi(n) for the named real character, on an int or integer array."""
    tab = CHARACTERS[name]
    return tab[np.asarray(n, dtype=np.int64) % len(tab)]


def nonsplit_sums(N: int, name: str, lam: np.ndarray | None = None) -> np.ndarray:
    """S[n] = sum_{k <= n} Lambda(k) (1 - chi(k)) for 0 <= n <= N."""
    if lam is None:
        lam = von_mangoldt_sieve(N)
    lam = lam[: N + 1]
    return np.cumsum(lam * (1 - char_values(name, np.arange(N + 1))))


def sup_nonsplit_ratio(N: int, beta: float, name: str, S: np.ndarray | None = None) -> float:
    """max_{1 <= n <= N} (S(n) - n)/n^beta for the non-split sum of the named character.

    Numerical evidence only (finite range).
    """
    if S is None:
        S = nonsplit_sums(N, name)
    n = np.arange(1, N + 1, dtype=np.float64)
    return float(np.max((S[1 : N + 1] - n) / n**beta))


def sup_ratio_table(N: int, betas=(0.5, 0.6, 0.75), names=None, lam=None) -> dict:
    """{(name, beta): sup ratio} for n <= N."""
    names = list(CHARACTERS) if names is None else names
    if lam is None:
        lam = von_mangoldt_sieve(N)
    out = {}
    for name in names:
        S = nonsplit_sums(N, name, lam)
        for b in betas:
            out[(name, b)] = sup_nonsplit_ratio(N, b, name, S)
    return out


def sign_lemma_limit(x0: float, m: int, h, K, eps: float, dps: int = 40) -> mpmath.mpf:
    """(x - x0) (K(x) - E'(x)/E(x)) at x = x0 + eps for E(s) = (s - x0)^m h(s).

    E' is computed by numerical differentiation (mpmath.diff), not from the closed form.
    Expected limit as eps -> 0+: -m (when h(x0) != 0 and K is continuous at x0).
    """
    with mpmath.workdps(dps):
        x0 = mpmath.mpf(x0)

        def E(s):
            return (s - x0) ** m * h(s)

        x = x0 + mpmath.mpf(eps)
        dE = mpmath.diff(E, x)
        return (x - x0) * (K(x) - dE / E(x))


def window_sup_nonsplit_ratio(S: np.ndarray, beta: float, N: int) -> float:
    """max_{N/10 < n <= N} (S(n) - n)/n^beta: the sup restricted to the top decade."""
    n = np.arange(N // 10 + 1, N + 1, dtype=np.float64)
    return float(np.max((S[N // 10 + 1 : N + 1] - n) / n**beta))


def planted_siegel_sums(S: np.ndarray, x0: float) -> np.ndarray:
    """Synthetic S_syn(n) = S(n) + n^{x0}/x0: the contribution of a real zero x0 of L(s, chi)."""
    n = np.arange(len(S), dtype=np.float64)
    return S + n**x0 / x0


def planted_siegel_sup(S: np.ndarray, x0: float, beta: float, Ns) -> list[float]:
    """sup_{n <= N} (S_syn(n) - n)/n^beta for each N in Ns (synthetic data)."""
    Ssyn = planted_siegel_sums(S, x0)
    n = np.arange(1, len(S), dtype=np.float64)
    r = (Ssyn[1:] - n) / n**beta
    run = np.maximum.accumulate(r)
    return [float(run[N - 1]) for N in Ns]


def first_zero_zeta(dps: int = 20) -> mpmath.mpf:
    with mpmath.workdps(dps):
        return mpmath.im(mpmath.zetazero(1))


def L_chi(s, name: str = "chi_-4"):
    """L(s, chi) via mpmath.dirichlet."""
    return mpmath.dirichlet(s, [int(v) for v in CHARACTERS[name]])


def first_zero_L(name: str = "chi_-4", guess: float = 6.02, dps: int = 20) -> mpmath.mpf:
    """Ordinate of the zero of L(1/2 + i t, chi) near ``guess`` (Hardy Z-type real root search)."""
    with mpmath.workdps(dps):
        t = mpmath.findroot(lambda t: L_chi(mpmath.mpf(0.5) + 1j * t, name), mpmath.mpf(guess))
        return mpmath.re(t)
