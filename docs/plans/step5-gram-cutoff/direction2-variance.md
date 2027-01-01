# FDG Direction 2: variance form of the log-convexity defect — NEGATIVE (circular / blind)

Status: evidence and argument, not a theorem. Nothing here is progress on GRH or on an unconditional `PickHypF`.

## Statement of the direction
Under GRH, C(α) = ∫ e^{−2αt} w(t) dt with w ≥ 0, so g(α) := (log C)''(α) = C''/C − (C'/C)² = 4·Var_{p_α}(t),
p_α = e^{−2αt} w / C(α). The hope was that the positivity of this variance (the "density positivity") could be
an input that is easier to obtain than `PickHypF`.

## Why it carries no GRH information
1. `PickHypF χ` (`CountertermPickF.lean`) is already exactly the guarded midpoint log-convexity
   C(m)² ≤ C(m−h) C(m+h) for nodes in (3/4,1), stated for the ENNReal integral `countertermE`; it agrees with the real
   `counterterm` (used by the numerics) wherever |H|² is integrable on the line (`countertermE_eq_ofReal`). Its infinitesimal limit h → 0 is g(m) ≥ 0. So the variance form is
   the local (second-order) version of `PickHypF`, not a new criterion.
2. The local version holds whether or not GRH holds. On each α-window J whose lines Re w = 2α−1 cross no zero, C
   restricted to J is again a Laplace transform of a nonnegative density (Plancherel on the line minus the residues
   crossed, with |f_J|² x^{1−2α} integrable on J; this inner-window step is a paper-level argument. In Lean only for the rightmost window: `normF_eq_counterterm_of_zeroFree`, `counterterm_pick_psd_of_zeroFree'`).
   Hence g > 0 on every such window, including windows next to an off-line zero. At α* = (1+β₀)/2, g → +∞ like 1/δ² (δ = |α−α*|, a double pole),
   and it does not change sign.
3. So an off-line zero is visible only through the **non-local** midpoint inequality with m − h < α* < m + h,
   which is `PickHypF` itself (GRH ⇔ `PickHypF`, `grh_iff_pickHypF`). The x-side norm 𝓝(α) = ∫|M_χ|² x^{1−2α} dx is
   log-convex unconditionally (Hölder), but finiteness on (3/4,1) already implies GRH (`grh_of_finiteNorms'`, one
   direction; the converse holds by the GRH Laplace representation). Proving positivity
   of the density is the same as proving GRH. The direction is circular.

## Numerics (`riemann_lab/step5_variance.py`, L(s, χ₋₄), planted pair β₀ = 0.8, γ = 8, with FE mirror)
Local variance g = (log C)'' (exact line derivatives):

| α | 0.78 | 0.85 | 0.89 | 0.8999 | 0.9001 | 0.91 | 0.95 | 0.98 |
|---|---|---|---|---|---|---|---|---|
| true χ₋₄ | 28.17 | 4.396 | 3.962 | 3.918 | 3.917 | 3.885 | 3.830 | 3.834 |
| planted 0.8 | 63.91 | 8.003 | 287.0 | 8.32e7 | 8.33e7 | 287.5 | 6.406 | 4.614 |

g > 0 everywhere in both models. The planted zero only makes g blow up.

Midpoint defect Δ(m,h) = log C(m) − ½(log C(m−h) + log C(m+h)) (Δ > 0 ⇔ `PickHypF` fails on m ± h):
- true χ₋₄: Δ ≈ −g h²/2 < 0 throughout (e.g. m = 0.9002: −7.8e−6, −2.0e−4, −3.1e−3 at h = 0.002, 0.01, 0.04).
- planted, m = 0.9002: +0.47, +0.51, +0.52, +0.53, +0.53, +0.54 at h = 0.002, 0.004, 0.007, 0.01, 0.02, 0.04.
- planted, m = 0.9010: +0.043, +0.096, +0.113, +0.119, +0.125, +0.126.
- planted, m = 0.9050: −0.0053 (h = 0.002, nodes on one side), −0.047 (0.004, one side), **−0.014 (0.007, straddling
  but not detected)**, +0.0077 (0.01), +0.018 (0.02), +0.020 (0.04).
  So straddling α* is necessary but not sufficient. The detection needs m close enough to α* relative to h.

Tests: `tests/test_step5_variance.py` (6 checks) together with `tests/test_step5_pick_curvature.py`: 18 passed, 18.3 s.

## Verdict
Direction 2 is closed as negative: the variance form is the h → 0 limit of `PickHypF`, holds unconditionally on every
zero-free window, and cannot see off-line zeros. No Lean target comes out of it; the only matching Lean statements
(Pick on zero-free half-planes) are already proved. With Direction 1 (Gram/residue) and Direction 3 (curvature) also
negative, all three FDG directions are closed.
