# Closing `blowup_limit`: proving the zero expansion

**Status: done.** `zeroExpansion_of_GRH` (`ContourShift.lean`) and `blowup_limit` (`BlowupLimit.lean`) are proved on
standard axioms only; no statement in the library uses `sorry`.

The text below is the original plan. As built, the zero count is `sum_divisor_LFunction_le`, the zero-free step is
`exists_factor_zeros` with `norm_inv_le_of_zeroFree` (Borel–Carathéodory), the good-height exponent `goodExp`
is O(log·log log), as planned (the docstrings state the weaker O(log²)), and
`Open.lean` now holds only shared definitions (including `GRH`).

`blowup_limit` (in `Open.lean`) was the only statement still stated with `sorry`. `Blowup.lean`
proves it from the named hypothesis `ZeroExpansion χ`. This plan proves `ZeroExpansion χ` under
the hypotheses that `blowup_limit` already carries: `χ` primitive and nontrivial, GRH, simple
zeros, and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ, χ)| < ∞`.

## Done criteria (written before the work)

1. Lean proves `zeroExpansion_of_GRH : GRH χ → (simple zeros) → (Σ |Γ/L'| < ∞) → ZeroExpansion χ`
   for primitive `χ ≠ 1`, with no `sorry` and only the three standard axioms.
2. `blowup_limit` moves out of `Open.lean` and is proved by `blowup_limit_of_expansion` +
   `zeroExpansion_of_GRH`. The audit reports **0 open** statements.
3. The intermediate results are separate audited theorems: the zero count in unit windows
   (`card_zeros_window_le`), the good-height lemma for `1/L` (`exists_good_height`), the
   rectangle residue lemma, and the remainder bound.
4. Full `lake build`, CI and pytest pass. README, docs/TESTS.md and the paper say exactly what
   is proved. The README keeps the wording: the blow-up is a theorem **under GRH**; GRH stays open.

## The argument

Write `w = 1 - 2s`. On `-1 < Re s < 0`, `mellin_Mt` gives `M̃_χ` as the inverse Mellin transform of
`Γ(s)/L(1-2s, χ)`. For `x > 1`, shift the line `Re s = c ∈ (-1, 0)` to the right, to
`Re s = 3/8`. The poles crossed are:

- `s = 0` (pole of `Γ`): residue `1/L(1, χ)`, which turns `M̃_χ` into `M_χ`;
- `s = (1-ρ)/2` for each nontrivial zero `ρ` (under GRH all on `Re s = 1/4`): residue
  `-resCoef χ ρ · x^{-(1-ρ)/2}` of `x^{-s}Γ(s)/L(1-2s)`, with `resCoef = Γ((1-ρ)/2)/(2L'(ρ))`
  (simple zeros). Shifting the line to the right subtracts residues, so the zero term of `M_χ`
  is `+resCoef χ ρ · x^{-(1-ρ)/2}`.

**Sign of `c_ρ`.** Earlier versions of `ZeroExpansion` used `c_ρ = -Γ((1-ρ)/2)/(2L'(ρ))`. That sign
is wrong (the expansion with it is false); the numerics in `hlr.py` and `combined.py` always used
`+Γ((1-ρ)/2)/(2L'(ρ))`. The blow-up constant `B_χ = (1/2)Σ|c_ρ|²` does not depend on the sign, so
`blowup_limit_of_expansion` and its proof are unchanged.

No trivial zero is crossed: the trivial zeros of `L(w, χ)` are at `w ∈ {0, -1, -2, …}`, i.e.
`Re s ≥ 1/2 > 3/8`. So the functional equation is needed only for the remainder line, not for
the poles.

The remainder is `r(x) = (1/2π) ∫ Γ(3/8 + it) x^{-3/8-it} / L(1/4 - 2it, χ) dt`. On `Re w = 1/4`
the functional equation (`completedLFunction_one_sub` in Mathlib) gives
`|1/L(1/4 + iτ, χ)| ≍ |τ|^{-1/4} |1/L(3/4 - iτ, χ̄)|`, and `norm_inv_LFunction_le`
(`InvLBound.lean`, GRH for `χ̄` from GRH for `χ` by conjugation) bounds the right side
polynomially. With the exponential decay of `Γ`, `|r(x)| ≤ C x^{-3/8}`, so
`∫₁^∞ |r|² x^{-1/2} dx ≤ C² ∫₁^∞ x^{-5/4} dx < ∞`.

### The hard step: horizontal segments

The shift is done on rectangles `c ≤ Re s ≤ 3/8`, `|Im s| ≤ T_k`. The horizontal sides vanish as
`T_k → ∞` if `|1/L(w, χ)| ≤ e^{A|Im w|}` on them with `A < π/4`, because `|Γ(σ + it)|` decays like
`e^{-π|t|/2}` and `Im w = -2 Im s`. This is much weaker than the classical bound, but it still
needs heights that avoid the zeros. Plan (all ingredients are in Mathlib v4.36):

1. **Zero count** (`card_zeros_window_le`). Jensen's inequality
   `AnalyticOnNhd.sum_divisor_le` (`Mathlib/Analysis/Complex/JensenFormula.lean`) on the disk with
   center `4 + iτ`, radius `3.95`, inner radius `3.9`. On the outer circle `Re w ≥ 0.05`, where
   `LGrowth.lean` (Abel summation) bounds `|L| ≤ C(|τ| + 2)`. At the center `|L(4 + iτ)| ≥ c > 0`
   (`one_le_norm_LFunction_mul_Z`). So the number of zeros with `Re w ≥ 1/4`,
   `|Im w - τ| ≤ 1/2` is at most `n(τ) = O(log(|τ| + 2))`.
2. **Zero-free part** (Harnack). `MeromorphicOn.exists_ecanonicalDecomp` and
   `ECanonicalDecomp.log_norm_eq` (`CanonicalDecomposition.lean`) write `L = B · h` on the disk,
   with `B` the finite Blaschke product of the zeros and `h` zero-free. `log M - log|h|` is a
   nonnegative harmonic function (it equals `log M - log|L| ≥ 0` on the circle, where `|B| = 1`),
   so the Poisson-kernel bounds in `Poisson.lean` (`re_herglotzRieszKernel_le`) give Harnack:
   `log|h(w)| ≥ -C log(|τ| + 2)` on the inner disk.
3. **Good height** (`exists_good_height`). Among `n(τ) + 1` equally spaced heights in
   `[τ - 1/2, τ + 1/2]`, one is at distance `≥ 1/(4(n+1))` from every zero in the window
   (pigeonhole). There each Blaschke factor is `≥ |w - ρ|/(2R)`, so
   `log|1/L(w)| ≤ C log(|τ| + 2) · log log(|τ| + 3)` on the whole segment `1/4 ≤ Re w ≤ 3`,
   which is `o(|τ|)`, more than enough for `A < π/4`.
4. **Rectangle residue lemma.** On each rectangle, subtract the principal parts
   `resCoef χ ρ · x^{-(1-ρ)/2} / (s - (1-ρ)/2)` of the finitely many poles inside. The difference
   is holomorphic (removable singularities, simple zeros), so its boundary integral vanishes
   (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). The boundary integral of
   `1/(s - p)` around a rectangle containing `p` is `2πi`.
5. **Limit.** Let `k → ∞`. The vertical sides converge to the two line integrals, the horizontal
   sides go to 0 by step 3, and the partial residue sums converge to the `tsum` in
   `ZeroExpansion` because `Σ |resCoef χ ρ| < ∞` (hypothesis) and `|x^{-(1-ρ)/2}| = x^{-1/4}`.

## Files

- `ZeroCount.lean`: steps 1–3 (zero count, Harnack lower bound, good heights). This is useful on
  its own: it is the standard "1/L is not too small on suitable horizontal lines" lemma.
- `ContourShift.lean`: steps 4–5, the remainder bound, `zeroExpansion_of_GRH`.
- `Open.lean`: `blowup_limit` proved and moved out; the file then states only what stays open
  (GRH itself is never stated there).

## Risks

- Harnack from the Poisson kernel needs a nonnegative harmonic function on the closed disk; the
  canonical decomposition handles zeros on the circle only through the extended version
  (`ECanonicalDecomp`). If the radius can be chosen to avoid zeros on the circle (there are
  finitely many radii to avoid), the simpler version is enough.
- The rectangle residue lemma may need the computation `∮_rect 1/(s - p) = 2πi` from scratch.
- The remainder line needs the functional equation in the form `|L(1/4 + iτ, χ)|` vs
  `|L(3/4 - iτ, χ⁻¹)|` with an explicit `Γ`-ratio bound (Stirling on vertical lines).
