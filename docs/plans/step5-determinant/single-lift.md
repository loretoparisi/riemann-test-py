# Can a single lift, averaging, or a short chain replace the √x-chain? (s5det, 2027-01-01)

Source (read-only): `/workspace/external-rh/grh-lean/grh-compact/src/New` (paths below are relative to it).
Scope: read the source; no builds; no code copied. Task: see whether (i) m = 1, (ii) averaging over M or d, or (iii) m = x^θ could give some fixed β < 1 without the deep inputs.

## 1. How the saving depends on m

**Exact form of (⋆).** `Main.lean:121` `star_inequality : D.m * D.remainder ≤ D.logB ^ 2 * D.budget`, where `budget = f·a·log³b` (`Data/AdmissibleData.lean:143`). The proof (`Main.lean:122-145`) puts together:
- the lower bound `integral_forms_long` (`Endgame/LongForms.lean:63`): `rowDim·(h_main − 3L) ≤ V + 2δ`, with `L = log b·budget = f a log⁴ b`;
- the upper bound `exists_family_covolumeSq_le` (`LongForms.lean:78-81`): `V ≤ n(h_main − m·rem + L)` and `δ ≤ 5·rowDim·log(1+b²)·budget`;
- the missing-dimension share `4/b²` times the crude bound `|h_main| + m|rem| ≤ b² x⁹⁹` (`Endgame/ShortAndEnough.lean:74`).

`h_main = m k dirCost` (`ShortAndEnough.lean:32`) cancels. What is left is `m·rem ≤ 4L + 4x⁹⁹ + 10 log(1+b²)·budget`. **Every error term is independent of m.** The m only multiplies the signal.

**From rem to primeError.** `remainder_eq` (`ShortAndEnough.lean:86`) gives `rem = a(#thick(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R₁(x₁))`. Dividing by `m a #thick` and using `f = #tops·φ(N₀)` and `#thick ≥ #tops/log b` (`Data/DataExist.lean:51`):

  R_{N₀}(x) − R_{N₀}(x₁) + (#tops/#thick)R₁(x₁) ≤ φ(N₀)·log⁶b / m   (`Main.lean:161-167`, comment at line 166).

So the **saving is exactly 1/m, with a loss of log⁶ b**. `exists_data` forces log b = x^ε (`DataExist.lean:49-51`). It is needed for prime windows of width √log b (`AdmissibleData.lean:44`) and for the Behrend set.

**Chain length m = x^θ.** This gives R(x) ≤ x^{6ε−θ}, so β = 1 − θ + 6ε (plus the window term e^{−10⁶ log x}, `Main.lean:158-165`). The lower limits on m are all harmless:
- `10000 ≤ m` (`Data/Magnitudes.lean:137`);
- `100m ≤ k` (`Magnitudes.lean:195`);
- `99 log b ≤ m log b` (`Seesaw/IndexTypes.lean:137-140`);
- **`2 log b ≤ m`** (`Columns/MarkedPrimeType.lean:61`), so θ > ε.

**Threshold.** Some power saving survives for every fixed θ > 6ε. Because ε can be made arbitrarily small (at a worse constant), any θ > 0 gives some β < 1. If m = x^{o(1)}, the factor log⁶ b = x^{6ε} eats the saving, and at best a log-power saving remains, which is useless for Landau.

**Where the ceiling m ≲ √x comes from (not Stepanov).** The level prime N has `log N ∈ [m log b, 30 m log b]` (`Seesaw/IndexTypes.lean:133-162`). Its allowed loss is `4 m f b` (`Columns/SizeEstimates.lean:83-84`), so it costs `≈120 m² f b log b`. This must fit in `budget = f a log³ b` with `a ≈ x b` (`sum_allowedLoss_mul_log_le`, `SizeEstimates.lean:88`). Hence m² ≲ x log² b. The √x is an upper limit only; a shorter chain satisfies it with room to spare.

**Caveat.** 2^s = m²² ties the field degree f ~ m²² to m (`AdmissibleData.lean:33`, `Magnitudes.lean:148-152`). Changing m's exponent means rechecking every `le_of_hasLogBound` comparison. `Main.lean:114` says the x-exponents are slack below b, so this looks plausible, but it is not verified.

## 2. What the Selmer/Sha control is for

The Selmer/Sha control is **not the index δ**. δ comes from the scaled Hecke operators: `short_forms` (b) (`ShortAndEnough.lean:138-141`) and `MarkedPrimeType.lean:15-18`, with inputs from Columns, TwistedHecke and Curve.

It is the **ℓ-adic denominator of every single lift**. `IsFitFamily` (`Selmer/FitTwists.lean:256-263`) bounds the denominators of the projections to the j-th theta lift, for j ≤ m powers of the twist, by Σ_ℓ γ ≤ B₀. Here `B₀ = budget/(m k)` (`FitTwists.lean:250`), built from `rowBudget` (which contains a Sha-length bound, `Selmer/RibetElement.lean:36`) and `SelmerLengthLe` (`Selmer/AptTupleDefs.lean:34-38`).

It enters through `heightLe_liftVolume_ratio` (`Rows/LiftVolumeHeight.lean:103-104`): each lift's volume ratio has height ≤ `rowDim·k·(log b·B₀ − dirCost)`. So each lift gains `dirCost` and may lose only `log b·B₀`.

Summed over m lifts, this gives the L-size error in `heightLe_volume_ratio_sq` (`LongForms.lean:19-27`). The precision it needs is relative to L = f a log⁴ b, while h_main = m k·dirCost with k ≈ x⁵. That gap does not depend on m: **at m = 1 you still need denominators ≪ h_main/x^{≈4}**. So a small m does not make this term trivial. The anticyclotomic twist (`Selmer/TwistForRows.lean:14-26`) is needed for every m ≥ 1.

## 3. Averaging over M or d

- **Averaging over d is already used, for a different job.** `exists_entireL_quadTwist_ne_zero` (`Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193-205`, a zero-density estimate over quadratic twists) picks one d whose twists have no zeros in a box. This keeps the twisted poles from cancelling the pole at ρ inside Landau (`Endgame/OneSidedCriterion.lean:28-36`). The pointwise bound is still needed **for that fixed d and all large x**.
- **A fixed positive average Σ w_d R_d.** It still has nonnegative coefficients, so Landau applies. But then every residue in Re s > β must vanish, which means zero-freeness for **every** member L(s, ξχ_d) with w_d > 0, barring simultaneous-zero coincidences. So it is at least as hard as the individual statement.
- **Large sieve / BDH averages.** They save only when the family size D ≳ x. With fixed weights, the first few d dominate and give no saving. With D = D(x), the Dirichlet series changes with x and Landau cannot be applied. This is the classical barrier: such averages give density and exceptional-set results (like Bombieri–Vinogradov), never zero-freeness of one fixed χ. The one-sided trick removes the absolute value; it does not remove the need for a fixed series.
- **How the published proof gets around it.** Its "average" over the tops is an exact orthogonality identity that collapses to the single R_{N₀} (`remainder_eq`). It is not a statistical average. The m-fold chain then amplifies the signal by m against an m-independent error.

## Verdicts

- **(i) m = 1: not viable.** The bound becomes R ≤ φ(N₀) log⁶b, with no saving. It still needs all of Selmer, Columns and Seesaw.
- **(ii) Averaging over M or d: not viable.** A fixed average is at least as hard; an x-growing family gives only density results.
- **(iii) m = x^θ: formally plausible, β = 1 − θ + O(ε), but unverified.** It needs re-parametrisation. It removes **no** deep input: every per-lift lemma (j < m), the Selmer twist, the p-adic divisibility and the seesaw remain.

Any fixed β < 1 for χ₋₄ would itself be a new unconditional theorem, far beyond Vinogradov–Korobov. No cheap weak version was found.
