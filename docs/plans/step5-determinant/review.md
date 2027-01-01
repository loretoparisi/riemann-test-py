# Adversarial review of the s5det notes (2027-01-01)

Reviewed: `balance.md`, `lattices.md` (+ `scripts/`), `single-lift.md`, `interface.md`.
Sources spot-checked (read-only): `grh-compact/src/New/{Main.lean, Endgame/ShortAndEnough.lean,
Endgame/PrimeError.lean, Endgame/OneSidedCriterion.lean, Data/AdmissibleData.lean,
Columns/SizeEstimates.lean, Seesaw/IndexTypes.lean}` and `riemann-test-py-main/lean/RiemannLab` at 45ec561.
No builds. Light Python only (two scripts re-run).

## 1. Factual accuracy

Confirmed against source:
- `star_inequality` (Main.lean:121): `m·rem ≤ logB²·budget`. The proof does reduce to
  `m·rem ≤ 4L + 4x⁹⁹ + 10·log(1+b²)·budget` after `h_main` cancels (Main.lean:141-145). Every error term is
  independent of m.
- `remainder_eq` (ShortAndEnough.lean:86): `rem = a(#thick(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R₁(x₁))`. The
  main-term cancellation is an identity, by definition of `mainAsk` (the `main` step).
- `heightPerRow_le` (ShortAndEnough.lean:48) and the level-prime window (IndexTypes.lean:133-162) are as
  stated: `log N ∈ [m log b, 30 m log b]`.
- `allowedLoss(N) = 4mfb` and `sum_allowedLoss_mul_log_le ≤ budget` (SizeEstimates.lean:83-88) are as stated.
- The primeError definition and `λ ≥ 0` (PrimeError.lean:25-41) are as stated.
- Dependence on m: the Main.lean:166 comment gives `φ(N₀)·log⁶b/√x`. So with `m = x^θ` and `log b = x^ε`,
  R ≤ x^{6ε−θ}, that is β = 1 − θ + 6ε. The arithmetic is correct. Main.lean uses 8ε for slack.
- √x ceiling: `120 m² f b log b ≤ f·(xb)·log³b` gives `m ≲ √x·log b`. This is correct as an upper limit.
  Note that `m ∈ [√x, 2√x]` is also hard-coded as a field of `Data` (`m_mem`, AdmissibleData.lean:31), with
  `m = 2^{e+1}` and `s = 22(e+1)` (`m_pow`).
- Gelfond–Schnirelman:
  - The script reproduces the values 0.696, 0.784 and 0.843, and the inequality holds in all cases.
  - "Integer Chebyshev constant `t_Z[0,1] > 1/e`" is stated correctly. The known bounds are about
    0.4213 < t_Z < 0.4232, so `log(1/t) ≤ 0.864 < 1`.
  - The conclusion needs only `t_Z > 1/e`. Please double-check the attribution of the 0.4213 lower bound.

Errors and imprecisions:
- **E1 (lattices.md §3).** The note says "m ≤ 2√x is limited by the real-place band limits". The source does
  not support this. The band limits (`Filling/BesselSystem`, `RealPlace/BandLimits`) are in powers of b, not x.
  The computed ceiling is the level prime, as in single-lift.md. Replace the sentence.
- **E2 (lattices.md §3, last line).** "Selmer control (the index δ)" is wrong. single-lift.md §2 has it right:
  δ comes from scaled Hecke / `short_forms`, and Selmer/Sha controls the ℓ-adic denominators of the lifts
  (B₀ in `heightLe_liftVolume_ratio`).
- **E3 (the notes disagree on the sign).**
  - balance.md calls (⋆) an *upper* bound on the non-split count. interface.md calls it a *lower* bound.
  - Both are true, in different normalisations. The primeError definition subtracts the exact constant
    κ = Re logDerivMean(1), so primeError is the head sum minus log x/φ minus κ. By Abel summation this equals
    `−∫_x^∞ (S(t) − t/φ) t⁻² dt`. An upper bound on the head is therefore a lower bound on the tail.
  - Consequence: only a pointwise **lower** bound `S ≥ t/φ − Ct^β` implies `R ≤ x^{β−1}`. A candidate-B-style
    pointwise upper bound does not imply it.
  - State this once, explicitly, in both notes.
- **E4 (balance.md §3, §4).**
  - "exactly what Landau needs (coefficients λ ≥ 0)" is imprecise. `IsPolar.landau` uses the one-sided bound
    on the function `R(e^v)`. The real-axis problem is handled by the residue formula plus twist selection,
    not by the positivity of λ.
  - The Landau conclusion applies to `entireL χ` for **all χ mod M**. It needs a bound for every prime
    d ≡ a with d ≡ 7 mod 8 (hypothesis `h`), and it needs β > 1/2 (`hβ`, OneSidedCriterion.lean:28).
  - Q(√−d) with d ≡ 7 mod 8 is never Q(i), so the published pipeline never instantiates χ₋₄ directly.
    interface.md says this; balance.md §4 should too.
- **E5 (minor).** The `gelfond_schnirelman.py` docstring says "→ 2 log(1/‖P‖^{1/n})". It should be `log(1/t)`,
  because N = 2kn + 1.

## 2. Circularity and equivalence

- No step silently assumes GRH or ZeroFreeRe.
- However, the interface input H(β) for all β > 1/2 is, by construction, **equivalent** to zero-freeness of
  ζ·L(χ₋₄) (that is, RH for ζ_{Q(i)}), up to ε. For a fixed β, H(β⁺) is equivalent to zero-freeness on
  Re > β. interface.md states this honestly.
- So "find a simpler arithmetic input" means exactly "prove a zero-free strip". Any candidate must be judged by
  whether its proof avoids L-function input, not by its shape.
- balance.md says "(UP)+(LOW) are together equivalent in strength to R ≪ x^{−1/2+ε}". They *imply* it; a
  converse is not meaningful. This wording is an overstatement, not an error.

## 3. Negative verdicts

- **m = 1, averaging over d or M, and single lattices C1–C6.** These are justified.
  - Averaging: a fixed positive combination still forces zero-freeness of every member. A family growing with x
    breaks Landau's fixed Dirichlet series.
- **m = x^θ.** I agree with single-lift.md that it drops no deep ingredient.
  - Every per-lift lemma is still needed: Katz/inert divisibility, Hecke transfer, Selmer-twist denominators,
    seesaw/Siegel–Weil covolume.
  - The accuracy each lift needs is set by `L = f a log⁴ b` against `h_main ≈ m k 𝖴` with k ≈ x⁵, and that gap
    is independent of m.
  - A shorter chain only weakens the output (β = 1 − θ + 6ε). Its one benefit is slack in the level-prime
    budget, and that was never the bottleneck.
  - Re-parametrisation is unverified: `m_mem`, `m_pow` (tower degree 2^s = m²²), `r ∈ [x⁵, 3x⁵]` and
    `100m ≤ k` would all have to be rechecked.
- **Gelfond–Schnirelman obstruction.**
  - It is proven for the [0,1] integral / sup-norm form.
  - Weighted or multivariate variants (Nair, Chudnovsky) have no proven ceiling of 1.
  - Even so, they give *lower* bounds on ψ with a constant factor, never a power saving. The dismissal stands.

## 4. Interface claims (RiemannLab at 45ec561)

- All 22 cited declarations exist in the stated files. This includes `zeroFree_chi4_of_psi_le`
  (LandauMellinPrimes), `ne_zero_of_partialSum_ge` (LandauMellinLower), the non-split trio
  (LandauMellinNonsplit), `LFunction_chi4_real_ne_zero` (Chi4RealPos) and `riemannZeta_real_ne_zero`
  (ZetaRealNeg).
- The signatures match the table:
  - `zeroFree_chi4_of_psi_le`: 0 < β < 1, C ≥ 0, a bound for all n ≥ 1, concluding
    `ZeroFreeRe chi4 β ∧ ζ ≠ 0`.
  - `ne_zero_of_partialSum_ge` has the extra `S ≤ K n`.
  - `counterterm_pick_psd_chi4_of_psi_le` needs β ∈ [1/2, 1).
- The cited files contain no `sorry`, `admit` or `native_decide`, and the repo has no `axiom`.
- ψ_K numerics were re-checked to n ≤ 10⁶: max (ψ_K − n)/√n = 1.7335 at n = 617537, as claimed.
- Not checked: that a Chebyshev upper bound for ψ, needed for L3's K, is already in the repo.

## 5. Worth reopening?

No deep-ingredient candidate. Only one item is worth an edit: the E3 sign mismatch. If an input ever arrives in
the published (tail-lower) shape, the missing piece is the "lower-bound pole" Landau variant that interface.md
already lists. That is plumbing, not research.
