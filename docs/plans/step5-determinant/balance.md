# The two-sided balance behind `star_inequality` (grh-compact), isolated

Date: 2027-01-01. Source (read-only): `/workspace/external-rh/grh-lean/grh-compact/src`.
All paths below are relative to that `src/`. No code copied into our repo; ideas only.

## 0. Notation (all real numbers attached to `D : Data P`)

| symbol | Lean | definition (file:line) |
|---|---|---|
| `m` | `D.m` | number of theta lifts, `m ∈ [√x, 2√x]` (Main.lean:94) |
| `k` | `D.k` | rank of the definite source `U(k)`; `r+1 = k+m` |
| `D` (dim) | `D.rowDim = finrank ℂ D.rows` | dimension of target cusp forms on `U(r)` |
| `f`, `a`, `b` | `D.f`, `D.a`, `D.b` | #infinite places of `E`; long order `a ≈ x b`; big scale `b` |
| `budget` | `f·a·(log b)^3` | AdmissibleData.lean:141 |
| `L` | `logB · budget = f a log⁴ b` | unit of error (Main.lean:126) |
| `jetSize j` | `log j! − j·log(Ω/g)` | AdmissibleData.lean:147 (Ω = `bigOmega`, period) |
| `primeSum y σ` | `∑_{ν≤a} λ₁(ν)·(y/ν − w(−ν·σ))⁺`, `λ₁(ν)=Λ(ν)(1−(ν/d))` | AdmissibleData.lean:136 |
| `nominalWeight σ` = `w(σ)` | `a/x` if σ thick, `a/x₁` otherwise | AdmissibleData.lean:133 |
| `dirCost` = `𝖴` | `∑_σ (jetSize(w₀σ) − primeSum(w σ, σ))` | AdmissibleData.lean:151 |
| `h_main` | `mainHeight = m·k·𝖴` | ShortAndEnough.lean:32 |
| `mainAsk` | `a(log a − 1 − ℓ_CS − mean_σ log w(σ))` | ShortAndEnough.lean:36 |
| `remainder` | `∑_{τ∈tops} (primeSum(a,τ) − mainAsk)` | ShortAndEnough.lean:42 |
| `heightPerRow` = `h₀` | `m(∑_τ (jetSize a − primeSum(a,τ)) + k𝖴) − #tops·a·log N` | Columns/SizeEstimates.lean:20 |
| `V` | `∀σ, covolumeSq(Θ₁∘y) σ ≤ exp V` | LongForms.lean:14 (variable `hV`) |
| `δ` | `IndexLe y δ` (log-index of the family at all primes) | ShortAndEnough.lean:130 |
| `𝔷 ϑ` | `(Θ ϑ).normDet²`, squared volume of the chain of lifts twisted by `ϑ` | Rows/RowVolume.lean:30 |

## 1. The two bounds (exact statements)

Upper side (size + divisibility of explicit forms), packaged in
`Data.exists_family_covolumeSq_le` (Endgame/LongForms.lean:78): there are `n` independent rows `y`
with `(1 − 4/b²)·D ≤ n`, index `δ ≤ 5·D·log(1+b²)·budget`, and
```
∀σ, covolumeSq (Θ₁ ∘ y) σ ≤ exp( n · (h_main − m·remainder + L) ).      (UP)
```
So `V = n(h_main − m·rem + L)`, i.e. `V/n ≤ h_main − m·rem + L`. Ingredients:
* `Data.short_forms` (ShortAndEnough.lean:138): spanning set of integral ramified columns with
  `‖Θ₁ B_s φ‖²_σ ≤ exp(h_main − m·rem + L)` and index of any family from `|t|` translates
  `≤ |t|·dim(Column)·budget`.
* `Data.enough_forms` (ShortAndEnough.lean:173): `|t|·dim Column ≤ 5D log(1+b²)` translates span
  `≥ (1−4/b²)D` (greedy covering, `exists_few_translates`, OneDeterminant.lean:~97).
* `Data.heightPerRow_le` (ShortAndEnough.lean:48): `h₀ ≤ h_main − m·rem + budget`.
* `Data.weylNormSq_Bmu_le` (Columns/LocalStatement.lean:201): archimedean size
  `‖σ B_μ φ‖² ≤ exp(B + h₀ + 2∑_{p<x₁ nonsplit} gain(p) log p + budget)`.
* `Data.exists_indexDvd_Bmu_divisible` (LocalStatement.lean:285): `p^{−β} B_μ φ` integral for
  `β < gain(p) − allowedLoss(p) + 1` on a submodule of index `p^{≤ allowedLoss(p)·dim}`.
* The rational `q = ∏_{p∈nonsplit ∪ {N}} p^{⌊allowedLoss p − gain p⌋}`
  (`exists_rat_log_eq_and_padic_norm_eq`, ShortAndEnough.lean:21; used at :143) divides out the gains:
  `2 log q ≈ −2∑ gain(p) log p + 2∑ allowedLoss(p) log p`, cancelling the `+2∑ gain log p` in the size.

Lower side (Theorem C), `Data.integral_forms_long` (LongForms.lean:63):
```
D · (h_main − 3L) ≤ V + 2δ.                                              (LOW)
```
Proof = product formula applied to `X · X⁻²·X² = 1` with `X_ι = 𝔷(θ_ι)/𝔷(1)`:
* `Data.heightLe_volume_rows` (LongForms.lean:39): `HeightLe (V + 2δ + D·b) X` — via
  `one_determinant` (Heights/OneDeterminant.lean:129: height of a Gram-volume ratio ≤
  `α + 2δ + k·g`, α = archimedean log-size, δ = index, `g` = height of the completing scalar from
  `crude_rows`). This is where `V` and `δ` of (UP) get consumed.
* `Data.heightLe_volume_ratio_sq` (LongForms.lean:19): `HeightLe (2D(2L − h_main)) (𝔷1²/𝔷θ²)`, from
  `volume_iota_eq_prod_liftVolume` (RowVolume.lean:37: `𝔷ϑ = |c ϑ|^D ∏_{j=1}^m λ_j(ϑ^j)`, all `≠0`) and
  `heightLe_liftVolume_ratio` (Rows/LiftVolumeHeight.lean:103: each `λ_j(1)/λ_j(θ^j)` has height
  `≤ D·k·(logB·B₀ − 𝖴)`, `B₀ = budget/(mk)`), itself from `heightLe_inv_heckeValueProd_div` /
  `heightLe_inv_ratio` (Rows/HeckeValueHeight.lean:223/155: inverse Hecke-L-value ratio has height
  `≤ 6B₀ − 𝖴`; here `forcedPart ℓ` enters as ℓ-adic divisibility of L-value ratios at inert ℓ).
* `HeightLe.mul`, `.pow`, `HeightLe.nonneg` (Heights/Heights.lean:47, 59, 65) ⇒
  `0 ≤ 2(V+2δ+Db) + 2D(2L − h_main)` ⇒ (LOW) (using `D·b ≤ D·L`).

Combination `star_inequality` (Main.lean:121–145): with `h := h_main − m·rem + L`,
`D(h_main − 3L) ≤ V + 2δ ≤ n·h + 2δ = D·h + (D−n)(−h) + 2δ`, `D−n ≤ 4D/b²`,
crude `−h ≤ b² x⁹⁹` (`abs_mainHeight_add_remainder_le`, ShortAndEnough.lean:74), so after dividing by
`D`, `h_main` cancels and
```
m·rem ≤ 4L + 4x⁹⁹ + 10·log(1+b²)·budget ≤ (log b)²·budget.               (⋆)
```

## 2. `remainder` vs `primeError`, and why the main terms cancel

`Data.remainder_eq` (ShortAndEnough.lean:86):
```
remainder = a · ( #thick·(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R₁(x₁) ),   R_M = primeError d M
```
with `primeError d M z = ∑_{ν≤z} λ_M(ν)(1/ν − 1/z) − log z/φ(M) − Re logDerivMean(1)`
(Endgame/PrimeError.lean:38), `λ_M(ν) = 1_{ν≡1 (M)}·Λ(ν)(1−(ν/d))` (PrimeError.lean:25, `≥ 0`: :41).
Mechanism:
* `primeError_eq_sum` (PrimeError.lean:60): for `z ≤ A`,
  `R_M(z) = ∑_{ν≤A} λ_M(ν)(A/ν − A/z)⁺/A − log z/φ(M) − const_M`.
* `primeSum(a,τ) = ∑ν λ₁(ν)(a/ν − a/z_{τ,ν})⁺` with `z = x` if `(−ν)·τ` is thick else `x₁`
  (the nominal weight). Lemma `A` in `remainder_eq`: as τ runs over the tops, `(−ν)·τ` is thick for
  exactly `#thick` tops when `ν ≡ 1 mod N₀`, for none otherwise (class-field bookkeeping of places of
  `E`, `placeOfInt`). So `∑_τ primeSum(a,τ) = a[#thick(S_{N₀}(x) − S_{N₀}(x₁)) + #tops·S₁(x₁)]`,
  with `S` the truncated sums.
* Main terms: `log x/φ(N₀)`, `log x₁`, and the constants `const₁ = −1 − ℓ_CS`
  (`re_logDerivMean_one`, PrimeError.lean:~52) — `const_{N₀}` cancels in the difference. `mainAsk` is
  defined as exactly the mean of these (`main`, :106, using `f = #tops·φ(N₀)`), so
  `#tops·mainAsk` equals the main-term part identically: the cancellation is an algebraic identity by
  *definition* of `mainAsk`, not an estimate.
* `mainAsk` itself is "paid" in the upper bound by the level prime `N`: `log N ∈ [logLevelTarget, +√log b]`,
  `logLevelTarget = m(w̄+G) − G − 7.5 log b`, and Stirling `jetSize a − mainAsk ≤ a(w̄ + G) + O(log a)`
  (`heightPerRow_le`, :51–70). So `m·#tops·(jetSize a − mainAsk) − #tops·a·log N = O(budget)`.
* In `eventually_primeError_le_rpow` (Main.lean:149) the second scale x₁ is moved into a window where
  `R_{N₀}(x₁) − (#tops/#thick)R₁(x₁) ≤ x^{−10⁶}` (`IsPolar.exists_window_sub_mul_le`), leaving
  `R_{N₀}(x) ≤ (log b)²·budget/(m·a·#thick) + tiny ≈ φ(N₀) log⁶b/√x`.

## 3. Essential vs scaffolding

Essential (the saving lives here):
1. **Product formula** `HeightLe.nonneg` (Heights.lean:65): a nonzero algebraic number cannot be small
   at all places. Only the sign `≥ 0` is used.
2. **`m` multiplies the prime sum but not the error.** In the upper side, each of the `m` lifts
   contributes divisibility `∑_τ localAsk_p(a,τ)` at every nonsplit `p` (`gain p = m(∑_τ localAsk_p(a,τ) + k·forcedPart p)`,
   Curve/LiveSum.lean:28), while the loss is `loss p = f log²b·a/p`, multiplied by `m` only for the
   sparse "short" primes `p ≡ ±1 mod m` (LiveSum.lean:39; `sum_allowedLoss_mul_log_le`,
   SizeEstimates.lean:88 gives `∑ allowedLoss·log p ≤ budget`). This asymmetry is the 1/m.
   It is delivered by the scaled-Hecke / marked-prime argument (`gaugeLe_Bmu_of_isMarked`,
   `gaugeLe_collisionSum`, LocalStatement.lean ~250–280; Stepanov-type root lemma in `New/TwistedHecke`,
   Katz divisibility in `New/Curve`). **This is the hard, GRH-strength input.**
3. **Exact matching of `h_main = m k 𝖴` on both sides**: `k·forcedPart` appears in `gain` (upper) and
   `forcedPart ℓ` appears as ℓ-adic divisibility of Hecke L-value ratios (lower, HeckeValueHeight.lean:155ff);
   archimedean `jetSize(w₀σ)` appears as jet sizes (upper, `weylNormSq_Bmu_le`) and in the lift-volume
   comparison (lower). Any mismatch of order `> L/m` would kill the saving.
4. **Non-vanishing** `𝔷 ϑ ≠ 0` (RowVolume.lean:37) and linear independence, so `X` is a unit.
5. **Level prime `N`** absorbing `m·#tops·(jetSize a − mainAsk)` so that only the *fluctuation* `rem` survives.

Where split/non-split enters the upper bound: only in `gain p`, through the factor `(1 − χ_K(p))/2` in
`localAsk` (LiveSum.lean:19) restricted to odd `e` (or `p = d`), and in `nonsplitPrimes`
(SizeEstimates.lean:25) defining `q`. Split primes give no divisibility (`gain = 0`); inert primes give
`p`-power divisibility of the chain via Hecke transfer at places of `E` above inert `p`
(`exists_hecke_transfer`, LocalStatement.lean:~50, uses `q_eq_inert`). Sign: more non-split primes =
more divisibility = smaller forms, contradicting the volume lower bound; hence a *one-sided* upper bound
on the weighted count of non-split primes — exactly what Landau needs (coefficients `λ ≥ 0`).

Scaffolding: Stirling/`bigOmega`/Chowla–Selberg constant bookkeeping, greedy covering
(`exists_few_translates`), missing dimensions `4/b²`, crude bound `b²x⁹⁹`, `HasLogBound` scale
comparisons, `crude_rows` completion, `CostsSquares` constants, choice of x₁ by polarity.

## 4. Abstract balance lemma (schema)

Data: a field `K` with product formula (number field); a nonzero `X ∈ K` (in the proof, a family
indexed by `ι : ℂ ≅ ℚ̄_ℓ`); reals `m ≥ 1, D ≥ 1, H, R, E₁, E₂`; "height certificate"
`ht(Y) ≤ c` := `HeightLe c Y` (log of archimedean size + Σ log of p-adic sizes, after a nonzero scaling).

Hypotheses:
* (PF) `ht(1) ≤ c ⇒ c ≥ 0`, and `ht` subadditive under products. [free: Heights.lean]
* (UP) `ht(X) ≤ D·(H − m·R) + D·E₁`. [HARD: explicit objects whose archimedean size is
  `≈ D·(S_main + m·S_top)` and whose p-adic divisibility at *non-split* p is `≥ D·(G_main + m·G_top(p)) − loss(p)`
  with `Σ_p loss(p) log p ≤ E₁` independent of m; `H = S_main − G_main`, `m R = m(G_top − S_top)`
  after a normalising level; i.e. "divisibility grows linearly in m, loss does not".]
* (LOW) `ht(X⁻¹) ≤ −D·H + D·E₂`. [HARD: an independent arithmetic lower bound for `X` (L-value /
  Hecke-eigenvalue divisibility) reproducing the *same* main term `H` to accuracy `E₂ ≪ m·R`.]
* (NZ) `X ≠ 0`. [medium]
Conclusion: `0 ≤ ht(X) + ht(X⁻¹) ≤ D(E₁+E₂ − m R)`, i.e. **`m·R ≤ E₁ + E₂`**.
(The Lean proof has an extra layer: `ht(X) ≤ V + 2δ` with `V ≤ n(H − mR + L)`, `n ≥ (1−η)D`, needing
a crude a-priori bound on `|H − mR|`; this is bookkeeping.)

Then, for Landau: `R = a·#thick·R_{N₀}(x) + (terms killed by x₁-window)`, so
`R_{N₀}(x) ≤ (E₁+E₂)/(m·a·#thick) = O(x^{−1/2+O(ε)})`, and `λ ≥ 0` + one-sided Landau
(`entireL_ne_zero_of_primeError_le`) gives zero-freeness for `Re s > 1/2 + 8ε`.

Honesty: (UP)+(LOW) with `m ≈ √x` are together equivalent in strength to the one-sided bound
`R_{N₀}(x) ≪ x^{−1/2+ε}`, which (with Landau) is GRH-equivalent for the relevant L-functions. Any
"simpler object" instantiating the schema must supply an m-fold amplification of divisibility at
non-split primes with m-independent losses; a single algebraic number (m = 1) gives only a
Chebyshev/Gelfond–Schnirelman-type bound `R ≪ E` with no saving. (PF) and (NZ) are cheap; the
whole difficulty is in (UP)'s linear-in-m gain and the exact main-term match between (UP) and (LOW).
