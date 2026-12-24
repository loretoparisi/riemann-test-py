import RiemannLab.DirSeq

/-!
# The planted series `D_{β₀}(w) = L(w, χ)(1 - 2^{β₀ - w})`

For `χ ≠ 1` and `β₀ < 1`, `D_{β₀}` is entire and vanishes at `w = β₀ + 2πik/log 2` for every
`k ∈ ℤ`, whatever the zeros of `L(·, χ)` are. On `Re w > 1`,
`1/D_{β₀}(w) = (Σ μχ(n) n^{-w}) (Σ_k 2^{kβ₀} 2^{-kw})`, the Dirichlet series of the convolution
`a = μχ ⋆ p_{β₀}`, with `p_{β₀}(2^k) = 2^{kβ₀}` and `p_{β₀} = 0` off the powers of 2. This is the
`DirSeq` `planted χ hχ β₀ hβ₀` (S3.4 Wave 3, planted zeros). `ofChar χ hχ` is the `DirSeq` of
`L(·, χ)` itself; its `Mt`, `M` are `Mt χ`, `M χ`.

**Proved here (no `sorry`).** `plantedFactor`, `LSeriesSummable_plantedFactor`,
`LSeries_plantedFactor`, `differentiable_plantedD`, `planted`, `plantedD_eq_zero`,
`plantedD_beta`, `plantedD_one_ne_zero`, `ofChar`, `ofChar_Mt`, `ofChar_M`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.Moebius Real

noncomputable section

namespace RiemannLab

/-- `p_{β₀}(n) = 2^{kβ₀}` if `n = 2^k`, else `0`. -/
def plantedFactor (β₀ : ℝ) (n : ℕ) : ℂ :=
  if n = 2 ^ Nat.log 2 n then (2 : ℂ) ^ ((Nat.log 2 n : ℂ) * β₀) else 0

/-- `‖2^z‖ = 2^{Re z}`. -/
private lemma planted_norm_two_cpow (z : ℂ) : ‖(2 : ℂ) ^ z‖ = (2 : ℝ) ^ z.re := by
  have := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) z
  simpa using this

private lemma planted_norm_lt_one {z : ℂ} (hz : z.re < 0) : ‖(2 : ℂ) ^ z‖ < 1 := by
  rw [planted_norm_two_cpow]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hz

private lemma planted_one_sub_ne_zero {z : ℂ} (hz : z.re < 0) : 1 - (2 : ℂ) ^ z ≠ 0 := by
  have hr := planted_norm_lt_one hz
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hr
  simp at hr

private lemma planted_natCast_two_pow_cpow (k : ℕ) (w : ℂ) :
    (((2 ^ k : ℕ) : ℂ)) ^ w = ((2 : ℂ) ^ w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]
    norm_num

private lemma planted_term_pow (β₀ : ℝ) (w : ℂ) (k : ℕ) :
    LSeries.term (plantedFactor β₀) w (2 ^ k) = ((2 : ℂ) ^ ((β₀ : ℂ) - w)) ^ k := by
  rw [LSeries.term_of_ne_zero (by positivity), plantedFactor, Nat.log_pow (by norm_num),
    ite_eq_left_of_eq_true _ _ (eq_self _), planted_natCast_two_pow_cpow, cpow_nat_mul,
    cpow_sub _ _ (by norm_num), div_pow]

private lemma planted_hasSum {β₀ : ℝ} {w : ℂ} (hw : β₀ < w.re) :
    HasSum (LSeries.term (plantedFactor β₀) w) (1 - (2 : ℂ) ^ ((β₀ : ℂ) - w))⁻¹ := by
  have hr : ‖(2 : ℂ) ^ ((β₀ : ℂ) - w)‖ < 1 := planted_norm_lt_one (by simp; linarith)
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k) := Nat.pow_right_injective le_rfl
  rw [← hinj.hasSum_iff]
  · have : (LSeries.term (plantedFactor β₀) w ∘ fun k : ℕ => 2 ^ k) =
        fun k => ((2 : ℂ) ^ ((β₀ : ℂ) - w)) ^ k := funext (planted_term_pow β₀ w)
    rw [this]
    exact hasSum_geometric_of_norm_lt_one hr
  · intro n hn
    rcases eq_or_ne n 0 with rfl | h0
    · exact LSeries.term_zero _ _
    have h : ¬ n = 2 ^ Nat.log 2 n := fun h => hn ⟨_, h.symm⟩
    rw [LSeries.term_of_ne_zero h0, plantedFactor, ite_eq_right_of_eq_false _ _ (eq_false h), zero_div]

lemma LSeriesSummable_plantedFactor {β₀ : ℝ} {w : ℂ} (hw : β₀ < w.re) :
    LSeriesSummable (plantedFactor β₀) w :=
  (planted_hasSum hw).summable

/-- `Σ_n p_{β₀}(n) n^{-w} = 1/(1 - 2^{β₀ - w})` for `Re w > β₀`. -/
lemma LSeries_plantedFactor {β₀ : ℝ} {w : ℂ} (hw : β₀ < w.re) :
    LSeries (plantedFactor β₀) w * (1 - (2 : ℂ) ^ ((β₀ : ℂ) - w)) = 1 := by
  have hne := planted_one_sub_ne_zero (z := (β₀ : ℂ) - w) (by simp; linarith)
  rw [LSeries, (planted_hasSum hw).tsum_eq, inv_mul_cancel₀ hne]

variable {N : ℕ} [NeZero N]

/-- The planted series `D_{β₀}(w) = L(w, χ)(1 - 2^{β₀ - w})`. -/
def plantedD (χ : DirichletCharacter ℂ N) (β₀ : ℝ) (w : ℂ) : ℂ :=
  LFunction χ w * (1 - (2 : ℂ) ^ ((β₀ : ℂ) - w))

lemma differentiable_plantedD (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (β₀ : ℝ) :
    Differentiable ℂ (plantedD χ β₀) := by
  refine (differentiable_LFunction hχ).mul ((differentiable_const _).sub ?_)
  exact ((differentiable_const _).sub differentiable_id).const_cpow (Or.inl two_ne_zero)

omit [NeZero N] in
private lemma planted_summable_mu (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (↗χ * ↗μ) w :=
  LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw)

/-- The planted series as a `DirSeq`. -/
def planted (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (β₀ : ℝ) (hβ₀ : β₀ < 1) : DirSeq where
  a := LSeries.convolution (↗χ * ↗μ) (plantedFactor β₀)
  D := plantedD χ β₀
  summable := by
    intro σ hσ
    exact LSeriesSummable.convolution (planted_summable_mu χ (by simpa using hσ))
      (LSeriesSummable_plantedFactor (by simp; linarith))
  differentiable := differentiable_plantedD χ hχ β₀
  mul_eq_one := by
    intro w hw
    have hB : LSeriesSummable (plantedFactor β₀) w := LSeriesSummable_plantedFactor (by linarith)
    have h1 := LSeries.mul_mu_eq_one χ hw
    have h2 := LSeries_plantedFactor (β₀ := β₀) (w := w) (by linarith)
    rw [LSeries_convolution' (planted_summable_mu χ hw) hB, plantedD, LFunction_eq_LSeries χ hw]
    linear_combination (LSeries (plantedFactor β₀) w * (1 - (2 : ℂ) ^ ((β₀ : ℂ) - w))) * h1 + h2

/-- The planted zeros: `D_{β₀}(β₀ + 2πik/log 2) = 0`. -/
lemma plantedD_eq_zero (χ : DirichletCharacter ℂ N) (β₀ : ℝ) (k : ℤ) :
    plantedD χ β₀ (β₀ + 2 * π * I * k / Real.log 2) = 0 := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h2 : (2 : ℂ) ^ ((β₀ : ℂ) - (β₀ + 2 * π * I * k / Real.log 2)) = 1 := by
    rw [cpow_def_of_ne_zero two_ne_zero]
    have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    rw [hl]
    have : (Real.log 2 : ℂ) * ((β₀ : ℂ) - (β₀ + 2 * π * I * k / Real.log 2)) =
        -((k : ℂ) * (2 * π * I)) := by
      field_simp
      ring
    rw [this, Complex.exp_neg, exp_int_mul_two_pi_mul_I, inv_one]
  rw [plantedD, h2, sub_self, mul_zero]

lemma plantedD_beta (χ : DirichletCharacter ℂ N) (β₀ : ℝ) : plantedD χ β₀ β₀ = 0 := by
  rw [plantedD, sub_self, cpow_zero, sub_self, mul_zero]

lemma plantedD_one_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    plantedD χ β₀ 1 ≠ 0 :=
  mul_ne_zero (LFunction_apply_one_ne_zero hχ) (planted_one_sub_ne_zero (by simp; linarith))

/-- `L(·, χ)` itself as a `DirSeq`. -/
def ofChar (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : DirSeq where
  a := ↗χ * ↗μ
  D := LFunction χ
  summable := by
    intro σ hσ
    exact planted_summable_mu χ (by simpa using hσ)
  differentiable := differentiable_LFunction hχ
  mul_eq_one := by
    intro w hw
    rw [LFunction_eq_LSeries χ hw, mul_comm]
    exact LSeries.mul_mu_eq_one χ hw

lemma ofChar_Mt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : (ofChar χ hχ).Mt = Mt χ := by
  rfl

lemma ofChar_M (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : (ofChar χ hχ).M = M χ := by
  rfl

end RiemannLab
