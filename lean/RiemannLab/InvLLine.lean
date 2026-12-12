import RiemannLab.LBounds

/-!
# A polynomial bound for `1/L(w, χ)` on the strip `1 ≤ Re w ≤ 3`

For a nontrivial Dirichlet character `χ` (not necessarily primitive) we show
`‖1/L(w, χ)‖ ≤ C (|Im w| + 2)^4` for `1 ≤ Re w ≤ 3`.

* `3/2 ≤ Re w`: Dirichlet series of `1/L` (`inv_LFunction_of_three_halves_le`).
* `|Im w| ≤ 1`: compactness and nonvanishing on `Re ≥ 1`.
* `|Im w| ≥ 1`, `1 ≤ Re w ≤ 2`: the classical 3-4-1 argument (`norm_LFunction_product_ge_one`)
  together with the bounds of `LBounds.lean`, then a mean value inequality on a short
  horizontal segment (`inv_LFunction_le_of_one_le_abs_im`).
-/

open Complex Set Filter Topology DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.Moebius

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- Polynomial bound for `1/L` on the strip `1 ≤ Re w ≤ 3`. -/
def InvLLineBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 3 →
    ‖(LFunction χ w)⁻¹‖ ≤ C * (|w.im| + 2) ^ K

/-- On `Re w ≥ 3/2`: `1 ≤ |L(w, χ)| · Z(1/4)`, with `Z(1/4) = Σ n^{-3/2}`. -/
lemma one_le_norm_LFunction_mul_Z_of_three_halves_le (χ : DirichletCharacter ℂ N) {w : ℂ}
    (hw : 3 / 2 ≤ w.re) : 1 ≤ ‖LFunction χ w‖ * Z (1 / 4) := by
  have hre : 1 < w.re := by linarith
  have h1 := LSeries.mul_mu_eq_one χ hre
  have hterm : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗μ) w n‖ ≤ (n : ℝ) ^ (-1 - 2 * (1 / 4 : ℝ)) := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn0 : (0:ℝ) < n := by linarith
      rw [show (-1 - 2 * (1 / 4 : ℝ)) = -(3 / 2) by norm_num, Real.rpow_neg hn0.le]
      calc ‖(↗χ * ↗μ) n‖ / (n : ℝ) ^ w.re ≤ 1 / (n : ℝ) ^ w.re :=
            div_le_div_of_nonneg_right (norm_mulMu_le χ n) (by positivity)
        _ ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hw)
        _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := one_div _
  have hsum : Summable fun n => ‖LSeries.term (↗χ * ↗μ) w n‖ :=
    (summable_Z (by norm_num : (0:ℝ) < 1 / 4)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hle : ‖LSeries (↗χ * ↗μ) w‖ ≤ Z (1 / 4) :=
    (norm_tsum_le_tsum_norm hsum).trans
      (hsum.tsum_le_tsum hterm (summable_Z (by norm_num : (0:ℝ) < 1 / 4)))
  rw [LFunction_eq_LSeries χ hre]
  calc (1:ℝ) = ‖LSeries ↗χ w * LSeries (↗χ * ↗μ) w‖ := by rw [h1, norm_one]
    _ = ‖LSeries ↗χ w‖ * ‖LSeries (↗χ * ↗μ) w‖ := norm_mul _ _
    _ ≤ ‖LSeries ↗χ w‖ * Z (1 / 4) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- On `Re w ≥ 3/2`: `‖1/L(w, χ)‖ ≤ Z(1/4)`. -/
lemma inv_LFunction_of_three_halves_le (χ : DirichletCharacter ℂ N) {w : ℂ}
    (hw : 3 / 2 ≤ w.re) : ‖(LFunction χ w)⁻¹‖ ≤ Z (1 / 4) := by
  have h := one_le_norm_LFunction_mul_Z_of_three_halves_le χ hw
  have hL : LFunction χ w ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_mul] at h; norm_num at h
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hL), mul_comm]
  exact h

lemma Z_one_quarter_nonneg : 0 ≤ Z (1 / 4) :=
  tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- 3-4-1 lower bound: `‖L(χ, 1+x+iy)‖^4 ≥ c x³ / (|y| + 2)` for `0 < x ≤ 1`, `|y| ≥ 1`. -/
lemma exists_lower_341 (χ : DirichletCharacter ℂ N) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x y : ℝ, 0 < x → x ≤ 1 → 1 ≤ |y| →
      c * x ^ 3 / (|y| + 2) ≤ ‖LFunction χ (1 + x + I * y)‖ ^ 4 := by
  obtain ⟨D1, hD1, h1⟩ := exists_norm_LFunctionTrivChar_real_le (N := N)
  obtain ⟨D2, hD2, h2⟩ := exists_norm_LFunction_sq_le χ
  refine ⟨min 1 (1 / (D1 ^ 3 * D2)), by positivity, min_le_left _ _, ?_⟩
  intro x y hx hx1 hy
  have hP := norm_LFunction_product_ge_one χ hx y
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hP
  have ha := h1 x hx hx1
  have hd := h2 x y hx hx1 hy
  have hT : 0 < |y| + 2 := by positivity
  have key : 1 ≤ (D1 / x) ^ 3 * ‖LFunction χ (1 + x + I * y)‖ ^ 4 * (D2 * (|y| + 2)) := by
    calc (1:ℝ) ≤ ‖LFunctionTrivChar N (1 + x)‖ ^ 3 * ‖LFunction χ (1 + x + I * y)‖ ^ 4 *
          ‖LFunction (χ ^ 2) (1 + x + 2 * I * y)‖ := hP
      _ ≤ _ := by gcongr
  have hb : x ^ 3 / (D1 ^ 3 * D2 * (|y| + 2)) ≤ ‖LFunction χ (1 + x + I * y)‖ ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have heq : (D1 / x) ^ 3 * ‖LFunction χ (1 + x + I * y)‖ ^ 4 * (D2 * (|y| + 2)) =
        ‖LFunction χ (1 + x + I * y)‖ ^ 4 * (D1 ^ 3 * D2 * (|y| + 2)) / x ^ 3 := by
      field_simp
    rw [heq, le_div_iff₀ (by positivity)] at key
    linarith
  calc min 1 (1 / (D1 ^ 3 * D2)) * x ^ 3 / (|y| + 2)
      ≤ 1 / (D1 ^ 3 * D2) * x ^ 3 / (|y| + 2) := by gcongr; exact min_le_right _ _
    _ = x ^ 3 / (D1 ^ 3 * D2 * (|y| + 2)) := by field_simp
    _ ≤ _ := hb

/-- For `|Im w| ≥ 1` and `1 ≤ Re w ≤ 2`: `‖1/L(w, χ)‖ ≤ A (|Im w| + 2)^4`. -/
lemma inv_LFunction_le_of_one_le_abs_im (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| →
      ‖(LFunction χ w)⁻¹‖ ≤ A * (|w.im| + 2) ^ 4 := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lower_341 χ
  obtain ⟨B, hB1, hB⟩ := exists_norm_deriv_LFunction_le χ hχ
  have hB0 : 0 < B := by linarith
  refine ⟨16 * B ^ 3 / c, by positivity, ?_⟩
  intro w hw1 hw2 hy
  set y := w.im with hy_def
  set T := |y| + 2 with hT_def
  have hT2 : 2 ≤ T := by have := abs_nonneg y; linarith
  have hT0 : 0 < T := by linarith
  set x0 := c / (16 * B ^ 4 * T ^ 5) with hx0_def
  have hx0 : 0 < x0 := by positivity
  have hx01 : x0 ≤ 1 := by
    rw [hx0_def, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
    have h2 : 1 ≤ T ^ 5 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ B ^ 4 * T ^ 5 := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  set f : ℝ → ℂ := fun t => LFunction χ ((t : ℂ) + (y : ℂ) * I) with hf_def
  have hfw : f w.re = LFunction χ w := by
    simp only [hf_def, hy_def]; rw [re_add_im]
  have hf1 : ∀ x : ℝ, f (1 + x) = LFunction χ (1 + x + I * y) := by
    intro x; simp only [hf_def]; congr 1; push_cast; ring
  -- lower bound `2 x0 B T` on `[1 + x0, 2]`
  have hpow : (2 * x0 * B * T) ^ 4 = c * x0 ^ 3 / T := by
    rw [hx0_def]; field_simp; ring
  have hbig : ∀ x : ℝ, x0 ≤ x → x ≤ 1 → 2 * x0 * B * T ≤ ‖f (1 + x)‖ := by
    intro x hx hx1
    rw [hf1]
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (norm_nonneg _)
    rw [hpow]
    calc c * x0 ^ 3 / T ≤ c * x ^ 3 / T := by gcongr
      _ ≤ _ := hc x y (by linarith) hx1 hy
  have hlow : x0 * B * T ≤ ‖f w.re‖ := by
    rcases le_or_gt w.re (1 + x0) with hσ | hσ
    · -- mean value inequality on `[w.re, 1 + x0]`
      have hderiv : ∀ t ∈ Icc w.re (1 + x0),
          HasDerivWithinAt f (deriv (LFunction χ) ((t : ℂ) + (y : ℂ) * I)) (Icc w.re (1 + x0)) t := by
        intro t _
        have h := ((differentiable_LFunction hχ) ((t : ℂ) + (y : ℂ) * I)).hasDerivAt
        exact ((h.comp_add_const (t : ℂ) ((y : ℂ) * I)).comp_ofReal).hasDerivWithinAt
      have hbound : ∀ t ∈ Ico w.re (1 + x0),
          ‖deriv (LFunction χ) ((t : ℂ) + (y : ℂ) * I)‖ ≤ B * T := by
        intro t ht
        have := hB ((t : ℂ) + (y : ℂ) * I) (by simp; linarith [ht.1])
          (by simp; linarith [ht.2])
        simpa using this
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (1 + x0)
        ⟨hσ, le_rfl⟩
      have hb := hbig x0 le_rfl hx01
      have h3 : B * T * (1 + x0 - w.re) ≤ B * T * x0 := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have htri : ‖f (1 + x0)‖ ≤ ‖f (1 + x0) - f w.re‖ + ‖f w.re‖ := norm_le_norm_sub_add _ _
      nlinarith
    · have hb := hbig (w.re - 1) (by linarith) (by linarith)
      rw [show 1 + (w.re - 1) = w.re by ring] at hb
      have : 0 ≤ x0 * B * T := by positivity
      linarith
  rw [hfw] at hlow
  have hpos : 0 < x0 * B * T := by positivity
  rw [norm_inv]
  calc ‖LFunction χ w‖⁻¹ ≤ (x0 * B * T)⁻¹ := inv_anti₀ hpos hlow
    _ = 16 * B ^ 3 / c * T ^ 4 := by rw [hx0_def]; field_simp

/-- Compactness: `1/L` is bounded on `[1, 3] × [-1, 1]`. -/
lemma inv_LFunction_bounded_box (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ M : ℝ, ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 3 → |w.im| ≤ 1 → ‖(LFunction χ w)⁻¹‖ ≤ M := by
  have hK : IsCompact (Icc (1:ℝ) 3 ×ℂ Icc (-1:ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w => (LFunction χ w)⁻¹) (Icc (1:ℝ) 3 ×ℂ Icc (-1:ℝ) 1) := by
    refine ((differentiable_LFunction hχ).continuous.continuousOn).inv₀ ?_
    intro w hw
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hw.1.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun w h1 h3 him => hM w ⟨⟨h1, h3⟩, ?_⟩⟩
  exact abs_le.mp him

theorem invLLineBound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : InvLLineBound χ := by
  obtain ⟨A, hA, hAb⟩ := inv_LFunction_le_of_one_le_abs_im χ hχ
  obtain ⟨M, hM⟩ := inv_LFunction_bounded_box χ hχ
  have hZ := Z_one_quarter_nonneg
  refine ⟨A + Z (1 / 4) + max M 0, 4, by positivity, by norm_num, ?_⟩
  intro w hw1 hw3
  have hT1 : 1 ≤ (|w.im| + 2) ^ 4 := one_le_pow₀ (by have := abs_nonneg w.im; linarith)
  have h4 : (|w.im| + 2) ^ (4:ℝ) = (|w.im| + 2) ^ (4:ℕ) := by
    exact_mod_cast Real.rpow_natCast (|w.im| + 2) 4
  rw [h4]
  have hC : 0 ≤ max M 0 := le_max_right _ _
  have hsplit : A + Z (1 / 4) + max M 0 ≥ 0 := by positivity
  rcases le_or_gt 1 |w.im| with hy | hy
  · rcases le_or_gt w.re 2 with h2 | h2
    · calc ‖(LFunction χ w)⁻¹‖ ≤ A * (|w.im| + 2) ^ 4 := hAb w hw1 h2 hy
        _ ≤ _ := by gcongr; linarith
    · calc ‖(LFunction χ w)⁻¹‖ ≤ Z (1 / 4) := inv_LFunction_of_three_halves_le χ (by linarith)
        _ ≤ (A + Z (1 / 4) + max M 0) * 1 := by linarith
        _ ≤ _ := by gcongr
  · calc ‖(LFunction χ w)⁻¹‖ ≤ max M 0 := (hM w hw1 hw3 hy.le).trans (le_max_left _ _)
      _ ≤ (A + Z (1 / 4) + max M 0) * 1 := by linarith
      _ ≤ _ := by gcongr

end RiemannLab
