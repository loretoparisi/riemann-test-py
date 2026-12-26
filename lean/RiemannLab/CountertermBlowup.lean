import RiemannLab.CountertermConverse

/-!
# The blow-up of the counterterm near an off-line zero (A4)

If `L(ρ, χ) = 0` with `Re ρ = 2α₀ − 1` and `α₀ < 1`, then `𝓒ᴱ(α) ≥ c / |α − α₀|` for `α` near `α₀`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem countertermE_blowup (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α₀ : ℝ} (hα1 : α₀ < 1)
    {ρ : ℂ} (hρ : LFunction χ ρ = 0) (hre : ρ.re = 2 * α₀ - 1) :
    ∃ c > 0, ∃ δ > 0, ∀ α : ℝ, 0 < |α - α₀| → |α - α₀| < δ →
      ENNReal.ofReal (c / |α - α₀|) ≤ countertermE χ α := by
  set y₀ : ℝ := -ρ.im / 2 with hy₀
  set s₀ : ℂ := ((1 - α₀ : ℝ) : ℂ) + y₀ * I with hs₀
  have hs₀re : 0 < s₀.re := by simp [hs₀]; linarith
  obtain ⟨K, hK, r, hr, hL⟩ := LFunction_local_of_zero χ hχ hρ
  obtain ⟨m, hm, r', hr', hG⟩ := Gamma_local_lower hs₀re
  set C : ℝ := ‖Cχ χ‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  set δ : ℝ := min (min (1 - α₀) (r / 4)) (min (r' / 2) (1 / (8 * K * (C + 1)))) with hδ
  have hδ0 : 0 < δ := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) ?_)
    positivity
  set B : ℝ := m ^ 2 / (64 * K ^ 2) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B / (2 * Real.pi), by positivity, δ, hδ0, fun α hα0 hαδ => ?_⟩
  set a : ℝ := |α - α₀| with ha
  have ha1 : a < 1 - α₀ := hαδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har : a < r / 4 := hαδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have har' : a < r' / 2 := hαδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haC : a < 1 / (8 * K * (C + 1)) :=
    hαδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hαlt : α < 1 := by
    have := le_abs_self (α - α₀)
    linarith
  -- pointwise bound
  have key : ∀ y ∈ Ioo y₀ (y₀ + a), B * (a⁻¹ * a⁻¹) ≤ ‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2 := by
    intro y hy
    set u : ℝ := y - y₀ with hu
    have hu0 : 0 < u := by simp only [hu]; linarith [hy.1]
    have hua : u < a := by simp only [hu]; linarith [hy.2]
    set s : ℂ := ((1 - α : ℝ) : ℂ) + y * I with hs
    set w : ℂ := 1 - 2 * s with hw
    have hwre : (w - ρ).re = 2 * (α - α₀) := by
      simp [hw, hs]; linarith
    have hwim : (w - ρ).im = -2 * u := by
      simp [hw, hs, hu, hy₀]; ring
    have hnw : ‖w - ρ‖ ≤ 4 * a := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hwre, hwim, abs_mul, abs_mul, abs_of_pos hu0]
      norm_num
      linarith
    have hwne : w ≠ ρ := fun h => by
      have h2 : (w - ρ).re = 0 := by rw [h, sub_self, zero_re]
      rw [hwre] at h2
      have : α - α₀ = 0 := by linarith
      rw [ha, this, abs_zero] at hα0
      exact lt_irrefl _ hα0
    have hwr : dist w ρ < r := by rw [dist_eq_norm]; linarith
    obtain ⟨hLne, hLle⟩ := hL w hwne hwr
    have hLle' : ‖LFunction χ w‖ ≤ 4 * K * a := by
      calc ‖LFunction χ w‖ ≤ K * ‖w - ρ‖ := hLle
        _ ≤ K * (4 * a) := by gcongr
        _ = 4 * K * a := by ring
    have hsre : (s - s₀).re = -(α - α₀) := by simp [hs, hs₀]
    have hsim : (s - s₀).im = u := by simp [hs, hs₀, hu]
    have hsr : dist s s₀ < r' := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [hsre, hsim, abs_neg, abs_of_pos hu0, ← ha]
      linarith
    have hGm := hG s hsr
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp [hs] at this
      linarith
    have hHe : H χ s = Gamma s * (phi χ s - Cχ χ) := H_eq χ hs0
    set A : ℝ := ‖LFunction χ w‖ with hA
    have hA0 : 0 < A := norm_pos_iff.mpr hLne
    have hphi : ‖phi χ s‖ = A⁻¹ := by rw [phi, norm_inv]
    have h8K : 0 < 8 * K * a := by positivity
    have hinvA : 2 * (8 * K * a)⁻¹ ≤ A⁻¹ := by
      have := inv_anti₀ hA0 hLle'
      calc 2 * (8 * K * a)⁻¹ = (4 * K * a)⁻¹ := by field_simp; ring
        _ ≤ A⁻¹ := this
    have hCle : C ≤ (8 * K * a)⁻¹ := by
      have h1 : a * (8 * K * (C + 1)) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at haC; linarith
      rw [← one_div, le_div_iff₀ h8K]
      nlinarith
    have hdiff : (8 * K * a)⁻¹ ≤ ‖phi χ s - Cχ χ‖ := by
      have := norm_sub_norm_le (phi χ s) (Cχ χ)
      rw [hphi] at this
      linarith
    have hHlow : m * (8 * K * a)⁻¹ ≤ ‖H χ s‖ := by
      rw [hHe, norm_mul]
      exact mul_le_mul hGm hdiff (by positivity) (norm_nonneg _)
    have hsq : (m * (8 * K * a)⁻¹) ^ 2 ≤ ‖H χ s‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hHlow 2
    have hexp : (m * (8 * K * a)⁻¹) ^ 2 = B * (a⁻¹ * a⁻¹) := by
      rw [hB]; field_simp; ring
    rw [hexp] at hsq
    exact hsq
  -- integrate
  have hint : ENNReal.ofReal (B * (a⁻¹ * a⁻¹)) * ENNReal.ofReal a ≤
      ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 := by
    calc ENNReal.ofReal (B * (a⁻¹ * a⁻¹)) * ENNReal.ofReal a
        = ∫⁻ _ in Ioo y₀ (y₀ + a), ENNReal.ofReal (B * (a⁻¹ * a⁻¹)) := by
          rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
      _ ≤ ∫⁻ y in Ioo y₀ (y₀ + a), ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (key y hy)
      _ ≤ ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have ha0 : 0 < a := hα0
  have heq : ENNReal.ofReal (B / (2 * Real.pi) / a) =
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        (ENNReal.ofReal (B * (a⁻¹ * a⁻¹)) * ENNReal.ofReal a) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [heq, countertermE]
  gcongr

end RiemannLab
