import RiemannLab.SysPointwise

/-!
# Tail-to-integral transfer with an `n^{1+ε-2α}` error

Sharpens `TowerSys.coeff_tail_le_integral_tail` (`SysPointwise.lean`), whose error term is
`n^{5/4-2α}` (from `(1 + log y)² ≤ 81 y^{1/4}`), by using `one_add_log_sq_le_rpow`
(`(1 + log y)² ≤ (1 + 2/ε)² y^ε`) for any `0 < ε < 2α - 1`. Valid for `1/2 < α ≤ 1`.

**Proved here (no `sorry`).** `coeff_tail_le_integral_tail_eps`.
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- Local copy of `one_add_log_sq_le_rpow` (`TowerLower.lean`, not imported here). -/
private lemma sysUpperEps_one_add_log_sq_le_rpow {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 1 ≤ y) :
    (1 + Real.log y) ^ 2 ≤ (1 + 2 / ε) ^ 2 * y ^ ε := by
  have hy0 : 0 < y := by linarith
  have hl := Real.log_le_rpow_div hy0.le (by positivity : (0 : ℝ) < ε / 2)
  have hl0 := Real.log_nonneg hy
  have h1 : (1 : ℝ) ≤ y ^ (ε / 2) := Real.one_le_rpow hy (by positivity)
  have h2 : 1 + Real.log y ≤ (1 + 2 / ε) * y ^ (ε / 2) := by
    have e : y ^ (ε / 2) / (ε / 2) = 2 / ε * y ^ (ε / 2) := by field_simp
    rw [e] at hl
    nlinarith
  have h3 : y ^ ε = y ^ (ε / 2) * y ^ (ε / 2) := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [h3]
  have h4 : 0 ≤ 1 + Real.log y := by linarith
  calc (1 + Real.log y) ^ 2 ≤ ((1 + 2 / ε) * y ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ h4 h2 2
    _ = _ := by ring

/-- **Tower tail from the weighted integral tail, error `n^{1+ε-2α}`.** -/
theorem coeff_tail_le_integral_tail_eps (F : TowerSys) {α ε : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hε : 0 < ε) (hεα : ε < 2 * α - 1)
    (hint : IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤
        K₁ * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          K₂ * (n : ℝ) ^ (1 + ε - 2 * α) := by
  have hC := F.coeff_pointwise (α := α) hα hα1
  set C := 3 + 24 * F.S with hCdef
  have hC3 := F.sum_f_sq_le_integral_of (α := α) hα hα1 hint F.norm_f_sub_le
  rw [abs_of_nonneg F.S_nonneg] at hC3
  set C3 := 6 + F.S ^ 2 / (2 * α - 1) with hC3def
  set A := (1 + 2 / ε) ^ 2 with hAdef
  have hA0 : 0 ≤ A := sq_nonneg _
  set δ := 2 * α - 1 - ε with hδ
  have hδ0 : 0 < δ := by linarith
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  refine ⟨2 * C ^ 2 * |C3|, 2 * C ^ 2 * (|C3| + A * δ⁻¹), by positivity,
    by have := inv_nonneg.mpr hδ0.le; positivity, ?_⟩
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hterm : ∀ m ∈ Finset.Ico n M, ‖F.coeff α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 +
        81 * (A / 81 * ((m : ℝ) + 1) ^ (-1 - δ))) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ?_ (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · rw [sq, ← Real.rpow_add hx]; congr 1; ring
    · have hy2 : (((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2]
      have hL := sysUpperEps_one_add_log_sq_le_rpow hε hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-1 : ℝ) *
          (A * ((m : ℝ) + 1) ^ ε)) = 81 * (A / 81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
        rw [show ∀ P Q D : ℝ, P * (Q * (A * D)) = A * (P * Q * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        rw [show (81 : ℝ) * (A / 81 * ((m : ℝ) + 1) ^ (-1 - (2 * α - 1 - ε)))
          = A * ((m : ℝ) + 1) ^ (-1 - (2 * α - 1 - ε)) by ring]
        congr 2; ring
      rw [← e]
      gcongr
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hB := sum_Ico_rpow_le hδ0 hn M
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    linarith
  have hp1 : (n : ℝ) ^ (-(2 * α - 1)) ≤ (n : ℝ) ^ (1 + ε - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp2 : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (1 + ε - 2 * α) := by rw [hδ]; congr 1; ring
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤ |C3| * (n : ℝ) ^ (1 + ε - 2 * α) :=
    mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  rw [hp2] at hB
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          |C3| * (n : ℝ) ^ (1 + ε - 2 * α)) +
          81 * (A / 81 * (δ⁻¹ * (n : ℝ) ^ (1 + ε - 2 * α)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add le_rfl hint2)) ?_) hC2
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity))
          (by norm_num)
    _ = _ := by ring

end TowerSys

end RiemannLab
