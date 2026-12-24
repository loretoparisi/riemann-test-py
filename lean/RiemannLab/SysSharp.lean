import RiemannLab.SysUpperEps
import RiemannLab.SysRate

/-!
# Sharp tower bounds from `O(1/k)` bounds on the discrete twin

`coeff_pointwise` (`SysPointwise.lean`) uses the half-moment bounds
`‖G(k+1) - G(k)‖ ≤ 2S k^{-1/2}` and `‖G(k) - f(2k)‖ ≤ 4S k^{-1/2}`; its error term
`(m+1)^{-1/2}(1 + log(m+1))` limits the tail rate to `σ < 1/2`. When both differences are
`O(1/k)`, Abel summation (`Σ_{j ≤ m} 1/(j(m - j + 1)) ≤ 2(1 + log m)/(m + 1)`) gives the error
`(m+1)^{-1}(1 + log(m+1))`, the transfer error becomes `n^{ε-2α}`, and the tail rate
`n^{2-2α-2σ}` holds for `1 - α < σ < 1`.

**Proved here (no `sorry`).** `abel_alt_bound_one`, `TowerSys.coeff_pointwise_sharp`
(`SysSharpRate.lean`: the transfer and the rate).
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

/-- Partial fractions: `j⁻¹ · 1/(m - j + 1) = (m + 1)⁻¹ (1/j + 1/(m - j + 1))`. -/
private lemma sysSharp_inv_div_eq {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1)) =
      ((m : ℝ) + 1)⁻¹ * (1 / (j : ℝ) + 1 / ((m : ℝ) - j + 1)) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have ht : 0 < (m : ℝ) - j + 1 := by linarith
  rw [Real.rpow_neg_one]
  field_simp
  ring

/-- `Σ_{j=1}^m j^{-1}/(m-j+1) ≤ 2 (1 + log m) (m + 1)⁻¹`. -/
private lemma sysSharp_sum_inv_div_le (m : ℕ) :
    ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1)) ≤
      2 * (1 + Real.log m) * ((m : ℝ) + 1)⁻¹ := by
  calc ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1))
      = ∑ j ∈ Icc 1 m, ((m : ℝ) + 1)⁻¹ * (1 / (j : ℝ) + 1 / ((m : ℝ) - j + 1)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact sysSharp_inv_div_eq hj.1 hj.2
    _ = ((m : ℝ) + 1)⁻¹ * (2 * ∑ j ∈ Icc 1 m, 1 / (j : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_Icc_inv_reflect]; ring
    _ ≤ ((m : ℝ) + 1)⁻¹ * (2 * (1 + Real.log m)) := by
        gcongr
        exact sum_Icc_one_div_le_log m
    _ = 2 * (1 + Real.log m) * ((m : ℝ) + 1)⁻¹ := by ring

/-- Abel summation against an alternating, increasing weight `d k ≤ 1/(m - k + 1)` with
`O(1/k)` increments. -/
theorem abel_alt_bound_one {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℝ} {v : ℕ → ℂ} {B : ℝ}
    (hd0 : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ d k)
    (hdmono : ∀ k, 1 ≤ k → k < m → d k ≤ d (k + 1))
    (hdle : ∀ k, 1 ≤ k → k ≤ m → d k ≤ 1 / ((m : ℝ) - k + 1))
    (hv : ∀ k, 1 ≤ k → k ≤ m → ‖v k - v (k + 1)‖ ≤ B * (k : ℝ) ^ (-1 : ℝ))
    (hvm : v (m + 1) = 0) :
    ‖∑ k ∈ Icc 1 m, (d k : ℂ) * (-1) ^ k * v k‖ ≤
      4 * B * (1 + Real.log m) * ((m : ℝ) + 1) ^ (-1 : ℝ) := by
  have hB : 0 ≤ B := by
    have h := hv 1 le_rfl hm
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c : ℕ → ℂ := fun k => (d k : ℂ) * (-1) ^ k with hc_def
  have hS : ∑ k ∈ Icc 1 m, (d k : ℂ) * (-1) ^ k * v k =
      ∑ j ∈ Icc 1 m, (v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k := by
    have h := sum_mul_eq_abel c v m
    rw [hvm, zero_mul, add_zero] at h
    exact h
  have hT : ∀ j ∈ Finset.Icc 1 m, ‖(v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖ ≤
      B * ((j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hc : ∑ k ∈ Icc 1 j, c k = ((∑ k ∈ Icc 1 j, d k * (-1) ^ k : ℝ) : ℂ) := by
      simp [hc_def]
    rw [norm_mul, hc, Complex.norm_real, Real.norm_eq_abs]
    have habs := abs_alt_partial_sum_le d hj.1 (fun k h1 h2 => hd0 k h1 (by omega))
      (fun k h1 h2 => hdmono k h1 (by omega))
    have hdj := hdle j hj.1 hj.2
    calc ‖v j - v (j + 1)‖ * |∑ k ∈ Icc 1 j, d k * (-1) ^ k|
        ≤ (B * (j : ℝ) ^ (-1 : ℝ)) * d j :=
          mul_le_mul (hv j hj.1 hj.2) habs (abs_nonneg _) (by positivity)
      _ ≤ (B * (j : ℝ) ^ (-1 : ℝ)) * (1 / ((m : ℝ) - j + 1)) :=
          mul_le_mul_of_nonneg_left hdj (by positivity)
      _ = B * ((j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1))) := by ring
  have hL : 0 ≤ 1 + Real.log m := by have := Real.log_nonneg hm1; linarith
  have hinv : 0 ≤ ((m : ℝ) + 1)⁻¹ := by positivity
  rw [hS, Real.rpow_neg_one]
  calc ‖∑ j ∈ Icc 1 m, (v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖
      ≤ ∑ j ∈ Icc 1 m, ‖(v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Icc 1 m, B * ((j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1))) := sum_le_sum hT
    _ = B * ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 : ℝ) * (1 / ((m : ℝ) - j + 1)) := by rw [mul_sum]
    _ ≤ B * (2 * (1 + Real.log m) * ((m : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left (sysSharp_sum_inv_div_le m) hB
    _ ≤ 4 * B * (1 + Real.log m) * ((m : ℝ) + 1)⁻¹ := by
        have := mul_nonneg (mul_nonneg hB hL) hinv
        nlinarith

namespace TowerSys

/-- **Sharp pointwise bound** from `O(1/k)` bounds on `G`. -/
theorem coeff_pointwise_sharp (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {C1 C2 : ℝ} (hC1 : ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ C1 * (k : ℝ) ^ (-1 : ℝ))
    (hC2 : ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ C2 * (k : ℝ) ^ (-1 : ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ‖F.coeff α m‖ ≤ C * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
        (‖F.f (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  refine ⟨3 / 2 * (2 + 4 * |C1| + 2 * |C2|), by positivity, ?_⟩
  set B1 := |C1|
  set B2 := |C2|
  have hB1 : 0 ≤ B1 := abs_nonneg _
  have hB2 : 0 ≤ B2 := abs_nonneg _
  set K := 2 + 4 * B1 + 2 * B2 with hK
  intro m hm
  have ha : 0 < 2 * α - 1 := by linarith
  have ha1 : 2 * α - 1 ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a := 2 * α - 1 with ha_def
  set y := ((m : ℝ) + 1) ^ (-1 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := 1 + Real.log ((m : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1); linarith
  set Fv := ‖F.f (2 * m + 2)‖ with hFv
  have hF0 : 0 ≤ Fv := norm_nonneg _
  set v : ℕ → ℂ := fun k => F.G k - F.G (m + 1) with hv
  set r : ℝ := ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k with hr
  have hsplit : ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k + ((r : ℂ) + (-1) ^ m) * F.G (m + 1) := by
    have hrc : (r : ℂ) = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k := by
      rw [hr]; push_cast; rfl
    rw [hrc, add_mul, ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hv]; ring
  -- the Abel part
  have habel : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤
      4 * B1 * (1 + Real.log m) * y := by
    refine abel_alt_bound_one hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk) (fun k _ hk => dd_le_inv ha ha1 hk) (fun k hk _ => ?_)
      (by simp [hv])
    have e : v k - v (k + 1) = -(F.G (k + 1) - F.G k) := by simp only [hv]; ring
    rw [e, norm_neg]
    exact (hC1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have habel' : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤ 4 * B1 * L * y := by
    have h2 : Real.log m ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    calc _ ≤ _ := habel
      _ ≤ 4 * B1 * L * y := by gcongr; rw [hL]; linarith
  -- the boundary part
  have hrabs : |r| ≤ 1 := by
    have h := abs_alt_partial_sum_le (dd a m) hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk)
    have h' := dd_le_inv ha ha1 (le_refl m)
    simp only [sub_self, zero_add, div_one] at h'
    exact h.trans h'
  have hGt : ‖F.G (m + 1)‖ ≤ Fv + B2 * y := by
    have h := hC2 (m + 1) (by omega)
    push_cast at h
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * m + 2 by ring] at h
    have h' : ‖F.G (m + 1)‖ ≤ ‖F.f (2 * m + 2)‖ + ‖F.G (m + 1) - F.f (2 * m + 2)‖ := by
      have := norm_add_le (F.f (2 * m + 2)) (F.G (m + 1) - F.f (2 * m + 2))
      simpa using this
    have h'' : C2 * ((m : ℝ) + 1) ^ (-1 : ℝ) ≤ B2 * y :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith
  have hbd : ‖((r : ℂ) + (-1) ^ m) * F.G (m + 1)‖ ≤ 2 * (Fv + B2 * y) := by
    rw [norm_mul]
    have : ‖(r : ℂ) + (-1) ^ m‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow]
      linarith
    exact mul_le_mul this hGt (norm_nonneg _) (by norm_num)
  have hS : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1)‖
      ≤ K * (Fv + y * L) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e1 : B2 * y ≤ B2 * y * L := le_mul_of_one_le_right (by positivity) hL1
    have e2 : 0 ≤ B1 * L * y := by positivity
    rw [hK]
    nlinarith
  rw [TowerSys.coeff, F.coeff_eq_alt hα m, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two]
  have hN := abs_levelN_le hα hα1 hm
  have hz : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) := by positivity
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ (3 * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) / 2 * (K * (Fv + y * L)) :=
        mul_le_mul (div_le_div_of_nonneg_right hN (by norm_num)) hS (norm_nonneg _) (by positivity)
    _ = _ := by ring

end TowerSys

end RiemannLab
