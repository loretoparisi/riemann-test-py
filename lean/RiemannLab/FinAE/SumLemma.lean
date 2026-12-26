import RiemannLab.FinAE.Interface
namespace RiemannLab.FinAEI
open Filter

private lemma sl_int_of_nat (g : ℝ → ℝ) (h : Summable (fun n : ℕ => g (n : ℝ))) :
    Summable (fun n : ℤ => g |(n : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa [Nat.abs_cast] using h
  · simpa [Nat.abs_cast] using h

private lemma sl_part2 (B : ℝ) (hB : 0 ≤ B) :
    Summable (fun n : ℕ => B * Real.log ((n : ℝ) + 3) * (((n : ℝ) + 2) ^ 3)⁻¹) := by
  have hs : Summable (fun n : ℕ => B * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left B
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · have : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    positivity
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : Real.log ((n : ℝ) + 3) ≤ (n : ℝ) + 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n + 3 by linarith); linarith
    have hl0 : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith)
    push_cast
    have h2 : 0 < (n : ℝ) + 2 := by linarith
    calc B * Real.log ((n : ℝ) + 3) * (((n : ℝ) + 2) ^ 3)⁻¹
        ≤ B * ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ 3)⁻¹ := by gcongr
      _ = B * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp
      _ ≤ B * (1 / ((n : ℝ) + 1) ^ 2) := by gcongr; linarith

private lemma sl_part1 (A B c : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    Summable (fun n : ℕ => Real.exp (-(Real.pi * (n : ℝ)) / 4) *
      (((n : ℝ) + 3) ^ A * ((n : ℝ) + 2) ^ (3 * B * Real.log ((n : ℝ) + 3)) + c) ^ 2) := by
  set K : ℝ := 2 * A + 6 * B with hK
  set K' : ℝ := 2 * Real.log (1 + c) + 2 * A with hK'
  have hK0 : 0 ≤ K := by positivity
  have hg : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(1/2)))) :=
    Real.summable_exp_nat_mul_iff.mpr (by norm_num)
  have htend : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 3) ^ 2 / (1 * ((n : ℝ) + 3) + 0))
      atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hev1 := (tendsto_order.1 htend).2 (1 / (8 * (K + 1))) (by positivity)
  have hev2 : ∀ᶠ n : ℕ in atTop, K' + 3 / 8 ≤ (n : ℝ) / 8 := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [this.eventually_ge_atTop (8 * (K' + 3/8))] with n hn
    linarith
  refine Summable.of_norm_bounded_eventually_nat (hg.mul_left (Real.exp (3 / 8))) ?_
  filter_upwards [hev1, hev2] with n h1 h2
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set y : ℝ := (n : ℝ)
  set L : ℝ := Real.log (y + 3) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL2 : Real.log (y + 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have h3 : (0:ℝ) < y + 3 := by linarith
  have h2' : (0:ℝ) < y + 2 := by linarith
  -- bracket bound
  have hb1 : (y + 3) ^ A = Real.exp (L * A) := Real.rpow_def_of_pos h3 A
  have hb2 : (y + 2) ^ (3 * B * L) ≤ Real.exp (L * (3 * B * L)) := by
    rw [Real.rpow_def_of_pos h2']
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 3 * B * L := by positivity
    nlinarith
  have hE0 : 1 ≤ Real.exp (L * A + L * (3 * B * L)) := Real.one_le_exp (by positivity)
  have hbr : (y + 3) ^ A * (y + 2) ^ (3 * B * L) + c
      ≤ (1 + c) * Real.exp (L * A + L * (3 * B * L)) := by
    rw [hb1, Real.exp_add]
    have := mul_le_mul_of_nonneg_left hb2 (Real.exp_pos (L * A)).le
    nlinarith [Real.exp_pos (L * A), Real.exp_pos (L * (3 * B * L)),
      mul_nonneg hc (le_trans zero_le_one hE0), Real.exp_add (L * A) (L * (3 * B * L))]
  have hbr0 : 0 ≤ (y + 3) ^ A * (y + 2) ^ (3 * B * L) + c := by positivity
  have hsq : ((y + 3) ^ A * (y + 2) ^ (3 * B * L) + c) ^ 2
      ≤ Real.exp (2 * Real.log (1 + c) + 2 * (L * A + L * (3 * B * L))) := by
    calc _ ≤ ((1 + c) * Real.exp (L * A + L * (3 * B * L))) ^ 2 := by gcongr
      _ = _ := by
        have hc1 : (0:ℝ) < (1 + c) ^ 2 := by positivity
        generalize L * A + L * (3 * B * L) = E
        rw [show 2 * Real.log (1 + c) + 2 * E = Real.log ((1 + c) ^ 2) + (E + E) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_add, Real.exp_add, Real.exp_log hc1]
        ring
  -- exponent bound
  have hLL : L ≤ 1 + L ^ 2 := by nlinarith
  have hK1 : K * L ^ 2 ≤ (y + 3) / 8 := by
    have h1' : L ^ 2 / (1 * (y + 3) + 0) < 1 / (8 * (K + 1)) := h1
    rw [one_mul, add_zero, div_lt_div_iff₀ h3 (by positivity)] at h1'
    nlinarith [sq_nonneg L]
  have hexp : 2 * Real.log (1 + c) + 2 * (L * A + L * (3 * B * L)) ≤ y / 4 + 3 / 8 := by
    have : 2 * (L * A) ≤ 2 * A * (1 + L ^ 2) := by nlinarith
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (-(Real.pi * y) / 4) * ((y + 3) ^ A * (y + 2) ^ (3 * B * L) + c) ^ 2
      ≤ Real.exp (-(Real.pi * y) / 4) * Real.exp (y / 4 + 3 / 8) := by
        gcongr
        exact hsq.trans (Real.exp_le_exp.mpr hexp)
    _ = Real.exp (-(Real.pi * y) / 4 + (y / 4 + 3 / 8)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (3 / 8 + y * (-(1/2))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_gt_three]
    _ = Real.exp (3 / 8) * Real.exp (y * (-(1/2))) := Real.exp_add _ _

theorem sumLemma : SumLemma := by
  intro A B c hA hB hc
  exact ⟨sl_int_of_nat (fun x => Real.exp (-(Real.pi * x) / 4) *
      ((x + 3) ^ A * (x + 2) ^ (3 * B * Real.log (x + 3)) + c) ^ 2) (sl_part1 A B c hA hB hc),
    sl_int_of_nat (fun x => B * Real.log (x + 3) * ((x + 2) ^ 3)⁻¹) (sl_part2 B hB)⟩

end RiemannLab.FinAEI
