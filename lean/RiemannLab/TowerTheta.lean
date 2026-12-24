import RiemannLab.TowerTail
import RiemannLab.ConverseTheta

/-!
# Tower tail rate from `Θ_χ` (unconditional)

`tower_tail_grh_partial_explicit` uses GRH only through the weighted integrability of `f_χ` at `α'`
(`integrableOn_fM_of_GRH`). That integrability holds whenever `Θ_χ < 2α' - 1`, with no hypothesis on
the zeros: then `Σ_{m≥n} |c_m(α)|² ≤ towerConst χ α I' · n^{2α'-2α}` with
`I' = ∫_0^∞ |f_χ|² x^{1-2α'}`, for `3/4 < α' < α ≤ 1`.

**Proved here (no `sorry`).** `integrableOn_fM_of_theta`, `tower_tail_partial_of_integrable_explicit`,
`tower_tail_theta_explicit`, `tower_tail_theta`.
-/

open MeasureTheory Set Finset

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- Finite norm of `M_χ` gives finite norm of `f_χ` (copy of `integrableOn_fM_of_normFinite`). -/
private lemma towerTheta_fM_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1)
    (hfin : NormFinite χ α) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hsum : IntegrableOn (fun x : ℝ => 2 * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      + 2 * ‖Cχ χ‖ ^ 2 * (Real.exp (-x) * x ^ ((2 - 2 * α) - 1))) (Ioi 0) :=
    (hfin.const_mul 2).add (hexp.const_mul _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_fM χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show (0:ℝ) < x from hx)))
  refine hsum.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx
  have hpow' : x ^ ((2 - 2 * α) - 1) = x ^ (1 - 2 * α) := by congr 1; ring
  have hp0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
  have he : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-x)]
  have hsq : ‖fM χ x‖ ^ 2 ≤ 2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
    rw [fM_eq_M_sub]
    have h1 := norm_sub_le (M χ x) (Cχ χ * (Real.exp (-x) : ℂ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h0 := norm_nonneg (M χ x - Cχ χ * (Real.exp (-x) : ℂ))
    nlinarith [sq_nonneg (‖M χ x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (M χ x),
      norm_nonneg (Cχ χ), Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow']
  have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
  calc ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ (2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hp0
    _ ≤ (2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x)) * x ^ (1 - 2 * α) := by
        gcongr
    _ = _ := by ring

/-- `∫_0^∞ |f_χ|² x^{1-2α} < ∞` when `Θ_χ < 2α - 1` and `3/4 < α < 1`. -/
theorem integrableOn_fM_of_theta (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) (hΘ : Theta χ < 2 * α - 1) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) :=
  towerTheta_fM_of_normFinite χ hα.2 ((normFinite_iff χ hχ).1 ⟨hΘ, hα.2⟩)

/-- The explicit tail bound of `tower_tail_grh_partial_explicit` from the integrability alone. -/
theorem tower_tail_partial_of_integrable_explicit (χ : DirichletCharacter ℂ N) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α)
    (hf : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α')) (Ioi 0)) :
    ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
        towerConst χ α (∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α')) *
          (n : ℝ) ^ (2 * α' - 2 * α) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hα'0, hα'α⟩ := hα'
  have hC := towerCoeff_pointwise_of χ (α := α) (by linarith) hα1 (norm_Gt_succ_sub_le_explicit χ)
    (norm_Gt_sub_fM_le_explicit χ)
  set C := 3 / 2 * (2 + 4 * |2 * ∑' n, b n| + 2 * |3 * ∑' n, b n + ‖Cχ χ‖|) with hCdef
  have hf' := hf
  have hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    (tail_weight_shift (f := fM χ) hα'α.le le_rfl hf').1
  have hC3 := sum_fM_sq_le_integral_of χ (α := α) (by linarith) hα1 hint (norm_fM_sub_le_explicit χ)
  set C3 := 6 + |∑' n, b n + ‖Cχ χ‖| ^ 2 / (2 * α - 1) with hC3def
  set I' := ∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α') with hI'
  have hI'0 : 0 ≤ I' := setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => by positivity
  set δ := 2 * α - 5 / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  set p := 2 * α' - 2 * α with hp
  have hconst : towerConst χ α I' = 2 * C ^ 2 * (|C3| * I' + |C3| + 81 * δ⁻¹) := rfl
  rw [hconst]
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 ≤ (n : ℝ) ^ p := by positivity
  -- termwise bound
  have hterm : ∀ m ∈ Finset.Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 +
        81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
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
      have hL := one_add_log_sq_le hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-1 : ℝ) *
          (81 * ((m : ℝ) + 1) ^ (1 / 4 : ℝ))) = 81 * ((m : ℝ) + 1) ^ (-1 - δ) := by
        rw [show ∀ A B D : ℝ, A * (B * (81 * D)) = 81 * (A * B * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        congr 2; ring
      rw [← e]
      gcongr
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hB := sum_Ico_rpow_le hδ0 hn M
  -- the integral tail
  have hT := (tail_weight_shift (f := fM χ) (X := 2 * n) hα'α.le (by linarith) hf').2
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have h2n : (2 * (n : ℝ)) ^ p ≤ (n : ℝ) ^ p :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith)
  -- `sum_fM_sq_le_integral`, in the form `Σ ≤ |C₃| ∫_{2n}^∞ |f|² x^{1-2α} + |C₃| n^{-a}`.
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    have hc3 : 0 ≤ |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by positivity
    linarith
  have hint1 : |C3| * ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      |C3| * I' * (n : ℝ) ^ p := by
    calc _ ≤ |C3| * ((2 * (n : ℝ)) ^ p * I') := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ ≤ |C3| * ((n : ℝ) ^ p * I') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n hI'0) (abs_nonneg _)
      _ = _ := by ring
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤ |C3| * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (abs_nonneg _)
  have hint3 : δ⁻¹ * (n : ℝ) ^ (-δ) ≤ δ⁻¹ * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (inv_nonneg.mpr hδ0.le)
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * I' * (n : ℝ) ^ p + |C3| * (n : ℝ) ^ p) + 81 * (δ⁻¹ * (n : ℝ) ^ p)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add hint1 hint2)) ?_) hC2
        exact mul_le_mul_of_nonneg_left (hB.trans hint3) (by norm_num)
    _ = _ := by ring

/-- **Unconditional tail rate from `Θ_χ`, explicit constant.** For `3/4 < α' < α ≤ 1` with
`Θ_χ < 2α' - 1`, the tower is square-summable and
`Σ_{m≥n} |c_m(α)|² ≤ towerConst χ α I' · n^{2α'-2α}`. -/
theorem tower_tail_theta_explicit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) (hΘ : Theta χ < 2 * α' - 1) :
    Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
      ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤
        towerConst χ α (∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α')) *
          (n : ℝ) ^ (2 * α' - 2 * α) := by
  have hf := integrableOn_fM_of_theta χ hχ (α := α') ⟨hα'.1, by linarith [hα'.2, hα.2]⟩ hΘ
  have hC := tower_tail_partial_of_integrable_explicit χ hα hα' hf
  set C := towerConst χ α (∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α')) with hCdef
  refine ⟨summable_of_sum_range_le (c := ‖towerCoeff χ α 0‖ ^ 2 + C * (1 : ℝ) ^ (2 * α' - 2 * α))
    (fun _ => sq_nonneg _) fun K => ?_, fun n hn => ?_⟩
  · have hsub : range K ⊆ insert 0 (Ico 1 K) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    calc _ ≤ ∑ m ∈ insert 0 (Ico 1 K), ‖towerCoeff χ α m‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = _ := by
          rw [sum_insert (by simp)]
      _ ≤ _ := by
          have := hC 1 le_rfl K
          push_cast at this ⊢
          linarith
  · refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun K => ?_
    have h := hC n hn (n + K)
    rw [sum_Ico_eq_sum_range, show n + K - n = K by omega] at h
    simpa only [add_comm n] using h

theorem tower_tail_theta (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) (hΘ : Theta χ < 2 * α' - 1) :
    Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α) :=
  ⟨(tower_tail_theta_explicit χ hχ hα hα' hΘ).1, _, (tower_tail_theta_explicit χ hχ hα hα' hΘ).2⟩

end RiemannLab
