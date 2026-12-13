import RiemannLab.ConverseRates
import RiemannLab.ZFRDecay

open Complex MeasureTheory Set Filter Topology DirichletCharacter

noncomputable section


namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `a √v ≤ (b/2) v + a²/(2b)` (AM-GM), and hence, for `0 ≤ u ≤ L`,
`-2a√u ≤ a²/(2b) - a√L + (b/2)(L - u)`. -/
lemma zfr_key_ineq {a b u L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (huL : u ≤ L) :
    -(2 * a) * Real.sqrt u ≤ a ^ 2 / (2 * b) - a * Real.sqrt L + b / 2 * (L - u) := by
  have hv : 0 ≤ L - u := by linarith
  have hsu := Real.sq_sqrt hu
  have hsv := Real.sq_sqrt hv
  have hsL := Real.sq_sqrt (hu.trans huL)
  have h1 := Real.sqrt_nonneg u
  have h2 := Real.sqrt_nonneg (L - u)
  have h3 := Real.sqrt_nonneg L
  -- √L ≤ √u + √(L-u)
  have hsub : Real.sqrt L ≤ Real.sqrt u + Real.sqrt (L - u) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  -- a √(L-u) ≤ (b/2)(L-u) + a²/(2b)
  have hamgm : a * Real.sqrt (L - u) ≤ b / 2 * (L - u) + a ^ 2 / (2 * b) := by
    have : 0 ≤ b / 2 * (Real.sqrt (L - u) - a / b) ^ 2 := by positivity
    have e : b / 2 * (Real.sqrt (L - u) - a / b) ^ 2
        = b / 2 * (L - u) - a * Real.sqrt (L - u) + a ^ 2 / (2 * b) := by
      field_simp
      linear_combination b ^ 2 * hsv
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hsub ha.le, mul_nonneg ha.le h1]

/-- Pointwise: for `1 ≤ x ≤ X`,
`e^{-2a√log x} x^{b-1} ≤ e^{a²/(2b)} e^{-a√log X} X^{b/2} x^{b/2-1}`. -/
lemma zfr_pointwise {a b x X : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 1 ≤ x) (hxX : x ≤ X) :
    Real.exp (-(2 * a) * Real.sqrt (Real.log x)) * x ^ (b - 1) ≤
      Real.exp (a ^ 2 / (2 * b)) * Real.exp (-a * Real.sqrt (Real.log X)) * X ^ (b / 2) *
        x ^ (b / 2 - 1) := by
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hk := zfr_key_ineq ha hb (Real.log_nonneg hx) (Real.log_le_log hx0 hxX)
  rw [show b - 1 = b / 2 + (b / 2 - 1) by ring, Real.rpow_add hx0, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hX0, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  nlinarith [hk]

/-- **Truncated norm under a zero-free region.** For `α < 1` and `X ≥ 2`,
`N_α(X) ≤ C (1 + X^{2-2α} e^{-c'√log X})`. -/
theorem truncNormSq_le_of_zeroFreeRegion (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {c A : ℝ}
    (hZ : ZeroFreeRegion χ c A) {α : ℝ} (hα : α < 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
      truncNormSq χ α X ≤ C * (1 + X ^ (2 - 2 * α) * Real.exp (-c' * Real.sqrt (Real.log X))) := by
  obtain ⟨C₀, a, ha, hM⟩ := norm_M_le_of_zeroFreeRegion χ hχ hZ
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 - 2 * α := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; linarith
  have hexp : 1 - 2 * α = b - 1 := by rw [hb]; ring
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = Z 1 * 2 + ‖Cχ χ‖ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * Real.exp (a ^ 2 / (2 * b)) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨D / (b / 2), a, ha, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-a * Real.sqrt (Real.log X)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  -- `1 ≤ e^{a²/(2b)} E X^{b/2}`
  have hone : 1 ≤ Real.exp (a ^ 2 / (2 * b)) * E * X ^ (b / 2) := by
    have := zfr_pointwise (x := 1) ha hb0 le_rfl (by linarith : (1:ℝ) ≤ X)
    simpa [hE] using this
  -- pointwise bound on `(0, X]`
  have hpt : ∀ x ∈ Ioc 0 X, ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by
    intro x hx
    have hx0 := hx.1
    rw [hexp]
    have hsplit : x ^ (b - 1) = x ^ (b / 2) * x ^ (b / 2 - 1) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rcases le_or_gt x 2 with hx2 | hx2
    · -- small `x`
      have h1 : ‖M χ x‖ ≤ B0 := by
        have := mul_le_mul_of_nonneg_left hx2 (Z_nonneg 1)
        rw [hB0]; linarith [norm_M_le χ hx0]
      have h1' : ‖M χ x‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 : x ^ (b / 2) ≤ 2 ^ (b / 2) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
      have hxp : 0 ≤ x ^ (b / 2 - 1) := Real.rpow_nonneg hx0.le _
      have hxq : 0 ≤ x ^ (b / 2) := Real.rpow_nonneg hx0.le _
      have hmax : B0 ^ 2 * 2 ^ (b / 2) ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) := le_max_left _ _
      calc ‖M χ x‖ ^ 2 * x ^ (b - 1) ≤ B0 ^ 2 * 2 ^ (b / 2) * x ^ (b / 2 - 1) := by
            rw [hsplit, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hxp
            exact mul_le_mul h1' h2 hxq (sq_nonneg _)
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * 1 * x ^ (b / 2 - 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hmax hxp
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * (Real.exp (a ^ 2 / (2 * b)) * E * X ^ (b / 2))
              * x ^ (b / 2 - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hxp
            exact mul_le_mul_of_nonneg_left hone (le_trans (sq_nonneg _) (le_max_right _ _))
        _ = D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by rw [hD]; ring
    · -- large `x`
      have h1 := hM x hx2.le
      have h1' : ‖M χ x‖ ^ 2 ≤ C₀ ^ 2 * Real.exp (-(2 * a) * Real.sqrt (Real.log x)) := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, ← Real.exp_nat_mul] at this
        convert this using 3; push_cast; ring
      have hp := zfr_pointwise ha hb0 (by linarith : (1:ℝ) ≤ x) hx.2
      have hmax : C₀ ^ 2 ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) := le_max_right _ _
      have hxp : 0 ≤ x ^ (b - 1) := Real.rpow_nonneg hx0.le _
      have hrhs : 0 ≤ Real.exp (a ^ 2 / (2 * b)) * Real.exp (-a * Real.sqrt (Real.log X)) *
          X ^ (b / 2) * x ^ (b / 2 - 1) := by positivity
      calc ‖M χ x‖ ^ 2 * x ^ (b - 1)
          ≤ C₀ ^ 2 * Real.exp (-(2 * a) * Real.sqrt (Real.log x)) * x ^ (b - 1) :=
            mul_le_mul_of_nonneg_right h1' hxp
        _ = C₀ ^ 2 * (Real.exp (-(2 * a) * Real.sqrt (Real.log x)) * x ^ (b - 1)) := by ring
        _ ≤ C₀ ^ 2 * (Real.exp (a ^ 2 / (2 * b)) * Real.exp (-a * Real.sqrt (Real.log X)) *
              X ^ (b / 2) * x ^ (b / 2 - 1)) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * (Real.exp (a ^ 2 / (2 * b)) *
              Real.exp (-a * Real.sqrt (Real.log X)) * X ^ (b / 2) * x ^ (b / 2 - 1)) :=
            mul_le_mul_of_nonneg_right hmax hrhs
        _ = D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by rw [hD, hE]; ring
  -- integrate
  have hint : IntegrableOn (fun x : ℝ => x ^ (b / 2 - 1)) (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hval : ∫ x in Ioc 0 X, x ^ (b / 2 - 1) = X ^ (b / 2) / (b / 2) := by
    rw [← intervalIntegral.integral_of_le hX0.le, integral_rpow (Or.inl (by linarith))]
    rw [show b / 2 - 1 + 1 = b / 2 by ring, Real.zero_rpow (by positivity), sub_zero]
  have hmain : truncNormSq χ α X ≤ D * E * X ^ (b / 2) * (X ^ (b / 2) / (b / 2)) := by
    unfold truncNormSq
    rw [← hval, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_weight_Ioc χ hα X) (hint.const_mul _)
      measurableSet_Ioc hpt
  have hXb : X ^ (b / 2) * X ^ (b / 2) = X ^ (2 - 2 * α) := by
    rw [← Real.rpow_add hX0, hb]; ring_nf
  rw [← hE]
  calc truncNormSq χ α X ≤ D * E * X ^ (b / 2) * (X ^ (b / 2) / (b / 2)) := hmain
    _ = D / (b / 2) * (X ^ (2 - 2 * α) * E) := by rw [← hXb]; field_simp
    _ ≤ D / (b / 2) * (1 + X ^ (2 - 2 * α) * E) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RiemannLab
