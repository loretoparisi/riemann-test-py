import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Bounds for `Γ` on vertical lines

* `norm_Gamma_mul_le`: for `0 < σ₁ ≤ σ₂`, `|Γ(σ₁ + iT)| Γ(σ₂) ≤ |Γ(σ₂ + iT)| Γ(σ₁)`, i.e.
  `σ ↦ |Γ(σ + iT)| / Γ(σ)` is nondecreasing. Proof: termwise in Euler's product
  `Γ(s) = lim n^s n! / ∏_{j ≤ n} (s + j)`, since `x ↦ x / |x + iT|` is nondecreasing on `x > 0`.
* `norm_Gamma_half_sq`: `|Γ(1/2 + iT)|² = π / cosh(πT)` (reflection formula).
* `norm_Gamma_le_exp`: for `0 < σ ≤ 1/2`, `|Γ(σ + iT)| ≤ Γ(σ) √2 e^{-π|T|/2}`.
-/

open Complex Filter Topology Finset

noncomputable section

namespace RiemannLab

lemma mul_norm_le_aux {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * ‖(b : ℂ) + T * I‖ ≤ b * ‖(a : ℂ) + T * I‖ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : ‖(b : ℂ) + T * I‖ ^ 2 = b ^ 2 + T ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : ‖(a : ℂ) + T * I‖ ^ 2 = a ^ 2 + T ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, h1, h2]
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2) (sq_nonneg T)
  nlinarith

lemma norm_GammaSeq_eq (σ T : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq ((σ : ℂ) + T * I) n‖ =
      (n : ℝ) ^ σ * n ! / ∏ j ∈ range (n + 1), ‖((σ + j : ℝ) : ℂ) + T * I‖ := by
  rw [GammaSeq, norm_div, norm_mul, norm_prod, Complex.norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast]
  congr 2
  · simp
  · refine prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

lemma GammaSeq_ineq {σ₁ σ₂ : ℝ} (T : ℝ) (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) {n : ℕ} (hn : 0 < n) :
    ‖GammaSeq ((σ₁ : ℂ) + T * I) n‖ * ‖GammaSeq ((σ₂ : ℂ) + 0 * I) n‖ ≤
      ‖GammaSeq ((σ₂ : ℂ) + T * I) n‖ * ‖GammaSeq ((σ₁ : ℂ) + 0 * I) n‖ := by
  rw [norm_GammaSeq_eq _ _ hn, norm_GammaSeq_eq _ _ hn, norm_GammaSeq_eq _ _ hn,
    norm_GammaSeq_eq _ _ hn]
  have hpos : ∀ (σ t : ℝ), 0 < σ → 0 < ∏ j ∈ range (n + 1), ‖((σ + j : ℝ) : ℂ) + t * I‖ := by
    intro σ t hσ
    refine prod_pos fun j _ => norm_pos_iff.mpr fun h => ?_
    have := congrArg re h
    simp at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : 0 < σ₂ := lt_of_lt_of_le h1 h12
  set A1T := ∏ j ∈ range (n + 1), ‖((σ₁ + j : ℝ) : ℂ) + T * I‖
  set A2T := ∏ j ∈ range (n + 1), ‖((σ₂ + j : ℝ) : ℂ) + T * I‖
  set A1 := ∏ j ∈ range (n + 1), ‖((σ₁ + j : ℝ) : ℂ) + 0 * I‖
  set A2 := ∏ j ∈ range (n + 1), ‖((σ₂ + j : ℝ) : ℂ) + 0 * I‖
  have hA1T := hpos σ₁ T h1
  have hA2T := hpos σ₂ T h2
  have hA1 := hpos σ₁ 0 h1
  have hA2 := hpos σ₂ 0 h2
  have key : A2T * A1 ≤ A1T * A2 := by
    simp only [A1T, A2T, A1, A2, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have ha : ‖((σ₁ + j : ℝ) : ℂ) + 0 * I‖ = σ₁ + j := by
      rw [zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hb : ‖((σ₂ + j : ℝ) : ℂ) + 0 * I‖ = σ₂ + j := by
      rw [zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [ha, hb, mul_comm, mul_comm (‖((σ₁ + j : ℝ) : ℂ) + T * I‖)]
    exact mul_norm_le_aux (by linarith) (by linarith)
  set X := (n : ℝ) ^ σ₁ * n ! with hX
  set Y := (n : ℝ) ^ σ₂ * n ! with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm Y X]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **Monotonicity of `|Γ(σ + iT)| / Γ(σ)`.** -/
theorem norm_Gamma_mul_le {σ₁ σ₂ : ℝ} (T : ℝ) (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) :
    ‖Gamma ((σ₁ : ℂ) + T * I)‖ * Real.Gamma σ₂ ≤ ‖Gamma ((σ₂ : ℂ) + T * I)‖ * Real.Gamma σ₁ := by
  have h2 : 0 < σ₂ := lt_of_lt_of_le h1 h12
  have hlim : ∀ s : ℂ, Tendsto (fun n => ‖GammaSeq s n‖) atTop (𝓝 ‖Gamma s‖) := fun s =>
    (GammaSeq_tendsto_Gamma s).norm
  have hR : ∀ σ : ℝ, 0 < σ → ‖Gamma ((σ : ℂ) + 0 * I)‖ = Real.Gamma σ := by
    intro σ hσ
    rw [zero_mul, add_zero, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hσ).le]
  rw [← hR σ₂ h2, ← hR σ₁ h1]
  refine le_of_tendsto_of_tendsto ((hlim _).mul (hlim _)) ((hlim _).mul (hlim _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact GammaSeq_ineq T h1 h12 hn

/-- `|Γ(1/2 + iT)|² = π / cosh(πT)`. -/
theorem norm_Gamma_half_sq (T : ℝ) :
    ‖Gamma ((1 / 2 : ℂ) + T * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * T) := by
  set s : ℂ := 1 / 2 + T * I with hs
  have hconj : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext <;> simp [hs] <;> norm_num
  have hrefl := Gamma_mul_Gamma_one_sub s
  rw [hconj, Gamma_conj, mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq] at hrefl
  have hsin : Complex.sin (Real.pi * s) = Real.cosh (Real.pi * T) := by
    rw [hs, mul_add, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, add_comm,
      Complex.sin_add_pi_div_two, show (Real.pi : ℂ) * (T * I) = ((Real.pi * T : ℝ) : ℂ) * I by
        push_cast; ring, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin] at hrefl
  have h := congrArg Complex.re hrefl
  rw [Complex.ofReal_re, ← Complex.ofReal_div, Complex.ofReal_re] at h
  exact h

/-- **Exponential decay of `Γ` on vertical lines `0 < σ ≤ 1/2`.**
`|Γ(σ + iT)| ≤ Γ(σ) √2 e^{-π|T|/2}`. -/
theorem norm_Gamma_le_exp {σ : ℝ} (T : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1 / 2) :
    ‖Gamma ((σ : ℂ) + T * I)‖ ≤ Real.Gamma σ * Real.sqrt 2 * Real.exp (-(Real.pi * |T|) / 2) := by
  have hmono := norm_Gamma_mul_le T h0 h1
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  rw [hhalf, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at hmono
  have hsq := norm_Gamma_half_sq T
  have hcosh : Real.exp (Real.pi * |T|) / 2 ≤ Real.cosh (Real.pi * T) := by
    rw [Real.cosh_eq, ← Real.cosh_abs, Real.cosh_eq] at *
    rw [show |Real.pi * T| = Real.pi * |T| by rw [abs_mul, abs_of_pos Real.pi_pos]]
    have := Real.exp_pos (-(Real.pi * |T|))
    linarith
  have hpi := Real.pi_pos
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  -- `|Γ(1/2 + iT)| ≤ √(2π) e^{-π|T|/2}`
  have hG : ‖Gamma ((1 / 2 : ℂ) + T * I)‖ ≤
      Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-(Real.pi * |T|) / 2) := by
    have hrhs : (Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-(Real.pi * |T|) / 2)) ^ 2 =
        2 * Real.pi / Real.exp (Real.pi * |T|) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpi.le, ← Real.exp_nat_mul,
        Real.exp_neg]
      field_simp
      ring_nf
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [hsq, hrhs, div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _)]
    nlinarith
  calc ‖Gamma ((σ : ℂ) + T * I)‖
      = ‖Gamma ((σ : ℂ) + T * I)‖ * Real.sqrt Real.pi / Real.sqrt Real.pi := by
        field_simp
    _ ≤ ‖Gamma ((1 / 2 : ℂ) + T * I)‖ * Real.Gamma σ / Real.sqrt Real.pi := by
        gcongr
    _ ≤ Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-(Real.pi * |T|) / 2) * Real.Gamma σ /
          Real.sqrt Real.pi := by
        gcongr
        exact (Real.Gamma_pos_of_pos h0).le
    _ = Real.Gamma σ * Real.sqrt 2 * Real.exp (-(Real.pi * |T|) / 2) := by
        field_simp

end RiemannLab
