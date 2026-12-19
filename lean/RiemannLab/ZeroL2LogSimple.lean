import RiemannLab.ZeroL2LogSuff

/-!
# `ZeroL2Log` from simple zeros and a lower bound for `|L′(ρ)|`

* `zeroCoef_zero_of_mult_eq_one`: at a simple zero, `zeroCoef χ ρ 0 = Γ((1-ρ)/2) / (2 L′(ρ))`.
* `zeroL2Log_of_deriv_lower`: if every zero is simple and `e^{-θ|Im ρ|} ≤ A ‖L′(ρ)‖` with `θ < π/4`,
  then `ZeroL2Log χ K` for every `K`. Under GRH, `|Γ((1-ρ)/2)| ≤ Γ(1/4) √2 e^{-π|Im ρ|/4}`
  (`norm_Gamma_le_exp`), so `‖zeroCoef χ ρ 0‖ ≤ C e^{-(π/4 - θ)|Im ρ|}` and `zeroL2Log_of_coef_exp` applies.
-/

open Complex Set Filter DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- At a simple zero, `L′(ρ) = Lfac χ ρ ρ`. -/
private lemma deriv_LFunction_of_mult_eq_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (h1 : mult χ ρ = 1) : deriv (LFunction χ) ρ = Lfac χ ρ ρ := by
  obtain ⟨ha, -, hev⟩ := Lfac_spec χ hχ ρ
  rw [h1] at hev
  have hd : HasDerivAt (fun w => (w - ρ) ^ 1 * Lfac χ ρ w)
      (1 * Lfac χ ρ ρ + (ρ - ρ) ^ 1 * deriv (Lfac χ ρ) ρ) ρ := by
    have h2 : HasDerivAt (fun w : ℂ => (w - ρ) ^ 1) 1 ρ := by
      simpa using (hasDerivAt_id ρ).sub_const ρ
    exact h2.mul ha.differentiableAt.hasDerivAt
  have hev' : LFunction χ =ᶠ[nhds ρ] fun w => (w - ρ) ^ 1 * Lfac χ ρ w := hev
  rw [hev'.deriv_eq, hd.deriv]
  simp

/-- At a simple zero, `zeroCoef χ ρ 0 = Γ((1-ρ)/2) / (2 L′(ρ))`. -/
theorem zeroCoef_zero_of_mult_eq_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (h1 : mult χ ρ = 1) :
    zeroCoef χ ρ 0 = Gamma ((1 - ρ) / 2) / (2 * deriv (LFunction χ) ρ) := by
  rw [deriv_LFunction_of_mult_eq_one χ hχ h1]
  simp only [zeroCoef, psiZ, h1, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.sub_self, iteratedDeriv_zero, pow_one]
  rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
  have h0 := (Lfac_spec χ hχ ρ).2.1
  field_simp

/-- **Simple zeros and a lower bound for `|L′(ρ)|` give `ZeroL2Log`.** If every zero is simple and
`e^{-θ|Im ρ|} ≤ A ‖L′(ρ)‖` with `θ < π/4`, then `ZeroL2Log χ K` for every `K`. -/
theorem zeroL2Log_of_deriv_lower (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, mult χ ρ = 1) {A θ : ℝ} (hA : 0 < A) (hθ : θ < Real.pi / 4)
    (hL' : ∀ ρ ∈ zeros χ, Real.exp (-θ * |ρ.im|) ≤ A * ‖deriv (LFunction χ) ρ‖) (K : ℕ) :
    ZeroL2Log χ K := by
  have hθ' : 0 < Real.pi / 4 - θ := by linarith
  have hK1 : ZeroL2Log χ (K + 1) := by
    refine zeroL2Log_of_coef_exp χ hχ hGRH (K := K + 1)
      (fun ρ hρ => by rw [hsimple ρ hρ]; omega) (A := Real.Gamma (1 / 4) * Real.sqrt 2 * A / 2)
      hθ' ?_
    intro ρ j hj
    have hm := hsimple ρ ρ.2
    rw [hm] at hj
    obtain rfl : j = 0 := by omega
    rw [zeroCoef_zero_of_mult_eq_one χ hχ hm]
    set γ := (ρ : ℂ).im
    have hL := hL' ρ ρ.2
    have hE := Real.exp_pos (-θ * |γ|)
    have hD : 0 < ‖deriv (LFunction χ) ρ‖ := by
      by_contra h
      push Not at h
      nlinarith [norm_nonneg (deriv (LFunction χ) ρ)]
    have hp : (1 - (ρ : ℂ)) / 2 = ((1 / 4 : ℝ) : ℂ) + ((-γ / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext
      · rw [pole_re χ hGRH ρ]; simp
      · rw [pole_im]; simp [γ]
    have hG := norm_Gamma_le_exp (-γ / 2) (σ := 1 / 4) (by norm_num) (by norm_num)
    rw [← hp] at hG
    have habs : |-γ / 2| = |γ| / 2 := by rw [neg_div, abs_neg, abs_div, abs_two]
    rw [habs, show -(Real.pi * (|γ| / 2)) / 2 = -(Real.pi / 4) * |γ| by ring] at hG
    rw [norm_div, norm_mul, Complex.norm_two]
    have hexp : Real.exp (-(Real.pi / 4) * |γ|) =
        Real.exp (-(Real.pi / 4 - θ) * |γ|) * Real.exp (-θ * |γ|) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp] at hG
    have hC : 0 ≤ Real.Gamma (1 / 4) * Real.sqrt 2 :=
      mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (Real.sqrt_nonneg _)
    have hE' := Real.exp_pos (-(Real.pi / 4 - θ) * |γ|)
    rw [div_le_iff₀ (by positivity)]
    calc ‖Gamma ((1 - (ρ : ℂ)) / 2)‖
        ≤ Real.Gamma (1 / 4) * Real.sqrt 2 *
            (Real.exp (-(Real.pi / 4 - θ) * |γ|) * Real.exp (-θ * |γ|)) := hG
      _ ≤ Real.Gamma (1 / 4) * Real.sqrt 2 *
            (Real.exp (-(Real.pi / 4 - θ) * |γ|) * (A * ‖deriv (LFunction χ) ρ‖)) := by
          gcongr
      _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hK1
  · exact mul_nonneg (Finset.sum_nonneg fun j _ => by positivity)
      (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])) _)
  · refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j _ => by positivity)
    have h1 : 1 ≤ Real.log (|(ρ : ℂ).im| + 8) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg (ρ : ℂ).im]
    exact pow_le_pow_right₀ h1 (by omega)

end RiemannLab
