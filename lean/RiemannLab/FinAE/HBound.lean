import RiemannLab.FinAE.Interface
import RiemannLab.GammaBounds

/-!
# `HBound`: the pointwise bound of `H` on the line `Re s = 1 − α`

For `s ≠ 0`, `H(s) = Γ(s+1) (φ(s) − φ(0)) / s = Γ(s) (1/L(1−2s) − 1/L(1))`, and on the line
`s = (1 − α) + iy` with `0 < 1 − α < 1/4` we bound `|Γ(s)| ≤ Γ(1−α) √2 e^{−π|y|/2}`
(`norm_Gamma_le_exp`), `Γ(1−α) ≤ 1/(1−α)` and `√2 ≤ 2`.
-/

open Complex DirichletCharacter

noncomputable section

namespace RiemannLab.FinAEI

variable {N : ℕ} [NeZero N]

/-- `Γ(x) ≤ 1/x` for `0 < x ≤ 1`, from `Γ(x) = Γ(x+1)/x` and `Γ ≤ 1` on `[1, 2]` (convexity). -/
lemma real_Gamma_le_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : Real.Gamma x ≤ x⁻¹ := by
  have hle : Real.Gamma (x + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (z := x + 1)
      (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩
    rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
    exact h
  rw [Real.Gamma_add_one hx0.ne'] at hle
  rw [le_inv_comm₀ (Real.Gamma_pos_of_pos hx0) hx0]
  rw [le_inv_comm₀ hx0 (Real.Gamma_pos_of_pos hx0)]
  rw [inv_eq_one_div, le_div_iff₀ hx0]
  linarith [mul_comm x (Real.Gamma x)]

theorem hBound (χ : DirichletCharacter ℂ N) : HBound χ := by
  intro α y hα1 hα2
  set s : ℂ := ((1 - α : ℝ) : ℂ) + (y : ℂ) * I with hs
  have hx0 : 0 < 1 - α := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
    linarith
  have hHs : H χ s = Gamma s * (phi χ s - phi χ 0) := by
    simp only [H]
    rw [dslope_of_ne _ hs0, slope_def_field, Complex.Gamma_add_one s hs0, sub_zero]
    field_simp
  have hphi_s : phi χ s = (LFunction χ (((2 * α - 1 : ℝ) : ℂ) - 2 * (y : ℂ) * I))⁻¹ := by
    simp only [phi]
    congr 2
    rw [hs]; push_cast; ring
  have hphi_0 : phi χ 0 = (LFunction χ 1)⁻¹ := by
    simp [phi]
  have hG : ‖Gamma s‖ ≤ Real.Gamma (1 - α) * Real.sqrt 2 * Real.exp (-(Real.pi * |y|) / 2) :=
    RiemannLab.norm_Gamma_le_exp y hx0 (by linarith)
  have hGam : Real.Gamma (1 - α) ≤ (1 - α)⁻¹ := real_Gamma_le_inv hx0 (by linarith)
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hexp : 0 < Real.exp (-(Real.pi * |y|) / 2) := Real.exp_pos _
  have hGpos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos hx0
  have hG2 : ‖Gamma s‖ ≤ 2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * |y|) / 2) := by
    calc ‖Gamma s‖ ≤ Real.Gamma (1 - α) * Real.sqrt 2 * Real.exp (-(Real.pi * |y|) / 2) := hG
      _ ≤ (1 - α)⁻¹ * 2 * Real.exp (-(Real.pi * |y|) / 2) := by
          gcongr
      _ = 2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * |y|) / 2) := by ring
  have hdiff : ‖phi χ s - phi χ 0‖ ≤
      ‖LFunction χ (((2 * α - 1 : ℝ) : ℂ) - 2 * (y : ℂ) * I)‖⁻¹ + ‖LFunction χ 1‖⁻¹ := by
    rw [hphi_s, hphi_0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_inv]
  rw [hHs, norm_mul]
  exact mul_le_mul hG2 hdiff (norm_nonneg _) (by positivity)

end RiemannLab.FinAEI
