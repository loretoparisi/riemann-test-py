import RiemannLab.ZFRProof
import RiemannLab.ZFRDecay
import RiemannLab.ZFRTrunc

/-!
# Unconditional de la Vallée Poussin decay

`zeroFreeRegion_holds` discharges the hypothesis `ZeroFreeRegion` of Step 2 U3, so the bounds on
`H`, `f_χ`, `M_χ` and the truncated norm hold for every `χ ≠ 1` (constants ineffective).
-/

open Complex DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem exists_H_bound_uncond (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ σ₀ c₁ K : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ →
      s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ (H χ) s ∧ ‖H χ s‖ ≤ K * Real.exp (-|s.im|) := by
  obtain ⟨c, hZ⟩ := zeroFreeRegion_holds χ hχ
  exact exists_H_bound_of_zeroFreeRegion χ hχ hZ

theorem norm_fM_le_uncond (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖fM χ x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hZ⟩ := zeroFreeRegion_holds χ hχ
  exact norm_fM_le_of_zeroFreeRegion χ hχ hZ

theorem norm_M_le_uncond (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖M χ x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hZ⟩ := zeroFreeRegion_holds χ hχ
  exact norm_M_le_of_zeroFreeRegion χ hχ hZ

theorem truncNormSq_le_uncond (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ} (hα : α < 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
      truncNormSq χ α X ≤ C * (1 + X ^ (2 - 2 * α) * Real.exp (-c' * Real.sqrt (Real.log X))) := by
  obtain ⟨c, hZ⟩ := zeroFreeRegion_holds χ hχ
  exact truncNormSq_le_of_zeroFreeRegion χ hχ hZ hα

end RiemannLab
