import RiemannLab.ZetaEndpoint
import RiemannLab.ZetaZFR

/-!
# de la Vallée Poussin decay of `M_ζ`

The ζ analogue of `ZeroFreeRegion.lean` (`exists_H_bound_of_zeroFreeRegion`), `ZFRDecay.lean` and
`ZFRTrunc.lean`, now unconditional: `|M_ζ(x)| ≤ C exp(-c' √(log x))` and the truncated weighted
norm grows at most like `X^{2-2α} exp(-c' √(log X))`.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-- The truncated weighted norm `∫₀^X |M_ζ|² x^{1-2α} dx`. -/
def truncNormSqZeta (α X : ℝ) : ℝ :=
  ∫ x in Ioc 0 X, ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)

theorem exists_Hzeta_bound_zfr :
    ∃ σ₀ c₁ K : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ →
      s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ Hzeta s ∧ ‖Hzeta s‖ ≤ K * Real.exp (-|s.im|) := by
  sorry

theorem norm_Mzeta_le_zfr :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖Mzeta x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  sorry

theorem truncNormSqZeta_le_zfr {α : ℝ} (hα : α < 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
      truncNormSqZeta α X ≤ C * (1 + X ^ (2 - 2 * α) * Real.exp (-c' * Real.sqrt (Real.log X))) := by
  sorry

end RiemannLab
