import RiemannLab.ZetaExplicitAux

/-!
# An explicit bound for `H_ζ` in the thin region

`H_ζ(s) = -2 Γ(s+1)/ζ₁(1 - 2s)` is holomorphic and `‖H_ζ(s)‖ ≤ KHzeta e^{-|Im s|}` on
`0 ≤ Re s ≤ (cZetaZFR/16) / log(|Im s| + 3)`, with an explicit `KHzeta`.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

/-- Explicit constant for `H_ζ` in the thin region. -/
def KHzeta : ℝ := Real.exp (2000 / cZetaZFR)

theorem Hzeta_bound_explicit : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ (cZetaZFR / 16) / Real.log (|s.im| + 3) →
    DifferentiableAt ℂ Hzeta s ∧ ‖Hzeta s‖ ≤ KHzeta * Real.exp (-|s.im|) := by
  sorry

end RiemannLab
