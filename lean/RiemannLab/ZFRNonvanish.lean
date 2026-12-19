import RiemannLab.ZFRLandau
import RiemannLab.ZFRDirichlet

/-!
# The de la Vallée Poussin zero-free region for `L(s, χ)`, `χ ≠ 1`

Away from the real axis (`|Im ρ| ≥ 1/2`, so Siegel zeros play no role), every zero satisfies
`Re ρ ≤ 1 - c / log(|Im ρ| + 3)`. Proof: the 3-4-1 inequality for logarithmic derivatives at
`σ = 1 + δ / log(|γ| + 3)`, with Landau's lemma bounding `-Re L'/L` at `σ + iγ` (keeping the term of
the zero `ρ`) and at `σ + 2iγ` (dropping all zero terms, which have nonnegative real part).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem exists_zeroFree_LFunction (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  sorry

end RiemannLab
