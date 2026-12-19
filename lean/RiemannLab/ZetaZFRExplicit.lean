import RiemannLab.ZetaExplicit

/-!
# An effective zero-free region for `ζ`

With the explicit inputs of `ZetaExplicit.lean`, the 3-4-1 argument of `ZFRNonvanish.lean` gives a
numeric constant `cZetaZFR`: every zero with `|Im ρ| ≥ 1/2` has
`Re ρ ≤ 1 - cZetaZFR / log(|Im ρ| + 3)`. Together with `riemannZeta₁_ne_zero_low` this covers the
whole half-plane `Re ρ ≥ 9/10` except `ρ = 1`. The constant is not optimized.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

/-- The explicit zero-free-region constant for `ζ`. -/
def cZetaZFR : ℝ := 1 / 10 ^ 10

theorem riemannZeta_zeroFree_explicit : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ |ρ.im| →
    ρ.re ≤ 1 - cZetaZFR / Real.log (|ρ.im| + 3) := by
  sorry

end RiemannLab
