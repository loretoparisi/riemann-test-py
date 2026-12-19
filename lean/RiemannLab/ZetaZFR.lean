import RiemannLab.ZetaBasics

/-!
# The classical zero-free region for `ζ`

The ζ case of `ZFRNonvanish.lean` / `ZFRProof.lean` (no Siegel zero for `ζ`): zeros with
`|Im ρ| ≥ 1/2` satisfy `Re ρ ≤ 1 - c/log(|Im ρ| + 3)`, and `1/ζ ≪ log t` in the region.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

theorem exists_zeroFree_riemannZeta :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  sorry

theorem zeroFreeRegion_zeta :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : ℂ, 1 ≤ |w.im| → 1 - c / Real.log (|w.im| + 3) ≤ w.re → w.re ≤ 3 →
      riemannZeta w ≠ 0 ∧ ‖(riemannZeta w)⁻¹‖ ≤ C * Real.log (|w.im| + 3) := by
  sorry

end RiemannLab
