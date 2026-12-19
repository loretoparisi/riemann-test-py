import RiemannLab.ZetaZFRExplicit

/-!
# An effective bound for `1/ζ` in the zero-free region

`‖1/ζ(w)‖ ≤ CZetaInv · log(|Im w| + 3)` for `|Im w| ≥ 1`,
`1 - (cZetaZFR / 4) / log(|Im w| + 3) ≤ Re w ≤ 3`, with explicit `CZetaInv` (the proof of
`ZFRProof.lean` with the explicit inputs). Also an explicit low-height zero-free strip for `ζ`.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

/-- The explicit constant in `‖1/ζ‖ ≪ log t`. -/
def CZetaInv : ℝ := 10 ^ 30

theorem norm_inv_riemannZeta_le_explicit : ∀ w : ℂ, 1 ≤ |w.im| →
    1 - (cZetaZFR / 4) / Real.log (|w.im| + 3) ≤ w.re → w.re ≤ 3 →
      riemannZeta w ≠ 0 ∧ ‖(riemannZeta w)⁻¹‖ ≤ CZetaInv * Real.log (|w.im| + 3) := by
  sorry

theorem riemannZeta_ne_zero_low_explicit : ∀ w : ℂ, 9 / 10 ≤ w.re → |w.im| ≤ 1 / 2 → w ≠ 1 →
    riemannZeta w ≠ 0 := by
  sorry

end RiemannLab
