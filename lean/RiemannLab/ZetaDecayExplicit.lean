import RiemannLab.ZetaHzetaExplicit
import RiemannLab.ZetaZFRDecay

/-!
# Effective de la Vallée Poussin decay of `M_ζ`

`‖M_ζ(x)‖ ≤ CMzeta · exp(-cMzeta √(log x))` for `x ≥ 2`, with explicit constants: the rectangle
shift of `ZetaZFRDecay.lean` from `Re s = 0` with `T = √(log x)`, fed by `Hzeta_bound_explicit`.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-- Explicit decay rate. -/
def cMzeta : ℝ := cZetaZFR / 100

/-- Explicit decay constant. -/
def CMzeta : ℝ := 100 * KHzeta

theorem norm_Mzeta_le_explicit : ∀ x : ℝ, 2 ≤ x →
    ‖Mzeta x‖ ≤ CMzeta * Real.exp (-cMzeta * Real.sqrt (Real.log x)) := by
  sorry

end RiemannLab
