import RiemannLab.Endpoint
import RiemannLab.ZetaRH

/-!
# The endpoint `α = 1` for `ζ`

The ζ analogue of `Endpoint.lean`. On `-1/2 ≤ Re s ≤ 0`, `Re(1 - 2s) ≥ 1`, where
`ζ₁(w) = (w - 1) ζ(w)` has no zeros, so `H_ζ(s) = -2 Γ(s+1)/ζ₁(1 - 2s)` is holomorphic; a
polynomial bound for `1/ζ₁` on `1 ≤ Re w ≤ 3` (3-4-1) gives `|H_ζ(s)| ≤ E (1 + Im² s)⁻¹`. Hence,
unconditionally, Mellin inversion of `M_ζ` on `Re s = 0` and
`∫₀^∞ |M_ζ(x)|² x^{-1} dx = 𝓒_ζ(1)`.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-- `𝓒_ζ(α) = (1/2π) ∫ |H_ζ((1-α) + iy)|² dy`. -/
def countertermZeta (α : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖Hzeta ((1 - α : ℝ) + y * I)‖ ^ 2

/-- Polynomial bound for `1/ζ₁` on the strip `1 ≤ Re w ≤ 3`. -/
theorem invZeta₁LineBound : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 3 →
    riemannZeta₁ w ≠ 0 ∧ ‖(riemannZeta₁ w)⁻¹‖ ≤ C * (|w.im| + 2) ^ K := by
  sorry

theorem differentiableOn_Hzeta_endpoint :
    DifferentiableOn ℂ Hzeta {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 0} := by
  sorry

theorem norm_Hzeta_le_endpoint :
    ∃ E : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → ‖Hzeta s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
  sorry

/-- **Mellin inversion of `M_ζ` on `Re s = 0`**, unconditionally. -/
theorem Mzeta_eq_mellinInv_zero {x : ℝ} (hx : 0 < x) :
    Mzeta x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + y * I)) •
      Hzeta (((0 : ℝ) : ℂ) + y * I) := by
  sorry

/-- **The endpoint norm of `M_ζ` is finite**, unconditionally. -/
theorem integrableOn_Mzeta_endpoint :
    IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (-1 : ℝ)) (Ioi 0) := by
  sorry

/-- **Plancherel at `α = 1` for `ζ`**: `∫₀^∞ |M_ζ(x)|² x^{-1} dx = 𝓒_ζ(1)`. -/
theorem normMzeta_eq_countertermZeta_one :
    ∫ x in Ioi (0 : ℝ), ‖Mzeta x‖ ^ 2 * x ^ (-1 : ℝ) = countertermZeta 1 := by
  sorry

end RiemannLab
