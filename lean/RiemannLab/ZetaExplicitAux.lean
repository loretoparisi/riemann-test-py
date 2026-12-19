import RiemannLab.ZetaInvExplicit
import RiemannLab.UncondExpansion

/-!
# More explicit inputs for `ζ`

* `norm_Gamma_upper_strip_explicit`: the bound of `exists_Gamma_upper_strip` with `A = 100`.
* `logDeriv_riemannZeta₁_ge_explicit`: `Re ζ₁'/ζ₁(σ) ≥ -2/3` on `[1, 3]`.
* `norm_riemannZeta₁_ge_box`: `‖ζ₁(w)‖ ≥ 1/10` on `9/10 ≤ Re w ≤ 3`, `|Im w| ≤ 1`
  (`ζ₁(w) = (w+1)/2 - w(w-1)E(w)`, `|E(w)| ≤ |w+1| / (8 (Re w + 1))`).
* `riemannZeta_ne_zero_strip_explicit`: no zeros with `|Im w| ≤ 1`, `Re w ≥ 1 - cZetaZFR/2`.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

theorem norm_Gamma_upper_strip_explicit : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 7 / 4 → 1 / 4 ≤ ‖z‖ →
    ‖Gamma z‖ ≤ 100 * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) := by
  sorry

theorem logDeriv_riemannZeta₁_ge_explicit : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 →
    -2 / 3 ≤ (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re := by
  sorry

theorem norm_riemannZeta₁_ge_box : ∀ w : ℂ, 9 / 10 ≤ w.re → w.re ≤ 3 → |w.im| ≤ 1 →
    1 / 10 ≤ ‖riemannZeta₁ w‖ := by
  sorry

theorem riemannZeta_ne_zero_strip_explicit : ∀ w : ℂ, |w.im| ≤ 1 → 1 - cZetaZFR / 2 ≤ w.re →
    w ≠ 1 → riemannZeta w ≠ 0 := by
  sorry

end RiemannLab
