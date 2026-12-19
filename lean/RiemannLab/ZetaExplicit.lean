import RiemannLab.ZFRLandau
import RiemannLab.ZFRDirichlet
import RiemannLab.ZetaBasics

/-!
# Explicit inputs for an effective zero-free region of `ζ`

* `vonMangoldt_sum_le_explicit`: `Σ Λ(n) n^{-σ} ≤ 1/(σ-1) + 1` on `(1, 3]`, from
  `ζ₁(σ) = σ - σ(σ-1) R(σ)` with `R(σ) = ∫₁^∞ {x} x^{-σ-1} dx`.
* `norm_riemannZeta_strip_le_explicit`: `‖ζ(s)‖ ≤ 11 (|Im s| + 3)` on `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1/4`.
* `landau_logDeriv_48`: Landau's lemma with the constant `K = 48`.
* `riemannZeta₁_ne_zero_low`: `ζ₁(w) ≠ 0` for `Re w ≥ 9/10`, `|Im w| ≤ 1/2`.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace RiemannLab

theorem vonMangoldt_sum_le_explicit : ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) + 1 := by
  sorry

theorem norm_riemannZeta_strip_le_explicit : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ 11 * (|s.im| + 3) := by
  sorry

theorem landau_logDeriv_48 : ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ∀ z ∈ closedBall z₀ (R / 4), f z ≠ 0 →
        ‖deriv f z / f z - ∑ u ∈ S, (m u : ℂ) / (z - u)‖ ≤ 48 * (M + 1) / R := by
  sorry

theorem riemannZeta₁_ne_zero_low : ∀ w : ℂ, 9 / 10 ≤ w.re → |w.im| ≤ 1 / 2 →
    riemannZeta₁ w ≠ 0 := by
  sorry

end RiemannLab
