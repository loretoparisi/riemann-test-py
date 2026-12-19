import RiemannLab.ZeroCount

/-!
# Landau's lemma for the logarithmic derivative

If `f` is analytic on `closedBall z₀ R`, `f z₀ ≠ 0` and `‖f z‖ ≤ e^M ‖f z₀‖` on that disc, then on
`closedBall z₀ (R/4)` the logarithmic derivative `f'/f` equals the sum of `m_u / (z - u)` over the
zeros `u` of `f` in `closedBall z₀ (R/2)` (with multiplicities), up to an error `K M / R` with an
absolute constant `K`.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace RiemannLab

/-- **Landau's lemma.** -/
theorem landau_logDeriv : ∃ K : ℝ, 0 < K ∧ ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ∀ z ∈ closedBall z₀ (R / 4), f z ≠ 0 →
        ‖deriv f z / f z - ∑ u ∈ S, (m u : ℂ) / (z - u)‖ ≤ K * (M + 1) / R := by
  sorry

end RiemannLab
