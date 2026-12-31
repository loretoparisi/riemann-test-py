import RiemannLab.LandauMellinDefect

/-!
# Landau's theorem with poles: a one-sided bound forces cancellation of zeros

(docstring to be written)
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- **Wronskian ⇒ equal orders.** If `E₁, E₂, G` are analytic at `s₀`, `E₁, E₂` have finite
order at `s₀`, and `E₁' E₂ - E₁ E₂' + G E₁ E₂ = 0` near `s₀`, then `E₁` and `E₂` have the same
order of vanishing at `s₀`. -/
theorem analyticOrderAt_eq_of_wronskian {E₁ E₂ G : ℂ → ℂ} {s₀ : ℂ}
    (h₁ : AnalyticAt ℂ E₁ s₀) (h₂ : AnalyticAt ℂ E₂ s₀) (hG : AnalyticAt ℂ G s₀)
    (h₁t : analyticOrderAt E₁ s₀ ≠ ⊤) (h₂t : analyticOrderAt E₂ s₀ ≠ ⊤)
    (hW : ∀ᶠ z in 𝓝 s₀, deriv E₁ z * E₂ z - E₁ z * deriv E₂ z + G z * E₁ z * E₂ z = 0) :
    analyticOrderAt E₁ s₀ = analyticOrderAt E₂ s₀ := by
  sorry

/-- **Sign lemma.** At a real zero `x₀` of finite order of `E`, the function `K - E'/E`
(with `K` continuous at `x₀`) has a pole with negative residue, so its real part cannot stay
`≥ 0` on the right of `x₀`. -/
theorem not_eventually_nonneg_sub_logDeriv {E K : ℂ → ℂ} {x₀ : ℝ}
    (hE : AnalyticAt ℂ E x₀) (hEt : analyticOrderAt E x₀ ≠ ⊤) (hE0 : E x₀ = 0)
    (hK : ContinuousAt K x₀) :
    ¬ ∀ᶠ x : ℝ in 𝓝[>] x₀, 0 ≤ (K x - deriv E x / E x).re := by
  sorry

/-- **Landau's theorem with poles, one-sided partial-sum form.** Let `a ≥ 0` with
`S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`), and suppose
`LSeries a = 1/(s-1) - E₁'/E₁ + E₂'/E₂` on `Re s > 1` (written without division), with `E₁, E₂`
holomorphic on `Re s > β`, `E₁` nonzero on the real ray `(β, ∞)` and `E₂ 2 ≠ 0`. Then `E₁` and
`E₂` have the same order of vanishing at every point of `Re s > β`. In particular `E₂` has no
real zeros in `(β, ∞)`: the zeros of `E₂` (which enter `LSeries a` with the "wrong" sign and give
poles of the defect series with positive residue) are not allowed on the real axis, and off the
axis they must cancel the zeros of `E₁` exactly. -/
theorem analyticOrderAt_eq_of_partialSum_le {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β)
    {E₁ E₂ : ℂ → ℂ} (hE₁ : DifferentiableOn ℂ E₁ {s | β < s.re})
    (hE₂ : DifferentiableOn ℂ E₂ {s | β < s.re})
    (hreal : ∀ x : ℝ, β < x → E₁ x ≠ 0) (hE₂2 : E₂ 2 ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E₁ s * E₂ s * LSeries a s =
      E₁ s * E₂ s / (s - 1) - deriv E₁ s * E₂ s + E₁ s * deriv E₂ s) :
    ∀ s : ℂ, β < s.re → analyticOrderAt E₁ s = analyticOrderAt E₂ s := by
  sorry

end RiemannLab
