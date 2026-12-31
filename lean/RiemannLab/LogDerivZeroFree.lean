import Mathlib

/-!
# Zero-freeness from a first-order linear ODE

If `E' + G E = 0` on a connected open set `Ω ⊆ ℂ`, with `E` and `G` holomorphic on `Ω` and
`E` nonzero at one point, then `E` has no zeros in `Ω`.

Proof: if `E ρ = 0`, take a ball `B ⊆ Ω` around `ρ` and a primitive `K` of `G` on `B`
(`DifferentiableOn.isExactOn_ball`). Then `E · exp K` has zero derivative on `B`, hence is
constant there and equal to its value `0` at `ρ`; so `E` vanishes near `ρ`. By the identity
principle `E ≡ 0` on `Ω`, a contradiction.

A corollary is stated for right half-planes `{s | β < s.re}`.
-/

open Complex Metric Set Filter Topology

namespace RiemannLab

/-- If `E' + G E = 0` on a connected open set with `G` holomorphic and `E` nonzero somewhere,
then `E` has no zeros there. -/
theorem ne_zero_of_deriv_add_mul_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {E G : ℂ → ℂ} (hE : DifferentiableOn ℂ E Ω) (hG : DifferentiableOn ℂ G Ω)
    (hrel : ∀ s ∈ Ω, deriv E s + G s * E s = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hEz₀ : E z₀ ≠ 0) :
    ∀ s ∈ Ω, E s ≠ 0 := by
  intro ρ hρ hEρ
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hΩ ρ hρ
  obtain ⟨K, hK⟩ := (hG.mono hB).isExactOn_ball
  have hEd : ∀ z ∈ ball ρ r, HasDerivAt E (deriv E z) z := fun z hz =>
    ((hE z (hB hz)).differentiableAt (hΩ.mem_nhds (hB hz))).hasDerivAt
  have hderiv : ∀ z ∈ ball ρ r,
      HasDerivAt (fun w => E w * Complex.exp (K w)) 0 z := by
    intro z hz
    have h1 := (hEd z hz).mul ((hK z hz).cexp)
    have h2 : deriv E z * Complex.exp (K z) + E z * (Complex.exp (K z) * G z) = 0 := by
      have := hrel z (hB hz)
      linear_combination Complex.exp (K z) * this
    rw [h2] at h1
    exact h1
  have hdiff : DifferentiableOn ℂ (fun w => E w * Complex.exp (K w)) (ball ρ r) :=
    fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball ρ r, E z * Complex.exp (K z) = E ρ * Complex.exp (K ρ) :=
    fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ρ r).isPreconnected hdiff
      (fun w hw => (hderiv w hw).deriv) hz (mem_ball_self hr)
  have hloc : E =ᶠ[𝓝 ρ] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have := hconst z hz
    rw [hEρ, zero_mul] at this
    simpa [Complex.exp_ne_zero] using this
  have hzero := (hE.analyticOnNhd hΩ).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hρ hloc
  exact hEz₀ (hzero hz₀)

/-- Half-plane version of `ne_zero_of_deriv_add_mul_eq_zero`. -/
theorem ne_zero_of_deriv_add_mul_eq_zero_halfPlane {β : ℝ} {E G : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E {s | β < s.re}) (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, β < s.re → deriv E s + G s * E s = 0) {z₀ : ℂ} (hz₀ : β < z₀.re)
    (hEz₀ : E z₀ ≠ 0) : ∀ s : ℂ, β < s.re → E s ≠ 0 :=
  fun s hs => ne_zero_of_deriv_add_mul_eq_zero (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_re_gt β).isPreconnected hE hG hrel (Ω := {s | β < s.re}) hz₀ hEz₀ s hs

end RiemannLab
