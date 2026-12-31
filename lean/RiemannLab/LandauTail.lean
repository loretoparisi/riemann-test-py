import RiemannLab.LandauZeroFree
import RiemannLab.TailExponent

/-!
# Landau criterion and the tower tail exponent

Closes target (2) of the Step 5 plan: a nonnegative Dirichlet series `c` with
`L(s, χ) · LSeries c s = G s`, `G` holomorphic and zero-free on `Re s > β`, and `L(x, χ) ≠ 0`
on the real segment `(β, 1)`, gives `Θ_χ ≤ β` (`Theta_le_of_nonneg_LSeries`), hence every
`e < 2α - 1 - β` is a tail rate of the Majorana tower at `α ∈ (3/4, 1]`
(`tailRate_of_nonneg_LSeries`).

**Honesty label.** Conditional criterion; it proves neither `PickHypF` nor GRH.
-/

open Set
open scoped ComplexOrder

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- A zero-free half-plane `Re w > β` with `β ≥ 1/2` bounds `Θ_χ`. -/
theorem Theta_le_of_zeroFreeRe (χ : DirichletCharacter ℂ N) {β : ℝ} (hβ : 1 / 2 ≤ β)
    (h : ZeroFreeRe χ β) : Theta χ ≤ β :=
  Theta_le_of_forall χ hβ fun ρ hρ => not_lt.1 fun hlt => h ρ hlt hρ.2.2

/-- **Landau criterion ⇒ `Θ_χ ≤ β`.** -/
theorem Theta_le_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β x₀ : ℝ}
    (hβ : 1 / 2 ≤ β)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → DirichletCharacter.LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → DirichletCharacter.LFunction χ x ≠ 0)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0) :
    Theta χ ≤ β :=
  Theta_le_of_zeroFreeRe χ hβ (zeroFreeRe_of_nonneg_LSeries χ hχ hc hx₀ hG hrel hreal hGne)

/-- **Landau criterion ⇒ tower tail rate.** Under the hypotheses of `Theta_le_of_nonneg_LSeries`,
every `e ∈ [0, 2α - 1 - β)` is a tail rate of the tower at `α ∈ (3/4, 1]`. -/
theorem tailRate_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β x₀ : ℝ}
    (hβ : 1 / 2 ≤ β)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → DirichletCharacter.LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → DirichletCharacter.LFunction χ x ≠ 0)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0)
    {α e : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (he0 : 0 ≤ e) (he : e < 2 * α - 1 - β) :
    TailRate χ α e := by
  have hΘ := Theta_le_of_nonneg_LSeries χ hχ hβ hc hx₀ hG hrel hreal hGne
  exact tailRate_of_lt_theta χ hχ hα he0 (by linarith)

end RiemannLab
