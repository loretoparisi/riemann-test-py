import RiemannLab.MixRate
import RiemannLab.MixDyadic

/-!
# T1c: the exact tail rate of a model term with `x^{-σ}` decay

`dyadicMix σ` (`MixDyadic.lean`) is an explicit Laplace mixture whose `f` satisfies
`c x^{-σ} ≤ |f(x)| ≤ C x^{-σ}` for `x ≥ 1` (`0 < σ < 1/2`): a sum of dyadic bumps
`2^{-jσ}(e^{-x 2^{-j}} - e^{-x 2^{1-j}})`. It is the model of the contribution `x^{-(1-ρ)/2}` of
one zero `ρ` of real part `β`, with `σ = (1 - β)/2`. `coeff_tail_two_sided` (`MixRate.lean`)
turns two-sided mean-square decay into a two-sided tail rate of the tower.

**Proved here (no `sorry`).**

* `dyadicMix_tower_tail`: for `α ∈ (3/4, 1]`, `1 - α < σ ≤ 3/8`, `σ < 3/4 - α/2`, the tower of
  `dyadicMix σ` is square-summable and `c n^{2-2α-2σ} ≤ Σ_{m≥n} |c_m(α)|² ≤ C n^{2-2α-2σ}`.
* `dyadicMix_tower_tail_of_zero_model`: with `σ = (1 - β)/2`, `β ∈ (1/2, 1)` and
  `α ∈ ((1+β)/2, 1]`: `Σ_{m≥n} |c_m(α)|² ≍ n^{1+β-2α}`, the exponent measured in S3.4 wave 3 and
  the one ruled out from above by `not_tower_tail_of_zero`.

Unconditional. This is a model statement: it says nothing about `f_χ` itself.
-/

open Set

namespace RiemannLab

theorem dyadicMix_tower_tail {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hσα : 1 - α < σ) (hσ38 : σ ≤ 3 / 8) (hσ' : σ < 3 / 4 - α / 2) :
    Summable (fun m => ‖(dyadicMix σ hσ).coeff α m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 - 2 * α - 2 * σ) ≤ ∑' m, ‖(dyadicMix σ hσ).coeff α (m + n)‖ ^ 2 ∧
          ∑' m, ‖(dyadicMix σ hσ).coeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
  (dyadicMix σ hσ).coeff_tail_two_sided hα hσα hσ38 hσ'
    (dyadicMix_mean_square_upper hσ (by linarith)) (dyadicMix_mean_square_lower hσ)

theorem dyadicMix_tower_tail_of_zero_model {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1) {α : ℝ}
    (hα : (1 + β) / 2 < α) (hα1 : α ≤ 1) :
    Summable (fun m => ‖(dyadicMix ((1 - β) / 2) (by linarith)).coeff α m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 + β - 2 * α) ≤
            ∑' m, ‖(dyadicMix ((1 - β) / 2) (by linarith)).coeff α (m + n)‖ ^ 2 ∧
          ∑' m, ‖(dyadicMix ((1 - β) / 2) (by linarith)).coeff α (m + n)‖ ^ 2 ≤
            C * (n : ℝ) ^ (1 + β - 2 * α) := by
  have he : 2 - 2 * α - 2 * ((1 - β) / 2) = 1 + β - 2 * α := by ring
  have h := dyadicMix_tower_tail (σ := (1 - β) / 2) (by linarith) (α := α)
    ⟨by linarith, hα1⟩ (by linarith) (by linarith) (by linarith)
  rw [he] at h
  exact h

end RiemannLab
