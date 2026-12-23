import RiemannLab.MixPointwise
import RiemannLab.MixLower

/-!
# The tower machinery for `M_ζ`, from the Laplace-mixture version

`mixZeta` (`LaplaceMix.lean`) writes `M_ζ(x) = Σ_n μ(n)/n (e^{-x/n²} - 1)` as a Laplace mixture,
so the generic results of `MixPointwise.lean` and `MixLower.lean` apply to Riemann's ζ with no new
analysis. Before, only the `χ ≠ 1` versions existed (`towerCoeff_pointwise`,
`tower_tail_le_integral_tail`, `integral_tail_le_tower_tail`, `fM_le_towerCoeff`).

**Proved here (no `sorry`).**

* `towerCoeffZeta_pointwise`: `|c_m^ζ(α)| ≤ (3 + 24 S_ζ) (m+1)^{-a/2} (|M_ζ(2m+2)| + (m+1)^{-1/2}(1 + log(m+1)))`.
* `towerZeta_tail_le_integral_tail`: unconditional transfer, tower tail ≤ `K₁ ∫_{2n}^∞ |M_ζ|² x^{1-2α} + K₂ n^{5/4-2α}`.
* `integral_tail_le_towerZeta_tail`: the reverse, given that the ζ tower is square-summable.
-/

open MeasureTheory Set Finset

namespace RiemannLab

theorem towerCoeffZeta_pointwise {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∀ m : ℕ, 1 ≤ m → ‖towerCoeffZeta α m‖ ≤ (3 + 24 * mixZeta.S) * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
      (‖Mzeta (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  intro m hm
  have h := mixZeta.coeff_pointwise hα hα1 m hm
  rwa [mixZeta_coeff, mixZeta_f] at h

theorem towerZeta_tail_le_integral_tail {α : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hint : IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ K₁ K₂ : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeffZeta α m‖ ^ 2 ≤
        K₁ * (∫ x in Ioi (2 * (n : ℝ)), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) +
          K₂ * (n : ℝ) ^ (5 / 4 - 2 * α) := by
  rw [← mixZeta_f] at hint ⊢
  rw [← mixZeta_coeff]
  exact ⟨_, _, mixZeta.coeff_tail_le_integral_tail hα hint⟩

theorem integral_tail_le_towerZeta_tail {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hsum : Summable (fun m => ‖towerCoeffZeta α m‖ ^ 2)) :
    ∃ K₃ : ℝ, ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) ∧
        (∫ x in Ioi (2 * (n : ℝ)), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) ≤
          K₃ * ∑' m, ‖towerCoeffZeta α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
  rw [← mixZeta_coeff] at hsum ⊢
  rw [← mixZeta_f]
  exact mixZeta.integral_tail_le_coeff_tail hα hα1 hsum

end RiemannLab
