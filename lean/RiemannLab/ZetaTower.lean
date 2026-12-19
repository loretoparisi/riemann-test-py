import RiemannLab.ZetaEndpoint
import RiemannLab.ConverseTower

/-!
# The Majorana tower for `ζ`

The ζ analogue of `ConverseTower.lean` and of the tower part of `Endpoint.lean`.
`c_m^ζ(α) = ∫₀^∞ ψ_m(x) M_ζ(x) x^{1-2α} dx` (for `ζ` there is no `C_χ e^{-x}` term, since
`1/ζ(1) = 0`).

* `towerZeta_bounded_iff_normFiniteZeta`: for `0 < α < 1`, bounded partial sums ⇔ `NormFiniteZeta α`.
* `towerZeta_tendsto_atTop_of_not_normFiniteZeta`: otherwise the partial sums tend to `+∞`.
* `riemannHypothesis_iff_towerZeta_bounded`: RH ⇔ the tower is bounded for every `α ∈ (3/4, 1)`.
* `towerZeta_hasSum_countertermZeta_one`: Parseval at `α = 1`, unconditionally.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace RiemannLab

/-- The tower coefficient of `M_ζ`. -/
def towerCoeffZeta (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (levelFun α m x : ℂ) * Mzeta x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

theorem towerZeta_bounded_iff_normFiniteZeta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C) ↔ NormFiniteZeta α := by
  sorry

theorem towerZeta_tendsto_atTop_of_not_normFiniteZeta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ¬ NormFiniteZeta α) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2) atTop atTop := by
  sorry

/-- **RH ⇔ bounded Majorana tower for `ζ`.** -/
theorem riemannHypothesis_iff_towerZeta_bounded :
    RiemannHypothesis ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1,
      ∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C := by
  sorry

/-- **Parseval for the ζ tower at `α = 1`**, unconditionally: `Σ_m |c_m^ζ(1)|² = 𝓒_ζ(1)`. -/
theorem towerZeta_hasSum_countertermZeta_one :
    HasSum (fun m => ‖towerCoeffZeta 1 m‖ ^ 2) (countertermZeta 1) := by
  sorry

end RiemannLab
