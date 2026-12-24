import RiemannLab.DirSeqConverse
import RiemannLab.DirSeqTower
import RiemannLab.PlantedSeries

/-!
# T4b: detection of a planted zero by the tower tail rate

The formal counterpart of S3.4 Wave 3. For a `DirSeq` `A` (`DirSeq.lean`), a zero `ρ` of `D`
with `Re ρ > 1/2` rules out every tail rate `Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}` of the tower of `f_A`
with `η > max 0 (2α - 1 - Re ρ)` (`DirSeq.not_tower_tail_of_zero`): by
`normFinite_of_tower_tail` the norm of `M_A` would be finite at some `α'' < (1 + Re ρ)/2`, and
`not_normFinite_of_zero` forbids that. For the planted series `D_{β₀}(w) = L(w, χ)(1 - 2^{β₀-w})`
(`PlantedSeries.lean`), whose zero `β₀` is explicit, this holds unconditionally
(`planted_not_tower_tail`): no hypothesis on the zeros of `L(·, χ)`.

**Proved here (no `sorry`).** `DirSeq.re_le_of_tower_tail`, `DirSeq.not_tower_tail_of_zero`,
`planted_not_tower_tail`.
-/

open Set Finset Filter

noncomputable section

namespace RiemannLab

namespace DirSeq

variable (A : DirSeq)

/-- **A tail rate bounds the real parts of the zeros of `D`.** If the tower at `α ∈ (1/2, 1]` is
square-summable with `Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}`, `η > 0`, then every zero `ρ` of `D` with
`Re ρ > 2α - 1 - (2α - 1)/2` has `Re ρ ≤ 2α - 1 - η`. -/
theorem re_le_of_tower_tail {α η : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hη : 0 < η)
    (hsum : Summable (fun m => ‖A.towerCoeff α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η))
    {ρ : ℂ} (hρ : A.D ρ = 0) (hρα : α - 1 / 2 < ρ.re) : ρ.re ≤ 2 * α - 1 - η := by
  by_contra h
  replace h := lt_of_not_ge h
  have hδ0 : 0 < min η ((2 * α - 1) / 2) := lt_min hη (by linarith)
  have hδη : min η ((2 * α - 1) / 2) ≤ η := min_le_left _ _
  have hδα : min η ((2 * α - 1) / 2) ≤ (2 * α - 1) / 2 := min_le_right _ _
  have hL : α - min η ((2 * α - 1) / 2) / 2 < (1 + ρ.re) / 2 := by
    rcases min_cases η ((2 * α - 1) / 2) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; linarith
    · rw [he]; linarith
  have hL1 : α - min η ((2 * α - 1) / 2) / 2 < 1 := by linarith
  have hu : α - min η ((2 * α - 1) / 2) / 2 < min 1 ((1 + ρ.re) / 2) := lt_min hL1 hL
  have hm1 := min_le_left (1 : ℝ) ((1 + ρ.re) / 2)
  have hm2 := min_le_right (1 : ℝ) ((1 + ρ.re) / 2)
  have h1 : α - min η ((2 * α - 1) / 2) / 2 <
      (α - min η ((2 * α - 1) / 2) / 2 + min 1 ((1 + ρ.re) / 2)) / 2 := by linarith
  have h2 : (α - min η ((2 * α - 1) / 2) / 2 + min 1 ((1 + ρ.re) / 2)) / 2 < 1 := by linarith
  have h3 : (α - min η ((2 * α - 1) / 2) / 2 + min 1 ((1 + ρ.re) / 2)) / 2 < (1 + ρ.re) / 2 := by
    linarith
  exact A.not_normFinite_of_zero hρ h3 h2 (A.normFinite_of_tower_tail hα hα1 hη h1 h2 hsum htail)

/-- **Detection lemma for a `DirSeq`.** A zero `ρ` of `D` with `α - 1/2 < Re ρ` rules out the tail
rate `n^{-η}` of the tower at `α ∈ (1/2, 1]` for every `η > max 0 (2α - 1 - Re ρ)`. -/
theorem not_tower_tail_of_zero {ρ : ℂ} (hρ : A.D ρ = 0) {α η : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hρα : α - 1 / 2 < ρ.re) (hη0 : 0 < η) (hη : 2 * α - 1 - ρ.re < η) :
    ¬ (Summable (fun m => ‖A.towerCoeff α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) := by
  rintro ⟨hsum, htail⟩
  have := A.re_le_of_tower_tail hα hα1 hη0 hsum htail hρ hρα
  linarith

end DirSeq

variable {N : ℕ} [NeZero N]

/-- **T4b: the planted zero is detected, unconditionally.** For `χ ≠ 1`, `1/2 < β₀ < 1`,
`α ∈ (1/2, 1]` and `η > max 0 (2α - 1 - β₀)`, the tower of the planted series
`D_{β₀} = L(·, χ)(1 - 2^{β₀ - w})` has no tail rate `Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}`. -/
theorem planted_not_tower_tail (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β₀ : ℝ}
    (hβ₀ : 1 / 2 < β₀) (hβ₀1 : β₀ < 1) {α η : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hη : 2 * α - 1 - β₀ < η) :
    ¬ (Summable (fun m => ‖(planted χ hχ β₀ hβ₀1).towerCoeff α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖(planted χ hχ β₀ hβ₀1).towerCoeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) := by
  have hz : (planted χ hχ β₀ hβ₀1).D (β₀ : ℂ) = 0 := plantedD_beta χ β₀
  exact (planted χ hχ β₀ hβ₀1).not_tower_tail_of_zero hz hα hα1
    (by simp only [Complex.ofReal_re]; linarith) hη0 (by simp only [Complex.ofReal_re]; exact hη)

end RiemannLab
