import RiemannLab.TowerConverse
import RiemannLab.ConverseEndpoint

/-!
# Detection: a nontrivial zero bounds the tail rate of Majorana's tower

Let `c_m = towerCoeff χ α m` and `T_n = Σ_{m≥n} |c_m|²`. The S3.4 numerics measure the tail exponent
`T_n ≍ n^{-(2α - 1 - β)}` for a planted zero of real part `β`. Here is its formal counterpart, with no
hypothesis on the zeros (no GRH): a zero `ρ` forbids every tail rate faster than `n^{-(2α - 1 - Re ρ)}`.

**Proved here (no `sorry`).**

* `re_le_of_tower_tail`: if the tower at `α ∈ (3/4, 1]` is square-summable and
  `T_n ≤ C n^{2α'-2α}` for one `α' ∈ (3/4, α)`, then `Re ρ ≤ 2α' - 1` for every nontrivial zero.
  For every `α'' ∈ (α', α)`, `normFinite_of_tower_tail` gives `NormFinite χ α''`, and
  `not_normFinite_of_zero` rules out a zero with `Re ρ > 2α'' - 1`.
* `not_tower_tail_of_zero`: if `ρ` is a nontrivial zero, `α ∈ (3/4, 1]` and
  `2α - 1 - Re ρ < η < 2α - 3/2`, the tail bound `T_n ≤ C n^{-η}` fails for every `C`. If
  `Re ρ ≥ 2α - 1` the tower is not even square-summable (`tower_tendsto_atTop_of_zero`).

Both are unconditional. Neither proves or assumes GRH: at `η < 2α - 3/2` the excluded rate is slower
than the GRH rate of `tower_tail_grh`.
-/

open Set Finset Filter

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **A tail rate bounds the real parts of the zeros.** If the tower at `α ∈ (3/4, 1]` is
square-summable with `Σ_{m≥n} |c_m(α)|² ≤ C n^{2α'-2α}` for `n ≥ 1`, for one `α' ∈ (3/4, α)`, then
every nontrivial zero has `Re ρ ≤ 2α' - 1`. -/
theorem re_le_of_tower_tail (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : 3 / 4 < α') (hα'α : α' < α)
    (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α)) :
    ∀ ρ ∈ zeros χ, ρ.re ≤ 2 * α' - 1 := by
  intro ρ hρ
  by_contra h
  replace h := lt_of_not_ge h
  set u : ℝ := min α ((1 + ρ.re) / 2) with hu
  have hu1 : α' < u := lt_min hα'α (by linarith)
  set α'' : ℝ := (α' + u) / 2 with hα''
  have h1 : α' < α'' := by linarith
  have h2 : α'' < α := by linarith [min_le_left α ((1 + ρ.re) / 2)]
  have h3 : α'' < (1 + ρ.re) / 2 := by linarith [min_le_right α ((1 + ρ.re) / 2)]
  exact not_normFinite_of_zero χ hχ hρ h3 (normFinite_of_tower_tail χ hα hα' h1 h2 hsum htail)

/-- **Detection lemma.** A nontrivial zero `ρ` rules out the tail rate `n^{-η}` of the tower at
`α ∈ (3/4, 1]` for every `η` with `2α - 1 - Re ρ < η < 2α - 3/2`: no `C` has
`Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}` for all `n ≥ 1` (and if `Re ρ ≥ 2α - 1` the tower is not square-summable). -/
theorem not_tower_tail_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zeros χ)
    {α η : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hη : 2 * α - 1 - ρ.re < η) (hη' : η < 2 * α - 3 / 2) :
    ¬ (Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) := by
  rintro ⟨hsum, C, hC⟩
  rcases lt_or_ge ρ.re (2 * α - 1) with hre | hre
  · have hη0 : 0 < η := by linarith
    have key := re_le_of_tower_tail χ hχ hα (α' := α - η / 2) (by linarith) (by linarith) hsum
      ⟨C, fun n hn => by
        have he : 2 * (α - η / 2) - 2 * α = -η := by ring
        rw [he]; exact hC n hn⟩ ρ hρ
    linarith
  · have hdiv := tower_tendsto_atTop_of_zero χ hχ hρ (α := α) (by linarith [hα.1]) (by linarith)
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hdiv) ((∑' m, ‖towerCoeff χ α m‖ ^ 2) + 1) |>.exists
    have := hsum.sum_le_tsum (Finset.range n) (fun m _ => sq_nonneg _)
    linarith

end RiemannLab
