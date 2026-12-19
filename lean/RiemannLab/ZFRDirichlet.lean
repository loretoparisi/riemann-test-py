import RiemannLab.LBounds
import RiemannLab.ZetaBasics

/-!
# Dirichlet-series inputs for the zero-free region

* `exists_vonMangoldt_sum_le`: `Σ Λ(n) n^{-σ} ≤ 1/(σ-1) + C` for `1 < σ ≤ 3`.
* `norm_logDeriv_LFunction_le`: `‖L'/L(s, ψ)‖ ≤ Σ Λ(n) n^{-Re s}` for `Re s > 1`.
* `logDeriv_341`: the 3-4-1 inequality for logarithmic derivatives.
* `norm_inv_LFunction_le_of_one_lt`: `‖1/L(s, ψ)‖ ≤ 1 + 1/(Re s - 1)` for `Re s > 1`.
* `exists_norm_LFunction_strip_le`: `‖L(s, ψ)‖ ≤ C (|Im s| + 3)` for `1/4 ≤ Re s ≤ 4`,
  `|Im s| ≥ 1/4` (any `ψ`, including the trivial character).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem exists_vonMangoldt_sum_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) + C := by
  sorry

theorem norm_logDeriv_LFunction_le (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  sorry

theorem logDeriv_341 (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ -(3 * (deriv (LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
            LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)) +
          4 * (deriv (LFunction χ) ((σ : ℂ) + t * I) / LFunction χ ((σ : ℂ) + t * I)) +
          deriv (LFunction (χ ^ 2)) ((σ : ℂ) + 2 * t * I) /
            LFunction (χ ^ 2) ((σ : ℂ) + 2 * t * I)).re := by
  sorry

theorem norm_inv_LFunction_le_of_one_lt (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LFunction ψ s ≠ 0 ∧ ‖(LFunction ψ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  sorry

theorem exists_norm_LFunction_strip_le (ψ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
      ‖LFunction ψ s‖ ≤ C * (|s.im| + 3) := by
  sorry

end RiemannLab
