import RiemannLab.LandauMellinPoles
import RiemannLab.LandauMellinPrimes

/-!
# Non-split primes: a one-sided bound forces `ζ` and `L(·, χ)` to share their zeros

(docstring to be written)
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

variable {N : ℕ} [NeZero N]

/-- **Candidate B (non-split primes).** For a Dirichlet character `χ ≠ 1` with `1 - χ(n) ≥ 0`
(a real character): if `Σ_{k ≤ n} Λ(k) (1 - χ(k)) ≤ n + C n^β` for all `n ≥ 1`, then `(s-1)ζ(s)`
and `L(s, χ)` have the same order of vanishing at every `s` with `Re s > β`. -/
theorem analyticOrderAt_zeta_eq_LFunction_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re →
      analyticOrderAt (fun z => (z - 1) * riemannZeta z) s = analyticOrderAt (LFunction χ) s := by
  sorry

/-- Same zeros: on `Re s > β`, `ζ(s) = 0 ↔ L(s, χ) = 0`. -/
theorem riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → (riemannZeta s = 0 ↔ LFunction χ s = 0) := by
  sorry

/-- No Siegel zero: the one-sided non-split bound excludes real zeros of `L(·, χ)` in `(β, 1)`. -/
theorem LFunction_real_ne_zero_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ x : ℝ, β < x → LFunction χ x ≠ 0 := by
  sorry

open RiemannLab.EM (chi4 chi4_ne_one)

/-- `χ₋₄` instance: `ψ(n) - ψ(n, χ₋₄) ≤ n + C n^β` forces `ζ` and `L(·, χ₋₄)` to have the same
zeros on `Re s > β`. -/
theorem riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - chi4 k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → (riemannZeta s = 0 ↔ LFunction chi4 s = 0) := by
  sorry

end RiemannLab
