import RiemannLab.LandauMellin

/-!
# The defect series of a one-sided partial-sum bound

Shared machinery for the pole variant of the one-sided Mellin form of Landau's theorem
(`LandauMellinPoles.lean`), extracted from the proof of `ne_zero_of_partialSum_le`
(`LandauMellin.lean`).

Let `a ≥ 0` with `S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for `n ≥ 1` (`0 < β < 1`, `C ≥ 0`). The defect
`T(n) = n + C n^β - S(n) ≥ 0` defines the nonnegative Dirichlet series `D = LSeries d`,
`d n = T(n)/n`, and (`defect_setup`):

* `abscissaOfAbsConv d ≤ 1`;
* on `Re s > 1`, `D(s) = ζ(s) + C ζ(s+1-β) - (LSeries a s / s + R s)`, with `R` holomorphic on
  `Re s > 0`;
* if `abscissaOfAbsConv d ≤ β`, then `LSeries a = 1/(s-1) + G` on `Re s > 1` with `G`
  holomorphic on `Re s > β`.
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

theorem defect_setup {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β) :
    ∃ d : ℕ → ℂ, 0 ≤ d ∧ LSeries.abscissaOfAbsConv d ≤ 1 ∧
      (∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s | 0 < s.re} ∧
        ∀ s : ℂ, 1 < s.re → LSeries d s =
          riemannZeta s + C * riemannZeta (s + 1 - β) - (LSeries a s / s + R s)) ∧
      (LSeries.abscissaOfAbsConv d ≤ β → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | β < s.re} ∧
        ∀ s : ℂ, 1 < s.re → LSeries a s = 1 / (s - 1) + G s) := by
  sorry

end RiemannLab
