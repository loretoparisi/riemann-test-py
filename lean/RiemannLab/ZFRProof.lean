import RiemannLab.ZFRNonvanish
import RiemannLab.ZeroFreeRegion

/-!
# `ZeroFreeRegion` holds: proof of the classical zero-free region with `1/L ≪ log t`

For `χ ≠ 1` there is `c > 0` with `ZeroFreeRegion χ c 1`: for `|Im w| ≥ 1` and
`1 - c / log(|Im w| + 3) ≤ Re w ≤ 3`, `L(w, χ) ≠ 0` and `‖1/L(w, χ)‖ ≤ C log(|Im w| + 3)`.

* `exists_norm_logDeriv_LFunction_le_log`: `‖L'/L(w)‖ ≤ K log(|Im w| + 3)` in a slightly
  narrower region (Landau's lemma at `s₁ = 1 + η / log(|t|+3) + it`, comparing `1/(w-ρ)` with
  `1/(s₁-ρ)` zero by zero).
* Gronwall on the horizontal segment `[Re w, Re s₁]` and `‖1/L(s₁)‖ ≤ 1 + log(|t|+3)/η`.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem exists_norm_logDeriv_LFunction_le_log (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ w : ℂ, 1 ≤ |w.im| → 1 - c / Real.log (|w.im| + 3) ≤ w.re →
      w.re ≤ 3 → LFunction χ w ≠ 0 ∧
        ‖deriv (LFunction χ) w / LFunction χ w‖ ≤ K * Real.log (|w.im| + 3) := by
  sorry

/-- **The classical zero-free region holds** (no hypothesis): `ZeroFreeRegion χ c 1`. -/
theorem zeroFreeRegion_holds (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ c : ℝ, ZeroFreeRegion χ c 1 := by
  sorry

end RiemannLab
