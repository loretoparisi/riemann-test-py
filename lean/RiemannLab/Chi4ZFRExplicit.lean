import RiemannLab.ZFRExplicitDirichlet
import RiemannLab.Chi4BoxZeroFree

/-!
# An explicit zero-free region for `L(s, χ₋₄)` at every height

* `LFunction_chi4_zeroFree_explicit`: every zero with `|Im ρ| ≥ 1/2` has
  `Re ρ ≤ 1 - 1 / (40000 · log(|Im ρ| + 3))` (the modulus-uniform region of
  `ZFRExplicitDirichlet.lean` with `D_4 ≤ 5600`).
* `LFunction_chi4_ne_zero_of_explicit_region`: `L(s, χ₋₄) ≠ 0` whenever
  `Re s > 1 - 1 / (40000 · log(|Im s| + 3))`, at **every** height. For `|Im s| ≤ 91` this is the
  certified zero-free box `Re s > 1/2` (`LFunction_chi4_ne_zero_box_91`, Track 2 certificates);
  for `|Im s| > 91` it is the de la Vallée Poussin region above.

**Honesty label.** Classical in substance; the explicit constant is new in formalisation here
and is far from the best known. This does **not** give any zero-free half-plane `Re s > θ`,
`θ < 1`, so it is not progress toward `PickHypF`, `ZeroFreeRe` or GRH for `χ₋₄`.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- `D_N ≤ 400 (log(11 N + 1) + 10)` is, for `N = 4`, at most `5600`. -/
theorem dvpD_four_le : dvpD 4 ≤ 5600 := by
  unfold dvpD
  have he1 := Real.exp_one_gt_d9
  have h4 : Real.log (11 * ((4 : ℕ) : ℝ) + 1) ≤ 4 := by
    have h4e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_le_iff_le_exp (by norm_num), h4e]
    have : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1.le 4
    norm_num at this ⊢; linarith
  linarith

/-- **Effective zero-free region for `L(s, χ₋₄)` away from the real axis.** Every zero with
`|Im ρ| ≥ 1/2` has `Re ρ ≤ 1 - 1 / (40000 · log(|Im ρ| + 3))`. -/
theorem LFunction_chi4_zeroFree_explicit :
    ∀ ρ : ℂ, LFunction chi4 ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - 1 / 40000 / Real.log (|ρ.im| + 3) := by
  intro ρ hρ hγ
  have h := LFunction_zeroFree_explicit chi4 ρ hρ hγ
  have hℓ : 0 < Real.log (|ρ.im| + 3) :=
    Real.log_pos (by have := abs_nonneg ρ.im; linarith)
  have hD0 : 0 < dvpD 4 := by unfold dvpD; positivity
  have hc : 1 / 40000 ≤ 13 / (87 * dvpD 4) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [dvpD_four_le]
  have := div_le_div_of_nonneg_right hc hℓ.le
  linarith

/-- **Explicit zero-free region for `L(s, χ₋₄)`, all heights.** `L(s, χ₋₄) ≠ 0` whenever
`Re s > 1 - 1 / (40000 · log(|Im s| + 3))`. -/
theorem LFunction_chi4_ne_zero_of_explicit_region :
    ∀ s : ℂ, 1 - 1 / 40000 / Real.log (|s.im| + 3) < s.re → LFunction chi4 s ≠ 0 := by
  intro s hs h0
  have hℓ1 : 1 ≤ Real.log (|s.im| + 3) := by
    rw [Real.le_log_iff_exp_le (by have := abs_nonneg s.im; linarith)]
    have := Real.exp_one_lt_d9
    have := abs_nonneg s.im
    linarith
  have hc : 1 / 40000 / Real.log (|s.im| + 3) ≤ 1 / 40000 :=
    div_le_self (by norm_num) hℓ1
  by_cases ht : |s.im| ≤ 91
  · exact LFunction_chi4_ne_zero_box_91 s (by linarith) ht h0
  · have := LFunction_chi4_zeroFree_explicit s h0 (by linarith)
    linarith

end RiemannLab
