import RiemannLab.Chi4BoxZeroFree153
import RiemannLab.Chi4PickTruncCertWindowGen

/-!
# Truncated Pick positivity for `χ₋₄` on the full node window, certified range `2Y ≤ 153`

**Honesty label (CLASSICAL batch).** Unconditional, effective, finite-height statement. It is
**not** `PickHypF`, **not** `ZeroFreeRe`, and **not** GRH.

Instantiation of `Chi4PickTruncCertWindowGen.lean` with the certified zero-free box of height
`153` (`LFunction_chi4_ne_zero_box_153`). It extends `Chi4PickTruncCertWindow.lean` (height `91`)
to the full node window `(3/4, 1)` at good heights near every `Y₀ ∈ [1/4, 76]`.
-/

open Complex Set DirichletCharacter

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- Enlarged window with the certified height `153`:
(`2Y ≤ 153` or `1 − 1/(40000 log(2Y + 3)) < lo`). Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_cert153_window {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 / 2 < lo →
      (2 * Y ≤ 153 ∨ 1 - 1 / 40000 / Real.log (2 * Y + 3) < lo) → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) :=
  countertermTrunc_pick_ge_chi4_gen_window LFunction_chi4_ne_zero_box_153 hY₀

/-- **Full window for `1/4 ≤ Y₀ ≤ 76`, no hypotheses** (certified height `153`).
Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_cert153_full_window {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀)
    (hY₀' : Y₀ ≤ 76) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) :=
  countertermTrunc_pick_ge_chi4_gen_full_window LFunction_chi4_ne_zero_box_153 hY₀
    (by linarith)

end RiemannLab
