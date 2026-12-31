import RiemannLab.Cert.M41
import RiemannLab.Chi4BoxZeroFree

/-!
# The certified zero-free box for `L(·, χ₋₄)` at height `153`

The statements of `Chi4BoxZeroFree.lean` at height `153`, from `Cert/M41.lean`
(`N(153) = 87`), via `LFunction_chi4_ne_zero_box_of_zeroSet`.

**Honest label.** Unconditional consequences of the certificates. Any counterterm Pick violation
for `χ₋₄` must come from a zero above height `153`. This does not prove `PickHypF` or GRH.
-/

open Complex Set DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- **Zero-free box.** `L(w, χ₋₄) ≠ 0` for `Re w > 1/2` and `|Im w| ≤ 153`. -/
theorem LFunction_chi4_ne_zero_box_153 :
    ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ 153 → LFunction chi4 w ≠ 0 := by
  obtain ⟨γ, -, -, hset, -⟩ := Cert.LFunction_chi4_zeros_im_le_153
  exact LFunction_chi4_ne_zero_box_of_zeroSet γ hset

/-- **Closed-box form.** For `1/2 < lo` and `2Y ≤ 153`, `L(w, χ₋₄) ≠ 0` on
`lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`. -/
theorem LFunction_chi4_ne_zero_closedBox_153 {lo hi Y : ℝ} (hlo : 1 / 2 < lo) (hY : 2 * Y ≤ 153) :
    ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| ≤ 2 * Y → LFunction chi4 w ≠ 0 :=
  fun w h1 _ h3 => LFunction_chi4_ne_zero_box_153 w (lt_of_lt_of_le hlo h1) (h3.trans hY)

/-- **Counterterm Pick detector for `χ₋₄` (candidate "B").** For `θ ∈ [1/2, 1)`, a negative
counterterm Pick value on nodes in `((1+θ)/2, 1)` forces a zero `ρ` of `L(·, χ₋₄)` with
`Re ρ > θ` and `|Im ρ| > 153`. This does not prove `PickHypF` or GRH. -/
theorem exists_zero_above_153_of_counterterm_pick_neg {θ : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) < 0) :
    ∃ ρ : ℂ, LFunction chi4 ρ = 0 ∧ θ < ρ.re ∧ 153 < |ρ.im| := by
  have h := not_zeroFree_of_counterterm_pick_neg chi4 chi4_ne_one (by linarith) hθ1 a ξ ha hneg
  unfold ZeroFreeRe at h
  push Not at h
  obtain ⟨ρ, hre, hz⟩ := h
  refine ⟨ρ, hz, hre, ?_⟩
  by_contra hle
  exact LFunction_chi4_ne_zero_box_153 ρ (by linarith) (not_lt.1 hle) hz

/-- The detector with the functional-equation reflection: `1 - conj ρ` is a zero too
(`Re (1 - conj ρ) = 1 - Re ρ < 1 - θ`, same imaginary part). -/
theorem exists_zero_above_153_of_counterterm_pick_neg_with_reflection {θ : ℝ}
    (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1) {n : ℕ} (a ξ : Fin n → ℝ)
    (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) < 0) :
    ∃ ρ : ℂ, LFunction chi4 ρ = 0 ∧ θ < ρ.re ∧ 153 < |ρ.im| ∧
      LFunction chi4 (1 - conj ρ) = 0 := by
  obtain ⟨ρ, hz, hre, him⟩ :=
    exists_zero_above_153_of_counterterm_pick_neg hθ0 hθ1 a ξ ha hneg
  have h1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (not_lt.1 h) hz
  exact ⟨ρ, hz, hre, him, Arg.LFunction_chi4_one_sub_conj_eq_zero (by linarith) h1 hz⟩

/-- Target (3) for `χ₋₄` on the window certified at height `153` (`2Y ≤ 153`): the truncated
Pick inequality of `countertermTrunc_pick_ge_chi4` for `Y ≤ 76.5`. Effective, finite-height
statement; it does not prove `PickHypF` or GRH. -/
theorem countertermTrunc_pick_ge_chi4_153 {Y : ℝ} (hY0 : 0 ≤ Y) (hY : 2 * Y ≤ 153)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) {lo hi : ℝ} (hlo2 : 1 / 2 < lo)
    (hlo : ∀ j, lo ≤ 2 * a j - 1) (hhi : ∀ j, 2 * a j - 1 ≤ hi)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| = 2 * Y → ‖(LFunction chi4 w)⁻¹‖ ≤ M)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀a : ∀ j, σ₀ ≤ 1 - a j) :
    -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 * (M + ‖Cχ chi4‖) ^ 2) * Real.exp (-(Real.pi * Y)) *
        ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
      ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) :=
  countertermTrunc_pick_ge chi4 chi4_ne_one hY0 a ξ ha hlo hhi
    (LFunction_chi4_ne_zero_closedBox_153 hlo2 hY) hM0 hM hσ₀ hσ₀a

end RiemannLab
