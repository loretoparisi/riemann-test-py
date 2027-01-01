import RiemannLab.ZeroCountJoint
import RiemannLab.DirichletPickTruncAllHeights

/-!
# Truncated Pick positivity at every height, explicit constant, every `χ ≠ 1` mod `N`

**Honesty label.** CLASSICAL batch; unconditional; finite-height; node window shrinks to α = 1;
not PickHypF, ZeroFreeRe or GRH.

This strictly strengthens `DirichletPickTruncAllHeights.lean` for **complex** characters. There,
the edge bound `‖1/L‖ ≤ M` on both edges `Im w = ±2Y` was explicit only for real `χ`
(`dirichlet_countertermTrunc_pick_ge_real_all_heights`), because `exists_good_height` gives a height
good for `χ` alone, while the lower edge of `χ` is the upper edge of `χ⁻¹`
(`L(w, χ) = conj L(conj w, χ⁻¹)`). Here the joint good-height lemma `joint_exists_good_height`
(`ZeroCountJoint.lean`) supplies one height good for `χ` and `χ⁻¹` at once, so the constant
`K = (1/π) Γ(σ₀)² (exp(joint_goodExp2 χ (2Y₀)) + |C_χ|)²` is explicit for every `χ ≠ 1`.

The low zero-free box `hlow` (`1 − δ ≤ Re w`, `|Im w| ≤ 1/2`) stays a hypothesis, as in the real
version; no claim about Siegel zeros is made. The ineffective-`δ` corollary uses
`dirichlet_exists_lowBox_all_heights` (compactness).
-/

open Complex Set DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `L(w, χ) = conj L(conj w, χ⁻¹)` for `χ ≠ 1`. -/
lemma joint_LFunction_eq_conj_inv (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (w : ℂ) :
    LFunction χ w = conj (LFunction χ⁻¹ (conj w)) := by
  have h := LFunction_inv_conj χ⁻¹ (inv_ne_one.mpr hχ) w
  rw [inv_inv] at h
  exact h

/-- **Edge bound at a joint good height, both edges, every `χ ≠ 1`.** -/
lemma joint_edge_bound_of_good_height (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {τ B : ℝ}
    (hτ : 0 ≤ τ)
    (hgood : ∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ B)
    (hgood' : ∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ⁻¹ (σ + τ * I))⁻¹‖ ≤ B) :
    ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 3 → |w.im| = τ → ‖(LFunction χ w)⁻¹‖ ≤ B := by
  intro w h1 h2 him
  rcases abs_eq hτ |>.1 him with h | h
  · have hw : w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    rw [hw]; exact hgood w.re ⟨h1, h2⟩
  · have hw : conj w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    rw [joint_LFunction_eq_conj_inv χ hχ w, ← map_inv₀, Complex.norm_conj, hw]
    exact hgood' w.re ⟨h1, h2⟩

/-- **Truncated Pick positivity at every height, every `χ ≠ 1` mod `N` (complex included),
explicit constant.** Assume a low zero-free box of width `δ` (`hlow`). For every `Y₀ ≥ 1/4` there
is `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for all node families `a_j ∈ (3/4, 1)` with
`lo ≤ 2a_j − 1`, where `1 − δ ≤ lo` and `1 − 13/(87 D_N)/log(2Y + 3) < lo`, and all
`0 < σ₀ ≤ 1 − a_j`,
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`,
`K = (1/π) Γ(σ₀)² (exp(joint_goodExp2 χ (2Y₀)) + |C_χ|)²`.
CLASSICAL batch; unconditional; finite-height; node window shrinks to α = 1; not PickHypF,
ZeroFreeRe or GRH. -/
theorem joint_dirichlet_countertermTrunc_pick_ge_all_heights (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {δ : ℝ}
    (hlow : ∀ w : ℂ, 1 - δ ≤ w.re → |w.im| ≤ 1 / 2 → LFunction χ w ≠ 0)
    {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 - δ ≤ lo →
      1 - 13 / (87 * dvpD N) / Real.log (2 * Y + 3) < lo → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (joint_goodExp2 χ (2 * Y₀)) + ‖Cχ χ‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  obtain ⟨τ, hτ, hgood⟩ := joint_exists_good_height χ hχ (2 * Y₀)
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  intro n a ξ ha lo hδlo hlo hlo' σ₀ hσ₀ hσ₀a
  have h2Y : 2 * (τ / 2) = τ := by ring
  rw [h2Y] at hlo
  have hquart : (1 / 4 : ℝ) < lo :=
    (dirichlet_explicit_threshold_gt_quarter_all_heights (N := N) hτ0).trans hlo
  have hbox := dirichlet_LFunction_ne_zero_box_all_heights χ hlow hδlo hlo
  have hedge := joint_edge_bound_of_good_height χ hχ hτ0
    (B := Real.exp (joint_goodExp2 χ (2 * Y₀))) (fun σ hσ => (hgood σ hσ).1.2)
    (fun σ hσ => (hgood σ hσ).2.2)
  refine countertermTrunc_pick_ge χ hχ (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 (by linarith))
    (Real.exp_pos _).le (fun w h1 h2 h3 => hedge w (by linarith) (by linarith)
      (by rw [h3, h2Y])) hσ₀ hσ₀a

/-- **Every `χ ≠ 1`, unconditional form.** As `joint_dirichlet_countertermTrunc_pick_ge_all_heights`
with the low box supplied by compactness: the width `δ_χ > 0` is **ineffective**; the constant `K`
is explicit. -/
theorem joint_dirichlet_countertermTrunc_pick_ge_all_heights' (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Y₀ : ℝ}, 1 / 4 ≤ Y₀ →
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 - δ ≤ lo →
      1 - 13 / (87 * dvpD N) / Real.log (2 * Y + 3) < lo → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (joint_goodExp2 χ (2 * Y₀)) + ‖Cχ χ‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  obtain ⟨δ, hδ, hlow⟩ := dirichlet_exists_lowBox_all_heights χ hχ
  exact ⟨δ, hδ, fun hY₀ => joint_dirichlet_countertermTrunc_pick_ge_all_heights χ hχ hlow hY₀⟩

end RiemannLab
