import RiemannLab.Chi4ZFRExplicit
import RiemannLab.ZeroCount

/-!
# Truncated Pick positivity for `χ₋₄` at every height

**Honesty label (CLASSICAL batch).** Unconditional, effective, finite-height statement. It combines
three results already proved in this repository:

* the explicit de la Vallée Poussin region for `L(s, χ₋₄)`
  (`LFunction_chi4_ne_zero_of_explicit_region`, `Chi4ZFRExplicit.lean`);
* the good-height lemma `exists_good_height` (`ZeroCount.lean`), which gives a height `τ` near any
  `τ₀` with `‖1/L(σ + iτ)‖ ≤ exp(goodExp χ τ₀)` for `1/4 ≤ σ ≤ 3`;
* the contour-shift Pick inequality `countertermTrunc_pick_ge` (`CountertermPickTrunc.lean`).

The certified windows `Chi4BoxZeroFree*.lean` stop at `2Y ≤ 153` and keep the edge bound `M` as a
hypothesis. Here both limits are removed: for **every** `Y₀ ≥ 1/4` there is a truncation height
`Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that, for nodes close enough to `1`
(`2a_j − 1 > 1 − 1/(40000 log(2Y + 3))`), the truncated Pick form is bounded below by
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k|` with a fully explicit
`K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`.

The admissible node window shrinks to `α = 1` as `Y → ∞` (the zero-free region shrinks to
`Re s = 1`), so this is **not** `PickHypF`, **not** `ZeroFreeRe`, and **not** GRH.
-/

open Complex Set DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- `L(s, χ₋₄) ≠ 0` on the closed box `lo ≤ Re w`, `|Im w| ≤ T`, whenever `lo` lies to the right
of the explicit zero-free region at height `T`. -/
theorem LFunction_chi4_ne_zero_box_of_explicit {T lo : ℝ}
    (hlo : 1 - 1 / 40000 / Real.log (T + 3) < lo) :
    ∀ w : ℂ, lo ≤ w.re → |w.im| ≤ T → LFunction chi4 w ≠ 0 := by
  intro w hw hwT
  apply LFunction_chi4_ne_zero_of_explicit_region
  have h3 : (1 : ℝ) < |w.im| + 3 := by have := abs_nonneg w.im; linarith
  have hlogpos : 0 < Real.log (|w.im| + 3) := Real.log_pos h3
  have hmono : Real.log (|w.im| + 3) ≤ Real.log (T + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have : 1 / 40000 / Real.log (T + 3) ≤ 1 / 40000 / Real.log (|w.im| + 3) :=
    div_le_div_of_nonneg_left (by norm_num) hlogpos hmono
  linarith

/-- The explicit zero-free threshold at any height is above `1/4`. -/
lemma explicit_threshold_gt_quarter {T : ℝ} (hT : 0 ≤ T) :
    (1 / 4 : ℝ) < 1 - 1 / 40000 / Real.log (T + 3) := by
  have hℓ1 : 1 ≤ Real.log (T + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have : 1 / 40000 / Real.log (T + 3) ≤ 1 / 40000 := div_le_self (by norm_num) hℓ1
  linarith

/-- **Edge bound at a good height, both edges.** If `τ ≥ 0` is a good height for `χ₋₄` with bound
`B` on `1/4 ≤ σ ≤ 3`, then `‖1/L(w, χ₋₄)‖ ≤ B` for every `w` with `1/4 ≤ Re w ≤ 3` and
`|Im w| = τ` (the lower edge by conjugate symmetry). -/
lemma chi4_edge_bound_of_good_height {τ B : ℝ} (hτ : 0 ≤ τ)
    (hgood : ∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction chi4 (σ + τ * I))⁻¹‖ ≤ B) :
    ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 3 → |w.im| = τ → ‖(LFunction chi4 w)⁻¹‖ ≤ B := by
  intro w h1 h2 him
  rcases abs_eq hτ |>.1 him with h | h
  · have hw : w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    rw [hw]; exact hgood w.re ⟨h1, h2⟩
  · have hw : conj w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    have hc : LFunction chi4 w = conj (LFunction chi4 (conj w)) := by
      rw [Arg.LFunction_chi4_conj, Complex.conj_conj]
    rw [hc, ← map_inv₀, Complex.norm_conj, hw]
    exact hgood w.re ⟨h1, h2⟩

/-- **Truncated Pick positivity for `χ₋₄` at every height (unconditional).** For every
`Y₀ ≥ 1/4` there is a truncation height `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that, for all finite node
families `a_j ∈ (3/4, 1)` with `lo ≤ 2a_j − 1`, where `1 − 1/(40000 log(2Y + 3)) < lo`, and all
`0 < σ₀ ≤ 1 − a_j`,
`−K e^{−πY} Σ_{j,k} |ξ_j ξ_k| |a_j − a_k| ≤ Σ_{j,k} ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`, with
`K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`.

No zero-free box and no edge bound are assumed: the box comes from the explicit zero-free region
and the edge bound from the good-height lemma. Classical inputs; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_all_heights {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ},
      1 - 1 / 40000 / Real.log (2 * Y + 3) < lo → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) := by
  obtain ⟨τ, hτ, hgood⟩ := exists_good_height chi4 chi4_ne_one (2 * Y₀)
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  intro n a ξ ha lo hlo hlo' σ₀ hσ₀ hσ₀a
  have h2Y : 2 * (τ / 2) = τ := by ring
  rw [h2Y] at hlo
  have hquart : (1 / 4 : ℝ) < lo := (explicit_threshold_gt_quarter hτ0).trans hlo
  have hbox := LFunction_chi4_ne_zero_box_of_explicit hlo
  have hedge := chi4_edge_bound_of_good_height hτ0 (B := Real.exp (goodExp chi4 (2 * Y₀)))
    (fun σ hσ => (hgood σ hσ).2)
  refine countertermTrunc_pick_ge chi4 chi4_ne_one (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 (by linarith))
    (Real.exp_pos _).le (fun w h1 h2 h3 => hedge w (by linarith) (by linarith)
      (by rw [h3, h2Y])) hσ₀ hσ₀a

end RiemannLab
