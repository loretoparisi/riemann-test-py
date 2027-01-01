import RiemannLab.ZFRExplicitDirichlet
import RiemannLab.ZeroCount
import RiemannLab.CountertermPickTrunc

/-!
# Truncated Pick positivity at every height for every `L(s, χ)`, `χ ≠ 1` mod `N`

**Honesty label.** CLASSICAL batch, unconditional, finite-height; the admissible node window
shrinks to α=1, so this is not PickHypF, not ZeroFreeRe, not GRH.

This generalises `Chi4PickTruncAllHeights.lean` (`countertermTrunc_pick_ge_chi4_all_heights`)
from `χ₋₄` to every nontrivial Dirichlet character mod `N`. Inputs, all already proved here:

* the modulus-uniform explicit de la Vallée Poussin region `LFunction_zeroFree_explicit`
  (`ZFRExplicitDirichlet.lean`): a zero with `|Im ρ| ≥ 1/2` has
  `Re ρ ≤ 1 − 13/(87 D_N) / log(|Im ρ| + 3)`, `D_N = 400 (log(11N + 1) + 10)`;
* the good-height lemma `exists_good_height` (`ZeroCount.lean`);
* the contour-shift Pick inequality `countertermTrunc_pick_ge` (`CountertermPickTrunc.lean`).

**What the hypotheses are, honestly.**

1. *Low heights.* `LFunction_zeroFree_explicit` says nothing for `|Im ρ| < 1/2`. There one needs a
   zero-free box `1 − δ ≤ Re w`, `|Im w| ≤ 1/2`. For real `χ` this is exactly where a possible
   Siegel (exceptional) zero lives, so no explicit uniform `δ` is available. We either take the
   low box as a hypothesis (`hlow`, effective statements) or obtain some `δ_χ > 0` from
   `L(1 + it, χ) ≠ 0` and compactness (`dirichlet_exists_lowBox_all_heights`, **ineffective**).
   The node window is then `2a_j − 1 ≥ lo` with `lo ≥ 1 − δ` and
   `lo > 1 − 13/(87 D_N)/log(2Y + 3)`.
2. *Edge bound.* `countertermTrunc_pick_ge` needs `‖1/L‖ ≤ M` on **both** edges `Im w = ±2Y`. By
   `L(conj s, χ⁻¹) = conj L(s, χ)`, the lower edge for `χ` is the upper edge for `χ⁻¹`.
   * For **real** `χ` (`χ⁻¹ = χ`) a single good height serves both edges, and the constant is
     explicit: `K = (1/π) Γ(σ₀)² (exp(goodExp χ (2Y₀)) + |C_χ|)²`
     (`dirichlet_countertermTrunc_pick_ge_real_all_heights`, and its ineffective-`δ` corollary
     `dirichlet_countertermTrunc_pick_ge_real_all_heights'`).
   * For **complex** `χ` the good-height lemma does not give one height good for `χ` and `χ⁻¹`
     simultaneously, so for general `χ ≠ 1` we only claim an edge bound `M` from compactness
     (`L ≠ 0` on the closed rectangle). It depends on `χ`, `Y` and `lo` and is **not explicit**
     (`dirichlet_countertermTrunc_pick_ge_all_heights`). This holds at every `Y ≥ 0`, with no
     good-height selection.

`χ = 1` is excluded (the pole at `s = 1`; `countertermTrunc_pick_ge` assumes `χ ≠ 1`).
-/

open Complex Set DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `D_N > 0`. -/
lemma dirichlet_dvpD_pos_all_heights : 0 < dvpD N := by
  unfold dvpD
  have : 0 ≤ Real.log (11 * (N : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  linarith

omit [NeZero N] in
/-- The modulus-uniform explicit threshold at any height is above `1/4`. -/
lemma dirichlet_explicit_threshold_gt_quarter_all_heights {T : ℝ} (hT : 0 ≤ T) :
    (1 / 4 : ℝ) < 1 - 13 / (87 * dvpD N) / Real.log (T + 3) := by
  have hD := dirichlet_dvpD_pos_all_heights (N := N)
  have hD1 : 1 ≤ dvpD N := by
    unfold dvpD
    have : 0 ≤ Real.log (11 * (N : ℝ) + 1) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    linarith
  have hℓ1 : 1 ≤ Real.log (T + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hc0 : 0 ≤ 13 / (87 * dvpD N) := by positivity
  have hc : 13 / (87 * dvpD N) ≤ 13 / 87 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have : 13 / (87 * dvpD N) / Real.log (T + 3) ≤ 13 / (87 * dvpD N) := div_le_self hc0 hℓ1
  linarith

/-- **Low zero-free box (ineffective).** For `χ ≠ 1` there is `δ > 0` with `L(w, χ) ≠ 0` whenever
`1 − δ ≤ Re w` and `|Im w| ≤ 1/2`. From `L(1 + it, χ) ≠ 0` and compactness; `δ` is not explicit
(for real `χ` this is the Siegel-zero region). -/
theorem dirichlet_exists_lowBox_all_heights (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, 1 - δ ≤ w.re → |w.im| ≤ 1 / 2 → LFunction χ w ≠ 0 := by
  set K : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Icc (-(1 / 2)) (1 / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {w : ℂ | LFunction χ w ≠ 0} :=
    isOpen_ne_fun (differentiable_LFunction hχ).continuous continuous_const
  have hKU : K ⊆ {w : ℂ | LFunction χ w ≠ 0} := by
    rintro _ ⟨t, -, rfl⟩
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδ, fun w h1 h3 => ?_⟩
  rcases le_or_gt 1 w.re with h2 | h2
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h2
  refine hsub ?_
  have hp : (1 : ℂ) + (w.im : ℂ) * I ∈ K := ⟨w.im, abs_le.mp h3, rfl⟩
  refine Metric.mem_cthickening_of_dist_le w _ δ K hp ?_
  have e : w - ((1 : ℂ) + (w.im : ℂ) * I) = ((w.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- **Zero-free box at height `T`, every `χ` mod `N`.** Given a low box of width `δ`, `L(w, χ) ≠ 0`
on `lo ≤ Re w`, `|Im w| ≤ T` whenever `1 − δ ≤ lo` and `lo` lies to the right of the uniform
explicit region at height `T`. -/
theorem dirichlet_LFunction_ne_zero_box_all_heights (χ : DirichletCharacter ℂ N) {δ T lo : ℝ}
    (hlow : ∀ w : ℂ, 1 - δ ≤ w.re → |w.im| ≤ 1 / 2 → LFunction χ w ≠ 0)
    (hδlo : 1 - δ ≤ lo) (hlo : 1 - 13 / (87 * dvpD N) / Real.log (T + 3) < lo) :
    ∀ w : ℂ, lo ≤ w.re → |w.im| ≤ T → LFunction χ w ≠ 0 := by
  intro w hw hwT h0
  rcases lt_or_ge |w.im| (1 / 2) with hs | hs
  · exact hlow w (by linarith) hs.le h0
  have hz := LFunction_zeroFree_explicit χ w h0 hs
  have hD := dirichlet_dvpD_pos_all_heights (N := N)
  have h3 : (1 : ℝ) < |w.im| + 3 := by have := abs_nonneg w.im; linarith
  have hlogpos : 0 < Real.log (|w.im| + 3) := Real.log_pos h3
  have hmono : Real.log (|w.im| + 3) ≤ Real.log (T + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have : 13 / (87 * dvpD N) / Real.log (T + 3) ≤ 13 / (87 * dvpD N) / Real.log (|w.im| + 3) :=
    div_le_div_of_nonneg_left (by positivity) hlogpos hmono
  linarith

/-- For a real character (`χ⁻¹ = χ`), `L(w, χ) = conj L(conj w, χ)`. -/
lemma dirichlet_LFunction_conj_of_real_all_heights (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hreal : χ⁻¹ = χ) (w : ℂ) : LFunction χ w = conj (LFunction χ (conj w)) := by
  have h := LFunction_inv_conj χ hχ (conj w)
  rw [hreal] at h
  rw [h, Complex.conj_conj, Complex.conj_conj]

/-- **Edge bound at a good height, both edges, real `χ`.** -/
lemma dirichlet_edge_bound_of_good_height_real_all_heights (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hreal : χ⁻¹ = χ) {τ B : ℝ} (hτ : 0 ≤ τ)
    (hgood : ∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ B) :
    ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 3 → |w.im| = τ → ‖(LFunction χ w)⁻¹‖ ≤ B := by
  intro w h1 h2 him
  rcases abs_eq hτ |>.1 him with h | h
  · have hw : w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    rw [hw]; exact hgood w.re ⟨h1, h2⟩
  · have hw : conj w = (w.re : ℂ) + τ * I := by
      apply Complex.ext <;> simp [h]
    rw [dirichlet_LFunction_conj_of_real_all_heights χ hχ hreal w, ← map_inv₀,
      Complex.norm_conj, hw]
    exact hgood w.re ⟨h1, h2⟩

/-- **Truncated Pick positivity at every height, real `χ ≠ 1` mod `N`, explicit constant.**
Assume a low zero-free box of width `δ` (`hlow`). For every `Y₀ ≥ 1/4` there is
`Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for all node families `a_j ∈ (3/4, 1)` with
`lo ≤ 2a_j − 1`, where `1 − δ ≤ lo` and `1 − 13/(87 D_N)/log(2Y + 3) < lo`, and all
`0 < σ₀ ≤ 1 − a_j`,
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`,
`K = (1/π) Γ(σ₀)² (exp(goodExp χ (2Y₀)) + |C_χ|)²`. Not `PickHypF`, not GRH. -/
theorem dirichlet_countertermTrunc_pick_ge_real_all_heights (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hreal : χ⁻¹ = χ) {δ : ℝ}
    (hlow : ∀ w : ℂ, 1 - δ ≤ w.re → |w.im| ≤ 1 / 2 → LFunction χ w ≠ 0)
    {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 - δ ≤ lo →
      1 - 13 / (87 * dvpD N) / Real.log (2 * Y + 3) < lo → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp χ (2 * Y₀)) + ‖Cχ χ‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  obtain ⟨τ, hτ, hgood⟩ := exists_good_height χ hχ (2 * Y₀)
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  intro n a ξ ha lo hδlo hlo hlo' σ₀ hσ₀ hσ₀a
  have h2Y : 2 * (τ / 2) = τ := by ring
  rw [h2Y] at hlo
  have hquart : (1 / 4 : ℝ) < lo :=
    (dirichlet_explicit_threshold_gt_quarter_all_heights (N := N) hτ0).trans hlo
  have hbox := dirichlet_LFunction_ne_zero_box_all_heights χ hlow hδlo hlo
  have hedge := dirichlet_edge_bound_of_good_height_real_all_heights χ hχ hreal hτ0
    (B := Real.exp (goodExp χ (2 * Y₀))) (fun σ hσ => (hgood σ hσ).2)
  refine countertermTrunc_pick_ge χ hχ (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 (by linarith))
    (Real.exp_pos _).le (fun w h1 h2 h3 => hedge w (by linarith) (by linarith)
      (by rw [h3, h2Y])) hσ₀ hσ₀a

/-- **Real `χ ≠ 1`, unconditional form.** As `dirichlet_countertermTrunc_pick_ge_real_all_heights`
with the low box supplied by compactness: the width `δ_χ > 0` is **ineffective** (Siegel zeros);
the constant `K` is explicit. -/
theorem dirichlet_countertermTrunc_pick_ge_real_all_heights' (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hreal : χ⁻¹ = χ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Y₀ : ℝ}, 1 / 4 ≤ Y₀ →
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 - δ ≤ lo →
      1 - 13 / (87 * dvpD N) / Real.log (2 * Y + 3) < lo → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp χ (2 * Y₀)) + ‖Cχ χ‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  obtain ⟨δ, hδ, hlow⟩ := dirichlet_exists_lowBox_all_heights χ hχ
  exact ⟨δ, hδ, fun hY₀ => dirichlet_countertermTrunc_pick_ge_real_all_heights χ hχ hreal hlow hY₀⟩

/-- **Truncated Pick positivity at every height, every `χ ≠ 1` mod `N` (complex allowed).**
There is `δ_χ > 0` (ineffective) such that for every `Y ≥ 0` and every
`lo ≥ 1 − δ_χ` with `lo > 1 − 13/(87 D_N)/log(2Y + 3)` there is an edge constant `M ≥ 0`
(from compactness; depends on `χ`, `Y`, `lo`; **not explicit**) with
`−(1/π) Γ(σ₀)² (M + |C_χ|)² e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`
for all node families `a_j ∈ (3/4, 1)`, `lo ≤ 2a_j − 1`, and `0 < σ₀ ≤ 1 − a_j`.
Not `PickHypF`, not `ZeroFreeRe`, not GRH. -/
theorem dirichlet_countertermTrunc_pick_ge_all_heights (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Y : ℝ}, 0 ≤ Y → ∀ {lo : ℝ}, 1 - δ ≤ lo →
      1 - 13 / (87 * dvpD N) / Real.log (2 * Y + 3) < lo →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ {n : ℕ} (a ξ : Fin n → ℝ),
        (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → (∀ j, lo ≤ 2 * a j - 1) →
        ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
        -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 * (M + ‖Cχ χ‖) ^ 2) *
            Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
          ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  obtain ⟨δ, hδ, hlow⟩ := dirichlet_exists_lowBox_all_heights χ hχ
  refine ⟨δ, hδ, ?_⟩
  intro Y hY lo hδlo hlo
  have hbox := dirichlet_LFunction_ne_zero_box_all_heights χ hlow hδlo hlo
  set S : Set ℂ := (Icc lo 1) ×ℂ (Icc (-(2 * Y)) (2 * Y)) with hS
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w => (LFunction χ w)⁻¹) S :=
    (differentiable_LFunction hχ).continuous.continuousOn.inv₀ fun w hw =>
      hbox w (Complex.mem_reProdIm.mp hw).1.1 (abs_le.mpr (Complex.mem_reProdIm.mp hw).2)
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro n a ξ ha hlo' σ₀ hσ₀ hσ₀a
  exact countertermTrunc_pick_ge χ hχ (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 h3)
    (le_max_right _ _)
    (fun w h1 h2 h3 => (hM w (Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, abs_le.mp h3.le⟩)).trans
      (le_max_left _ _)) hσ₀ hσ₀a

end RiemannLab
