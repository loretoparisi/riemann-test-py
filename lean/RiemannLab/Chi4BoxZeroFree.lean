import RiemannLab.Cert.M22
import RiemannLab.Chi4RealPos
import RiemannLab.CountertermPickTrunc
import RiemannLab.Arg.Symmetry

/-!
# A certified zero-free box for `L(·, χ₋₄)` and the counterterm Pick detector

Unconditional consequences of the Track 2 bis certificates. This file uses `Cert/M22.lean`
(`N(91) = 44`); `Chi4BoxZeroFree153.lean` gives the same statements at height `153` from
`Cert/M41.lean` (`N(153) = 87`).

* `LFunction_chi4_ne_zero_box_91`: `L(w, χ₋₄) ≠ 0` for `Re w > 1/2`, `|Im w| ≤ 91`.
  Route: for `0 < Im w ≤ 91` every zero is one of the 44 certified zeros `1/2 + iγⱼ`
  (`LFunction_chi4_zeros_im_le_91`), so it has `Re = 1/2`; `Im w < 0` reduces to this by
  conjugate symmetry (`LFunction_chi4_conj`); the real axis `Re w > 0` is
  `LFunction_chi4_real_ne_zero`.
* `LFunction_chi4_ne_zero_closedBox_91`: the closed-box form `lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`,
  with `1/2 < lo`, `2Y ≤ 91`.
* `exists_zero_above_91_of_counterterm_pick_neg` (candidate "B" of target 3): for
  `θ ∈ [1/2, 1)`, a negative counterterm Pick value for `χ₋₄` on nodes in `((1+θ)/2, 1)` forces a
  zero `ρ` with `Re ρ > θ` and `|Im ρ| > 91`; `1 - conj ρ` is then a zero as well
  (`…_with_reflection`).

* `countertermTrunc_pick_ge_chi4`: target (3) for `χ₋₄`. The truncated Pick inequality of
  `CountertermPickTrunc.lean` with the box hypothesis discharged by the certificate, for
  `Y ≤ 45.5` (edge error `≈ e^{-πY}`). The edge bound `‖1/L‖ ≤ M` stays a hypothesis.

**Honest label.** The detector says that any counterterm Pick violation for `χ₋₄` must come from
a zero above height `91`. It does not prove the Pick hypothesis (`PickHypF`) or GRH for `χ₋₄`.

**Proved here (no `sorry`).**
-/

open Complex Set DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- **Zero-free box from a certified zero set.** If the zeros of `L(·, χ₋₄)` with
`0 < Im s ≤ T` are exactly points `1/2 + iγⱼ`, then `L(w, χ₋₄) ≠ 0` for `Re w > 1/2`,
`|Im w| ≤ T`. -/
theorem LFunction_chi4_ne_zero_box_of_zeroSet {T : ℝ} {m : ℕ} (γ : Fin m → ℝ)
    (hset : {s : ℂ | LFunction chi4 s = 0 ∧ 0 < s.im ∧ s.im ≤ T} =
      Set.range (fun j => (1 / 2 : ℂ) + (γ j : ℂ) * I)) :
    ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ T → LFunction chi4 w ≠ 0 := by
  -- positive imaginary part
  have hpos : ∀ w : ℂ, 1 / 2 < w.re → 0 < w.im → w.im ≤ T → LFunction chi4 w ≠ 0 := by
    intro w hre h0 h1 hz
    have hmem : w ∈ {s : ℂ | LFunction chi4 s = 0 ∧ 0 < s.im ∧ s.im ≤ T} := ⟨hz, h0, h1⟩
    rw [hset] at hmem
    obtain ⟨j, rfl⟩ := hmem
    simp at hre
  intro w hre him hz
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos'
  · refine hpos (conj w) (by rwa [conj_re]) (by rw [conj_im]; linarith)
      (by rw [conj_im]; linarith [neg_abs_le w.im]) ?_
    rw [Arg.LFunction_chi4_conj, hz, map_zero]
  · have hw : w = ((w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzero]
    rw [hw] at hz
    exact LFunction_chi4_real_ne_zero (by linarith) hz
  · exact hpos w hre hpos' (le_trans (le_abs_self _) him) hz

/-- **Zero-free box.** `L(w, χ₋₄) ≠ 0` for `Re w > 1/2` and `|Im w| ≤ 91`. -/
theorem LFunction_chi4_ne_zero_box_91 :
    ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ 91 → LFunction chi4 w ≠ 0 := by
  obtain ⟨γ, -, -, hset, -⟩ := Cert.LFunction_chi4_zeros_im_le_91
  exact LFunction_chi4_ne_zero_box_of_zeroSet γ hset

/-- **Closed-box form.** For `1/2 < lo` and `2Y ≤ 91`, `L(w, χ₋₄) ≠ 0` on
`lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`. -/
theorem LFunction_chi4_ne_zero_closedBox_91 {lo hi Y : ℝ} (hlo : 1 / 2 < lo) (hY : 2 * Y ≤ 91) :
    ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| ≤ 2 * Y → LFunction chi4 w ≠ 0 :=
  fun w h1 _ h3 => LFunction_chi4_ne_zero_box_91 w (lt_of_lt_of_le hlo h1) (h3.trans hY)

/-- **Counterterm Pick detector for `χ₋₄` (candidate "B").** For `θ ∈ [1/2, 1)`, a negative
counterterm Pick value on nodes in `((1+θ)/2, 1)` forces a zero `ρ` of `L(·, χ₋₄)` with
`Re ρ > θ` and `|Im ρ| > 91`. This does not prove `PickHypF` or GRH. -/
theorem exists_zero_above_91_of_counterterm_pick_neg {θ : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) < 0) :
    ∃ ρ : ℂ, LFunction chi4 ρ = 0 ∧ θ < ρ.re ∧ 91 < |ρ.im| := by
  have h := not_zeroFree_of_counterterm_pick_neg chi4 chi4_ne_one (by linarith) hθ1 a ξ ha hneg
  unfold ZeroFreeRe at h
  push Not at h
  obtain ⟨ρ, hre, hz⟩ := h
  refine ⟨ρ, hz, hre, ?_⟩
  by_contra hle
  exact LFunction_chi4_ne_zero_box_91 ρ (by linarith) (not_lt.1 hle) hz

/-- The detector with the functional-equation reflection: `1 - conj ρ` is a zero too
(`Re (1 - conj ρ) = 1 - Re ρ < 1 - θ`, same imaginary part). -/
theorem exists_zero_above_91_of_counterterm_pick_neg_with_reflection {θ : ℝ}
    (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1) {n : ℕ} (a ξ : Fin n → ℝ)
    (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) < 0) :
    ∃ ρ : ℂ, LFunction chi4 ρ = 0 ∧ θ < ρ.re ∧ 91 < |ρ.im| ∧
      LFunction chi4 (1 - conj ρ) = 0 := by
  obtain ⟨ρ, hz, hre, him⟩ :=
    exists_zero_above_91_of_counterterm_pick_neg hθ0 hθ1 a ξ ha hneg
  have h1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (not_lt.1 h) hz
  exact ⟨ρ, hz, hre, him, Arg.LFunction_chi4_one_sub_conj_eq_zero (by linarith) h1 hz⟩

/-- **Target (3) for `χ₋₄`: truncated Pick positivity on the certified window.** For nodes
`a_j ∈ (3/4, 1)` with `2a_j − 1 ∈ [lo, hi]`, `1/2 < lo`, and `2Y ≤ 91`, the truncated counterterm
satisfies `−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j+a_k)/2)` with
`K = (1/π) Γ(σ₀)² (M + |C_χ|)²`, given only the edge bound `‖1/L‖ ≤ M` on `|Im w| = 2Y`. The
zero-free box is discharged by the certificate `Cert/M22.lean`. Effective, finite-height
statement; it does not prove `PickHypF` or GRH. -/
theorem countertermTrunc_pick_ge_chi4 {Y : ℝ} (hY0 : 0 ≤ Y) (hY : 2 * Y ≤ 91)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) {lo hi : ℝ} (hlo2 : 1 / 2 < lo)
    (hlo : ∀ j, lo ≤ 2 * a j - 1) (hhi : ∀ j, 2 * a j - 1 ≤ hi)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| = 2 * Y → ‖(LFunction chi4 w)⁻¹‖ ≤ M)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀a : ∀ j, σ₀ ≤ 1 - a j) :
    -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 * (M + ‖Cχ chi4‖) ^ 2) * Real.exp (-(Real.pi * Y)) *
        ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
      ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) :=
  countertermTrunc_pick_ge chi4 chi4_ne_one hY0 a ξ ha hlo hhi
    (LFunction_chi4_ne_zero_closedBox_91 hlo2 hY) hM0 hM hσ₀ hσ₀a

end RiemannLab
