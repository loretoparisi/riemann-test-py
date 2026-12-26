import RiemannLab.CountertermPick
import RiemannLab.ZeroFreeNorm

/-!
# Pick positivity of the counterterm to the right of a zero-free abscissa

`counterterm_pick_psd_of_grh` (`CountertermPick.lean`) needs GRH only through three facts on the
line `Re s = 1 - α`: `H` is holomorphic on a strip to its left, `H` decays like `(1 + Im² s)⁻¹`
there, and the Mellin inversion of `f_χ` shifts from `Re s = -1/2` to `Re s = 1 - α`. All three
hold under the weaker hypothesis `ZeroFreeRe χ θ` (`L(w, χ) ≠ 0` for `Re w > θ`, `0 ≤ θ < 1`)
as soon as `1 - α < (1 - θ)/2`, i.e. `α > (1 + θ)/2` (`ZeroFreeNorm.lean`). The strip used is
`-1 < Re s < (1 - θ)/2`, so `Re w = 1 - 2 Re s` ranges over `(θ, 3)`: no zero is crossed.

Main results:

* `normF_eq_counterterm_of_zeroFree`: `∫₀^∞ |f_χ|² x^{1-2α} dx = 𝓒(α)` for `α ∈ ((1+θ)/2, 1)`.
* `counterterm_pick_psd_of_zeroFree`: the Pick form `Σ ξ_j ξ_k 𝓒((a_j + a_k)/2)` is `≥ 0` for
  nodes in `((1+θ)/2, 1)` (stated for `σ₁ ∈ [1/2, 1)` and nodes also in `(3/4, 1)`, as in A1).
* `counterterm_pick_psd_of_zeroFree'`: the same with only `0 ≤ θ < 1`, nodes in `((1+θ)/2, 1)`.
* `not_zeroFree_of_counterterm_pick_neg`: a negative Pick value on such nodes shows `L(·, χ)` has
  a zero with `Re w > θ`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- On a zero-free half-plane `Re w > θ`, `H` on the line `Re s = c' ∈ (0, (1-θ)/2)` is in
`L¹ ∩ L²`. -/
lemma H_line_mem_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) {c' : ℝ} (hc'0 : 0 < c') (hc'1 : c' < (1 - θ) / 2) :
    Integrable (fun y : ℝ => H χ (c' + y * I)) ∧ MemLp (fun y : ℝ => H χ (c' + y * I)) 2 := by
  obtain ⟨E, hE⟩ := norm_H_le_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1
  have hS : {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} ⊆ stripθ θ := fun s hs =>
    ⟨show -1 < s.re by linarith [hs.1], show s.re < (1 - θ) / 2 by linarith [hs.2]⟩
  have hHd : DifferentiableOn ℂ (H χ) {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} :=
    (differentiableOn_H_of_zeroFree χ hχ hθ0 hz).mono hS
  have hmem : c' ∈ Icc (-1 / 2 : ℝ) c' := ⟨by linarith, le_rfl⟩
  set h : ℝ → ℂ := fun y => H χ (c' + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (c' + y * I) (by simp; linarith) (by simp)
    simpa [hh] using this
  refine ⟨hi, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (E ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hu0 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
  have hu1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖h y‖ ^ 2 ≤ (E * (1 + y ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
    _ = E ^ 2 * ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) := by ring
    _ ≤ E ^ 2 * (1 * (1 + y ^ 2)⁻¹) := by gcongr
    _ = E ^ 2 * (1 + y ^ 2)⁻¹ := by ring

/-- On a zero-free half-plane `Re w > θ`, the full norm of `f_χ` is finite for
`α ∈ ((1+θ)/2, 1)`. -/
lemma integrableOn_fM_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) (hα : α ∈ Ioo ((1 + θ) / 2) 1) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  have hc'0 : 0 < 1 - α := by linarith [hα.2]
  have hc'1 : 1 - α < (1 - θ) / 2 := by linarith [hα.1]
  obtain ⟨hi, h2⟩ := H_line_mem_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := 1 - α) (f := fM χ)
    (fun x hx => fM_eq_mellinInv_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1 hx)
  rwa [show 2 * (1 - α) - 1 = 1 - 2 * α by ring] at hw

/-- **Plancherel for the counterterm on a zero-free half-plane.** If `L(·, χ)` has no zeros on
`Re w > θ` (`0 ≤ θ < 1`), then `∫₀^∞ |f_χ(x)|² x^{1-2α} dx = 𝓒(α)` for `α ∈ ((1+θ)/2, 1)`. -/
theorem normF_eq_counterterm_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) (hα : α ∈ Ioo ((1 + θ) / 2) 1) :
    ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) = counterterm χ α := by
  have hc'0 : 0 < 1 - α := by linarith [hα.2]
  have hc'1 : 1 - α < (1 - θ) / 2 := by linarith [hα.1]
  obtain ⟨hi, h2⟩ := H_line_mem_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1
  have hw := weighted_norm_eq_of_mellinInv hi h2 (c := 1 - α) (f := fM χ)
    (fun x hx => fM_eq_mellinInv_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1 hx)
  rw [show 2 * (1 - α) - 1 = 1 - 2 * α by ring] at hw
  rw [hw, counterterm]

/-- **Pick positivity of the counterterm on a zero-free half-plane** (general form). If `L(·, χ)`
has no zeros on `Re w > θ` with `0 ≤ θ < 1`, then for nodes `a_j ∈ ((1+θ)/2, 1)` and real weights
`ξ_j`, `Σ_{j,k} ξ_j ξ_k 𝓒((a_j + a_k)/2) ≥ 0`. -/
theorem counterterm_pick_psd_of_zeroFree' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) := by
  have hmid : ∀ j k, (a j + a k) / 2 ∈ Ioo ((1 + θ) / 2) 1 := fun j k =>
    ⟨by linarith [(ha j).1, (ha k).1], by linarith [(ha j).2, (ha k).2]⟩
  set g : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 with hg
  have hint : ∀ j k, IntegrableOn (fun x : ℝ => g x * x ^ (1 - 2 * ((a j + a k) / 2))) (Ioi 0) :=
    fun j k => integrableOn_fM_of_zeroFree χ hχ hθ0 hθ1 hz (hmid j k)
  have hrw : ∀ j k, counterterm χ ((a j + a k) / 2) =
      ∫ x in Ioi (0:ℝ), g x * x ^ (1 - 2 * ((a j + a k) / 2)) := fun j k =>
    (normF_eq_counterterm_of_zeroFree χ hχ hθ0 hθ1 hz (hmid j k)).symm
  have hsum : ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) =
      ∫ x in Ioi (0:ℝ), ∑ j, ∑ k, ξ j * ξ k * (g x * x ^ (1 - 2 * ((a j + a k) / 2))) := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
      (hint j k).const_mul (ξ j * ξ k)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul (ξ j * ξ k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrw j k, integral_const_mul]
  rw [hsum]
  refine setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have hsq : ∑ j, ∑ k, ξ j * ξ k * (g x * x ^ (1 - 2 * ((a j + a k) / 2))) =
      g x * (∑ j, ξ j * x ^ ((1 - 2 * a j) / 2)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rpow_midpoint_weight hx]
    ring
  rw [hsq]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- **Pick positivity of the counterterm to the right of a zero-free abscissa** (task A1 form).
If `L(w, χ) ≠ 0` for `Re w > σ₁` with `σ₁ ∈ [1/2, 1)`, then the Pick matrix of `𝓒` is PSD on nodes
in `((1+σ₁)/2, 1) ∩ (3/4, 1)`. For `σ₁ = 1/2` (GRH) this is `counterterm_pick_psd_of_grh`. -/
theorem counterterm_pick_psd_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {σ₁ : ℝ}
    (hσ : σ₁ ∈ Ico (1 / 2 : ℝ) 1) (hz : ZeroFreeRe χ σ₁)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + σ₁) / 2) 1 ∩ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) :=
  counterterm_pick_psd_of_zeroFree' χ hχ (by linarith [hσ.1]) hσ.2 hz a ξ fun j => (ha j).1

/-- Sanity check: the zero-free form recovers `counterterm_pick_psd_of_grh`. -/
example (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) :=
  counterterm_pick_psd_of_zeroFree χ hχ ⟨le_rfl, by norm_num⟩ (zeroFreeRe_of_GRH χ hχ hGRH) a ξ
    fun j => ⟨by have := (ha j).1; constructor <;> linarith [(ha j).2], ha j⟩

/-- **A negative Pick value locates a zero.** If the Pick form is negative on nodes in
`((1+θ)/2, 1)`, `0 ≤ θ < 1`, then `L(w, χ) = 0` for some `w` with `Re w > θ`. -/
theorem not_zeroFree_of_counterterm_pick_neg (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {n : ℕ} (a ξ : Fin n → ℝ)
    (ha : ∀ j, a j ∈ Ioo ((1 + θ) / 2) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) < 0) :
    ¬ ZeroFreeRe χ θ :=
  fun hz => absurd (counterterm_pick_psd_of_zeroFree' χ hχ hθ0 hθ1 hz a ξ ha) (not_le.mpr hneg)

end RiemannLab
