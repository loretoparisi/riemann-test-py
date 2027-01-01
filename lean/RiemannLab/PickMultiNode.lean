import RiemannLab.FinAEUncond
import RiemannLab.CountertermPick

/-!
# Two-node and multi-node Pick positivity of the counterterm (target (1))

`PickHypF χ` (`CountertermPickF.lean`) is the two-node guarded inequality
`𝓒ᴱ((a+b)/2)² ≤ 𝓒ᴱ(a) 𝓒ᴱ(b)`. Here we introduce the multi-node guarded form

  `PickPSDGuarded χ`: for every finite family of nodes `a_j ∈ (3/4, 1)` with `𝓒ᴱ((a_j+a_k)/2) < ∞`
  for all `j, k`, and all real weights `ξ_j`, `Σ_{j,k} ξ_j ξ_k 𝓒ᴱ((a_j+a_k)/2) ≥ 0`.

**Proved here (no `sorry`).**

* `pickHypF_of_pickPSDGuarded` (every `χ`, unconditional): the multi-node form implies the two-node
  form (take two nodes; a positive semidefinite `2 × 2` matrix has `m² ≤ A B`).
* `pickPSDGuarded_of_grh` (`χ ≠ 1`): GRH implies the multi-node form (the Laplace-transform Gram
  argument `counterterm_pick_psd_of_grh`, with `𝓒ᴱ = 𝓒` on `(3/4, 1)` under GRH).
* `grh_iff_pickPSDGuarded`, `pickHypF_iff_pickPSDGuarded` (primitive `χ ≠ 1`): GRH, the two-node
  form and the multi-node form are equivalent.

**Honesty.** This is a reformulation. The implication "two-node ⇒ multi-node" is obtained *through*
GRH (`grh_iff_pickHypF`), not by a direct argument on the matrix. Nothing here proves `PickHypF`,
`PickPSDGuarded` or GRH, and nothing supplies the missing arithmetic positivity input.
-/

open Complex MeasureTheory Set Filter DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Multi-node guarded Pick positivity**: the Pick matrix `𝓒ᴱ((a_j+a_k)/2)` is positive
semidefinite on every finite family of nodes in `(3/4, 1)` at which all its entries are finite. -/
def PickPSDGuarded (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ (n : ℕ) (a ξ : Fin n → ℝ), (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) →
    (∀ j k, countertermE χ ((a j + a k) / 2) < ⊤) →
      0 ≤ ∑ j, ∑ k, ξ j * ξ k * (countertermE χ ((a j + a k) / 2)).toReal

/-- A nonnegative binary quadratic form `s² A + 2 s t m + t² B` with `A, B ≥ 0` has `m² ≤ A B`. -/
lemma pickMultiNode_sq_le_mul_of_quad {A B m : ℝ} (hA : 0 ≤ A)
    (h : ∀ s t : ℝ, 0 ≤ s * s * A + 2 * s * t * m + t * t * B) : m ^ 2 ≤ A * B := by
  rcases hA.lt_or_eq with hA | hA
  · have h1 := h m (-A)
    have h2 : 0 ≤ A * (A * B - m ^ 2) := by nlinarith
    have h3 : 0 ≤ A * B - m ^ 2 := by
      by_contra hneg
      have hneg' := lt_of_not_ge hneg
      nlinarith
    linarith
  · subst hA
    have h1 := h (-(B + 1) / 2) m
    nlinarith [sq_nonneg m]

/-- **Multi-node ⇒ two-node** (every `χ`, unconditional). -/
theorem pickHypF_of_pickPSDGuarded (χ : DirichletCharacter ℂ N) (h : PickPSDGuarded χ) :
    PickHypF χ := by
  intro a b ha hb hfa hfb hfm
  set A := (countertermE χ a).toReal with hAdef
  set B := (countertermE χ b).toReal with hBdef
  set m := (countertermE χ ((a + b) / 2)).toReal with hmdef
  have hnodes : ∀ j, (![a, b] : Fin 2 → ℝ) j ∈ Ioo (3 / 4 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [ha, hb]
  have hfin : ∀ j k, countertermE χ (((![a, b] : Fin 2 → ℝ) j + (![a, b] : Fin 2 → ℝ) k) / 2) < ⊤ := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [add_self_div_two, add_comm b a, hfa, hfb, hfm]
  have hquad : ∀ s t : ℝ, 0 ≤ s * s * A + 2 * s * t * m + t * t * B := by
    intro s t
    have := h 2 ![a, b] ![s, t] hnodes hfin
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_self_div_two, add_comm b a] at this
    rw [hAdef, hBdef, hmdef]
    linarith
  have hreal : m ^ 2 ≤ A * B :=
    pickMultiNode_sq_le_mul_of_quad ENNReal.toReal_nonneg hquad
  have hl : countertermE χ ((a + b) / 2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hfm.ne
  have hr : countertermE χ a * countertermE χ b ≠ ⊤ := ENNReal.mul_ne_top hfa.ne hfb.ne
  rw [← ENNReal.toReal_le_toReal hl hr, ENNReal.toReal_pow, ENNReal.toReal_mul]
  exact hreal

/-- **GRH ⇒ multi-node** (`χ ≠ 1`). -/
theorem pickPSDGuarded_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) :
    PickPSDGuarded χ := by
  intro n a ξ ha _
  have hmid : ∀ j k, (a j + a k) / 2 ∈ Ioo (3 / 4 : ℝ) 1 := fun j k =>
    ⟨by linarith [(ha j).1, (ha k).1], by linarith [(ha j).2, (ha k).2]⟩
  have hrw : ∀ j k, (countertermE χ ((a j + a k) / 2)).toReal = counterterm χ ((a j + a k) / 2) :=
    fun j k => by
      rw [countertermE_eq_ofReal_of_grh χ hχ hGRH (hmid j k),
        ENNReal.toReal_ofReal (counterterm_nonneg χ _)]
  simp only [hrw]
  exact counterterm_pick_psd_of_grh χ hχ hGRH a ξ ha

/-- **GRH ⇔ multi-node guarded Pick positivity** (primitive `χ ≠ 1`). A reformulation. -/
theorem grh_iff_pickPSDGuarded (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : GRH χ ↔ PickPSDGuarded χ :=
  ⟨pickPSDGuarded_of_grh χ hχ, fun h =>
    (grh_iff_pickHypF χ hprim hχ).2 (pickHypF_of_pickPSDGuarded χ h)⟩

/-- **Two-node ⇔ multi-node** (primitive `χ ≠ 1`). The forward direction goes through GRH. -/
theorem pickHypF_iff_pickPSDGuarded (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : PickHypF χ ↔ PickPSDGuarded χ := by
  rw [← grh_iff_pickHypF χ hprim hχ]
  exact grh_iff_pickPSDGuarded χ hprim hχ

end RiemannLab
