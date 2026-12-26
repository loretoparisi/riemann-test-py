import RiemannLab.CountertermConverse

/-!
# Measurability of the `[0, ∞]`-valued counterterm
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The complex Gamma function is measurable (pointwise limit of `GammaSeq`). -/
lemma measurable_complex_Gamma : Measurable Complex.Gamma := by
  have hseq : ∀ n : ℕ, Measurable (fun s : ℂ => GammaSeq s n) := by
    intro n
    unfold GammaSeq
    refine Measurable.div (Measurable.mul (measurable_const.pow measurable_id) measurable_const) ?_
    exact Finset.measurable_prod _ (fun j _ => measurable_id.add measurable_const)
  exact measurable_of_tendsto_metrizable hseq
    (tendsto_pi_nhds.2 fun s => GammaSeq_tendsto_Gamma s)

lemma measurable_update_complex {f : ℂ → ℂ} (hf : Measurable f) (a b : ℂ) :
    Measurable (Function.update f a b) := by
  have : Function.update f a b = fun z => if z = a then b else f z := by
    funext z; simp [Function.update_apply]
  rw [this]
  exact Measurable.ite (measurableSet_singleton a) measurable_const hf

lemma measurable_H (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : Measurable (H χ) := by
  have hL : Measurable (LFunction χ) :=
    (differentiable_LFunction hχ).continuous.measurable
  have hphi : Measurable (phi χ) := by
    unfold phi
    exact (hL.comp (measurable_const.sub (measurable_const.mul measurable_id))).inv
  have hslope : Measurable (slope (phi χ) 0) := by
    have : slope (phi χ) 0 = fun z : ℂ => z⁻¹ * (phi χ z - phi χ 0) := by
      funext z; rw [slope_def_module, smul_eq_mul, sub_zero]
    rw [this]
    have h1 : Measurable (fun z : ℂ => z⁻¹) := measurable_id.inv
    have h2 : Measurable (fun z : ℂ => phi χ z - phi χ 0) := hphi.sub measurable_const
    exact h1.mul h2
  have hds : Measurable (dslope (phi χ) 0) := measurable_update_complex hslope _ _
  unfold H
  exact (measurable_complex_Gamma.comp (measurable_id.add measurable_const)).mul hds

theorem measurable_countertermE (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Measurable (countertermE χ) := by
  have hH := measurable_H χ hχ
  have hjoint : Measurable (fun p : ℝ × ℝ =>
      ‖H χ (((1 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ₑ ^ 2) := by
    refine (hH.comp ?_).eNorm.pow_const 2
    exact (Complex.measurable_ofReal.comp (measurable_const.sub measurable_fst)).add
      ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const)
  unfold countertermE
  exact hjoint.lintegral_prod_right'.const_mul _

end RiemannLab
