import RiemannLab.ZFRTrunc

/-!
# Basic facts for the `ζ` case (U4)

The `χ = 1` analogue of the objects of `CombinedNorm.lean`, `GRHToNorm.lean` and
`UncondExpansion.lean`:

* `Mzeta x = Σ μ(n)/n · (e^{-x/n²} - 1)` (that is `Mt` for the trivial character mod `1`) and
  `Hzeta s = -2 Γ(s+1) / ζ₁(1 - 2s)`, which equals `Γ(s)/ζ(1 - 2s)` for `s ≠ 0`
  (`Hzeta_eq_of_ne`) and is analytic at `s = 0` with `Hzeta 0 = -2`: the pole of `Γ` at `0` is
  cancelled by the pole of `ζ` at `1`;
* `mellin_Mzeta`: `𝓜 Mzeta = Hzeta` on `-1 < Re s < 0`;
* `norm_riemannZeta_le_of_re_pos`: `|ζ(s)| ≤ |s|/|s - 1| + |s|/Re s` on `Re s > 0`, `s ≠ 1`
  (Abel summation continued by the identity theorem);
* `exists_Hzeta_left_line_bound` and `Mzeta_eq_mellinInv_left`: `(1 + y²)⁻¹` decay of `Hzeta`
  on `Re s = -1/4` and Mellin inversion on that line.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation Nat

noncomputable section

namespace RiemannLab

/-- `M_ζ(x) = Σ μ(n)/n · e^{-x/n²}`: `Mt` for the trivial character mod 1, with no constant term
(the true constant Σ μ(n)/n = 0; Mathlib's `riemannZeta 1` is a junk value, so `M` is not used). -/
def Mzeta (x : ℝ) : ℂ := Mt (1 : DirichletCharacter ℂ 1) x

/-- `H_ζ(s) = Γ(s)/ζ(1 - 2s)`, written through `riemannZeta₁` so that it is analytic at `s = 0`. -/
def Hzeta (s : ℂ) : ℂ := -2 * Gamma (s + 1) / riemannZeta₁ (1 - 2 * s)

theorem Hzeta_zero : Hzeta 0 = -2 := by
  simp [Hzeta, riemannZeta₁_one]

/-- `ζ₁(1 - 2s) = -2s ζ(1 - 2s)` for `s ≠ 0`. -/
lemma riemannZeta₁_one_sub_two_mul {s : ℂ} (hs : s ≠ 0) :
    riemannZeta₁ (1 - 2 * s) = -2 * s * riemannZeta (1 - 2 * s) := by
  have h1 : (1 - 2 * s) ≠ 1 := fun h => hs (by linear_combination -h / 2)
  have h2 : (1 - 2 * s - 1) ≠ 0 := fun h => hs (by linear_combination -h / 2)
  rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, show -2 * s = 1 - 2 * s - 1 by ring,
    mul_inv_cancel₀ h2, one_mul]

theorem Hzeta_eq_of_ne {s : ℂ} (hs : s ≠ 0) : Hzeta s = Gamma s / riemannZeta (1 - 2 * s) := by
  rw [Hzeta, riemannZeta₁_one_sub_two_mul hs, Gamma_add_one s hs, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hs)

theorem differentiableAt_Hzeta {s : ℂ} (hre : -1 < s.re)
    (h : s = 0 ∨ riemannZeta (1 - 2 * s) ≠ 0) : DifferentiableAt ℂ Hzeta s := by
  have hG : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1)) s := by
    refine (differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1)
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hD : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (1 - 2 * s)) s :=
    differentiable_riemannZeta₁.differentiableAt.comp s
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  have hne : riemannZeta₁ (1 - 2 * s) ≠ 0 := by
    by_cases hs : s = 0
    · subst hs; simp [riemannZeta₁_one]
    · have h' : riemannZeta (1 - 2 * s) ≠ 0 := h.resolve_left hs
      rw [riemannZeta₁_one_sub_two_mul hs]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs) h'
  have e : Hzeta = fun s => -2 * Gamma (s + 1) / riemannZeta₁ (1 - 2 * s) := rfl
  rw [e]
  exact ((differentiableAt_const _).mul hG).div hD hne

theorem continuous_Mzeta_on : ContinuousOn Mzeta (Ioi 0) :=
  continuousOn_Mt (1 : DirichletCharacter ℂ 1)

theorem mellinConvergent_Mzeta {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    MellinConvergent Mzeta s :=
  mellinConvergent_Mt' (1 : DirichletCharacter ℂ 1) h1 h0

theorem mellin_Mzeta {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) : mellin Mzeta s = Hzeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at h0; exact lt_irrefl _ h0
  have hre : 1 < (1 - 2 * s).re := by simp; linarith
  have e : Mzeta = Mt (1 : DirichletCharacter ℂ 1) := rfl
  rw [e, mellin_Mt _ h1 h0, ← LFunction_eq_LSeries _ hre, LFunction_modOne_eq,
    Hzeta_eq_of_ne hs0]

/-! ### `|ζ(s)|` on `Re s > 0` -/

/-- The fractional part `t - ⌊t⌋₊`, as a complex number. -/
private def fracC (t : ℝ) : ℂ := ((t - ⌊t⌋₊ : ℝ) : ℂ)

private lemma measurable_fracC : Measurable fracC :=
  measurable_ofReal.comp
    (measurable_id.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor))

private lemma norm_fracC_le (t : ℝ) (ht : 0 ≤ t) : ‖fracC t‖ ≤ 1 := by
  rw [fracC, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]

/-- `R(s) = ∫₁^∞ {t} t^{-s-1} dt`. -/
private def Rfrac (s : ℂ) : ℂ := mellinOn (Ioi 1) fracC (-s)

private lemma integrableOn_fracC {j : ℝ} (hj : j < 0) :
    IntegrableOn (fun t : ℝ => t ^ (j - 1) * ‖fracC t‖) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (j - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  · exact (((continuousOn_id.rpow_const fun x hx => Or.inl
      (ne_of_gt (zero_lt_one.trans (show (1:ℝ) < x from hx)))).aestronglyMeasurable
      measurableSet_Ioi).mul measurable_fracC.norm.aestronglyMeasurable)
  · have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    have hp : 0 ≤ t ^ (j - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (norm_nonneg _))]
    exact mul_le_of_le_one_right hp (norm_fracC_le t ht0.le)

private lemma differentiableAt_Rfrac {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Rfrac s := by
  have h : DifferentiableAt ℂ (mellinOn (Ioi 1) fracC) (-s) := by
    refine mellinOn_differentiableAt measurableSet_Ioi
      (fun t ht => (zero_lt_one.trans ht : (0:ℝ) < t))
      measurable_fracC.aestronglyMeasurable (v := s.re / 4) (by linarith) ?_
    intro j hj
    simp only [neg_re] at hj
    exact integrableOn_fracC (by linarith [hj.2])
  exact h.comp s differentiableAt_id.neg

private lemma norm_Rfrac_le {s : ℂ} (hs : 0 < s.re) : ‖Rfrac s‖ ≤ 1 / s.re := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hv : ∫ t in Ioi (1:ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
      show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg]
  rw [Rfrac, mellinOn, ← hv]
  refine norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht => ?_)
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht0]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (norm_fracC_le t ht0.le)

/-- Abel summation for `Re s > 1`: `ζ(s) = s/(s-1) - s R(s)`. -/
private lemma riemannZeta_eq_Rfrac_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s - 1)) - s * Rfrac s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n ↦ (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO]
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fracC t) (Ioi 1) := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hcpow_meas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1))
        (volume.restrict (Ioi 1)) :=
      (ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_ofReal_cpow_const _ _
        (Or.inr (zero_lt_one.trans (show (1:ℝ) < t from ht)).ne')).continuousWithinAt)
        measurableSet_Ioi)
    refine hint.mono' (hcpow_meas.smul measurable_fracC.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (norm_fracC_le t ht0.le)
  have hsplit : ∫ t in Ioi (1:ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1))
      = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s)) -
        ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s - 1) • fracC t := by
    rw [← integral_sub hI1 hI2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans (show (1:ℝ) < t from ht)).ne'
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
      rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one, fracC, hpow, smul_eq_mul, show -s - 1 = -(s + 1) by ring]
    push_cast
    ring
  have hval : ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  rw [hsplit, hval, mul_sub, Rfrac, mellinOn]

/-- `ζ₁(s) = s - s(s-1) R(s)` on `Re s > 0` (identity theorem). -/
private lemma riemannZeta₁_eq_Rfrac {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * Rfrac s := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have hf : AnalyticOnNhd ℂ riemannZeta₁ U :=
    DifferentiableOn.analyticOnNhd differentiable_riemannZeta₁.differentiableOn hUo
  have hg : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * Rfrac s) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_Rfrac hz))).differentiableWithinAt) hUo
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
  have hfg : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] fun s => s - s * (s - 1) * Rfrac s := by
    refine Filter.eventuallyEq_of_mem hV fun z (hz : 1 < z.re) => ?_
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have e := riemannZeta_eq_inv_sub_mul hz1
    rw [riemannZeta_eq_Rfrac_of_one_lt_re hz] at e
    have : riemannZeta₁ z = (z - 1) * (z * (1 / (z - 1)) - z * Rfrac z) := by
      rw [e, ← mul_assoc, mul_inv_cancel₀ hz1', one_mul]
    rw [this]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hfg hs

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have e : riemannZeta s = s / (s - 1) - s * Rfrac s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, riemannZeta₁_eq_Rfrac hs]
    field_simp
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (norm_div _ _)) ?_)
  rw [norm_mul]
  calc ‖s‖ * ‖Rfrac s‖ ≤ ‖s‖ * (1 / s.re) := mul_le_mul_of_nonneg_left (norm_Rfrac_le hs) (norm_nonneg _)
    _ = ‖s‖ / s.re := by ring

/-! ### Public access to `R(s)` -/

/-- Public form of `R(s) = ∫₁^∞ {t} t^{-s-1} dt`. -/
def zetaFracIntegral (s : ℂ) : ℂ := Rfrac s

theorem zetaFracIntegral_eq (s : ℂ) : zetaFracIntegral s =
    ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s - 1) • (((t - ⌊t⌋₊ : ℝ)) : ℂ) := rfl

theorem differentiableAt_zetaFracIntegral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaFracIntegral s := differentiableAt_Rfrac hs

theorem norm_zetaFracIntegral_le {s : ℂ} (hs : 0 < s.re) : ‖zetaFracIntegral s‖ ≤ 1 / s.re :=
  norm_Rfrac_le hs

theorem riemannZeta₁_eq_zetaFracIntegral {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * zetaFracIntegral s := riemannZeta₁_eq_Rfrac hs

/-! ### `Hzeta` on the line `Re s = -1/4` -/

/-- On `Re w = 3/2`: `ζ(w) ≠ 0` and `|1/ζ(w)| ≤ Z(1/4)`. -/
lemma inv_riemannZeta_three_halves {w : ℂ} (hw : w.re = 3 / 2) :
    riemannZeta w ≠ 0 ∧ ‖(riemannZeta w)⁻¹‖ ≤ Z (1 / 4) := by
  have h := inv_LFunction_three_halves (1 : DirichletCharacter ℂ 1) hw
  rwa [LFunction_modOne_eq] at h

theorem exists_Hzeta_left_line_bound :
    ∃ B : ℝ, ∀ y : ℝ, ‖Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I)‖ ≤ B * (1 + y ^ 2)⁻¹ := by
  obtain ⟨A, hA, hΓ⟩ := exists_Gamma_upper_strip
  have hZ : 0 ≤ Z (1 / 4) := Z_nonneg _
  set K := A * Z (1 / 4) with hK
  refine ⟨K * ((2 + 2) ! * Real.exp 1), le_inv_one_add_sq_of_poly_exp (h := fun y =>
    ‖Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I)‖) (by positivity) 2 fun y => ?_⟩
  set s : ℂ := ((-1 / 4 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = -1 / 4 := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have hsn : 1 / 4 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hsre, show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num] at h; exact h
  have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
  have hz : ‖(riemannZeta (1 - 2 * s))⁻¹‖ ≤ Z (1 / 4) :=
    (inv_riemannZeta_three_halves (w := 1 - 2 * s) (by simp [hs]; norm_num)).2
  have hG : ‖Gamma s‖ ≤ A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by
    have h := hΓ s (by rw [hsre]) (by rw [hsre]; norm_num) hsn
    simpa [hsim] using h
  have hE := Real.exp_pos (-(Real.pi * |y|) / 2)
  show ‖Hzeta s‖ ≤ _
  rw [Hzeta_eq_of_ne hs0, div_eq_mul_inv, norm_mul]
  calc ‖Gamma s‖ * ‖(riemannZeta (1 - 2 * s))⁻¹‖
      ≤ (A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) * Z (1 / 4) := by
        gcongr
    _ = K * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by rw [hK]; ring

lemma integrable_Hzeta_left_line :
    Integrable fun y : ℝ => Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I) := by
  obtain ⟨B, hB⟩ := exists_Hzeta_left_line_bound
  have hcont : Continuous fun y : ℝ => Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    refine ((differentiableAt_Hzeta (by simp; norm_num)
      (Or.inr (inv_riemannZeta_three_halves (by simp; norm_num)).1)).continuousAt).comp
      (f := fun y : ℝ => (((-1 / 4 : ℝ) : ℂ)) + y * I) ?_
    fun_prop
  exact (integrable_inv_one_add_sq.const_mul B).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hB)

theorem Mzeta_eq_mellinInv_left {x : ℝ} (hx : 0 < x) :
    Mzeta x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(((-1 / 4 : ℝ) : ℂ) + y * I)) •
      Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I) := by
  have hmel : ∀ y : ℝ, mellin Mzeta (((-1 / 4 : ℝ) : ℂ) + y * I) =
      Hzeta (((-1 / 4 : ℝ) : ℂ) + y * I) := fun y =>
    mellin_Mzeta (by simp; norm_num) (by simp; norm_num)
  have hvert : VerticalIntegrable (mellin Mzeta) (-1 / 4 : ℝ) := by
    refine integrable_Hzeta_left_line.congr (Eventually.of_forall fun y => ?_)
    exact (hmel y).symm
  have hcont : ContinuousAt Mzeta x := continuous_Mzeta_on.continuousAt (Ioi_mem_nhds hx)
  have hinv := mellinInv_mellin_eq (-1 / 4 : ℝ) Mzeta hx
    (mellinConvergent_Mzeta (by simp; norm_num) (by simp; norm_num)) hvert hcont
  rw [← hinv, mellinInv]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hmel y]

end RiemannLab
