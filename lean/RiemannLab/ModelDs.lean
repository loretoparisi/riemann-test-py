import RiemannLab.MeasMix

/-!
# The model term of one zero as a continuous Laplace mixture

For `s ∈ ℂ` with `0 < Re s < 1/2`, the model term `D_s(x) = x^{-s} (1 - e^{-x})` is a
continuous Laplace mixture (`MeasMix`) with density

  `ρ_s(u) = Γ(s)⁻¹ (u^{s-1} - 1_{u>1} (u-1)^{s-1})`.

Indeed `∫_0^∞ u^{s-1} e^{-ux} du = Γ(s) x^{-s}` and
`∫_1^∞ (u-1)^{s-1} e^{-ux} du = e^{-x} Γ(s) x^{-s}`, while `∫_0^∞ ρ_s = 0`
(dominated convergence as `x → 0⁺`, using `‖x^{-s}(1-e^{-x})‖ ≤ x^{1-Re s}`).

Proved here (no `sorry`):
* `dsDensity_half_moment`: `∫_0^∞ ‖ρ_s(u)‖ √u du < ∞` (mean value theorem for `u ≥ 2`);
* `dsMix`: the `MeasMix` with density `ρ_s`;
* `dsDensity_laplace`: `∫_0^∞ ρ_s(u) e^{-uy} du = y^{-s}(1 - e^{-y})` for `y > 0`;
* `dsMix_f`: `(dsMix s _ _).f x = x^{-s}(1 - e^{-x})` for `x > 0`;
* `ds_norm_bounds`: `(1 - e^{-1}) x^{-Re s} ≤ ‖D_s(x)‖ ≤ x^{-Re s}` for `x ≥ 1`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-- The density `ρ_s(u) = Γ(s)⁻¹ (u^{s-1} - 1_{u>1} (u-1)^{s-1})`. -/
def dsDensity (s : ℂ) (u : ℝ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ((u : ℂ) ^ (s - 1) - (Ioi (1 : ℝ)).indicator (fun v => ((v - 1 : ℝ) : ℂ) ^ (s - 1)) u)

lemma dsDensity_measurable (s : ℂ) : Measurable (dsDensity s) := by
  unfold dsDensity
  refine measurable_const.mul (Measurable.sub ?_ ?_)
  · exact Complex.measurable_ofReal.pow_const _
  · exact Measurable.indicator ((Complex.measurable_ofReal.comp (measurable_id.sub_const 1)).pow_const _) measurableSet_Ioi

/-- Mean value bound `‖u^{s-1} - (u-1)^{s-1}‖ ≤ ‖s-1‖ (u-1)^{Re s - 2}` for `u > 1`. -/
private lemma ds_cpow_sub_le {s : ℂ} (hs1 : s.re < 1) {u : ℝ} (hu : 1 < u) :
    ‖(u : ℂ) ^ (s - 1) - ((u - 1 : ℝ) : ℂ) ^ (s - 1)‖ ≤ ‖s - 1‖ * (u - 1) ^ (s.re - 2) := by
  have hderiv : ∀ t ∈ Icc (u - 1) u, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (s - 1))
      ((s - 1) * (t : ℂ) ^ (s - 1 - 1)) (Icc (u - 1) u) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    exact ((Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr htpos)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (u - 1) u, ‖(s - 1) * (t : ℂ) ^ (s - 1 - 1)‖ ≤ ‖s - 1‖ * (u - 1) ^ (s.re - 2) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    gcongr
    have : (s - 1 - 1).re = s.re - 2 := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hb u ⟨by linarith, le_rfl⟩
  simpa using this


private lemma ds_norm_le_small (s : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖dsDensity s u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ *
      (u ^ (s.re - 1) + (Ioi (1 : ℝ)).indicator (fun v => (v - 1) ^ (s.re - 1)) u) := by
  unfold dsDensity
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_))
    (norm_nonneg _)
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
  rw [norm_indicator_eq_indicator_norm]
  by_cases h : u ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h]
    have : 0 < u - 1 := by simp at h; linarith
    simp only [Complex.norm_cpow_eq_rpow_re_of_pos this, Complex.sub_re, Complex.one_re]
    exact le_rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h]

private lemma ds_norm_le_large {s : ℂ} (hs1 : s.re < 1) {u : ℝ} (hu : 2 ≤ u) :
    ‖dsDensity s u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ * ‖s - 1‖ * 2 ^ (2 - s.re) * u ^ (s.re - 2) := by
  have h1 : 1 < u := by linarith
  unfold dsDensity
  rw [indicator_of_mem (show u ∈ Ioi (1:ℝ) from h1), norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ds_cpow_sub_le hs1 h1).trans ?_)
    (norm_nonneg (Complex.Gamma s)⁻¹)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (s - 1))
  have hle : u / 2 ≤ u - 1 := by linarith
  calc (u - 1) ^ (s.re - 2) ≤ (u / 2) ^ (s.re - 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hle (by linarith)
    _ = 2 ^ (2 - s.re) * u ^ (s.re - 2) := by
        rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, mul_comm,
          ← Real.rpow_neg (by norm_num), neg_sub]

private lemma ds_rpow_integrableOn_Ioc {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ r) (Ioc a b) := by
  rcases le_or_gt a b with hab | hab
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (intervalIntegral.intervalIntegrable_rpow' hr)
  · rw [Ioc_eq_empty (not_lt.mpr hab.le)]; exact integrableOn_empty

private lemma ds_shift_integrableOn {r : ℝ} (hr : -1 < r) :
    IntegrableOn ((Ioi (1 : ℝ)).indicator (fun v => (v - 1) ^ r)) (Ioc 0 2) := by
  have hm : Measurable fun v : ℝ => (v - 1) ^ r := (measurable_id.sub_const 1).pow_const _
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi (1 : ℝ) ∩ Ioc 0 2 = Ioc 1 2 := by
    ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [hset]
  have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1)).comp_sub_right 1
  simp only [zero_add, show (1:ℝ) + 1 = 2 by norm_num] at this
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp this

theorem dsDensity_half_moment {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    IntegrableOn (fun u => ‖dsDensity s u‖ * Real.sqrt u) (Ioi 0) := by
  have hmeas : Measurable fun u => ‖dsDensity s u‖ * Real.sqrt u :=
    (dsDensity_measurable s).norm.mul Real.continuous_sqrt.measurable
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · -- near zero and near one
    have hint : IntegrableOn (fun u : ℝ => (‖(Complex.Gamma s)⁻¹‖ * Real.sqrt 2) *
        (u ^ (s.re - 1) + (Ioi (1 : ℝ)).indicator (fun v => (v - 1) ^ (s.re - 1)) u)) (Ioc 0 2) :=
      ((ds_rpow_integrableOn_Ioc (by linarith) 0 2).add (ds_shift_integrableOn (by linarith))).const_mul _
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have hsq : Real.sqrt u ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hu.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensity s u‖ * Real.sqrt u ≤ (‖(Complex.Gamma s)⁻¹‖ *
          (u ^ (s.re - 1) + (Ioi (1 : ℝ)).indicator (fun v => (v - 1) ^ (s.re - 1)) u)) * Real.sqrt 2 := by
          exact mul_le_mul (ds_norm_le_small s hu.1) hsq (Real.sqrt_nonneg _)
            (mul_nonneg (norm_nonneg _) (add_nonneg (Real.rpow_nonneg hu.1.le _)
              (indicator_nonneg (fun v hv => Real.rpow_nonneg (by simp at hv; linarith) _) _)))
      _ = _ := by ring
  · have hint : IntegrableOn (fun u : ℝ => (‖(Complex.Gamma s)⁻¹‖ * ‖s - 1‖ * 2 ^ (2 - s.re)) *
        u ^ (s.re - 3 / 2)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu' : (2:ℝ) ≤ u := le_of_lt hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensity s u‖ * Real.sqrt u
        ≤ (‖(Complex.Gamma s)⁻¹‖ * ‖s - 1‖ * 2 ^ (2 - s.re) * u ^ (s.re - 2)) * u ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (ds_norm_le_large (by linarith) hu') (Real.sqrt_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hu0]
          congr 2; ring


/-- The model mixture of one zero. -/
def dsMix (s : ℂ) (hs : 0 < s.re) (hs1 : s.re < 1 / 2) : MeasMix where
  w := dsDensity s
  meas := (dsDensity_measurable s).aestronglyMeasurable
  half_moment := dsDensity_half_moment hs hs1

private lemma ds_integrableOn {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    IntegrableOn (dsDensity s) (Ioi 0) := by
  have hm := (dsDensity_measurable s).aestronglyMeasurable (μ := volume)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · refine ((ds_rpow_integrableOn_Ioc (r := s.re - 1) (by linarith) 0 1).const_mul
      ‖(Complex.Gamma s)⁻¹‖).mono' hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have h := ds_norm_le_small s hu.1
    rwa [indicator_of_notMem (show u ∉ Ioi (1:ℝ) by simp; exact hu.2), add_zero] at h
  · refine ((dsDensity_half_moment hs hs1).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have : (1:ℝ) ≤ Real.sqrt u := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (le_of_lt hu)
    calc ‖dsDensity s u‖ = ‖dsDensity s u‖ * 1 := (mul_one _).symm
      _ ≤ ‖dsDensity s u‖ * Real.sqrt u := mul_le_mul_of_nonneg_left this (norm_nonneg _)

private lemma ds_exp_norm_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma ds_laplace_integrable {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) {y : ℝ}
    (hy : 0 ≤ y) :
    IntegrableOn (fun u => dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (Ioi 0) := by
  refine (ds_integrableOn hs hs1).norm.mono' ?_ ?_
  · exact ((dsDensity_measurable s).mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul]
    calc ‖dsDensity s u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensity s u‖ * 1 :=
          mul_le_mul_of_nonneg_left (ds_exp_norm_le hu hy) (norm_nonneg _)
      _ = _ := mul_one _

private lemma ds_integrable_of_integral_ne {f : ℝ → ℂ} {S : Set ℝ}
    (h : ∫ u in S, f u ≠ 0) : IntegrableOn f S := by
  by_contra h'
  exact h (integral_undef h')

private lemma ds_one_div_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (1 / (y : ℂ)) ^ s = (y : ℂ) ^ (-s) := by
  rw [one_div, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]

/-- The Laplace transform of the density. -/
theorem dsDensity_laplace {s : ℂ} (hs : 0 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ u in Ioi 0, dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ) =
      (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) := by
  set A : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * Complex.exp (-((y : ℂ) * u)) with hAdef
  set B : ℝ → ℂ := fun u => (Ioi (1 : ℝ)).indicator (fun v => ((v - 1 : ℝ) : ℂ) ^ (s - 1)) u *
    Complex.exp (-((y : ℂ) * u)) with hBdef
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have hA : ∫ u in Ioi 0, A u = (1 / (y : ℂ)) ^ s * Complex.Gamma s :=
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hy
  have hB : ∫ u in Ioi 0, B u = Complex.exp (-(y : ℂ)) * ((1 / (y : ℂ)) ^ s * Complex.Gamma s) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)]
    · rw [← integral_add_right_eq_self B 1]
      have : (fun t : ℝ => B (t + 1)) =
          (Ioi (0 : ℝ)).indicator (fun t => Complex.exp (-(y : ℂ)) * A t) := by
        funext t
        simp only [hBdef, hAdef]
        by_cases ht : t ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem ht, indicator_of_mem (show t + 1 ∈ Ioi (1:ℝ) by simp at ht ⊢; linarith)]
          simp only [add_sub_cancel_right, Complex.ofReal_add, Complex.ofReal_one]
          rw [show -((y:ℂ) * (t + 1)) = -(y:ℂ) + -((y:ℂ) * t) by ring, Complex.exp_add]
          ring
        · rw [indicator_of_notMem ht, indicator_of_notMem (show t + 1 ∉ Ioi (1:ℝ) by simp at ht ⊢; linarith)]
          simp
      rw [this, integral_indicator measurableSet_Ioi, integral_const_mul, hA]
    · have : u ∉ Ioi (1:ℝ) := fun h => hu (by simp at h ⊢; linarith)
      simp only [hBdef, indicator_of_notMem this, zero_mul]
  have hne : (1 / (y : ℂ)) ^ s * Complex.Gamma s ≠ 0 := by
    refine mul_ne_zero ?_ hG
    rw [ds_one_div_cpow hy]
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; rw [neg_eq_zero] at h; rw [h] at hs; simp at hs)).mpr
      (Complex.ofReal_ne_zero.mpr hy.ne')
  have hAi : IntegrableOn A (Ioi 0) := ds_integrable_of_integral_ne (by rw [hA]; exact hne)
  have hBi : IntegrableOn B (Ioi 0) := ds_integrable_of_integral_ne (by
    rw [hB]; exact mul_ne_zero (Complex.exp_ne_zero _) hne)
  have hpt : (fun u => dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) =
      fun u => (Complex.Gamma s)⁻¹ * (A u - B u) := by
    funext u
    simp only [dsDensity, hAdef, hBdef, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [mul_comm (u:ℂ) (y:ℂ)]
    ring
  rw [hpt, integral_const_mul, integral_sub hAi hBi, hA, hB, ds_one_div_cpow hy,
    Complex.ofReal_exp, Complex.ofReal_neg]
  field_simp


private lemma ds_model_tendsto_zero {s : ℂ} (hs1 : s.re < 1) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ (-s) * (1 - Real.exp (-y))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ => y ^ (1 - s.re)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 - s.re) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 < y := hy
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show (1 : ℂ) - (Real.exp (-y) : ℂ) = ((1 - Real.exp (-y) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)])]
  have h1 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  calc y ^ (-s).re * (1 - Real.exp (-y)) ≤ y ^ (-s).re * y :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)
    _ = y ^ (1 - s.re) := by
        rw [Complex.neg_re, show 1 - s.re = -s.re + 1 by ring, Real.rpow_add hy, Real.rpow_one]

private lemma ds_integral_eq_zero {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    ∫ u in Ioi 0, dsDensity s u = 0 := by
  have hT : Tendsto (fun y : ℝ => ∫ u in Ioi 0, dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, dsDensity s u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖dsDensity s u‖) ?_ ?_
      (ds_integrableOn hs hs1).norm ?_
    · exact Eventually.of_forall fun y => ((dsDensity_measurable s).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [norm_mul]
      calc ‖dsDensity s u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensity s u‖ * 1 :=
            mul_le_mul_of_nonneg_left (ds_exp_norm_le hu (le_of_lt hy)) (norm_nonneg _)
        _ = _ := mul_one _
    · refine Eventually.of_forall fun u => ?_
      have hc : Continuous fun y : ℝ => dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
  have hT' : Tendsto (fun y : ℝ => ∫ u in Ioi 0, dsDensity s u * ((Real.exp (-(u * y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    refine (ds_model_tendsto_zero (s := s) (by linarith)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (dsDensity_laplace hs hy).symm
  exact tendsto_nhds_unique hT hT'

/-- The model term `D_s(x) = x^{-s}(1 - e^{-x})` is the mixture `dsMix`. -/
theorem dsMix_f {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) {x : ℝ} (hx : 0 < x) :
    (dsMix s hs hs1).f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) := by
  have hpt : (fun u => (dsMix s hs hs1).w u * g (u * x)) =
      fun u => dsDensity s u * ((Real.exp (-(u * x)) : ℝ) : ℂ) - dsDensity s u := by
    funext u
    simp only [dsMix, g]
    push_cast
    ring
  rw [MeasMix.f, hpt, integral_sub (ds_laplace_integrable hs hs1 hx.le) (ds_integrableOn hs hs1),
    ds_integral_eq_zero hs hs1, sub_zero, dsDensity_laplace hs hx]

/-- Two-sided bounds on `‖D_s(x)‖` for `x ≥ 1`. -/
theorem ds_norm_bounds {s : ℂ} (_hs : 0 < s.re) {x : ℝ} (hx : 1 ≤ x) :
    (1 - Real.exp (-1)) * x ^ (-s.re) ≤ ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x))‖ ∧
      ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x))‖ ≤ x ^ (-s.re) := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 ≤ 1 - Real.exp (-x) := by linarith
  have hnorm : ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x))‖ = x ^ (-s.re) * (1 - Real.exp (-x)) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (1 : ℂ) - (Real.exp (-x) : ℂ) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos, Complex.neg_re]
  have hr : 0 < x ^ (-s.re) := Real.rpow_pos_of_pos hx0 _
  rw [hnorm]
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  · calc x ^ (-s.re) * (1 - Real.exp (-x)) ≤ x ^ (-s.re) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-x)]) hr.le
      _ = _ := mul_one _

end RiemannLab
