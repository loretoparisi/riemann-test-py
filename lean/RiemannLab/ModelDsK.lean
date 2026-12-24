import RiemannLab.ModelDs

/-!
# The model term `x^{-s}(1 - e^{-x})^K` as a continuous Laplace mixture

For `K ≥ 1` and `0 < Re s < 1/2`, `D_{s,K}(x) = x^{-s}(1 - e^{-x})^K` is a continuous Laplace
mixture (`MeasMix`) with density

  `ρ_{s,K}(u) = Γ(s)⁻¹ Σ_{j=0}^{K} (-1)^j C(K,j) 1_{u>j} (u-j)^{s-1}`.

Indeed `∫_j^∞ (u-j)^{s-1} e^{-ux} du = e^{-jx} Γ(s) x^{-s}`, and the binomial theorem gives
`Σ_j (-1)^j C(K,j) e^{-jx} = (1 - e^{-x})^K`. Since `Σ_j (-1)^j C(K,j) = 0`, the mean value
theorem gives `‖ρ_{s,K}(u)‖ ≤ C (u-K)^{Re s - 2}` for `u > K`, so the half-moment is finite.
For `K = 1` the density agrees with `dsDensity` on `(0, ∞)`.

**Proved here (no `sorry`).** `dsDensityK_measurable`, `dsDensityK_one`,
`dsDensityK_half_moment`, `dsMixK`, `dsDensityK_laplace`, `dsMixK_f`, `dsK_norm_bounds`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-- The density `ρ_{s,K}(u) = Γ(s)⁻¹ Σ_{j ≤ K} (-1)^j C(K,j) 1_{u>j} (u-j)^{s-1}`. -/
def dsDensityK (s : ℂ) (K : ℕ) (u : ℝ) : ℂ :=
  (Complex.Gamma s)⁻¹ * ∑ j ∈ Finset.range (K + 1),
    ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
      (Ioi (j : ℝ)).indicator (fun v => ((v - j : ℝ) : ℂ) ^ (s - 1)) u

lemma dsDensityK_measurable (s : ℂ) (K : ℕ) : Measurable (dsDensityK s K) := by
  unfold dsDensityK
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_)
  exact Measurable.indicator
    ((Complex.measurable_ofReal.comp (measurable_id.sub_const _)).pow_const _) measurableSet_Ioi

/-- For `K = 1` the density is `dsDensity` on `(0, ∞)`. -/
lemma dsDensityK_one (s : ℂ) {u : ℝ} (hu : 0 < u) : dsDensityK s 1 u = dsDensity s u := by
  unfold dsDensityK dsDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    pow_zero, pow_one, Nat.choose_self, Nat.choose_zero_right, sub_zero, one_mul]
  rw [indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu)]
  ring

/-- Binomial theorem: `Σ_j (-1)^j C(K,j) z^j = (1 - z)^K`. -/
private lemma dsK_binom (z : ℂ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * z ^ j = (1 - z) ^ K := by
  rw [show (1 : ℂ) - z = -z + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]; ring

private lemma dsK_coef_sum {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) = 0 := by
  have := dsK_binom 1 K
  simp only [one_pow, mul_one, sub_self] at this
  rw [this, zero_pow (by omega)]

private lemma dsK_term_norm (s : ℂ) (a u : ℝ) :
    ‖(Ioi a).indicator (fun v => ((v - a : ℝ) : ℂ) ^ (s - 1)) u‖ =
      (Ioi a).indicator (fun v => (v - a) ^ (s.re - 1)) u := by
  by_cases h : u ∈ Ioi a
  · have : 0 < u - a := by simp at h; linarith
    rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_cpow_eq_rpow_re_of_pos this]
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]

/-- The local dominating function `Σ_j C(K,j) 1_{u>j} (u-j)^{Re s - 1}`. -/
private def dsK_dom (s : ℂ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    (K.choose j : ℝ) * (Ioi (j : ℝ)).indicator (fun v => (v - j) ^ (s.re - 1)) u

private lemma dsK_dom_nonneg (s : ℂ) (K : ℕ) (u : ℝ) : 0 ≤ dsK_dom s K u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (indicator_nonneg (fun v hv => Real.rpow_nonneg (by simp at hv; linarith) _) _)

private lemma dsK_norm_le (s : ℂ) (K : ℕ) (u : ℝ) :
    ‖dsDensityK s K u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ * dsK_dom s K u := by
  unfold dsDensityK dsK_dom
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, dsK_term_norm]
  simp

private lemma dsK_shift_integrableOn {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntegrableOn ((Ioi a).indicator (fun v => (v - a) ^ r)) (Ioc 0 b) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  have hsub : Ioi a ∩ Ioc 0 b ⊆ Ioc a (max a b) :=
    fun v hv => ⟨hv.1, hv.2.2.trans (le_max_right _ _)⟩
  refine IntegrableOn.mono_set ?_ hsub
  have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := max a b - a)).comp_sub_right a
  simp only [zero_add, sub_add_cancel] at this
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left _ _)).mp this

private lemma dsK_dom_integrableOn {s : ℂ} (hs : 0 < s.re) (K : ℕ) (b : ℝ) :
    IntegrableOn (dsK_dom s K) (Ioc 0 b) := by
  unfold dsK_dom
  exact integrable_finsetSum _ fun j _ => (dsK_shift_integrableOn (by linarith) _ _).const_mul _

/-- Mean value bound `‖u^{s-1} - (u-a)^{s-1}‖ ≤ ‖s-1‖ (u-a)^{Re s - 2} a`. -/
private lemma dsK_cpow_sub_le {s : ℂ} (hs1 : s.re < 1) {u a : ℝ} (ha : 0 ≤ a) (hua : 0 < u - a) :
    ‖(u : ℂ) ^ (s - 1) - ((u - a : ℝ) : ℂ) ^ (s - 1)‖ ≤ ‖s - 1‖ * (u - a) ^ (s.re - 2) * a := by
  have hderiv : ∀ t ∈ Icc (u - a) u, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (s - 1))
      ((s - 1) * (t : ℂ) ^ (s - 1 - 1)) (Icc (u - a) u) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr htpos)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (u - a) u,
      ‖(s - 1) * (t : ℂ) ^ (s - 1 - 1)‖ ≤ ‖s - 1‖ * (u - a) ^ (s.re - 2) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    gcongr
    have : (s - 1 - 1).re = s.re - 2 := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hua ht.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hb u ⟨by linarith, le_rfl⟩
  simpa using this

private lemma dsK_eq_large {s : ℂ} {K : ℕ} (hK : 1 ≤ K) {u : ℝ} (hu : (K : ℝ) < u) :
    dsDensityK s K u = (Complex.Gamma s)⁻¹ * ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (((u - j : ℝ) : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1)) := by
  unfold dsDensityK
  congr 1
  have hsum : ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
      (Ioi (j : ℝ)).indicator (fun v => ((v - j : ℝ) : ℂ) ^ (s - 1)) u =
      ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
        ((u - j : ℝ) : ℂ) ^ (s - 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (j : ℝ) ≤ K := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
    rw [indicator_of_mem (show u ∈ Ioi (j:ℝ) by simp only [mem_Ioi]; linarith)]
  rw [hsum]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, dsK_coef_sum hK, zero_mul, sub_zero]

private lemma dsK_norm_le_large {s : ℂ} (hs1 : s.re < 1) {K : ℕ} (hK : 1 ≤ K) {u : ℝ}
    (hu : 2 * (K : ℝ) ≤ u) :
    ‖dsDensityK s K u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ * (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) *
      (‖s - 1‖ * 2 ^ (2 - s.re) * K) * u ^ (s.re - 2) := by
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hu0 : 0 < u := by linarith
  rw [dsK_eq_large hK (by linarith), norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [norm_mul, norm_sub_rev]
  have hnc : ‖(-1 : ℂ) ^ j * (K.choose j : ℂ)‖ = (K.choose j : ℝ) := by simp
  rw [hnc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (dsK_cpow_sub_le hs1 hj0 (by linarith)).trans ?_
  have hle : u / 2 ≤ u - j := by linarith
  have hpow : (u - j) ^ (s.re - 2) ≤ 2 ^ (2 - s.re) * u ^ (s.re - 2) := by
    calc (u - j) ^ (s.re - 2) ≤ (u / 2) ^ (s.re - 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hle (by linarith)
      _ = 2 ^ (2 - s.re) * u ^ (s.re - 2) := by
          rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by norm_num), neg_sub]
  calc ‖s - 1‖ * (u - j) ^ (s.re - 2) * j
      ≤ ‖s - 1‖ * (2 ^ (2 - s.re) * u ^ (s.re - 2)) * K := by gcongr
    _ = _ := by ring

/-- The half-moment `∫_0^∞ ‖ρ_{s,K}(u)‖ √u du` is finite. -/
theorem dsDensityK_half_moment {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    IntegrableOn (fun u => ‖dsDensityK s K u‖ * Real.sqrt u) (Ioi 0) := by
  have hmeas : Measurable fun u => ‖dsDensityK s K u‖ * Real.sqrt u :=
    (dsDensityK_measurable s K).norm.mul Real.continuous_sqrt.measurable
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 * K by positivity)]
  refine IntegrableOn.union ?_ ?_
  · have hint := (dsK_dom_integrableOn hs K (2 * K)).const_mul
      (‖(Complex.Gamma s)⁻¹‖ * Real.sqrt (2 * K))
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have hsq : Real.sqrt u ≤ Real.sqrt (2 * K) := Real.sqrt_le_sqrt hu.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensityK s K u‖ * Real.sqrt u
        ≤ (‖(Complex.Gamma s)⁻¹‖ * dsK_dom s K u) * Real.sqrt (2 * K) :=
          mul_le_mul (dsK_norm_le s K u) hsq (Real.sqrt_nonneg _)
            (mul_nonneg (norm_nonneg _) (dsK_dom_nonneg s K u))
      _ = _ := by ring
  · have hint : IntegrableOn (fun u : ℝ => (‖(Complex.Gamma s)⁻¹‖ *
        (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) * (‖s - 1‖ * 2 ^ (2 - s.re) * K)) *
        u ^ (s.re - 3 / 2)) (Ioi (2 * K)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul _
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu' : 2 * (K : ℝ) ≤ u := le_of_lt hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensityK s K u‖ * Real.sqrt u
        ≤ (‖(Complex.Gamma s)⁻¹‖ * (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) *
            (‖s - 1‖ * 2 ^ (2 - s.re) * K) * u ^ (s.re - 2)) * u ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (dsK_norm_le_large (by linarith) hK hu')
            (Real.sqrt_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hu0]
          congr 2; ring

/-- The continuous Laplace mixture with density `ρ_{s,K}`. -/
def dsMixK (s : ℂ) (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2) : MeasMix where
  w := dsDensityK s K
  meas := (dsDensityK_measurable s K).aestronglyMeasurable
  half_moment := dsDensityK_half_moment K hK hs hs1

private lemma dsK_integrable_of_integral_ne {f : ℝ → ℂ} {S : Set ℝ}
    (h : ∫ u in S, f u ≠ 0) : IntegrableOn f S := by
  by_contra h'
  exact h (integral_undef h')

private lemma dsK_one_div_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (1 / (y : ℂ)) ^ s = (y : ℂ) ^ (-s) := by
  have harg : (y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm
  rw [one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg]

private lemma dsK_shift_laplace {s : ℂ} (hs : 0 < s.re) {y : ℝ} (hy : 0 < y) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ u in Ioi 0, (Ioi a).indicator (fun v => ((v - a : ℝ) : ℂ) ^ (s - 1)) u *
      Complex.exp (-((y : ℂ) * u)) =
      Complex.exp (-(y : ℂ) * a) * ((1 / (y : ℂ)) ^ s * Complex.Gamma s) := by
  set A : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * Complex.exp (-((y : ℂ) * u)) with hAdef
  set B : ℝ → ℂ := fun u => (Ioi a).indicator (fun v => ((v - a : ℝ) : ℂ) ^ (s - 1)) u *
    Complex.exp (-((y : ℂ) * u)) with hBdef
  have hA : ∫ u in Ioi 0, A u = (1 / (y : ℂ)) ^ s * Complex.Gamma s :=
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hy
  show ∫ u in Ioi 0, B u = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)]
  · rw [← integral_add_right_eq_self B a]
    have : (fun t : ℝ => B (t + a)) =
        (Ioi (0 : ℝ)).indicator (fun t => Complex.exp (-(y : ℂ) * a) * A t) := by
      funext t
      simp only [hBdef, hAdef]
      by_cases ht : t ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem ht,
          indicator_of_mem (show t + a ∈ Ioi a by simp at ht ⊢; linarith)]
        simp only [add_sub_cancel_right, Complex.ofReal_add]
        rw [show -((y:ℂ) * (t + a)) = -(y:ℂ) * a + -((y:ℂ) * t) by ring, Complex.exp_add]
        ring
      · rw [indicator_of_notMem ht,
          indicator_of_notMem (show t + a ∉ Ioi a by simp at ht ⊢; linarith)]
        simp
    rw [this, integral_indicator measurableSet_Ioi, integral_const_mul, hA]
  · have : u ∉ Ioi a := fun h => hu (by simp at h ⊢; linarith)
    simp only [hBdef, indicator_of_notMem this, zero_mul]

/-- `∫_0^∞ ρ_{s,K}(u) e^{-uy} du = y^{-s}(1 - e^{-y})^K` for `y > 0`. -/
theorem dsDensityK_laplace {s : ℂ} (K : ℕ) (hs : 0 < s.re) {y : ℝ} (hy : 0 < y) :
    ∫ u in Ioi (0 : ℝ), dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ) =
      (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) ^ K := by
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have hne : (1 / (y : ℂ)) ^ s * Complex.Gamma s ≠ 0 := by
    refine mul_ne_zero ?_ hG
    rw [dsK_one_div_cpow hy]
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; rw [neg_eq_zero] at h; rw [h] at hs; simp at hs)).mpr
      (Complex.ofReal_ne_zero.mpr hy.ne')
  have hterm : ∀ j : ℕ, ∫ u in Ioi 0,
      (Ioi (j:ℝ)).indicator (fun v => ((v - j : ℝ) : ℂ) ^ (s - 1)) u *
        Complex.exp (-((y : ℂ) * u)) =
      Complex.exp (-(y : ℂ) * j) * ((1 / (y : ℂ)) ^ s * Complex.Gamma s) :=
    fun j => dsK_shift_laplace hs hy (Nat.cast_nonneg j)
  have hint : ∀ j : ℕ, IntegrableOn (fun u =>
      (Ioi (j:ℝ)).indicator (fun v => ((v - j : ℝ) : ℂ) ^ (s - 1)) u *
        Complex.exp (-((y : ℂ) * u))) (Ioi 0) := fun j =>
    dsK_integrable_of_integral_ne (by rw [hterm j]; exact mul_ne_zero (Complex.exp_ne_zero _) hne)
  have hpt : (fun u => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) =
      fun u => (Complex.Gamma s)⁻¹ * ∑ j ∈ Finset.range (K + 1),
        ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
          ((Ioi (j:ℝ)).indicator (fun v => ((v - j : ℝ) : ℂ) ^ (s - 1)) u *
            Complex.exp (-((y : ℂ) * u))) := by
    funext u
    simp only [dsDensityK, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [mul_comm (u:ℂ) (y:ℂ), mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hpt, integral_const_mul, integral_finsetSum _ (fun j _ => (hint j).const_mul _)]
  simp_rw [integral_const_mul, hterm]
  have hsum : ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
      (Complex.exp (-(y : ℂ) * j) * ((1 / (y : ℂ)) ^ s * Complex.Gamma s)) =
      (∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) *
        Complex.exp (-(y : ℂ)) ^ j) * ((1 / (y : ℂ)) ^ s * Complex.Gamma s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -(y:ℂ) * j = j * -(y:ℂ) by ring, Complex.exp_nat_mul]
    ring
  rw [hsum, dsK_binom, dsK_one_div_cpow hy, Complex.ofReal_exp, Complex.ofReal_neg]
  field_simp

private lemma dsK_integrableOn {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    IntegrableOn (dsDensityK s K) (Ioi 0) := by
  have hm := (dsDensityK_measurable s K).aestronglyMeasurable (μ := volume)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · refine ((dsK_dom_integrableOn hs K 1).const_mul ‖(Complex.Gamma s)⁻¹‖).mono' hm.restrict ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun u _ => dsK_norm_le s K u)
  · refine ((dsDensityK_half_moment K hK hs hs1).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have : (1:ℝ) ≤ Real.sqrt u := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (le_of_lt hu)
    calc ‖dsDensityK s K u‖ = ‖dsDensityK s K u‖ * 1 := (mul_one _).symm
      _ ≤ ‖dsDensityK s K u‖ * Real.sqrt u := mul_le_mul_of_nonneg_left this (norm_nonneg _)

private lemma dsK_exp_norm_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma dsK_laplace_integrable {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 1 / 2) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (Ioi 0) := by
  refine (dsK_integrableOn hK hs hs1).norm.mono' ?_ ?_
  · exact ((dsDensityK_measurable s K).mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul]
    calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
          mul_le_mul_of_nonneg_left (dsK_exp_norm_le hu hy) (norm_nonneg _)
      _ = _ := mul_one _

private lemma dsK_model_tendsto_zero {s : ℂ} (hs1 : s.re < 1) {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) ^ K) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ => y ^ (1 - s.re)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 - s.re) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : 0 < y := hy
  have h0 : 0 ≤ 1 - Real.exp (-y) := by
    linarith [Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show (1 : ℂ) - (Real.exp (-y) : ℂ) = ((1 - Real.exp (-y) : ℝ) : ℂ) by push_cast; ring,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have h1 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  have hle1 : 1 - Real.exp (-y) ≤ 1 := by linarith [Real.exp_pos (-y)]
  calc y ^ (-s).re * (1 - Real.exp (-y)) ^ K ≤ y ^ (-s).re * y :=
        mul_le_mul_of_nonneg_left ((pow_le_of_le_one h0 hle1 (by omega)).trans h1)
          (Real.rpow_nonneg hy.le _)
    _ = y ^ (1 - s.re) := by
        rw [Complex.neg_re, show 1 - s.re = -s.re + 1 by ring, Real.rpow_add hy, Real.rpow_one]

private lemma dsK_integral_eq_zero {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 1 / 2) :
    ∫ u in Ioi 0, dsDensityK s K u = 0 := by
  have hT : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, dsDensityK s K u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖dsDensityK s K u‖) ?_ ?_
      (dsK_integrableOn hK hs hs1).norm ?_
    · exact Eventually.of_forall fun y => ((dsDensityK_measurable s K).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [norm_mul]
      calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
            mul_le_mul_of_nonneg_left (dsK_exp_norm_le hu (le_of_lt hy)) (norm_nonneg _)
        _ = _ := mul_one _
    · refine Eventually.of_forall fun u => ?_
      have hc : Continuous fun y : ℝ => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
  have hT' : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (dsK_model_tendsto_zero (s := s) (by linarith) hK).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (dsDensityK_laplace K hs hy).symm
  exact tendsto_nhds_unique hT hT'

/-- The model term `D_{s,K}(x) = x^{-s}(1 - e^{-x})^K` is the mixture `dsMixK`. -/
theorem dsMixK_f {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2) {x : ℝ}
    (hx : 0 < x) :
    (dsMixK s K hK hs hs1).f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K := by
  have hpt : (fun u => (dsMixK s K hK hs hs1).w u * g (u * x)) =
      fun u => dsDensityK s K u * ((Real.exp (-(u * x)) : ℝ) : ℂ) - dsDensityK s K u := by
    funext u
    simp only [dsMixK, g]
    push_cast
    ring
  rw [MeasMix.f, hpt, integral_sub (dsK_laplace_integrable hK hs hs1 hx.le)
    (dsK_integrableOn hK hs hs1), dsK_integral_eq_zero hK hs hs1, sub_zero,
    dsDensityK_laplace K hs hx]

/-- Two-sided bounds on `‖D_{s,K}(x)‖` for `x ≥ 1`. -/
theorem dsK_norm_bounds (s : ℂ) (K : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (1 - Real.exp (-1)) ^ K * x ^ (-s.re) ≤ ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K‖ ∧
      ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K‖ ≤ x ^ (-s.re) := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 ≤ 1 - Real.exp (-x) := by linarith
  have hnorm : ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K‖ =
      x ^ (-s.re) * (1 - Real.exp (-x)) ^ K := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (1 : ℂ) - (Real.exp (-x) : ℂ) = ((1 - Real.exp (-x) : ℝ) : ℂ) by push_cast; ring,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos, Complex.neg_re]
  have hr : 0 < x ^ (-s.re) := Real.rpow_pos_of_pos hx0 _
  rw [hnorm]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) K) hr.le
  · calc x ^ (-s.re) * (1 - Real.exp (-x)) ^ K ≤ x ^ (-s.re) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hpos (by linarith [Real.exp_pos (-x)])) hr.le
      _ = _ := mul_one _

end RiemannLab
