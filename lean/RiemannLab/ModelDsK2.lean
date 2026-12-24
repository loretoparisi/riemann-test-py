import RiemannLab.ModelDsK

/-!
# The model `x^{-s}(1 - e^{-x})^K` for `K ≥ 2` and `0 < Re s < 3/2`

For `K ≥ 2` the coefficients of `ρ_{s,K}(u) = Γ(s)⁻¹ Σ_{j≤K} (-1)^j C(K,j) 1_{u>j}(u-j)^{s-1}`
satisfy `Σ_j (-1)^j C(K,j) = 0` and `Σ_j (-1)^j C(K,j) j = 0`, so the second-order Taylor bound
gives `‖ρ_{s,K}(u)‖ ≤ C u^{Re s - 3}` for `u ≥ 2K`, and the half-moment is finite for
`Re s < 3/2` (`ModelDsK.lean` has `Re s < 1/2` from the first-order bound). On `(0, 1]` only the
`j = 0` term is present.

**Proved here (no `sorry`).** `dsDensityK_norm_le_small`, `dsDensityK_norm_le_large`,
`dsDensityK_integrableOn_Ioc`, `dsDensityK_half_moment2`, `dsMixK2`, `dsMixK2_f`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-! ### Private helpers (copied/adapted from `ModelDsK.lean`) -/

private lemma dsK2_binom (z : ℂ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * z ^ j = (1 - z) ^ K := by
  rw [show (1 : ℂ) - z = -z + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]; ring

private lemma dsK2_coef_sum {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) = 0 := by
  have := dsK2_binom 1 K
  simp only [one_pow, mul_one, sub_self] at this
  rw [this, zero_pow (by omega)]

private lemma dsK2_coef_sum1 {K : ℕ} (hK : 2 ≤ K) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (j : ℂ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℂ)) * ((j + 1 : ℕ) : ℂ) =
        -((n + 1 : ℂ) * ((-1 : ℂ) ^ j * (n.choose j : ℂ))) := by
    intro j _
    have h := Nat.add_one_mul_choose_eq n j
    have h' : ((n + 1 : ℕ) : ℂ) * (n.choose j : ℂ) =
        ((n + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) := by exact_mod_cast h
    push_cast at h' ⊢
    rw [pow_succ]
    linear_combination ((-1 : ℂ) ^ j) * h'
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum,
    dsK2_coef_sum (by omega)]
  simp

private def dsK2_dom (s : ℂ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    (K.choose j : ℝ) * (Ioi (j : ℝ)).indicator (fun v => (v - j) ^ (s.re - 1)) u

private lemma dsK2_term_norm (s : ℂ) (a u : ℝ) :
    ‖(Ioi a).indicator (fun v => ((v - a : ℝ) : ℂ) ^ (s - 1)) u‖ =
      (Ioi a).indicator (fun v => (v - a) ^ (s.re - 1)) u := by
  by_cases h : u ∈ Ioi a
  · have : 0 < u - a := by simp at h; linarith
    rw [indicator_of_mem h, indicator_of_mem h, Complex.norm_cpow_eq_rpow_re_of_pos this]
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]

private lemma dsK2_dom_nonneg (s : ℂ) (K : ℕ) (u : ℝ) : 0 ≤ dsK2_dom s K u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (indicator_nonneg (fun v hv => Real.rpow_nonneg (by simp at hv; linarith) _) _)

private lemma dsK2_norm_le (s : ℂ) (K : ℕ) (u : ℝ) :
    ‖dsDensityK s K u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ * dsK2_dom s K u := by
  unfold dsDensityK dsK2_dom
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, dsK2_term_norm]
  simp

private lemma dsK2_shift_integrableOn {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntegrableOn ((Ioi a).indicator (fun v => (v - a) ^ r)) (Ioc 0 b) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  have hsub : Ioi a ∩ Ioc 0 b ⊆ Ioc a (max a b) :=
    fun v hv => ⟨hv.1, hv.2.2.trans (le_max_right _ _)⟩
  refine IntegrableOn.mono_set ?_ hsub
  have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := max a b - a)).comp_sub_right a
  simp only [zero_add, sub_add_cancel] at this
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left _ _)).mp this

private lemma dsK2_dom_integrableOn {s : ℂ} (hs : 0 < s.re) (K : ℕ) (b : ℝ) :
    IntegrableOn (dsK2_dom s K) (Ioc 0 b) := by
  unfold dsK2_dom
  exact integrable_finsetSum _ fun j _ => (dsK2_shift_integrableOn (by linarith) _ _).const_mul _

/-- First-order mean value bound with a general bound `M` on `v^{Re w - 2}`. -/
private lemma dsK2_cpow_sub_le (w : ℂ) {u a M : ℝ} (ha : 0 ≤ a) (hua : 0 < u - a)
    (hM : ∀ v ∈ Icc (u - a) u, v ^ (w.re - 2) ≤ M) :
    ‖(u : ℂ) ^ (w - 1) - ((u - a : ℝ) : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ * M * a := by
  have hderiv : ∀ t ∈ Icc (u - a) u, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (w - 1))
      ((w - 1) * (t : ℂ) ^ (w - 1 - 1)) (Icc (u - a) u) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr htpos)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (u - a) u,
      ‖(w - 1) * (t : ℂ) ^ (w - 1 - 1)‖ ≤ ‖w - 1‖ * M := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    gcongr
    have : (w - 1 - 1).re = w.re - 2 := by simp; ring
    rw [this]
    exact hM t (Ico_subset_Icc_self ht)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hb u ⟨by linarith, le_rfl⟩
  simpa using this

private lemma dsK2_rpow_le {r u v : ℝ} (hu : 0 < u) (hv1 : u / 2 ≤ v) (hv2 : v ≤ u) :
    v ^ r ≤ 2 ^ |r| * u ^ r := by
  rcases le_total r 0 with hr | hr
  · calc v ^ r ≤ (u / 2) ^ r := Real.rpow_le_rpow_of_nonpos (by linarith) hv1 hr
      _ = 2 ^ |r| * u ^ r := by
          rw [abs_of_nonpos hr, Real.div_rpow hu.le (by norm_num), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by norm_num)]
  · calc v ^ r ≤ u ^ r := Real.rpow_le_rpow (by linarith) hv2 hr
      _ ≤ 2 ^ |r| * u ^ r := le_mul_of_one_le_left (Real.rpow_nonneg hu.le _)
          (Real.one_le_rpow (by norm_num) (abs_nonneg _))

/-- Second-order Taylor bound for `v ↦ v^{s-1}` at `u`, step `a`. -/
private lemma dsK2_taylor (s : ℂ) {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hau : 2 * a ≤ u) :
    ‖((u - a : ℝ) : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1) + (a : ℂ) * ((s - 1) * (u : ℂ) ^ (s - 1 - 1))‖
      ≤ ‖s - 1‖ * (‖s - 1 - 1‖ * (2 ^ |s.re - 3| * u ^ (s.re - 3))) * a * a := by
  set D : ℂ := (s - 1) * (u : ℂ) ^ (s - 1 - 1) with hD
  set φ : ℝ → ℂ := fun t => ((u - t : ℝ) : ℂ) ^ (s - 1) + (t : ℂ) * D with hφ
  set φ' : ℝ → ℂ := fun t => -((s - 1) * ((u - t : ℝ) : ℂ) ^ (s - 1 - 1)) + D with hφ'
  have hderiv : ∀ t ∈ Icc 0 a, HasDerivWithinAt φ (φ' t) (Icc 0 a) t := by
    intro t ht
    have hpos : 0 < u - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (s - 1))
        ((s - 1) * ((u - t : ℝ) : ℂ) ^ (s - 1 - 1)) (u - t) :=
      (Complex.hasStrictDerivAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hpos)).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => u - t) (-1) t := (hasDerivAt_id t).const_sub u
    have h3 := h1.scomp t h2
    have h4 : HasDerivAt (fun t : ℝ => (t : ℂ) * D) (((1 : ℝ) : ℂ) * D) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const D
    have h5 := (h3.add h4).hasDerivWithinAt (s := Icc 0 a)
    convert h5 using 1
    case e'_8 => rfl
    case e'_9 => simp only [hφ', neg_smul, one_smul, Complex.ofReal_one, one_mul]
  have hbound : ∀ t ∈ Ico 0 a,
      ‖φ' t‖ ≤ ‖s - 1‖ * (‖s - 1 - 1‖ * (2 ^ |s.re - 3| * u ^ (s.re - 3))) * a := by
    intro t ht
    have hpos : 0 < u - t := by linarith [ht.2]
    have heq : φ' t = (s - 1) * ((u : ℂ) ^ (s - 1 - 1) - ((u - t : ℝ) : ℂ) ^ (s - 1 - 1)) := by
      simp only [hφ', hD]; ring
    rw [heq, norm_mul, mul_assoc]
    gcongr
    have hM : ∀ v ∈ Icc (u - t) u, v ^ ((s - 1).re - 2) ≤ 2 ^ |s.re - 3| * u ^ (s.re - 3) := by
      intro v hv
      have : (s - 1).re - 2 = s.re - 3 := by simp; ring
      rw [this]
      exact dsK2_rpow_le hu (by linarith [hv.1, ht.2]) hv.2
    calc _ ≤ ‖s - 1 - 1‖ * (2 ^ |s.re - 3| * u ^ (s.re - 3)) * t :=
          dsK2_cpow_sub_le (s - 1) ht.1 hpos hM
      _ ≤ _ := by
          gcongr
          exact ht.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound a ⟨ha, le_rfl⟩
  have he : φ a - φ 0 =
      ((u - a : ℝ) : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1) + (a : ℂ) * D := by
    simp only [hφ, sub_zero, Complex.ofReal_zero, zero_mul, add_zero]; ring
  rw [he, sub_zero] at this
  exact this

theorem dsDensityK_norm_le_small (s : ℂ) (K : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ‖dsDensityK s K u‖ ≤ ‖(Complex.Gamma s)⁻¹‖ * u ^ (s.re - 1) := by
  have hrest : ∑ j ∈ Finset.range K, ((-1 : ℂ) ^ (j + 1) * (K.choose (j + 1) : ℂ)) *
      (Ioi ((j + 1 : ℕ) : ℝ)).indicator (fun v => ((v - (j + 1 : ℕ) : ℝ) : ℂ) ^ (s - 1)) u = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have : u ∉ Ioi ((j + 1 : ℕ) : ℝ) := by
      simp only [mem_Ioi, not_lt]; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    rw [indicator_of_notMem this, mul_zero]
  have heq : dsDensityK s K u = (Complex.Gamma s)⁻¹ * (u : ℂ) ^ (s - 1) := by
    unfold dsDensityK
    rw [Finset.sum_range_succ', hrest, zero_add,
      indicator_of_mem (show u ∈ Ioi ((0 : ℕ) : ℝ) by simpa using hu)]
    simp
  rw [heq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

theorem dsDensityK_norm_le_large (s : ℂ) {K : ℕ} (hK : 2 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ, 2 * (K : ℝ) ≤ u → ‖dsDensityK s K u‖ ≤ C * u ^ (s.re - 3) := by
  refine ⟨‖(Complex.Gamma s)⁻¹‖ * ((∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * j * j) *
    (‖s - 1‖ * ‖s - 1 - 1‖ * 2 ^ |s.re - 3|)), by positivity, fun u hu => ?_⟩
  have hK1 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hu0 : 0 < u := by linarith
  set D : ℂ := (s - 1) * (u : ℂ) ^ (s - 1 - 1) with hD
  have heq : dsDensityK s K u = (Complex.Gamma s)⁻¹ * ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (((u - j : ℝ) : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1) +
        ((j : ℝ) : ℂ) * D) := by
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
    have h1 : ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (u : ℂ) ^ (s - 1)
        = 0 := by
      rw [← Finset.sum_mul, dsK2_coef_sum (by omega), zero_mul]
    have h2 : ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (((j : ℝ) : ℂ) * D)
        = 0 := by
      rw [Finset.sum_congr rfl (g := fun j => ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * (j : ℂ) * D)
        (fun j _ => by push_cast; ring), ← Finset.sum_mul, dsK2_coef_sum1 hK, zero_mul]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
    ring
  rw [heq, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [norm_mul]
  have hnc : ‖(-1 : ℂ) ^ j * (K.choose j : ℂ)‖ = (K.choose j : ℝ) := by simp
  rw [hnc]
  have ht := dsK2_taylor s hu0 hj0 (by linarith)
  calc (K.choose j : ℝ) * ‖((u - j : ℝ) : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1) + ((j : ℝ) : ℂ) * D‖
      ≤ (K.choose j : ℝ) *
          (‖s - 1‖ * (‖s - 1 - 1‖ * (2 ^ |s.re - 3| * u ^ (s.re - 3))) * j * j) :=
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = _ := by ring

theorem dsDensityK_integrableOn_Ioc {s : ℂ} (K : ℕ) (hs : 0 < s.re) (c : ℝ) :
    IntegrableOn (fun u => ‖dsDensityK s K u‖) (Ioc 0 c) := by
  refine ((dsK2_dom_integrableOn hs K c).const_mul ‖(Complex.Gamma s)⁻¹‖).mono'
    (dsDensityK_measurable s K).norm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact dsK2_norm_le s K u

theorem dsDensityK_half_moment2 {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) :
    IntegrableOn (fun u => ‖dsDensityK s K u‖ * Real.sqrt u) (Ioi 0) := by
  have hmeas : Measurable fun u => ‖dsDensityK s K u‖ * Real.sqrt u :=
    (dsDensityK_measurable s K).norm.mul Real.continuous_sqrt.measurable
  have hK1 : (2:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨C, hC0, hC⟩ := dsDensityK_norm_le_large s hK
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 * K by positivity)]
  refine IntegrableOn.union ?_ ?_
  · have hint := (dsK2_dom_integrableOn hs K (2 * K)).const_mul
      (‖(Complex.Gamma s)⁻¹‖ * Real.sqrt (2 * K))
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have hsq : Real.sqrt u ≤ Real.sqrt (2 * K) := Real.sqrt_le_sqrt hu.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensityK s K u‖ * Real.sqrt u
        ≤ (‖(Complex.Gamma s)⁻¹‖ * dsK2_dom s K u) * Real.sqrt (2 * K) :=
          mul_le_mul (dsK2_norm_le s K u) hsq (Real.sqrt_nonneg _)
            (mul_nonneg (norm_nonneg _) (dsK2_dom_nonneg s K u))
      _ = _ := by ring
  · have hint : IntegrableOn (fun u : ℝ => C * u ^ (s.re - 5 / 2)) (Ioi (2 * K)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul _
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu' : 2 * (K : ℝ) ≤ u := le_of_lt hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensityK s K u‖ * Real.sqrt u
        ≤ (C * u ^ (s.re - 3)) * u ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (hC u hu') (Real.sqrt_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hu0]
          congr 2; ring

/-- The continuous Laplace mixture with density `ρ_{s,K}`, `K ≥ 2`, `0 < Re s < 3/2`. -/
def dsMixK2 (s : ℂ) (K : ℕ) (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 3 / 2) : MeasMix where
  w := dsDensityK s K
  meas := (dsDensityK_measurable s K).aestronglyMeasurable
  half_moment := dsDensityK_half_moment2 hK hs hs1

private lemma dsK2_integrableOn {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) :
    IntegrableOn (dsDensityK s K) (Ioi 0) := by
  have hm := (dsDensityK_measurable s K).aestronglyMeasurable (μ := volume)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · refine ((dsK2_dom_integrableOn hs K 1).const_mul ‖(Complex.Gamma s)⁻¹‖).mono' hm.restrict ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun u _ => dsK2_norm_le s K u)
  · refine ((dsDensityK_half_moment2 hK hs hs1).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have : (1:ℝ) ≤ Real.sqrt u := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (le_of_lt hu)
    calc ‖dsDensityK s K u‖ = ‖dsDensityK s K u‖ * 1 := (mul_one _).symm
      _ ≤ ‖dsDensityK s K u‖ * Real.sqrt u := mul_le_mul_of_nonneg_left this (norm_nonneg _)

private lemma dsK2_exp_norm_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma dsK2_laplace_integrable {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (Ioi 0) := by
  refine (dsK2_integrableOn hK hs hs1).norm.mono' ?_ ?_
  · exact ((dsDensityK_measurable s K).mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul]
    calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
          mul_le_mul_of_nonneg_left (dsK2_exp_norm_le hu hy) (norm_nonneg _)
      _ = _ := mul_one _

private lemma dsK2_model_tendsto_zero {s : ℂ} (hs1 : s.re < 2) {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) ^ K) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ => y ^ (2 - s.re)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (2 - s.re) (Or.inr (by linarith))).tendsto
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
  calc y ^ (-s).re * (1 - Real.exp (-y)) ^ K ≤ y ^ (-s).re * y ^ 2 :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one h0 hle1 hK).trans
          (pow_le_pow_left₀ h0 h1 2)) (Real.rpow_nonneg hy.le _)
    _ = y ^ (2 - s.re) := by
        rw [Complex.neg_re, show 2 - s.re = -s.re + 2 by ring, Real.rpow_add hy,
          Real.rpow_two]

private lemma dsK2_integral_eq_zero {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) :
    ∫ u in Ioi 0, dsDensityK s K u = 0 := by
  have hT : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, dsDensityK s K u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖dsDensityK s K u‖) ?_ ?_
      (dsK2_integrableOn hK hs hs1).norm ?_
    · exact Eventually.of_forall fun y => ((dsDensityK_measurable s K).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [norm_mul]
      calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
            mul_le_mul_of_nonneg_left (dsK2_exp_norm_le hu (le_of_lt hy)) (norm_nonneg _)
        _ = _ := mul_one _
    · refine Eventually.of_forall fun u => ?_
      have hc : Continuous fun y : ℝ => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
  have hT' : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (dsK2_model_tendsto_zero (s := s) (by linarith) hK).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (dsDensityK_laplace K hs hy).symm
  exact tendsto_nhds_unique hT hT'

theorem dsMixK2_f {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 3 / 2) {x : ℝ}
    (hx : 0 < x) :
    (dsMixK2 s K hK hs hs1).f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K := by
  have hpt : (fun u => (dsMixK2 s K hK hs hs1).w u * g (u * x)) =
      fun u => dsDensityK s K u * ((Real.exp (-(u * x)) : ℝ) : ℂ) - dsDensityK s K u := by
    funext u
    simp only [dsMixK2, g]
    push_cast
    ring
  rw [MeasMix.f, hpt, integral_sub (dsK2_laplace_integrable hK hs hs1 hx.le)
    (dsK2_integrableOn hK hs hs1), dsK2_integral_eq_zero hK hs hs1, sub_zero,
    dsDensityK_laplace K hs hx]

end RiemannLab
