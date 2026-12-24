import RiemannLab.ModelDsK2

/-!
# The model `x^{-s}(1 - e^{-x})^K` for `0 < Re s < K - 1/2`

`B_K h(u) = Σ_{j≤K} (-1)^j C(K,j) h(u - j)` satisfies `B_{K+1} h(u) = B_K h(u) - B_K h(u-1)` and
`(B_K h_w)' = w B_K h_{w-1}` for `h_w(v) = v^w`. By induction on `K` and the mean value
inequality, `‖B_K h_w(u)‖ ≤ C u^{Re w - K}` for `u ≥ 2K`. With `w = s - 1` this is
`‖ρ_{s,K}(u)‖ ≤ C u^{Re s - 1 - K}` for `u ≥ 2K` (`ModelDsK2.lean` has the case `K = 2` of
the exponent), so the half-moment is finite for `Re s < K - 1/2`.

**Proved here (no `sorry`).** `dsDensityK_norm_le_largeK`, `dsDensityK_half_momentK`,
`dsMixKK`, `dsMixKK_f`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-! ### Private helpers -/

/-- Backward difference `Σ_{j≤K} (-1)^j C(K,j) f(u - j)`. -/
private def dsKK_P (K : ℕ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * f (u - j)

private lemma dsKK_P_succ (K : ℕ) (f : ℝ → ℂ) (u : ℝ) :
    dsKK_P (K + 1) f u = dsKK_P K f u - dsKK_P K f (u - 1) := by
  have h1 : dsKK_P K f u = ∑ j ∈ Finset.range (K + 2),
      ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * f (u - j) := by
    unfold dsKK_P
    rw [Finset.sum_range_succ _ (K + 1), Nat.choose_succ_self]
    simp
  rw [h1]
  unfold dsKK_P
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (K + 1)]
  have hterm : ∀ j ∈ Finset.range (K + 1),
      ((-1 : ℂ) ^ (j + 1) * ((K + 1).choose (j + 1) : ℂ)) * f (u - ((j + 1 : ℕ) : ℝ)) =
        ((-1 : ℂ) ^ (j + 1) * (K.choose (j + 1) : ℂ)) * f (u - ((j + 1 : ℕ) : ℝ)) -
          ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * f (u - 1 - j) := by
    intro j _
    rw [show u - ((j + 1 : ℕ) : ℝ) = u - 1 - j by push_cast; ring, Nat.choose_succ_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  simp
  ring

/-- `B K w u = Σ_{j≤K} (-1)^j C(K,j) (u - j)^w`. -/
private def dsKK_B (K : ℕ) (w : ℂ) (u : ℝ) : ℂ :=
  dsKK_P K (fun v => (v : ℂ) ^ w) u

private lemma dsKK_B_hasDerivAt (K : ℕ) (w : ℂ) {t : ℝ} (ht : (K : ℝ) < t) :
    HasDerivAt (dsKK_B K w) (w * dsKK_B K (w - 1) t) t := by
  unfold dsKK_B dsKK_P
  rw [Finset.mul_sum]
  have : (fun u : ℝ => ∑ j ∈ Finset.range (K + 1),
      ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * ((u - j : ℝ) : ℂ) ^ w) =
      fun u => ∑ j ∈ Finset.range (K + 1),
        (fun j u => ((-1 : ℂ) ^ j * (K.choose j : ℂ)) * ((u - j : ℝ) : ℂ) ^ w) j u := rfl
  rw [this]
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
  have hpos : 0 < t - j := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ w) (w * ((t - j : ℝ) : ℂ) ^ (w - 1)) (t - j) :=
    (Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hpos)).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => t - j) 1 t := (hasDerivAt_id t).sub_const _
  have h3 := (h1.scomp t h2).const_mul ((-1 : ℂ) ^ j * (K.choose j : ℂ))
  convert h3 using 1
  case e'_8 => rfl
  case e'_9 => simp only [one_smul]; ring

private lemma dsKK_rpow_le {r u v : ℝ} (hu : 0 < u) (hv1 : u / 2 ≤ v) (hv2 : v ≤ u) :
    v ^ r ≤ 2 ^ |r| * u ^ r := by
  rcases le_total r 0 with hr | hr
  · calc v ^ r ≤ (u / 2) ^ r := Real.rpow_le_rpow_of_nonpos (by linarith) hv1 hr
      _ = 2 ^ |r| * u ^ r := by
          rw [abs_of_nonpos hr, Real.div_rpow hu.le (by norm_num), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by norm_num)]
  · calc v ^ r ≤ u ^ r := Real.rpow_le_rpow (by linarith) hv2 hr
      _ ≤ 2 ^ |r| * u ^ r := le_mul_of_one_le_left (Real.rpow_nonneg hu.le _)
          (Real.one_le_rpow (by norm_num) (abs_nonneg _))

private lemma dsKK_B_bound (K : ℕ) : ∀ w : ℂ, ∃ C, 0 ≤ C ∧ ∀ u : ℝ, 2 * (K : ℝ) ≤ u → 0 < u →
    ‖dsKK_B K w u‖ ≤ C * u ^ (w.re - K) := by
  induction K with
  | zero =>
    intro w
    refine ⟨1, zero_le_one, fun u _ hu => ?_⟩
    simp [dsKK_B, dsKK_P, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  | succ K ih =>
    intro w
    obtain ⟨C, hC0, hC⟩ := ih (w - 1)
    refine ⟨‖w‖ * (C * 2 ^ |w.re - 1 - K|), by positivity, fun u hu _ => ?_⟩
    push_cast at hu ⊢
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hu0 : 0 < u := by linarith
    have hderiv : ∀ t ∈ Icc (u - 1) u, HasDerivWithinAt (dsKK_B K w)
        (w * dsKK_B K (w - 1) t) (Icc (u - 1) u) t :=
      fun t ht => (dsKK_B_hasDerivAt K w (by linarith [ht.1])).hasDerivWithinAt
    have hb : ∀ t ∈ Ico (u - 1) u,
        ‖w * dsKK_B K (w - 1) t‖ ≤ ‖w‖ * (C * 2 ^ |w.re - 1 - K| * u ^ (w.re - (K + 1))) := by
      intro t ht
      rw [norm_mul]
      gcongr
      have htpos : 0 < t := by linarith [ht.1]
      calc ‖dsKK_B K (w - 1) t‖ ≤ C * t ^ ((w - 1).re - K) :=
            hC t (by linarith [ht.1]) htpos
        _ ≤ C * (2 ^ |w.re - 1 - K| * u ^ (w.re - 1 - K)) := by
            gcongr
            rw [show (w - 1).re - K = w.re - 1 - K by simp]
            exact dsKK_rpow_le hu0 (by linarith [ht.1]) ht.2.le
        _ = _ := by rw [show w.re - (K + 1) = w.re - 1 - K by ring]; ring
    have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hb u ⟨by linarith, le_rfl⟩
    have hP : dsKK_B (K + 1) w u = dsKK_B K w u - dsKK_B K w (u - 1) := dsKK_P_succ K _ u
    rw [hP]
    calc _ ≤ ‖w‖ * (C * 2 ^ |w.re - 1 - K| * u ^ (w.re - (K + 1))) * (u - (u - 1)) := this
      _ = _ := by ring

theorem dsDensityK_norm_le_largeK (s : ℂ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℝ, 2 * (K : ℝ) ≤ u →
      ‖dsDensityK s K u‖ ≤ C * u ^ (s.re - 1 - K) := by
  obtain ⟨C, hC0, hC⟩ := dsKK_B_bound K (s - 1)
  refine ⟨‖(Complex.Gamma s)⁻¹‖ * C, by positivity, fun u hu => ?_⟩
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hu0 : 0 < u := by linarith
  have heq : dsDensityK s K u = (Complex.Gamma s)⁻¹ * dsKK_B K (s - 1) u := by
    unfold dsDensityK dsKK_B dsKK_P
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (j : ℝ) ≤ K := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
    rw [indicator_of_mem (show u ∈ Ioi (j:ℝ) by simp only [mem_Ioi]; linarith)]
  rw [heq, norm_mul, mul_assoc]
  gcongr
  have := hC u hu hu0
  rwa [show (s - 1).re - K = s.re - 1 - K by simp] at this

theorem dsDensityK_half_momentK {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) :
    IntegrableOn (fun u => ‖dsDensityK s K u‖ * Real.sqrt u) (Ioi 0) := by
  have hmeas : Measurable fun u => ‖dsDensityK s K u‖ * Real.sqrt u :=
    (dsDensityK_measurable s K).norm.mul Real.continuous_sqrt.measurable
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨C, hC0, hC⟩ := dsDensityK_norm_le_largeK s hK
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 * K by positivity)]
  refine IntegrableOn.union ?_ ?_
  · have hint := (dsDensityK_integrableOn_Ioc K hs (2 * K)).mul_const (Real.sqrt (2 * K))
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have hsq : Real.sqrt u ≤ Real.sqrt (2 * K) := Real.sqrt_le_sqrt hu.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
  · have hint : IntegrableOn (fun u : ℝ => C * u ^ (s.re - 1 - K + 1 / 2)) (Ioi (2 * K)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul _
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu' : 2 * (K : ℝ) ≤ u := le_of_lt hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dsDensityK s K u‖ * Real.sqrt u
        ≤ (C * u ^ (s.re - 1 - K)) * u ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (hC u hu') (Real.sqrt_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hu0]

/-- The continuous Laplace mixture with density `ρ_{s,K}`, `0 < Re s < K - 1/2`. -/
def dsMixKK (s : ℂ) (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < K - 1 / 2) :
    MeasMix where
  w := dsDensityK s K
  meas := (dsDensityK_measurable s K).aestronglyMeasurable
  half_moment := dsDensityK_half_momentK hK hs hs1

private lemma dsKK_integrableOn {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) :
    IntegrableOn (dsDensityK s K) (Ioi 0) := by
  have hm := (dsDensityK_measurable s K).aestronglyMeasurable (μ := volume)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · exact (integrable_norm_iff hm.restrict).mp (dsDensityK_integrableOn_Ioc K hs 1)
  · refine ((dsDensityK_half_momentK hK hs hs1).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      hm.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have : (1:ℝ) ≤ Real.sqrt u := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (le_of_lt hu)
    calc ‖dsDensityK s K u‖ = ‖dsDensityK s K u‖ * 1 := (mul_one _).symm
      _ ≤ ‖dsDensityK s K u‖ * Real.sqrt u := mul_le_mul_of_nonneg_left this (norm_nonneg _)

private lemma dsKK_exp_norm_le {u y : ℝ} (hu : 0 < u) (hy : 0 ≤ y) :
    ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma dsKK_laplace_integrable {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (Ioi 0) := by
  refine (dsKK_integrableOn hK hs hs1).norm.mono' ?_ ?_
  · exact ((dsDensityK_measurable s K).mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul]
    calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
          mul_le_mul_of_nonneg_left (dsKK_exp_norm_le hu hy) (norm_nonneg _)
      _ = _ := mul_one _

private lemma dsKK_model_tendsto_zero {s : ℂ} {K : ℕ} (hs1 : s.re < K) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) ^ K) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ => y ^ ((K : ℝ) - s.re)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 ((K : ℝ) - s.re) (Or.inr (by linarith))).tendsto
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
  calc y ^ (-s).re * (1 - Real.exp (-y)) ^ K ≤ y ^ (-s).re * y ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 K) (Real.rpow_nonneg hy.le _)
    _ = y ^ ((K : ℝ) - s.re) := by
        rw [Complex.neg_re, show (K : ℝ) - s.re = -s.re + K by ring, Real.rpow_add hy,
          Real.rpow_natCast]

private lemma dsKK_integral_eq_zero {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) :
    ∫ u in Ioi 0, dsDensityK s K u = 0 := by
  have hT : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, dsDensityK s K u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖dsDensityK s K u‖) ?_ ?_
      (dsKK_integrableOn hK hs hs1).norm ?_
    · exact Eventually.of_forall fun y => ((dsDensityK_measurable s K).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_id.mul_const y).neg)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [norm_mul]
      calc ‖dsDensityK s K u‖ * ‖((Real.exp (-(u * y)) : ℝ) : ℂ)‖ ≤ ‖dsDensityK s K u‖ * 1 :=
            mul_le_mul_of_nonneg_left (dsKK_exp_norm_le hu (le_of_lt hy)) (norm_nonneg _)
        _ = _ := mul_one _
    · refine Eventually.of_forall fun u => ?_
      have hc : Continuous fun y : ℝ => dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
  have hT' : Tendsto (fun y : ℝ => ∫ u in Ioi 0,
      dsDensityK s K u * ((Real.exp (-(u * y)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (dsKK_model_tendsto_zero (s := s) (K := K) (by linarith)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (dsDensityK_laplace K hs hy).symm
  exact tendsto_nhds_unique hT hT'

theorem dsMixKK_f {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < K - 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    (dsMixKK s K hK hs hs1).f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K := by
  have hpt : (fun u => (dsMixKK s K hK hs hs1).w u * g (u * x)) =
      fun u => dsDensityK s K u * ((Real.exp (-(u * x)) : ℝ) : ℂ) - dsDensityK s K u := by
    funext u
    simp only [dsMixKK, g]
    push_cast
    ring
  rw [MeasMix.f, hpt, integral_sub (dsKK_laplace_integrable hK hs hs1 hx.le)
    (dsKK_integrableOn hK hs hs1), dsKK_integral_eq_zero hK hs hs1, sub_zero,
    dsDensityK_laplace K hs hx]

end RiemannLab
