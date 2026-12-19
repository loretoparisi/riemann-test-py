import RiemannLab.ZetaEndpoint
import RiemannLab.ZetaZFR

/-!
# de la Vallée Poussin decay of `M_ζ`

The ζ analogue of `ZeroFreeRegion.lean` (`exists_H_bound_of_zeroFreeRegion`), `ZFRDecay.lean` and
`ZFRTrunc.lean`, now unconditional: `|M_ζ(x)| ≤ C exp(-c' √(log x))` and the truncated weighted
norm grows at most like `X^{2-2α} exp(-c' √(log X))`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Nat

noncomputable section

namespace RiemannLab

/-- The truncated weighted norm `∫₀^X |M_ζ|² x^{1-2α} dx`. -/
def truncNormSqZeta (α X : ℝ) : ℝ :=
  ∫ x in Ioc 0 X, ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)

/-- `ζ₁(w) = 0` forces `ζ(w) = 0` away from `w = 1`. -/
private lemma zzd_riemannZeta_eq_zero {w : ℂ} (hw : w ≠ 1) (h : riemannZeta₁ w = 0) :
    riemannZeta w = 0 := by
  rw [riemannZeta_eq_inv_sub_mul hw, h, mul_zero]

/-- `ζ₁ ≠ 0` on `Re w ≥ 1`. -/
private lemma zzd_riemannZeta₁_ne_zero {w : ℂ} (hw : 1 ≤ w.re) : riemannZeta₁ w ≠ 0 := by
  by_cases h1 : w = 1
  · rw [h1, riemannZeta₁_one]; exact one_ne_zero
  · exact fun h => riemannZeta_ne_zero_of_one_le_re hw (zzd_riemannZeta_eq_zero h1 h)

/-- Low zeros: `ζ₁ ≠ 0` on a thin rectangle `1 - δ ≤ Re w ≤ 1`, `|Im w| ≤ 1` (compactness). -/
private lemma zzd_exists_delta : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, 1 - δ ≤ w.re → w.re ≤ 1 →
    |w.im| ≤ 1 → riemannZeta₁ w ≠ 0 := by
  set K : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Icc (-1) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {w : ℂ | riemannZeta₁ w ≠ 0} :=
    isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hKU : K ⊆ {w : ℂ | riemannZeta₁ w ≠ 0} := by
    rintro _ ⟨t, -, rfl⟩
    exact zzd_riemannZeta₁_ne_zero (by simp)
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδ, fun w h1 h2 h3 => hsub ?_⟩
  have hp : (1 : ℂ) + (w.im : ℂ) * I ∈ K := ⟨w.im, abs_le.mp h3, rfl⟩
  refine Metric.mem_cthickening_of_dist_le w _ δ K hp ?_
  have e : w - ((1 : ℂ) + (w.im : ℂ) * I) = ((w.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- Differentiability of `Hzeta` where `ζ₁(1 - 2s) ≠ 0`. -/
private lemma zzd_differentiableAt {s : ℂ} (hre : -1 < s.re) (h : riemannZeta₁ (1 - 2 * s) ≠ 0) :
    DifferentiableAt ℂ Hzeta s := by
  refine differentiableAt_Hzeta hre ?_
  by_cases hs : s = 0
  · exact Or.inl hs
  · refine Or.inr fun hz => h ?_
    rw [riemannZeta₁_one_sub_two_mul hs, hz, mul_zero]

theorem exists_Hzeta_bound_zfr :
    ∃ σ₀ c₁ K : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ →
      s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ Hzeta s ∧ ‖Hzeta s‖ ≤ K * Real.exp (-|s.im|) := by
  obtain ⟨c, C, hc, hC⟩ := zeroFreeRegion_zeta
  obtain ⟨δ, hδ, hδZ⟩ := zzd_exists_delta
  set c₁ : ℝ := c / 4 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set σ₀ : ℝ := min (min (1 / 4) (δ / 2)) (c₁ / Real.log 4) with hσ₀
  have hσ₀pos : 0 < σ₀ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hσ₀14 : σ₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₀δ : σ₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ₀c : σ₀ ≤ c₁ / Real.log 4 := min_le_right _ _
  have hlogpos : ∀ y : ℝ, 0 < Real.log (|y| + 3) := fun y =>
    Real.log_pos (by linarith [abs_nonneg y])
  have hwim : ∀ s : ℂ, (1 - 2 * s).im = -(2 * s.im) := fun s => by simp
  have hwre : ∀ s : ℂ, (1 - 2 * s).re = 1 - 2 * s.re := fun s => by simp
  have hcond : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      1 - c / Real.log (|(1 - 2 * s).im| + 3) ≤ (1 - 2 * s).re := by
    intro s _ hre
    rw [hwim, hwre, abs_neg, abs_mul, abs_two]
    have hy := abs_nonneg s.im
    have hl := hlogpos s.im
    have hl2 : 0 < Real.log (2 * |s.im| + 3) := Real.log_pos (by linarith)
    have hle : Real.log (2 * |s.im| + 3) ≤ 2 * Real.log (|s.im| + 3) := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h1 : 2 * s.re ≤ c / (2 * Real.log (|s.im| + 3)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hl] at hre
      nlinarith [hc₁]
    have h2 : c / (2 * Real.log (|s.im| + 3)) ≤ c / Real.log (2 * |s.im| + 3) :=
      div_le_div_of_nonneg_left hc.le hl2 hle
    linarith
  have hne : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      riemannZeta₁ (1 - 2 * s) ≠ 0 := by
    intro s hs0 hs1 hs2
    rcases le_or_gt 1 |(1 - 2 * s).im| with hbig | hsmall
    · have hz := (hC _ hbig (hcond s hs0 hs2) (by rw [hwre]; linarith)).1
      have hw1 : (1 - 2 * s) ≠ 1 := fun h => by
        rw [h, one_im, abs_zero] at hbig; norm_num at hbig
      exact fun h => hz (zzd_riemannZeta_eq_zero hw1 h)
    · exact hδZ _ (by rw [hwre]; linarith) (by rw [hwre]; linarith) hsmall.le
  have hdiff : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ Hzeta s := fun s hs0 hs1 hs2 =>
    zzd_differentiableAt (by linarith) (hne s hs0 hs1 hs2)
  -- compact part `|Im s| ≤ 1`
  have hRect : ∀ s ∈ Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1,
      0 ≤ s.re ∧ s.re ≤ σ₀ ∧ s.re ≤ c₁ / Real.log (|s.im| + 3) := by
    intro s hs
    rw [mem_reProdIm] at hs
    refine ⟨hs.1.1, hs.1.2, hs.1.2.trans (hσ₀c.trans ?_)⟩
    have h1 : |s.im| ≤ 1 := abs_le.mpr hs.2
    exact div_le_div_of_nonneg_left hc₁0.le (hlogpos _)
      (Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith))
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    (f := Hzeta) (fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hRect s hs
      exact (hdiff s h1 h2 h3).continuousAt.continuousWithinAt)
  -- the Gamma bound and the `1/ζ` bound
  obtain ⟨A', hA', hΓ⟩ := exists_Gamma_upper_strip
  set C' : ℝ := max C 0 with hC'
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = A' * (3 * C') * (2 ^ 3 * (3 : ℕ)! * Real.exp (1 / 2)) :=
    ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨σ₀, c₁, max B0 0 * Real.exp 1 + K₁, hσ₀pos, hσ₀14, hc₁0, by positivity,
    fun s hs0 hs1 hs2 => ⟨hdiff s hs0 hs1 hs2, ?_⟩⟩
  set y := s.im with hy
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hE : 0 < Real.exp (-|y|) := Real.exp_pos _
  rcases le_or_gt |y| 1 with hsmall | hbig
  · have hmem : s ∈ Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1 := by
      rw [mem_reProdIm]; exact ⟨⟨hs0, hs1⟩, abs_le.mp hsmall⟩
    have h1 : ‖Hzeta s‖ ≤ max B0 0 := (hB0 s hmem).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-|y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hB : 0 ≤ max B0 0 := le_max_right _ _
    calc ‖Hzeta s‖ ≤ max B0 0 * 1 := by linarith
      _ ≤ max B0 0 * (Real.exp 1 * Real.exp (-|y|)) := by gcongr
      _ ≤ (max B0 0 * Real.exp 1 + K₁) * Real.exp (-|y|) := by nlinarith
  · have hsn : 1 ≤ ‖s‖ := hbig.le.trans (Complex.abs_im_le_norm s)
    have hs00 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
    have hw1 : 1 ≤ |(1 - 2 * s).im| := by
      rw [hwim, abs_neg, abs_mul, abs_two]; linarith
    have hLb := (hC _ hw1 (hcond s hs0 hs2) (by rw [hwre]; linarith)).2
    rw [hwim, abs_neg, abs_mul, abs_two] at hLb
    set u : ℝ := 2 * |y| + 3 with hu
    have hlogu : Real.log u ≤ 3 * (1 + |y|) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < u)]
    have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hinv : ‖(riemannZeta (1 - 2 * s))⁻¹‖ ≤ 3 * C' * (1 + |y|) := by
      calc ‖(riemannZeta (1 - 2 * s))⁻¹‖ ≤ C * Real.log u := hLb
        _ ≤ C' * Real.log u := by gcongr; exact le_max_left _ _
        _ ≤ C' * (3 * (1 + |y|)) := by gcongr
        _ = 3 * C' * (1 + |y|) := by ring
    have hG : ‖Gamma s‖ ≤ A' * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) :=
      hΓ s (by linarith) (by linarith) (by linarith)
    have hdecay := poly_exp_le_exp_neg 3 hy0
    rw [Hzeta_eq_of_ne hs00, div_eq_mul_inv, norm_mul]
    calc ‖Gamma s‖ * ‖(riemannZeta (1 - 2 * s))⁻¹‖
        ≤ (A' * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) * (3 * C' * (1 + |y|)) := by
          gcongr
      _ = A' * (3 * C') * ((1 + |y|) ^ 3 * Real.exp (-(Real.pi * |y|) / 2)) := by ring
      _ ≤ A' * (3 * C') * (2 ^ 3 * (3 : ℕ)! * Real.exp (1 / 2) * Real.exp (-|y|)) := by
          gcongr
      _ = K₁ * Real.exp (-|y|) := by rw [hK₁]; ring
      _ ≤ (max B0 0 * Real.exp 1 + K₁) * Real.exp (-|y|) := by
          have : 0 ≤ max B0 0 * Real.exp 1 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hE.le

/-- **Contour shift on a rectangle** for `M_ζ` (the ζ version of `norm_fM_le_rect`). -/
private lemma zzd_norm_Mzeta_le_rect {x σ T K : ℝ} (hx : 1 ≤ x)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hd : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ → |s.im| ≤ T → DifferentiableAt ℂ Hzeta s)
    (hb : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ → |s.im| ≤ T → ‖Hzeta s‖ ≤ K * Real.exp (-|s.im|))
    (hline : ∀ y : ℝ, ‖Hzeta (((0 : ℝ) : ℂ) + y * I)‖ ≤ K * Real.exp (-|y|))
    (hlc : Continuous fun y : ℝ => Hzeta (((0 : ℝ) : ℂ) + y * I)) :
    ‖Mzeta x‖ ≤ K * x ^ (-σ) + 5 * K * Real.exp (-T / 2) := by
  have x0 : 0 < x := by linarith
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr x0.ne'
  set Φ : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) • Hzeta s with hΦ
  have hnΦ : ∀ s : ℂ, ‖Φ s‖ = x ^ (-s.re) * ‖Hzeta s‖ := fun s => by
    rw [hΦ, norm_smul, norm_cpow_eq_rpow_re_of_pos x0, neg_re]
  set f : ℝ → ℂ := fun y => Φ (((0 : ℝ) : ℂ) + y * I) with hf
  have hfM : Mzeta x = (1 / (2 * Real.pi)) • ∫ y : ℝ, f y := Mzeta_eq_mellinInv_zero x0
  have hfb : ∀ y : ℝ, ‖f y‖ ≤ K * Real.exp (-|y|) := fun y => by
    rw [hf, hnΦ]
    simpa using hline y
  have hmeas : AEStronglyMeasurable f := by
    have hc : Continuous fun y : ℝ => (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + y * I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hx')
    exact (hc.smul hlc).aestronglyMeasurable
  have hfi : Integrable f := by
    refine (integrable_inv_one_add_sq.const_mul (2 * K)).mono' hmeas
      (Eventually.of_forall fun y => ?_)
    calc ‖f y‖ ≤ K * Real.exp (-|y|) := hfb y
      _ ≤ K * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (exp_neg_abs_le_inv y) hK
      _ = 2 * K * (1 + y ^ 2)⁻¹ := by ring
  set S : Set ℝ := Ioc (-T) T with hS
  have hsplit := integral_add_compl (μ := volume) measurableSet_Ioc (s := Ioc (-T) T) hfi
  have hSint : ∫ y in S, f y = ∫ y in (-T)..T, f y :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have htail : ‖∫ y in Sᶜ, f y‖ ≤ 8 * K * Real.exp (-T / 2) * Real.pi := by
    have hg : Integrable (fun y : ℝ => 8 * K * Real.exp (-T / 2) * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    have h1 := norm_integral_le_of_norm_le (μ := volume.restrict Sᶜ) hg.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioc.compl fun y hy => by
        have hy' : T ≤ |y| := by
          simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with hy | hy
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl hy.le)
        calc ‖f y‖ ≤ K * Real.exp (-|y|) := hfb y
          _ ≤ K * (Real.exp (-T / 2) * (8 * (1 + y ^ 2)⁻¹)) :=
              mul_le_mul_of_nonneg_left (exp_neg_abs_le_tail hy') hK
          _ = 8 * K * Real.exp (-T / 2) * (1 + y ^ 2)⁻¹ := by ring)
    have h2 := setIntegral_le_integral (s := Sᶜ) hg
      (Eventually.of_forall fun y => by positivity)
    have h3 : ∫ y : ℝ, 8 * K * Real.exp (-T / 2) * (1 + y ^ 2)⁻¹
        = 8 * K * Real.exp (-T / 2) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    exact h1.trans (h2.trans h3.le)
  have hR := integral_boundary_rect_eq_zero_of_differentiableOn Φ
    (((0 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) ((σ : ℂ) + (T : ℂ) * I) (by
      intro s hs
      rw [mem_reProdIm] at hs
      have h1 := hs.1
      have h2 := hs.2
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, zero_add, add_im, mul_im] at h1 h2
      rw [uIcc_of_le hσ0.le] at h1
      rw [uIcc_of_le (by linarith)] at h2
      exact ((differentiableAt_id.neg.const_cpow (Or.inl hx')).mul
        (hd s h1.1 h1.2 (abs_le.mpr ⟨h2.1, h2.2⟩))).differentiableWithinAt)
  have hzr : (((0 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I).re = 0 := by simp
  have hzi : (((0 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
  have hwr : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
  have hwi : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hzr, hzi, hwr, hwi] at hR
  set Bot := ∫ t : ℝ in (0 : ℝ)..σ, Φ (t + ((-T : ℝ) : ℂ) * I) with hBot
  set Top := ∫ t : ℝ in (0 : ℝ)..σ, Φ (t + (T : ℂ) * I) with hTop
  set Rt := ∫ y : ℝ in (-T)..T, Φ (σ + y * I) with hRt
  set Lf := ∫ y : ℝ in (-T)..T, Φ (((0 : ℝ) : ℂ) + y * I) with hLf
  have hhor : ∀ u : ℝ, |u| = T → ‖∫ t : ℝ in (0 : ℝ)..σ, Φ (t + (u : ℂ) * I)‖ ≤
      K * Real.exp (-T) := by
    intro u hu
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ)
      (C := K * Real.exp (-T)) (f := fun t : ℝ => Φ (t + (u : ℂ) * I)) (fun t ht => by
        rw [uIoc_of_le hσ0.le] at ht
        have hre : ((t : ℂ) + (u : ℂ) * I).re = t := by simp
        have him : ((t : ℂ) + (u : ℂ) * I).im = u := by simp
        rw [hnΦ, hre]
        have hb' := hb ((t : ℂ) + (u : ℂ) * I) (by rw [hre]; exact ht.1.le) (by rw [hre]; exact ht.2)
          (by rw [him, hu])
        rw [him, hu] at hb'
        have hp : x ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [ht.1])
        calc x ^ (-t) * ‖Hzeta _‖ ≤ 1 * (K * Real.exp (-T)) :=
              mul_le_mul hp hb' (norm_nonneg _) zero_le_one
          _ = K * Real.exp (-T) := one_mul _)
    rw [sub_zero, abs_of_pos hσ0] at h
    calc _ ≤ K * Real.exp (-T) * σ := h
      _ ≤ K * Real.exp (-T) * 1 := mul_le_mul_of_nonneg_left hσ1 (by positivity)
      _ = _ := mul_one _
  have hBotb : ‖Bot‖ ≤ K * Real.exp (-T) := hhor (-T) (by rw [abs_neg, abs_of_nonneg hT])
  have hTopb : ‖Top‖ ≤ K * Real.exp (-T) := hhor T (abs_of_nonneg hT)
  have hRtb : ‖Rt‖ ≤ 2 * Real.pi * K * x ^ (-σ) := by
    have hgi : IntervalIntegrable (fun y : ℝ => x ^ (-σ) * (2 * K) * (1 + y ^ 2)⁻¹) volume
        (-T) T := (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
    have h := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
      (Eventually.of_forall fun y (_ : y ∈ Ioc (-T) T) => by
        have hre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
        have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
        rw [hnΦ, hre]
        have hb' := hb ((σ : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hσ0.le) (by rw [hre])
          (by rw [him]; exact abs_le.mpr ⟨by linarith [‹y ∈ Ioc (-T) T›.1], ‹y ∈ Ioc (-T) T›.2⟩)
        rw [him] at hb'
        have hp0 : 0 ≤ x ^ (-σ) := Real.rpow_nonneg x0.le _
        calc x ^ (-σ) * ‖Hzeta _‖ ≤ x ^ (-σ) * (K * (2 * (1 + y ^ 2)⁻¹)) :=
              mul_le_mul_of_nonneg_left (hb'.trans
                (mul_le_mul_of_nonneg_left (exp_neg_abs_le_inv y) hK)) hp0
          _ = x ^ (-σ) * (2 * K) * (1 + y ^ 2)⁻¹ := by ring) hgi
    rw [intervalIntegral.integral_const_mul] at h
    have harc : ∫ y : ℝ in (-T)..T, (1 + y ^ 2)⁻¹ ≤ Real.pi := by
      have := integral_inv_one_add_sq (a := -T) (b := T)
      rw [this]
      linarith [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]
    have hp0 : 0 ≤ x ^ (-σ) * (2 * K) := by positivity
    calc ‖Rt‖ ≤ x ^ (-σ) * (2 * K) * ∫ y : ℝ in (-T)..T, (1 + y ^ 2)⁻¹ := h
      _ ≤ x ^ (-σ) * (2 * K) * Real.pi := mul_le_mul_of_nonneg_left harc hp0
      _ = 2 * Real.pi * K * x ^ (-σ) := by ring
  have hLfb : ‖Lf‖ ≤ ‖Bot‖ + ‖Top‖ + ‖Rt‖ := by
    have hEq : I • Lf = Bot - Top + I • Rt := by
      simp only [smul_eq_mul] at hR ⊢
      linear_combination -hR
    have hn : ‖Lf‖ = ‖I • Lf‖ := by rw [norm_smul, norm_I, one_mul]
    rw [hn, hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul]
    linarith [norm_sub_le Bot Top]
  have hLfS : Lf = ∫ y in S, f y := by rw [hSint]
  have hint : ‖∫ y : ℝ, f y‖ ≤ ‖Lf‖ + ‖∫ y in Sᶜ, f y‖ := by
    rw [← hsplit, hLfS]
    exact norm_add_le _ _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have he : Real.exp (-T) ≤ Real.exp (-T / 2) := Real.exp_le_exp.mpr (by linarith)
  have hE0 : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
  have hp0 : 0 ≤ x ^ (-σ) := Real.rpow_nonneg x0.le _
  have htot : ‖∫ y : ℝ, f y‖ ≤ 2 * Real.pi * (K * x ^ (-σ) + 5 * K * Real.exp (-T / 2)) := by
    have hKe : K * Real.exp (-T) ≤ Real.pi * (K * Real.exp (-T / 2)) := by
      calc K * Real.exp (-T) ≤ 1 * (K * Real.exp (-T / 2)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left he hK
        _ ≤ _ := mul_le_mul_of_nonneg_right hpi1 (by positivity)
    nlinarith
  rw [hfM, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, f y‖
      ≤ 1 / (2 * Real.pi) * (2 * Real.pi * (K * x ^ (-σ) + 5 * K * Real.exp (-T / 2))) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by field_simp

theorem norm_Mzeta_le_zfr :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖Mzeta x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨σ₀, c₁, K, hσ₀, hσ₀4, hc₁, hK, hH⟩ := exists_Hzeta_bound_zfr
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (min σ₀ (c₁ / 3)) (1 / 2) := ⟨_, rfl⟩
  have hc'σ : c' ≤ σ₀ := hc' ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc'c : c' ≤ c₁ / 3 := hc' ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc'h : c' ≤ 1 / 2 := hc' ▸ min_le_right _ _
  have hc'0 : 0 < c' := hc' ▸ lt_min (lt_min hσ₀ (by positivity)) (by norm_num)
  have hline0 : ∀ y : ℝ, DifferentiableAt ℂ Hzeta (((0 : ℝ) : ℂ) + y * I) ∧
      ‖Hzeta (((0 : ℝ) : ℂ) + y * I)‖ ≤ K * Real.exp (-|(((0 : ℝ) : ℂ) + y * I).im|) :=
    fun y => hH (((0 : ℝ) : ℂ) + y * I) (by simp) (by simpa using hσ₀.le)
      (by simpa using (div_pos hc₁ (Real.log_pos (by linarith [abs_nonneg y]))).le)
  have hlc : Continuous fun y : ℝ => Hzeta (((0 : ℝ) : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (hline0 y).1.continuousAt.comp (f := fun y : ℝ => ((0 : ℝ) : ℂ) + y * I)
      (by fun_prop)
  refine ⟨6 * K * Real.exp c', c', hc'0, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  obtain ⟨Lx, hLx⟩ : ∃ Lx : ℝ, Lx = Real.log x := ⟨_, rfl⟩
  have hL0 : 0 < Lx := hLx ▸ Real.log_pos (by linarith)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = Real.sqrt Lx := ⟨_, rfl⟩
  have hT0 : 0 < T := hTdef ▸ Real.sqrt_pos.mpr hL0
  have hTL : T ^ 2 = Lx := hTdef ▸ Real.sq_sqrt hL0.le
  have hlogT : 0 < Real.log (T + 3) := Real.log_pos (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min σ₀ (c₁ / Real.log (T + 3)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ lt_min hσ₀ (div_pos hc₁ hlogT)
  have hσσ₀ : σ ≤ σ₀ := hσ ▸ min_le_left _ _
  have hσc : σ ≤ c₁ / Real.log (T + 3) := hσ ▸ min_le_right _ _
  have hσ1 : σ ≤ 1 := hσσ₀.trans (by linarith)
  have hcond : ∀ s : ℂ, s.re ≤ σ → |s.im| ≤ T → s.re ≤ c₁ / Real.log (|s.im| + 3) := by
    intro s h1 h2
    refine h1.trans (hσc.trans ?_)
    exact div_le_div_of_nonneg_left hc₁.le (Real.log_pos (by linarith [abs_nonneg s.im]))
      (Real.log_le_log (by positivity) (by linarith))
  have hmain := zzd_norm_Mzeta_le_rect (x := x) (σ := σ) (T := T) (K := K) (by linarith) hσ0 hσ1
    hT0.le hK
    (fun s h0 h1 h2 => (hH s h0 (h1.trans hσσ₀) (hcond s h1 h2)).1)
    (fun s h0 h1 h2 => (hH s h0 (h1.trans hσσ₀) (hcond s h1 h2)).2)
    (fun y => by simpa using (hline0 y).2) hlc
  have hsq : Real.sqrt (Real.log x) = T := by rw [hTdef, hLx]
  rw [hsq]
  have ha : x ^ (-σ) ≤ Real.exp c' * Real.exp (-c' * T) := by
    rw [Real.rpow_def_of_pos x0, ← Real.exp_add, ← hLx]
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt T 1 with hT1 | hT1
    · nlinarith [mul_pos hσ0 hL0]
    · have hlog3 : Real.log (T + 3) ≤ 3 * T := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T + 3)]
      have h1 : c' / T ≤ σ := by
        rw [hσ]
        refine le_min ((div_le_self hc'0.le hT1.le).trans hc'σ) ?_
        calc c' / T ≤ (c₁ / 3) / T := div_le_div_of_nonneg_right hc'c hT0.le
          _ = c₁ / (3 * T) := by field_simp
          _ ≤ c₁ / Real.log (T + 3) := div_le_div_of_nonneg_left hc₁.le hlogT hlog3
      have h2 : c' ≤ σ * T := (div_le_iff₀ hT0).mp h1
      rw [← hTL]
      nlinarith
  have hb : Real.exp (-T / 2) ≤ Real.exp c' * Real.exp (-c' * T) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc ‖Mzeta x‖ ≤ K * x ^ (-σ) + 5 * K * Real.exp (-T / 2) := hmain
    _ ≤ K * (Real.exp c' * Real.exp (-c' * T)) + 5 * K * (Real.exp c' * Real.exp (-c' * T)) := by
        gcongr
    _ = 6 * K * Real.exp c' * Real.exp (-c' * T) := by ring

/-- `|M_ζ(x)| ≤ Z(1) x` for `x > 0`. -/
private lemma zzd_norm_Mzeta_le {x : ℝ} (hx : 0 < x) : ‖Mzeta x‖ ≤ Z 1 * x := by
  have h := norm_Mt_le (1 : DirichletCharacter ℂ 1) hx one_pos le_rfl
  rw [Real.rpow_one] at h
  exact h

private lemma zzd_integrableOn_weight_Ioc {α : ℝ} (hα : α < 1) (X : ℝ) :
    IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioc 0 X) := by
  rcases le_or_gt X 0 with hX | hX
  · rw [Ioc_eq_empty (not_lt.mpr hX)]
    exact integrableOn_empty
  have hpow : IntegrableOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hcont : ContinuousOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) :=
    (continuousOn_Mzeta'.norm.pow 2).mul
      (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))
  refine Integrable.mono' (hpow.const_mul ((Z 1 * X) ^ 2))
    ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le _))]
  have h1 : ‖Mzeta x‖ ≤ Z 1 * X := by
    have := mul_le_mul_of_nonneg_left hx.2 (Z_nonneg 1)
    linarith [zzd_norm_Mzeta_le hx.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Real.rpow_nonneg hx.1.le _)

theorem truncNormSqZeta_le_zfr {α : ℝ} (hα : α < 1) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ X : ℝ, 2 ≤ X →
      truncNormSqZeta α X ≤ C * (1 + X ^ (2 - 2 * α) * Real.exp (-c' * Real.sqrt (Real.log X))) := by
  obtain ⟨C₀, a, ha, hM⟩ := norm_Mzeta_le_zfr
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 - 2 * α := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; linarith
  have hexp : 1 - 2 * α = b - 1 := by rw [hb]; ring
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = Z 1 * 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * Real.exp (a ^ 2 / (2 * b)) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨D / (b / 2), a, ha, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-a * Real.sqrt (Real.log X)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hone : 1 ≤ Real.exp (a ^ 2 / (2 * b)) * E * X ^ (b / 2) := by
    have := zfr_pointwise (x := 1) ha hb0 le_rfl (by linarith : (1:ℝ) ≤ X)
    simpa [hE] using this
  have hpt : ∀ x ∈ Ioc 0 X, ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by
    intro x hx
    have hx0 := hx.1
    rw [hexp]
    have hsplit : x ^ (b - 1) = x ^ (b / 2) * x ^ (b / 2 - 1) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rcases le_or_gt x 2 with hx2 | hx2
    · have h1 : ‖Mzeta x‖ ≤ B0 := by
        have := mul_le_mul_of_nonneg_left hx2 (Z_nonneg 1)
        rw [hB0]; linarith [zzd_norm_Mzeta_le hx0]
      have h1' : ‖Mzeta x‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 : x ^ (b / 2) ≤ 2 ^ (b / 2) := Real.rpow_le_rpow hx0.le hx2 (by linarith)
      have hxp : 0 ≤ x ^ (b / 2 - 1) := Real.rpow_nonneg hx0.le _
      have hxq : 0 ≤ x ^ (b / 2) := Real.rpow_nonneg hx0.le _
      have hmax : B0 ^ 2 * 2 ^ (b / 2) ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) := le_max_left _ _
      calc ‖Mzeta x‖ ^ 2 * x ^ (b - 1) ≤ B0 ^ 2 * 2 ^ (b / 2) * x ^ (b / 2 - 1) := by
            rw [hsplit, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hxp
            exact mul_le_mul h1' h2 hxq (sq_nonneg _)
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * 1 * x ^ (b / 2 - 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hmax hxp
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * (Real.exp (a ^ 2 / (2 * b)) * E * X ^ (b / 2))
              * x ^ (b / 2 - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hxp
            exact mul_le_mul_of_nonneg_left hone (le_trans (sq_nonneg _) (le_max_right _ _))
        _ = D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by rw [hD]; ring
    · have h1 := hM x hx2.le
      have h1' : ‖Mzeta x‖ ^ 2 ≤ C₀ ^ 2 * Real.exp (-(2 * a) * Real.sqrt (Real.log x)) := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, ← Real.exp_nat_mul] at this
        convert this using 3; push_cast; ring
      have hp := zfr_pointwise ha hb0 (by linarith : (1:ℝ) ≤ x) hx.2
      have hmax : C₀ ^ 2 ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) := le_max_right _ _
      have hxp : 0 ≤ x ^ (b - 1) := Real.rpow_nonneg hx0.le _
      have hrhs : 0 ≤ Real.exp (a ^ 2 / (2 * b)) * Real.exp (-a * Real.sqrt (Real.log X)) *
          X ^ (b / 2) * x ^ (b / 2 - 1) := by positivity
      calc ‖Mzeta x‖ ^ 2 * x ^ (b - 1)
          ≤ C₀ ^ 2 * Real.exp (-(2 * a) * Real.sqrt (Real.log x)) * x ^ (b - 1) :=
            mul_le_mul_of_nonneg_right h1' hxp
        _ = C₀ ^ 2 * (Real.exp (-(2 * a) * Real.sqrt (Real.log x)) * x ^ (b - 1)) := by ring
        _ ≤ C₀ ^ 2 * (Real.exp (a ^ 2 / (2 * b)) * Real.exp (-a * Real.sqrt (Real.log X)) *
              X ^ (b / 2) * x ^ (b / 2 - 1)) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ ≤ max (B0 ^ 2 * 2 ^ (b / 2)) (C₀ ^ 2) * (Real.exp (a ^ 2 / (2 * b)) *
              Real.exp (-a * Real.sqrt (Real.log X)) * X ^ (b / 2) * x ^ (b / 2 - 1)) :=
            mul_le_mul_of_nonneg_right hmax hrhs
        _ = D * E * X ^ (b / 2) * x ^ (b / 2 - 1) := by rw [hD, hE]; ring
  have hint : IntegrableOn (fun x : ℝ => x ^ (b / 2 - 1)) (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hval : ∫ x in Ioc 0 X, x ^ (b / 2 - 1) = X ^ (b / 2) / (b / 2) := by
    rw [← intervalIntegral.integral_of_le hX0.le, integral_rpow (Or.inl (by linarith))]
    rw [show b / 2 - 1 + 1 = b / 2 by ring, Real.zero_rpow (by positivity), sub_zero]
  have hmain : truncNormSqZeta α X ≤ D * E * X ^ (b / 2) * (X ^ (b / 2) / (b / 2)) := by
    unfold truncNormSqZeta
    rw [← hval, ← integral_const_mul]
    exact setIntegral_mono_on (zzd_integrableOn_weight_Ioc hα X) (hint.const_mul _)
      measurableSet_Ioc hpt
  have hXb : X ^ (b / 2) * X ^ (b / 2) = X ^ (2 - 2 * α) := by
    rw [← Real.rpow_add hX0, hb]; ring_nf
  rw [← hE]
  calc truncNormSqZeta α X ≤ D * E * X ^ (b / 2) * (X ^ (b / 2) / (b / 2)) := hmain
    _ = D / (b / 2) * (X ^ (2 - 2 * α) * E) := by rw [← hXb]; field_simp
    _ ≤ D / (b / 2) * (1 + X ^ (2 - 2 * α) * E) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RiemannLab
