import RiemannLab.ZFRTrunc
import RiemannLab.ZetaInvBound
import RiemannLab.ZetaConverse

/-!
# RH ⇔ finite weighted norms of `M_ζ`

The ζ analogue of `GRHToNorm.lean`. Under RH, `H_ζ(s) = Γ(s)/ζ(1 - 2s)` is holomorphic on
`-1 < Re s < 1/4` and decays like `(1 + Im² s)⁻¹` on `-1/4 ≤ Re s ≤ c'`. Mellin inversion on the
unconditional line `Re s = -1/4` and a contour shift to `Re s = c'` then give the finite norms by
Plancherel. The converse is `riemannHypothesis_of_finite_norm_zeta`.
-/

open Complex MeasureTheory Set Filter Topology Metric

noncomputable section


namespace RiemannLab

/-- Under RH, `ζ(1 - 2s) ≠ 0` for `s ≠ 0` with `Re s < 1/4`. -/
lemma riemannZeta_one_sub_two_mul_ne_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : s.re < 1 / 4)
    (hs0 : s ≠ 0) : riemannZeta (1 - 2 * s) ≠ 0 := by
  intro hz
  have hre : 1 / 2 < (1 - 2 * s).re := by simp; linarith
  have htriv : ¬∃ n : ℕ, 1 - 2 * s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg re hn
    simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne1 : 1 - 2 * s ≠ 1 := fun h => hs0 (by linear_combination -h / 2)
  have := hRH _ hz htriv hne1
  linarith

/-- Under RH, `H_ζ` is holomorphic on `-1 < Re s < 1/4`. -/
lemma differentiableAt_Hzeta_of_RH (hRH : RiemannHypothesis) {s : ℂ} (h1 : -1 < s.re)
    (h2 : s.re < 1 / 4) : DifferentiableAt ℂ Hzeta s := by
  refine differentiableAt_Hzeta h1 ?_
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · exact Or.inr (riemannZeta_one_sub_two_mul_ne_zero hRH h2 hs0)

lemma differentiableOn_Hzeta_strip (hRH : RiemannHypothesis) {a b : ℝ} (ha : -1 < a)
    (hb : b < 1 / 4) : DifferentiableOn ℂ Hzeta {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := fun s hs =>
  (differentiableAt_Hzeta_of_RH hRH (by linarith [hs.1]) (by linarith [hs.2])).differentiableWithinAt

/-- Under RH, `H_ζ` decays like `(1 + Im² s)⁻¹` on `-1/4 ≤ Re s ≤ c'`, `0 < c' < 1/4`. -/
theorem norm_Hzeta_le (hRH : RiemannHypothesis) {c' : ℝ} (hc'0 : 0 < c') (hc' : c' < 1 / 4) :
    ∃ E : ℝ, ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ c' → ‖Hzeta s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, K, T₀, hC, hK, hbd⟩ := norm_inv_riemannZeta_le hRH (d := 1 / 2 - 2 * c')
    (by linarith) (by linarith)
  set m : ℕ := ⌈K⌉₊ with hm
  have hKm : K ≤ m := Nat.le_ceil K
  set T1 : ℝ := max (T₀ / 2) 1 with hT1
  have hT11 : 1 ≤ T1 := le_max_right _ _
  -- a bound for `Γ` on the compact interval of real parts
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := 3 / 4 + ((m + 1 : ℕ) : ℝ))
    (b := c' + 1 + ((m + 1 : ℕ) : ℝ))).exists_bound_of_continuousOn (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma fun k h => by
      have := hx.1
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [h] at this
      have : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith).continuousAt.continuousWithinAt)
  -- a bound for `H_ζ` on the compact box `|Im s| ≤ T1`
  have hKc : IsCompact (Icc (-1 / 4 : ℝ) c' ×ℂ Icc (-T1) T1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn Hzeta (Icc (-1 / 4 : ℝ) c' ×ℂ Icc (-T1) T1) := fun s hs => by
    rw [mem_reProdIm] at hs
    exact (differentiableAt_Hzeta_of_RH hRH (by linarith [hs.1.1])
      (by linarith [hs.1.2])).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn hcontK
  refine ⟨max B0 0 * (1 + T1 ^ 2) + 2 * G0 * (C * 10 ^ K + 0), fun s hs1 hs2 => ?_⟩
  have hden : 0 < 1 + s.im ^ 2 := by positivity
  have hG0nn : 0 ≤ G0 := (norm_nonneg _).trans (hG0 (3 / 4 + ((m + 1 : ℕ) : ℝ))
    ⟨le_rfl, by linarith⟩)
  have hQ : 0 ≤ 2 * G0 * (C * 10 ^ K + 0) := by positivity
  rcases le_or_gt |s.im| T1 with hsmall | hbig
  · have hmem : s ∈ Icc (-1 / 4 : ℝ) c' ×ℂ Icc (-T1) T1 := by
      rw [mem_reProdIm]
      exact ⟨⟨hs1, hs2⟩, abs_le.mp hsmall⟩
    have h1 : ‖Hzeta s‖ ≤ max B0 0 := (hB0 s hmem).trans (le_max_left _ _)
    have h2 : s.im ^ 2 ≤ T1 ^ 2 := by
      rw [← sq_abs s.im]
      exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    have h3 : max B0 0 ≤ max B0 0 * (1 + T1 ^ 2) * (1 + s.im ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hden]
      have := le_max_right B0 0
      nlinarith
    calc ‖Hzeta s‖ ≤ max B0 0 * (1 + T1 ^ 2) * (1 + s.im ^ 2)⁻¹ := h1.trans h3
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg hQ (inv_nonneg.mpr hden.le))
  · have ha1 : 1 ≤ |s.im| := hT11.trans hbig.le
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_im, abs_zero] at ha1; linarith
    have hΓ : ‖Gamma (s + 1)‖ * |s.im| ^ (m + 1) ≤ G0 := by
      have h := norm_Gamma_mul_pow_le (m + 1) (s + 1) (by rw [add_re, one_re]; linarith)
      rw [add_im, one_im, add_zero, add_re, one_re] at h
      refine h.trans ((le_abs_self _).trans ?_)
      exact hG0 _ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hre1 : 1 / 2 + (1 / 2 - 2 * c') ≤ (1 - 2 * s).re := by simp; linarith
    have hre2 : (1 - 2 * s).re ≤ 3 := by simp; linarith
    have him : |(1 - 2 * s).im| = 2 * |s.im| := by simp [abs_mul]
    have hT : T₀ ≤ |(1 - 2 * s).im| := by
      rw [him]; linarith [le_max_left (T₀ / 2) 1]
    have hφ : ‖(riemannZeta (1 - 2 * s))⁻¹‖ ≤ C * (2 * |s.im| + 8) ^ K := by
      have h := hbd (1 - 2 * s) hre1 hre2 hT
      rw [him] at h
      exact h
    have hH : Hzeta s = Gamma (s + 1) * ((riemannZeta (1 - 2 * s))⁻¹ / s) := by
      rw [Hzeta_eq_of_ne hs0, Gamma_add_one s hs0]
      field_simp
    have hds : ‖(riemannZeta (1 - 2 * s))⁻¹ / s‖
        ≤ (‖(riemannZeta (1 - 2 * s))⁻¹‖ + 0) / |s.im| := by
      rw [norm_div, add_zero]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (abs_im_le_norm s)
    have hmain := decay_arith (a := |s.im|) (P := 0) (g1 := ‖Gamma (s + 1)‖) ha1 hK hKm hC
      le_rfl (norm_nonneg (Gamma (s + 1))) hΓ hφ
    rw [sq_abs] at hmain
    calc ‖Hzeta s‖ = ‖Gamma (s + 1)‖ * ‖(riemannZeta (1 - 2 * s))⁻¹ / s‖ := by
          rw [hH, norm_mul]
      _ ≤ ‖Gamma (s + 1)‖ * ((‖(riemannZeta (1 - 2 * s))⁻¹‖ + 0) / |s.im|) :=
          mul_le_mul_of_nonneg_left hds (norm_nonneg _)
      _ ≤ 2 * G0 * (C * 10 ^ K + 0) * (1 + s.im ^ 2)⁻¹ := hmain
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) (inv_nonneg.mpr hden.le))

/-- **Shifted Mellin inversion for `M_ζ`.** Under RH, for `0 < c' < 1/4` and `x > 0`,
`M_ζ(x) = (1/2π) ∫ x^{-(c'+iy)} H_ζ(c'+iy) dy`. -/
theorem Mzeta_eq_mellinInv (hRH : RiemannHypothesis) {c' : ℝ} (hc'0 : 0 < c') (hc' : c' < 1 / 4)
    {x : ℝ} (hx : 0 < x) :
    Mzeta x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-((c' : ℂ) + y * I)) • Hzeta (c' + y * I) := by
  obtain ⟨E, hE⟩ := norm_Hzeta_le hRH hc'0 hc'
  have hHd : DifferentiableOn ℂ Hzeta {s : ℂ | (-1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ c'} :=
    differentiableOn_Hzeta_strip hRH (by norm_num) hc'
  have hcc : (-1 / 4 : ℝ) ≤ c' := by linarith
  rw [Mzeta_eq_mellinInv_left hx]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  set X : ℝ := x ^ (-(-1 / 4 : ℝ)) + x ^ (-c') with hX
  have hX0 : 0 ≤ X := by positivity
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  exact integral_vertical_eq (Φ := fun s => (x : ℂ) ^ (-s) • Hzeta s) (E := X * E) hcc
    (fun s hs => ((differentiableAt_id.neg.const_cpow (Or.inl hx')).differentiableWithinAt).mul
      (hHd s hs))
    (fun s h1 h2 => by
      rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, mul_assoc]
      exact mul_le_mul (rpow_le_of_mem hx h1 h2) (hE s h1 h2) (norm_nonneg _) hX0)

/-- RH ⇒ finite norms (Hardy–Littlewood 1918 for ζ, in L² form). -/
theorem finite_norm_zeta_of_RH (hRH : RiemannHypothesis) :
    ∀ α ∈ Ioo (3 / 4 : ℝ) 1, NormFiniteZeta α := by
  intro α hα
  set c' : ℝ := 1 - α with hc'
  have hc'0 : 0 < c' := by linarith [hα.2]
  have hc'1 : c' < 1 / 4 := by linarith [hα.1]
  obtain ⟨E, hE⟩ := norm_Hzeta_le hRH hc'0 hc'1
  have hHd : DifferentiableOn ℂ Hzeta {s : ℂ | -1 / 4 ≤ s.re ∧ s.re ≤ c'} :=
    differentiableOn_Hzeta_strip hRH (by norm_num) hc'1
  have hmem : c' ∈ Icc (-1 / 4 : ℝ) c' := ⟨by linarith, le_rfl⟩
  set h : ℝ → ℂ := fun y => Hzeta (c' + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (c' + y * I) (by simp; linarith) (by simp)
    simpa [hh] using this
  have h2 : MemLp h 2 := by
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
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := c') (f := Mzeta)
    (fun x hx => Mzeta_eq_mellinInv hRH hc'0 hc'1 hx)
  unfold NormFiniteZeta
  refine hw.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only
  congr 2
  rw [hc']
  ring

/-- **RH ⇔ finite norms of `M_ζ`.** -/
theorem riemannHypothesis_iff_finite_norm_zeta :
    RiemannHypothesis ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1, NormFiniteZeta α :=
  ⟨finite_norm_zeta_of_RH, riemannHypothesis_of_finite_norm_zeta⟩

end RiemannLab
