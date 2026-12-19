import RiemannLab.Endpoint
import RiemannLab.ZetaRH

/-!
# The endpoint `α = 1` for `ζ`

The ζ analogue of `Endpoint.lean`. On `-1/2 ≤ Re s ≤ 0`, `Re(1 - 2s) ≥ 1`, where
`ζ₁(w) = (w - 1) ζ(w)` has no zeros, so `H_ζ(s) = -2 Γ(s+1)/ζ₁(1 - 2s)` is holomorphic; a
polynomial bound for `1/ζ₁` on `1 ≤ Re w ≤ 3` (3-4-1) gives `|H_ζ(s)| ≤ E (1 + Im² s)⁻¹`. Hence,
unconditionally, Mellin inversion of `M_ζ` on `Re s = 0` and
`∫₀^∞ |M_ζ(x)|² x^{-1} dx = 𝓒_ζ(1)`.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-! ### Helpers: a polynomial bound for `1/ζ₁` -/

/-- `ζ₁(w) ≠ 0` on `Re w ≥ 1`. -/
lemma zetaEP_riemannZeta₁_ne_zero {w : ℂ} (hw : 1 ≤ w.re) : riemannZeta₁ w ≠ 0 := by
  by_cases h1 : w = 1
  · subst h1; simp
  · intro h0
    have e := riemannZeta_eq_inv_sub_mul h1
    rw [h0, mul_zero] at e
    exact riemannZeta_ne_zero_of_one_le_re hw e

/-- `|ζ'(z)| ≤ 12 (|Im z| + 2)` on `1 ≤ Re z ≤ 2`, `|Im z| ≥ 1` (Cauchy's estimate). -/
lemma zetaEP_norm_deriv_le :
    ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖deriv riemannZeta z‖ ≤ 12 * (|z.im| + 2) := by
  intro z hz1 hz2 hzi
  have hC : ∀ w ∈ Metric.sphere z (1/2), ‖riemannZeta w‖ ≤ 4 * (3 + |z.im|) := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre := Complex.abs_re_le_norm (w - z)
    have him := Complex.abs_im_le_norm (w - z)
    rw [hw, sub_re] at hre
    rw [hw, sub_im] at him
    have hwre1 : 1/2 ≤ w.re := by linarith [neg_abs_le (w.re - z.re)]
    have hwre2 : w.re ≤ 5/2 := by linarith [le_abs_self (w.re - z.re)]
    have hwim : |w.im| ≤ |z.im| + 1/2 := by
      have := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    have hwim2 : 1/2 ≤ |w.im| := by
      have := abs_sub_abs_le_abs_sub z.im w.im
      rw [abs_sub_comm] at this
      linarith
    have hw0 : 0 < w.re := by linarith
    have hw1 : w ≠ 1 := fun h => by rw [h, one_im, abs_zero] at hwim2; linarith
    have hwm1 : 1/2 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      rw [sub_im, one_im, sub_zero] at this
      linarith
    have hnw : ‖w‖ ≤ 3 + |z.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos hw0]; linarith
    refine (norm_riemannZeta_le_of_re_pos hw0 hw1).trans ?_
    have ha : ‖w‖ / ‖w - 1‖ ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg w]
    have hb : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ hw0]; nlinarith [norm_nonneg w]
    linarith
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball z (1/2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num : (1/2 : ℝ) ≠ 0)]
    intro w hw
    refine (differentiableAt_riemannZeta fun h => ?_).differentiableWithinAt
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have him := Complex.abs_im_le_norm (w - z)
    rw [sub_im] at him
    have h2 : |w.im - z.im| ≤ 1/2 := him.trans hw
    rw [h, one_im, zero_sub, abs_neg] at h2
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2) hd hC
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [abs_nonneg z.im]

/-- For `|Im w| ≥ 1` and `1 ≤ Re w ≤ 2`: `‖1/ζ(w)‖ ≤ A (|Im w| + 2)^4` (3-4-1 + mean value). -/
lemma zetaEP_inv_riemannZeta_le_of_one_le_abs_im :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| →
      ‖(riemannZeta w)⁻¹‖ ≤ A * (|w.im| + 2) ^ 4 := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lower_341 (1 : DirichletCharacter ℂ 1)
  simp only [DirichletCharacter.LFunction_modOne_eq] at hc
  set B : ℝ := 12 with hBdef
  have hB1 : (1:ℝ) ≤ B := by norm_num
  have hB0 : 0 < B := by linarith
  refine ⟨16 * B ^ 3 / c, by positivity, ?_⟩
  intro w hw1 hw2 hy
  set y := w.im with hy_def
  set T := |y| + 2 with hT_def
  have hT2 : 2 ≤ T := by have := abs_nonneg y; linarith
  have hT0 : 0 < T := by linarith
  set x0 := c / (16 * B ^ 4 * T ^ 5) with hx0_def
  have hx0 : 0 < x0 := by positivity
  have hx01 : x0 ≤ 1 := by
    rw [hx0_def, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
    have h2 : 1 ≤ T ^ 5 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ B ^ 4 * T ^ 5 := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  set f : ℝ → ℂ := fun t => riemannZeta ((t : ℂ) + (y : ℂ) * I) with hf_def
  have hfw : f w.re = riemannZeta w := by
    simp only [hf_def, hy_def]; rw [re_add_im]
  have hf1 : ∀ x : ℝ, f (1 + x) = riemannZeta (1 + x + I * y) := by
    intro x; simp only [hf_def]; congr 1; push_cast; ring
  have hpow : (2 * x0 * B * T) ^ 4 = c * x0 ^ 3 / T := by
    rw [hx0_def]; field_simp; ring
  have hbig : ∀ x : ℝ, x0 ≤ x → x ≤ 1 → 2 * x0 * B * T ≤ ‖f (1 + x)‖ := by
    intro x hx hx1
    rw [hf1]
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (norm_nonneg _)
    rw [hpow]
    calc c * x0 ^ 3 / T ≤ c * x ^ 3 / T := by gcongr
      _ ≤ _ := hc x y (by linarith) hx1 hy
  have hne1 : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * I ≠ 1 := by
    intro t h
    have := congrArg im h
    simp at this
    rw [this, abs_zero] at hy
    linarith
  have hlow : x0 * B * T ≤ ‖f w.re‖ := by
    rcases le_or_gt w.re (1 + x0) with hσ | hσ
    · have hderiv : ∀ t ∈ Icc w.re (1 + x0),
          HasDerivWithinAt f (deriv riemannZeta ((t : ℂ) + (y : ℂ) * I)) (Icc w.re (1 + x0)) t := by
        intro t _
        have h := (differentiableAt_riemannZeta (hne1 t)).hasDerivAt
        exact ((h.comp_add_const (t : ℂ) ((y : ℂ) * I)).comp_ofReal).hasDerivWithinAt
      have hbound : ∀ t ∈ Ico w.re (1 + x0),
          ‖deriv riemannZeta ((t : ℂ) + (y : ℂ) * I)‖ ≤ B * T := by
        intro t ht
        have := zetaEP_norm_deriv_le ((t : ℂ) + (y : ℂ) * I) (by simp; linarith [ht.1])
          (by simp; linarith [ht.2]) (by simpa using hy)
        simpa using this
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (1 + x0)
        ⟨hσ, le_rfl⟩
      have hb := hbig x0 le_rfl hx01
      have h3 : B * T * (1 + x0 - w.re) ≤ B * T * x0 := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have htri : ‖f (1 + x0)‖ ≤ ‖f (1 + x0) - f w.re‖ + ‖f w.re‖ := norm_le_norm_sub_add _ _
      nlinarith
    · have hb := hbig (w.re - 1) (by linarith) (by linarith)
      rw [show 1 + (w.re - 1) = w.re by ring] at hb
      have : 0 ≤ x0 * B * T := by positivity
      linarith
  rw [hfw] at hlow
  have hpos : 0 < x0 * B * T := by positivity
  rw [norm_inv]
  calc ‖riemannZeta w‖⁻¹ ≤ (x0 * B * T)⁻¹ := inv_anti₀ hpos hlow
    _ = 16 * B ^ 3 / c * T ^ 4 := by rw [hx0_def]; field_simp

/-- Compactness: `1/ζ₁` is bounded on `[1, 3] × [-1, 1]`. -/
lemma zetaEP_inv_riemannZeta₁_bounded_box :
    ∃ M : ℝ, ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 3 → |w.im| ≤ 1 → ‖(riemannZeta₁ w)⁻¹‖ ≤ M := by
  have hK : IsCompact (Icc (1:ℝ) 3 ×ℂ Icc (-1:ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w => (riemannZeta₁ w)⁻¹) (Icc (1:ℝ) 3 ×ℂ Icc (-1:ℝ) 1) := by
    refine (differentiable_riemannZeta₁.continuous.continuousOn).inv₀ ?_
    intro w hw
    exact zetaEP_riemannZeta₁_ne_zero hw.1.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun w h1 h3 him => hM w ⟨⟨h1, h3⟩, ?_⟩⟩
  exact abs_le.mp him

/-- For `|Im w| ≥ 1`: `‖1/ζ₁(w)‖ ≤ ‖1/ζ(w)‖`, as `|w - 1| ≥ 1`. -/
lemma zetaEP_inv_riemannZeta₁_le {w : ℂ} (hw : 1 ≤ |w.im|) :
    ‖(riemannZeta₁ w)⁻¹‖ ≤ ‖(riemannZeta w)⁻¹‖ := by
  have hw1 : w ≠ 1 := fun h => by rw [h, one_im, abs_zero] at hw; linarith
  have hn : 1 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1)
    rw [sub_im, one_im, sub_zero] at this
    linarith
  have e : riemannZeta₁ w = (w - 1) * riemannZeta w := by
    rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw1),
      one_mul]
  rw [e, mul_inv, norm_mul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)


/-- `𝓒_ζ(α) = (1/2π) ∫ |H_ζ((1-α) + iy)|² dy`. -/
def countertermZeta (α : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖Hzeta ((1 - α : ℝ) + y * I)‖ ^ 2

/-- Polynomial bound for `1/ζ₁` on the strip `1 ≤ Re w ≤ 3`. -/
theorem invZeta₁LineBound : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 3 →
    riemannZeta₁ w ≠ 0 ∧ ‖(riemannZeta₁ w)⁻¹‖ ≤ C * (|w.im| + 2) ^ K := by
  obtain ⟨A, hA, hAb⟩ := zetaEP_inv_riemannZeta_le_of_one_le_abs_im
  obtain ⟨M, hM⟩ := zetaEP_inv_riemannZeta₁_bounded_box
  have hZ := Z_one_quarter_nonneg
  refine ⟨A + Z (1 / 4) + max M 0, 4, by positivity, by norm_num, ?_⟩
  intro w hw1 hw3
  refine ⟨zetaEP_riemannZeta₁_ne_zero hw1, ?_⟩
  have hT1 : 1 ≤ (|w.im| + 2) ^ 4 := one_le_pow₀ (by have := abs_nonneg w.im; linarith)
  have h4 : (|w.im| + 2) ^ (4:ℝ) = (|w.im| + 2) ^ (4:ℕ) := by
    exact_mod_cast Real.rpow_natCast (|w.im| + 2) 4
  rw [h4]
  have hC : 0 ≤ max M 0 := le_max_right _ _
  rcases le_or_gt 1 |w.im| with hy | hy
  · refine (zetaEP_inv_riemannZeta₁_le hy).trans ?_
    rcases le_or_gt w.re 2 with h2 | h2
    · calc ‖(riemannZeta w)⁻¹‖ ≤ A * (|w.im| + 2) ^ 4 := hAb w hw1 h2 hy
        _ ≤ _ := by gcongr; linarith
    · have h := inv_LFunction_of_three_halves_le (1 : DirichletCharacter ℂ 1) (w := w)
        (by linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at h
      calc ‖(riemannZeta w)⁻¹‖ ≤ Z (1 / 4) := h
        _ ≤ (A + Z (1 / 4) + max M 0) * 1 := by linarith
        _ ≤ _ := by gcongr
  · calc ‖(riemannZeta₁ w)⁻¹‖ ≤ max M 0 := (hM w hw1 hw3 hy.le).trans (le_max_left _ _)
      _ ≤ (A + Z (1 / 4) + max M 0) * 1 := by linarith
      _ ≤ _ := by gcongr

theorem differentiableOn_Hzeta_endpoint :
    DifferentiableOn ℂ Hzeta {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 0} := by
  intro s hs
  refine (differentiableAt_Hzeta (by linarith [hs.1]) ?_).differentiableWithinAt
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · refine Or.inr (riemannZeta_ne_zero_of_one_le_re ?_)
    simp; linarith [hs.2]

theorem norm_Hzeta_le_endpoint :
    ∃ E : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → ‖Hzeta s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, K, hC, hK, hbd⟩ := invZeta₁LineBound
  set K' : ℝ := K + 1 with hK'
  have hK'0 : 0 ≤ K' := by linarith
  set m : ℕ := ⌈K'⌉₊ with hm
  have hKm : K' ≤ m := Nat.le_ceil K'
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := 1 / 2 + ((m + 1 : ℕ) : ℝ))
    (b := 1 + ((m + 1 : ℕ) : ℝ))).exists_bound_of_continuousOn (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma fun k h => by
      have := hx.1
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [h] at this
      have : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith).continuousAt.continuousWithinAt)
  have hKc : IsCompact (Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1 ⊆ {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 0} :=
    fun s hs => by
      rw [mem_reProdIm] at hs
      exact ⟨hs.1.1, hs.1.2⟩
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn
    (differentiableOn_Hzeta_endpoint.continuousOn.mono hKsub)
  refine ⟨2 * max B0 0 + 2 * G0 * (C * 10 ^ K' + 0), fun s hs1 hs2 => ?_⟩
  have hden : 0 < 1 + s.im ^ 2 := by positivity
  have hG0nn : 0 ≤ G0 := (norm_nonneg _).trans (hG0 (1 / 2 + ((m + 1 : ℕ) : ℝ))
    ⟨le_rfl, by linarith⟩)
  have hQ : 0 ≤ 2 * G0 * (C * 10 ^ K' + 0) := by positivity
  rcases le_or_gt |s.im| 1 with hsmall | hbig
  · have hmem : s ∈ Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1 := by
      rw [mem_reProdIm]
      exact ⟨⟨hs1, hs2⟩, abs_le.mp hsmall⟩
    have h1 : ‖Hzeta s‖ ≤ max B0 0 := (hB0 s hmem).trans (le_max_left _ _)
    have h2 : s.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg s.im, sq_abs s.im]
    have h3 : max B0 0 ≤ 2 * max B0 0 * (1 + s.im ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hden]
      nlinarith [le_max_right B0 0]
    calc ‖Hzeta s‖ ≤ 2 * max B0 0 * (1 + s.im ^ 2)⁻¹ := h1.trans h3
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg hQ (inv_nonneg.mpr hden.le))
  · have hΓ : ‖Gamma (s + 1)‖ * |s.im| ^ (m + 1) ≤ G0 := by
      have h := norm_Gamma_mul_pow_le (m + 1) (s + 1) (by rw [add_re, one_re]; linarith)
      rw [add_im, one_im, add_zero, add_re, one_re] at h
      refine h.trans ((le_abs_self _).trans ?_)
      exact hG0 _ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hre1 : 1 ≤ (1 - 2 * s).re := by simp; linarith
    have hre2 : (1 - 2 * s).re ≤ 3 := by simp; linarith
    have him : |(1 - 2 * s).im| = 2 * |s.im| := by simp [abs_mul]
    set φ : ℝ := ‖(riemannZeta₁ (1 - 2 * s))⁻¹‖ with hφdef
    have hφ0 : 0 ≤ φ := norm_nonneg _
    have hφ : φ ≤ C * (2 * |s.im| + 2) ^ K := by
      have h := (hbd (1 - 2 * s) hre1 hre2).2
      rw [him] at h
      exact h
    have ha0 : 0 < |s.im| := by linarith
    have hp : 2 * |s.im| * φ ≤ C * (2 * |s.im| + 8) ^ K' := by
      have hb8 : 0 < 2 * |s.im| + 8 := by linarith
      rw [hK', Real.rpow_add_one hb8.ne']
      have hpw : (2 * |s.im| + 2) ^ K ≤ (2 * |s.im| + 8) ^ K :=
        Real.rpow_le_rpow (by positivity) (by linarith) hK
      have hpw0 : 0 ≤ (2 * |s.im| + 8) ^ K := by positivity
      calc 2 * |s.im| * φ ≤ 2 * |s.im| * (C * (2 * |s.im| + 8) ^ K) :=
            mul_le_mul_of_nonneg_left (hφ.trans (mul_le_mul_of_nonneg_left hpw hC)) (by positivity)
        _ ≤ (2 * |s.im| + 8) * (C * (2 * |s.im| + 8) ^ K) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have hmain := decay_arith (a := |s.im|) (P := 0) (g1 := ‖Gamma (s + 1)‖) hbig.le hK'0 hKm hC
      le_rfl (norm_nonneg (Gamma (s + 1))) hΓ hp
    rw [sq_abs] at hmain
    have hHn : ‖Hzeta s‖ = ‖Gamma (s + 1)‖ * ((2 * |s.im| * φ + 0) / |s.im|) := by
      rw [Hzeta, div_eq_mul_inv, norm_mul, norm_mul, hφdef]
      field_simp
      norm_num
      ring
    rw [hHn]
    calc _ ≤ 2 * G0 * (C * 10 ^ K' + 0) * (1 + s.im ^ 2)⁻¹ := hmain
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) (inv_nonneg.mpr hden.le))

/-- **Mellin inversion of `M_ζ` on `Re s = 0`**, unconditionally. -/
theorem Mzeta_eq_mellinInv_zero {x : ℝ} (hx : 0 < x) :
    Mzeta x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + y * I)) •
      Hzeta (((0 : ℝ) : ℂ) + y * I) := by
  obtain ⟨E, hE⟩ := norm_Hzeta_le_endpoint
  have hHd : DifferentiableOn ℂ Hzeta {s : ℂ | (-1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ (0 : ℝ)} :=
    differentiableOn_Hzeta_endpoint.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hcc : (-1 / 4 : ℝ) ≤ 0 := by norm_num
  rw [Mzeta_eq_mellinInv_left hx]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  set X : ℝ := x ^ (-(-1 / 4 : ℝ)) + x ^ (-(0 : ℝ)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  exact integral_vertical_eq (Φ := fun s => (x : ℂ) ^ (-s) • Hzeta s) (E := X * E) hcc
    (fun s hs => ((differentiableAt_id.neg.const_cpow (Or.inl hx')).differentiableWithinAt).mul
      (hHd s hs))
    (fun s h1 h2 => by
      rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, mul_assoc]
      exact mul_le_mul (rpow_le_of_mem hx h1 h2) (hE s (by linarith) h2) (norm_nonneg _) hX0)

/-- `H_ζ` on the line `Re s = 0` is in `L¹ ∩ L²`. -/
lemma zetaEP_Hzeta_line_mem_zero :
    Integrable (fun y : ℝ => Hzeta (((0 : ℝ) : ℂ) + y * I)) ∧
      MemLp (fun y : ℝ => Hzeta (((0 : ℝ) : ℂ) + y * I)) 2 := by
  obtain ⟨E, hE⟩ := norm_Hzeta_le_endpoint
  have hHd := differentiableOn_Hzeta_endpoint
  have hmem : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  set h : ℝ → ℂ := fun y => Hzeta (((0 : ℝ) : ℂ) + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (((0 : ℝ) : ℂ) + y * I) (by simp; norm_num) (by simp)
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

/-- **The endpoint norm of `M_ζ` is finite**, unconditionally. -/
theorem integrableOn_Mzeta_endpoint :
    IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (-1 : ℝ)) (Ioi 0) := by
  obtain ⟨hi, h2⟩ := zetaEP_Hzeta_line_mem_zero
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := 0) (f := Mzeta)
    (fun x hx => Mzeta_eq_mellinInv_zero hx)
  rwa [show 2 * (0 : ℝ) - 1 = -1 by norm_num] at hw

/-- **Plancherel at `α = 1` for `ζ`**: `∫₀^∞ |M_ζ(x)|² x^{-1} dx = 𝓒_ζ(1)`. -/
theorem normMzeta_eq_countertermZeta_one :
    ∫ x in Ioi (0 : ℝ), ‖Mzeta x‖ ^ 2 * x ^ (-1 : ℝ) = countertermZeta 1 := by
  obtain ⟨hi, h2⟩ := zetaEP_Hzeta_line_mem_zero
  have hw := weighted_norm_eq_of_mellinInv hi h2 (c := 0) (f := Mzeta)
    (fun x hx => Mzeta_eq_mellinInv_zero hx)
  rw [show 2 * (0 : ℝ) - 1 = -1 by norm_num] at hw
  rw [hw, countertermZeta, show (1 : ℝ) - 1 = 0 by norm_num]

end RiemannLab
