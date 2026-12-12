import RiemannLab.Endpoint
import RiemannLab.ZeroFreeRegion

/-!
# Decay of `f_χ` and `M_χ` from a zero-free region

Given the classical zero-free region (`ZeroFreeRegion χ c A`), the function `H` is holomorphic
and `O(e^{-|Im s|})` on a thin region `0 ≤ Re s ≤ c₁ / log(|Im s| + 3)`. Shifting the Mellin
inversion integral of `f_χ` from `Re s = 0` to `Re s = σ` on the rectangle `|Im s| ≤ T`, with
`T = √(log x)` and `σ ≍ 1 / log T`, gives the de la Vallée Poussin rate

`|f_χ(x)|, |M_χ(x)| ≤ C exp(-c' √(log x))`  for `x ≥ 2`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter

noncomputable section


namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `e^{-|y|} ≤ 2 (1 + y²)⁻¹`. -/
lemma exp_neg_abs_le_inv (y : ℝ) : Real.exp (-|y|) ≤ 2 * (1 + y ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg y)
  rw [sq_abs] at h
  have h1 : 0 < (1 + y ^ 2) / 2 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp |y|)⁻¹ ≤ ((1 + y ^ 2) / 2)⁻¹ :=
        inv_anti₀ h1 (by nlinarith [abs_nonneg y])
    _ = 2 * (1 + y ^ 2)⁻¹ := by field_simp

/-- On `|y| ≥ T ≥ 0`, `e^{-|y|} ≤ e^{-T/2} · 8 (1 + y²)⁻¹`. -/
lemma exp_neg_abs_le_tail {T y : ℝ} (hy : T ≤ |y|) :
    Real.exp (-|y|) ≤ Real.exp (-T / 2) * (8 * (1 + y ^ 2)⁻¹) := by
  have h1 : Real.exp (-|y|) ≤ Real.exp (-T / 2) * Real.exp (-|y / 2|) := by
    rw [← Real.exp_add, abs_div, abs_two]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 := exp_neg_abs_le_inv (y / 2)
  have h3 : 2 * (1 + (y / 2) ^ 2)⁻¹ ≤ 8 * (1 + y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg y]
  calc Real.exp (-|y|) ≤ Real.exp (-T / 2) * Real.exp (-|y / 2|) := h1
    _ ≤ Real.exp (-T / 2) * (8 * (1 + y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le

/-- **Contour shift on a rectangle.** If `H` is holomorphic and `≤ K e^{-|Im s|}` on the closed
rectangle `0 ≤ Re s ≤ σ`, `|Im s| ≤ T`, and `≤ K e^{-|y|}` on the whole line `Re s = 0`, then for
`x ≥ 1`, `|f_χ(x)| ≤ K x^{-σ} + 5 K e^{-T/2}`. -/
lemma norm_fM_le_rect (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x σ T K : ℝ} (hx : 1 ≤ x)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hd : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ → |s.im| ≤ T → DifferentiableAt ℂ (H χ) s)
    (hb : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ → |s.im| ≤ T → ‖H χ s‖ ≤ K * Real.exp (-|s.im|))
    (hline : ∀ y : ℝ, ‖H χ (((0 : ℝ) : ℂ) + y * I)‖ ≤ K * Real.exp (-|y|)) :
    ‖fM χ x‖ ≤ K * x ^ (-σ) + 5 * K * Real.exp (-T / 2) := by
  have x0 : 0 < x := by linarith
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr x0.ne'
  set Φ : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) • H χ s with hΦ
  have hnΦ : ∀ s : ℂ, ‖Φ s‖ = x ^ (-s.re) * ‖H χ s‖ := fun s => by
    rw [hΦ, norm_smul, norm_cpow_eq_rpow_re_of_pos x0, neg_re]
  set f : ℝ → ℂ := fun y => Φ (((0 : ℝ) : ℂ) + y * I) with hf
  have hfM : fM χ x = (1 / (2 * Real.pi)) • ∫ y : ℝ, f y :=
    fM_eq_mellinInv_zero χ hχ (invLLineBound χ hχ) x0
  have hfb : ∀ y : ℝ, ‖f y‖ ≤ K * Real.exp (-|y|) := fun y => by
    rw [hf, hnΦ]
    simpa using hline y
  have hmeas : AEStronglyMeasurable f := by
    have hc : Continuous fun y : ℝ => (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + y * I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hx')
    exact hc.aestronglyMeasurable.smul (H_line_mem_zero χ hχ (invLLineBound χ hχ)).1.1
  have hfi : Integrable f := by
    refine (integrable_inv_one_add_sq.const_mul (2 * K)).mono' hmeas
      (Eventually.of_forall fun y => ?_)
    calc ‖f y‖ ≤ K * Real.exp (-|y|) := hfb y
      _ ≤ K * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (exp_neg_abs_le_inv y) hK
      _ = 2 * K * (1 + y ^ 2)⁻¹ := by ring
  -- split `ℝ = (-T, T] ∪ tail`
  set S : Set ℝ := Ioc (-T) T with hS
  have hsplit := integral_add_compl (μ := volume) measurableSet_Ioc (s := Ioc (-T) T) hfi
  have hSint : ∫ y in S, f y = ∫ y in (-T)..T, f y :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  -- the tail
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
  -- the rectangle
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
        have hp0 : 0 ≤ x ^ (-t) := Real.rpow_nonneg x0.le _
        calc x ^ (-t) * ‖H χ _‖ ≤ 1 * (K * Real.exp (-T)) :=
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
        calc x ^ (-σ) * ‖H χ _‖ ≤ x ^ (-σ) * (K * (2 * (1 + y ^ 2)⁻¹)) :=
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
  -- assemble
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

/-- **de la Vallée Poussin decay of `f_χ`.** Under the zero-free region hypothesis,
`|f_χ(x)| ≤ C exp(-c' √(log x))` for `x ≥ 2`. -/
theorem norm_fM_le_of_zeroFreeRegion (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {c A : ℝ}
    (hZ : ZeroFreeRegion χ c A) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖fM χ x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨σ₀, c₁, K, hσ₀, hσ₀4, hc₁, hK, hH⟩ := exists_H_bound_of_zeroFreeRegion χ hχ hZ
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (min σ₀ (c₁ / 3)) (1 / 2) := ⟨_, rfl⟩
  have hc'σ : c' ≤ σ₀ := hc' ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc'c : c' ≤ c₁ / 3 := hc' ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc'h : c' ≤ 1 / 2 := hc' ▸ min_le_right _ _
  have hc'0 : 0 < c' := hc' ▸ lt_min (lt_min hσ₀ (by positivity)) (by norm_num)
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
  have hmain := norm_fM_le_rect χ hχ (x := x) (σ := σ) (T := T) (K := K) (by linarith) hσ0 hσ1
    hT0.le hK
    (fun s h0 h1 h2 => (hH s h0 (h1.trans hσσ₀) (hcond s h1 h2)).1)
    (fun s h0 h1 h2 => (hH s h0 (h1.trans hσσ₀) (hcond s h1 h2)).2)
    (fun y => by
      have hy := (hH (((0 : ℝ) : ℂ) + y * I) (by simp) (by simpa using hσ₀.le)
        (by simpa using (div_pos hc₁ (Real.log_pos (by linarith [abs_nonneg y]))).le)).2
      simpa using hy)
  have hsq : Real.sqrt (Real.log x) = T := by rw [hTdef, hLx]
  rw [hsq]
  -- `x^{-σ} ≤ e^{c'} e^{-c' T}`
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
  calc ‖fM χ x‖ ≤ K * x ^ (-σ) + 5 * K * Real.exp (-T / 2) := hmain
    _ ≤ K * (Real.exp c' * Real.exp (-c' * T)) + 5 * K * (Real.exp c' * Real.exp (-c' * T)) := by
        gcongr
    _ = 6 * K * Real.exp c' * Real.exp (-c' * T) := by ring

/-- **de la Vallée Poussin decay of `M_χ`.** Under the zero-free region hypothesis,
`|M_χ(x)| ≤ C exp(-c' √(log x))` for `x ≥ 2`. -/
theorem norm_M_le_of_zeroFreeRegion (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {c A : ℝ}
    (hZ : ZeroFreeRegion χ c A) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ x : ℝ, 2 ≤ x →
      ‖M χ x‖ ≤ C * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨C, c', hc'0, hC⟩ := norm_fM_le_of_zeroFreeRegion χ hχ hZ
  obtain ⟨c'', hc''⟩ : ∃ c'' : ℝ, c'' = min c' 1 := ⟨_, rfl⟩
  have hc''0 : 0 < c'' := hc'' ▸ lt_min hc'0 one_pos
  have hc''1 : c'' ≤ c' := hc'' ▸ min_le_left _ _
  have hc''2 : c'' ≤ 1 := hc'' ▸ min_le_right _ _
  refine ⟨max C 0 + ‖Cχ χ‖, c'', hc''0, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hT]
  have hC' := hC x hx
  rw [← hT] at hC'
  have hT0 : 0 ≤ T := hT ▸ Real.sqrt_nonneg _
  have hTx : T ≤ x := by
    have h1 : T ≤ Real.log x + 1 := by
      rw [hT, Real.sqrt_le_left (by linarith)]
      nlinarith
    have h2 : Real.log x + 1 ≤ x := by
      have := Real.add_one_le_exp (Real.log x)
      rwa [Real.exp_log x0] at this
    linarith
  have he1 : Real.exp (-c' * T) ≤ Real.exp (-c'' * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-x) ≤ Real.exp (-c'' * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hE : 0 < Real.exp (-c'' * T) := Real.exp_pos _
  rw [M_eq_fM_add]
  calc ‖fM χ x + Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖fM χ x‖ + ‖Cχ χ * (Real.exp (-x) : ℂ)‖ :=
        norm_add_le _ _
    _ = ‖fM χ x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ max C 0 * Real.exp (-c'' * T) + ‖Cχ χ‖ * Real.exp (-c'' * T) := by
        gcongr
        calc ‖fM χ x‖ ≤ C * Real.exp (-c' * T) := hC'
          _ ≤ max C 0 * Real.exp (-c' * T) := by gcongr; exact le_max_left _ _
          _ ≤ max C 0 * Real.exp (-c'' * T) := by gcongr
    _ = (max C 0 + ‖Cχ χ‖) * Real.exp (-c'' * T) := by ring

end RiemannLab

