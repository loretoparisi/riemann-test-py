import RiemannLab.Hardy.Defs

/-!
# Hardy's theorem: the moment `hardyPhi 0` on the imaginary axis

We prove `hardyPhi_zero_imag : HardyDecay → hardyPhi 0 (I * u) = hardyG (I * u)` for real `u`,
i.e.

  `(1/2π) ∫ Λ(1/2+it) e^{iut} dt = e^{-u/2} θ(e^{-2u}) - 2 cosh (u/2)`.

Route (Riemann's theta representation plus Mellin inversion):

1. `hardyThetaKernel x = θ(x) - 1 - x^{-1/2}` has Mellin transform `Λ_P(w)` on `0 < Re w < 1/2`,
   where `P = hurwitzEvenFEPair 0` and `completedRiemannZeta s = Λ_P(s/2)/2`
   (`hardy_hasMellin_thetaKernel`).
2. Mellin inversion at `σ = 1/4` (`mellinInv_mellin_eq`), with vertical integrability coming
   from `HardyDecay`.
3. The substitution `x = e^{-2u}`, `t = 2y`.
-/

open Complex HurwitzZeta MeasureTheory Set Filter

noncomputable section

namespace RiemannLab

/-- The theta kernel `θ(x) - 1 - x^{-1/2}` (for `x > 0`), whose Mellin transform is `2 Λ(2w)`
on `0 < Re w < 1/2`. -/
def hardyThetaKernel (x : ℝ) : ℂ :=
  (evenKernel 0 x : ℂ) - 1 - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- Correction term at `∞`: `x^{-1/2}` on `x > 1`. -/
def hardyCorrTop (x : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x

/-- Correction term at `0`: `1` on `0 < x ≤ 1`. -/
def hardyCorrBot (x : ℝ) : ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x

lemma hardy_hasMellin_congr_ae {f g : ℝ → ℂ} {s m : ℂ}
    (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) (h : HasMellin f s m) : HasMellin g s m := by
  have hfg' : (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) := hfg.mono fun x hx => by simp only [hx]
  refine ⟨?_, ?_⟩
  · exact Integrable.congr h.1 hfg'
  · rw [← h.2, mellin, mellin]
    exact (integral_congr_ae hfg').symm

lemma hardyThetaKernel_ae_eq :
    (fun x => (hurwitzEvenFEPair 0).f_modif x - hardyCorrTop x - hardyCorrBot x)
      =ᵐ[volume.restrict (Ioi 0)] hardyThetaKernel := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx hx1
  have hx : (0 : ℝ) < x := hx
  have hf : (hurwitzEvenFEPair 0).f x = (evenKernel 0 x : ℂ) := rfl
  have hf0 : (hurwitzEvenFEPair 0).f₀ = 1 := by simp [hurwitzEvenFEPair]
  have hg0 : (hurwitzEvenFEPair 0).g₀ = 1 := rfl
  have hk : (hurwitzEvenFEPair 0).k = 1 / 2 := rfl
  have hε : (hurwitzEvenFEPair 0).ε = 1 := rfl
  rcases lt_or_gt_of_ne hx1 with h | h
  · have h1 : x ∉ Ioi (1 : ℝ) := fun h' => (lt_asymm h h')
    have h2 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, h⟩
    have h3 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, h.le⟩
    simp only [WeakFEPair.f_modif, Pi.add_apply, hardyCorrTop, hardyCorrBot, hardyThetaKernel,
      indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem h3, hf, hg0, hk, hε]
    simp only [one_mul, smul_eq_mul, mul_one, zero_add]
    ring
  · have h1 : x ∈ Ioi (1 : ℝ) := h
    have h2 : x ∉ Ioo (0 : ℝ) 1 := fun h' => lt_asymm h h'.2
    have h3 : x ∉ Ioc (0 : ℝ) 1 := fun h' => (not_le.mpr h) h'.2
    simp only [WeakFEPair.f_modif, Pi.add_apply, hardyCorrTop, hardyCorrBot, hardyThetaKernel,
      indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3, hf, hf0]
    ring

lemma hardy_hasMellin_corrTop {w : ℂ} (hw : w.re < 1 / 2) :
    HasMellin hardyCorrTop w (1 / (1 / 2 - w)) := by
  have key : ∀ t ∈ Ioi (1 : ℝ),
      (t : ℂ) ^ (w - 1) • ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (t : ℂ) ^ (w - 3 / 2) := by
    intro t ht
    have ht0' : (0 : ℝ) < t := zero_lt_one.trans ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0'.ne'
    rw [smul_eq_mul, ofReal_cpow ht0'.le, ← cpow_add _ _ ht0]
    congr 1
    push_cast
    ring
  have ha : (w - 3 / 2).re < -1 := by
    simp only [sub_re, div_ofNat_re]
    norm_num
    linarith
  have hI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 3 / 2)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt ha one_pos
  have eq1 : (fun t : ℝ => (t : ℂ) ^ (w - 1) • hardyCorrTop t) =
      (Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 3 / 2)) := by
    ext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [hardyCorrTop, indicator_of_mem ht]
      exact key t ht
    · simp [hardyCorrTop, indicator_of_notMem ht]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, eq1]
    exact (hI.integrable_indicator measurableSet_Ioi).integrableOn
  · rw [mellin, eq1, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), integral_Ioi_cpow_of_lt ha one_pos,
      ofReal_one, one_cpow]
    have hne : (1 / 2 : ℂ) - w ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, div_ofNat_re, one_re, zero_re] at this
      linarith
    rw [show w - 3 / 2 + 1 = -(1 / 2 - w) by ring]
    field_simp

lemma hardy_hasMellin_corrBot {w : ℂ} (hw : 0 < w.re) :
    HasMellin hardyCorrBot w (1 / w) :=
  hasMellin_one_Ioc hw

lemma hardy_hasMellin_f_modif (w : ℂ) :
    HasMellin (hurwitzEvenFEPair 0).f_modif w ((hurwitzEvenFEPair 0).Λ₀ w) :=
  ⟨((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin w).1, rfl⟩

/-- Step 1: the Mellin transform of `θ(x) - 1 - x^{-1/2}` is `Λ_P` on `0 < Re w < 1/2`. -/
theorem hardy_hasMellin_thetaKernel {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1 / 2) :
    HasMellin hardyThetaKernel w ((hurwitzEvenFEPair 0).Λ w) := by
  have hF := hardy_hasMellin_f_modif w
  have hT := hardy_hasMellin_corrTop h1
  have hB := hardy_hasMellin_corrBot h0
  have hA := hasMellin_sub hF.1 hT.1
  have hAB := hasMellin_sub hA.1 hB.1
  refine hardy_hasMellin_congr_ae hardyThetaKernel_ae_eq ⟨hAB.1, ?_⟩
  rw [hAB.2, hA.2, hF.2, hT.2, hB.2]
  have hf0 : (hurwitzEvenFEPair 0).f₀ = 1 := by simp [hurwitzEvenFEPair]
  have hg0 : (hurwitzEvenFEPair 0).g₀ = 1 := rfl
  have hk : (hurwitzEvenFEPair 0).k = 1 / 2 := rfl
  have hε : (hurwitzEvenFEPair 0).ε = 1 := rfl
  rw [WeakFEPair.Λ, hf0, hg0, hk, hε]
  simp only [smul_eq_mul, mul_one]
  push_cast
  ring

/-! ### Step 2: integrability on the critical line and Mellin inversion -/

lemma hardy_poly_exp_bound (t : ℝ) :
    (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) ≤
      (24 * Real.exp (Real.pi / 4) / (Real.pi / 4) ^ 4) * (1 + t ^ 2)⁻¹ := by
  set c := Real.pi / 4 with hcdef
  have hc : 0 < c := by positivity
  set s := 1 + |t| with hsdef
  have hs1 : 1 ≤ s := by simp [hsdef]
  have hs0 : 0 < s := by linarith
  have hexp : (c * s) ^ 4 / 24 ≤ Real.exp (c * s) := by
    have := Real.pow_div_factorial_le_exp (x := c * s) (hx := by positivity) (n := 4)
    simpa [Nat.factorial] using this
  have hE : Real.exp (-c * |t|) = Real.exp c / Real.exp (c * s) := by
    rw [← Real.exp_sub]
    congr 1
    rw [hsdef]
    ring
  have hq : 1 + t ^ 2 ≤ s ^ 2 := by
    rw [hsdef]
    nlinarith [abs_nonneg t, sq_abs t]
  rw [hE, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc s ^ 2 * (Real.exp c / Real.exp (c * s)) * (1 + t ^ 2)
      ≤ s ^ 2 * (Real.exp c / Real.exp (c * s)) * s ^ 2 := by gcongr
    _ = (Real.exp c * s ^ 4) / Real.exp (c * s) := by ring
    _ ≤ 24 * Real.exp c / c ^ 4 := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h24 : (c * s) ^ 4 ≤ 24 * Real.exp (c * s) := by linarith
      calc Real.exp c * s ^ 4 * c ^ 4 = Real.exp c * (c * s) ^ 4 := by ring
        _ ≤ Real.exp c * (24 * Real.exp (c * s)) := by gcongr
        _ = 24 * Real.exp c * Real.exp (c * s) := by ring

lemma hardy_continuous_crit : Continuous (fun t : ℝ => completedRiemannZeta (1 / 2 + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h0 : (1 / 2 : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : (1 / 2 : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  exact (differentiableAt_completedZeta h0 h1).continuousAt.comp
    (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) (by fun_prop)

lemma hardy_integrable_crit (hdec : HardyDecay) :
    Integrable (fun t : ℝ => completedRiemannZeta (1 / 2 + t * I)) := by
  obtain ⟨C, hC⟩ := hdec
  set K := 24 * Real.exp (Real.pi / 4) / (Real.pi / 4) ^ 4
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (|C| * K))
    hardy_continuous_crit.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  calc ‖completedRiemannZeta (1 / 2 + t * I)‖
      ≤ C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) := hC t
    _ ≤ |C| * ((1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (K * (1 + t ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (hardy_poly_exp_bound t) (abs_nonneg C)
    _ = |C| * K * (1 + t ^ 2)⁻¹ := by ring

lemma hardy_mellin_vertical (y : ℝ) :
    mellin hardyThetaKernel (((1 / 4 : ℝ) : ℂ) + y * I) =
      2 * completedRiemannZeta (1 / 2 + ((2 * y : ℝ) : ℂ) * I) := by
  have hre : (((1 / 4 : ℝ) : ℂ) + y * I).re = 1 / 4 := by simp
  rw [(hardy_hasMellin_thetaKernel (by rw [hre]; norm_num) (by rw [hre]; norm_num)).2,
    completedRiemannZeta, completedHurwitzZetaEven,
    show (1 / 2 + ((2 * y : ℝ) : ℂ) * I) / 2 = ((1 / 4 : ℝ) : ℂ) + y * I by push_cast; ring]
  ring

lemma hardy_verticalIntegrable (hdec : HardyDecay) :
    VerticalIntegrable (mellin hardyThetaKernel) (1 / 4 : ℝ) := by
  show Integrable (fun y : ℝ => mellin hardyThetaKernel (((1 / 4 : ℝ) : ℂ) + y * I))
  rw [funext hardy_mellin_vertical]
  exact ((hardy_integrable_crit hdec).comp_mul_left' two_ne_zero).const_mul 2

lemma hardy_continuousAt_thetaKernel {x : ℝ} (hx : 0 < x) : ContinuousAt hardyThetaKernel x := by
  have h1 : ContinuousAt (fun x : ℝ => (evenKernel 0 x : ℂ)) x :=
    continuous_ofReal.continuousAt.comp
      ((continuousOn_evenKernel 0).continuousAt (Ioi_mem_nhds hx))
  have h2 : ContinuousAt (fun x : ℝ => ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne'))
  exact (h1.sub continuousAt_const).sub h2

lemma hardy_evenKernel_zero (x : ℝ) : (evenKernel 0 x : ℂ) = hardyTheta x := by
  simpa [hardyTheta, jacobiTheta_eq_jacobiTheta₂] using evenKernel_def 0 x

/-! ### Step 3: the substitution `x = e^{-2u}` -/

/-- `Φ₀(iu) = e^{-u/2} θ(e^{-2u}) - 2 cosh(u/2)`: the moment `hardyPhi 0` agrees with `hardyG`
on the imaginary axis. -/
theorem hardyPhi_zero_imag (hdec : HardyDecay) (u : ℝ) : hardyPhi 0 (I * u) = hardyG (I * u) := by
  set x := Real.exp (-2 * u) with hxdef
  have hx : 0 < x := Real.exp_pos _
  have hre : (((1 / 4 : ℝ) : ℂ)).re = 1 / 4 := by simp
  have hconv : MellinConvergent hardyThetaKernel ((1 / 4 : ℝ) : ℂ) :=
    (hardy_hasMellin_thetaKernel (by rw [hre]; norm_num) (by rw [hre]; norm_num)).1
  have hinv := mellinInv_mellin_eq (1 / 4 : ℝ) hardyThetaKernel hx hconv
    (hardy_verticalIntegrable hdec) (hardy_continuousAt_thetaKernel hx)
  have hcpow : ∀ z : ℂ, (x : ℂ) ^ z = cexp (((-2 * u : ℝ) : ℂ) * z) := by
    intro z
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, hxdef,
      Real.log_exp]
  set G : ℝ → ℂ := fun t => (2 * cexp (u / 2)) *
    (completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ 0 * cexp (I * u * t)) with hG
  have e1 : (fun y : ℝ => (x : ℂ) ^ (-(((1 / 4 : ℝ) : ℂ) + y * I)) •
      mellin hardyThetaKernel (((1 / 4 : ℝ) : ℂ) + y * I)) = fun y => G (2 * y) := by
    funext y
    rw [smul_eq_mul, hcpow, hardy_mellin_vertical, hG]
    simp only
    rw [show (((-2 * u : ℝ) : ℂ)) * -(((1 / 4 : ℝ) : ℂ) + y * I) =
        (u : ℂ) / 2 + I * u * ((2 * y : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]
    ring
  have e2 : (∫ y : ℝ, G (2 * y)) = |(2 : ℝ)⁻¹| • ∫ t : ℝ, G t := Measure.integral_comp_mul_left G 2
  have e3 : (∫ t : ℝ, G t) = (2 * cexp (u / 2)) *
      ∫ t : ℝ, completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ 0 * cexp (I * u * t) :=
    integral_const_mul _ _
  have hL : mellinInv (1 / 4 : ℝ) (mellin hardyThetaKernel) x = cexp (u / 2) * hardyPhi 0 (I * u) := by
    rw [mellinInv, e1, e2, e3, hardyPhi, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hL] at hinv
  have hK : hardyThetaKernel x = hardyTheta (x : ℂ) - 1 - cexp (u / 2) * cexp (u / 2) := by
    rw [hardyThetaKernel, hardy_evenKernel_zero, Real.rpow_def_of_pos hx, hxdef, Real.log_exp,
      ← Complex.exp_add, ofReal_exp]
    congr 2
    push_cast
    ring_nf
  rw [hK] at hinv
  have hx2 : cexp (2 * I * (I * u)) = (x : ℂ) := by
    rw [hxdef, ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (u : ℂ)) * I_sq
  have hx3 : cexp (I * (I * u) / 2) = cexp (-(u / 2)) := by
    congr 1
    linear_combination ((u : ℂ) / 2) * I_sq
  have hcos : 2 * Complex.cos (I * u / 2) = cexp (u / 2) + cexp (-(u / 2)) := by
    rw [show I * (u : ℂ) / 2 = (u / 2) * I by ring, cos_mul_I, two_cosh]
  have hP : cexp (u / 2) * cexp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hardyG, hx2, hx3, hcos]
  linear_combination cexp (-(u / 2)) * hinv - (hardyPhi 0 (I * u) + cexp (u / 2)) * hP

end RiemannLab

end
