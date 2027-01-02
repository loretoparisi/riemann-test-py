import RiemannLab.HardyChi4.Defs

/-!
# Hardy's theorem for `L(s, χ₋₄)`: the moment `hardyChi4Phi 0` on the imaginary axis

We prove `hardyChi4Phi_zero_imag : HardyChi4Decay → hardyChi4Phi 0 (I * u) = hardyChi4G (I * u)`
for real `u`, i.e.

  `(1/2π) ∫ Ξ(1/2+it) e^{iut} dt = 4 e^{-3u/2} ψ(e^{-2u})`.

Route (odd theta kernel plus Mellin inversion; unlike `ζ` there are no pole corrections):

1. `Λ(s, χ₋₄) = 4^{-s} Λ_P((s+1)/2)` with `P = hurwitzOddFEPair (1/4)` a strong FE pair, so
   `Λ_P = mellin (oddKernel (1/4))` (`chi4_completedLFunction_eq`).
2. Hence `mellin K (3/4 + iy) = 2^{1/2+2iy} Ξ(1/2+2iy)`; Mellin inversion at `σ = 3/4`, at the
   point `x = 4 e^{-2u}`, with vertical integrability from `HardyChi4Decay`.
3. `oddKernel (1/4) (4x) = ψ(x)` (`chi4Psi_ofReal`) and the substitution `t = 2y`.
-/

open Complex HurwitzZeta MeasureTheory Set Filter

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- `ψ(x) = oddKernel (1/4) (4x)` for real `x > 0`. -/
theorem chi4Psi_ofReal (x : ℝ) (hx : 0 < x) :
    chi4Psi x = (oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (4 * x) : ℂ) := by
  have h := hasSum_int_oddKernel (1 / 4 : ℝ) (by positivity : (0 : ℝ) < 4 * x)
  rw [← hasSum_ofReal] at h
  rw [chi4Psi, ← h.tsum_eq]
  congr 1
  funext n
  push_cast
  ring_nf

/-- `Λ(s, χ₋₄) = 4^{-s} Λ_P((s+1)/2)` with `P = hurwitzOddFEPair (1/4)`. -/
theorem chi4_completedLFunction_eq (s : ℂ) :
    DirichletCharacter.completedLFunction chi4 s =
      (4 : ℂ) ^ (-s) * (hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).Λ ((s + 1) / 2) := by
  show ZMod.completedLFunction chi4 s = _
  rw [ZMod.completedLFunction]
  have key : ∀ f : ZMod 4 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [key, key, EM.chi4_zero, EM.chi4_one, EM.chi4_two, EM.chi4_three]
  have h1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show ZMod.val (1 : ZMod 4) = 1 from rfl]
    norm_num
  have h3 : ZMod.toAddCircle (3 : ZMod 4) = -((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show ZMod.val (3 : ZMod 4) = 3 from rfl, ← AddCircle.coe_neg,
      ← AddCircle.coe_add_period (1 : ℝ) (-(1 / 4 : ℝ))]
    congr 1
    norm_num
  rw [h1, h3, completedHurwitzZetaEven_neg, completedHurwitzZetaOdd_neg]
  simp only [completedHurwitzZetaOdd]
  ring_nf

/-! ### Powers with positive real base -/

private lemma hchi4I_cpow {b : ℝ} (hb : 0 < b) (z : ℂ) :
    (b : ℂ) ^ z = cexp (((Real.log b : ℝ) : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'), ofReal_log hb.le]

private lemma hchi4I_two_cpow (z : ℂ) : (2 : ℂ) ^ z = cexp (((Real.log 2 : ℝ) : ℂ) * z) := by
  have := hchi4I_cpow (b := 2) two_pos z
  rwa [ofReal_ofNat] at this

private lemma hchi4I_four_cpow (z : ℂ) :
    (4 : ℂ) ^ z = cexp (2 * ((Real.log 2 : ℝ) : ℂ) * z) := by
  have := hchi4I_cpow (b := 4) (by norm_num) z
  rw [ofReal_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
  rw [this]
  push_cast
  ring_nf

/-! ### The Mellin transform of the odd kernel on the line `Re w = 3/4` -/

/-- The odd kernel `oddKernel (1/4)`, as a complex-valued function. -/
private def hchi4I_K : ℝ → ℂ := (hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).f

private lemma hchi4I_mellin_eq (w : ℂ) :
    mellin hchi4I_K w = (hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).Λ w := by
  rw [(isStrong_hurwitzOddFEPair _).Λ_eq]
  rfl

private lemma hchi4I_mellin_vertical (y : ℝ) :
    mellin hchi4I_K (((3 / 4 : ℝ) : ℂ) + y * I) =
      (2 : ℂ) ^ (1 / 2 + ((2 * y : ℝ) : ℂ) * I) * chi4Xi (1 / 2 + ((2 * y : ℝ) : ℂ) * I) := by
  rw [hchi4I_mellin_eq, chi4Xi, chi4_completedLFunction_eq,
    show (1 / 2 + ((2 * y : ℝ) : ℂ) * I + 1) / 2 = ((3 / 4 : ℝ) : ℂ) + y * I by push_cast; ring]
  set s : ℂ := 1 / 2 + ((2 * y : ℝ) : ℂ) * I
  have hc : (2 : ℂ) ^ s * (2 : ℂ) ^ s * (4 : ℂ) ^ (-s) = 1 := by
    rw [hchi4I_two_cpow, hchi4I_four_cpow, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  linear_combination
    (-(hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).Λ (((3 / 4 : ℝ) : ℂ) + y * I)) * hc

/-! ### Integrability on the vertical line -/

private lemma hchi4I_poly_exp_bound (t : ℝ) :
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

private lemma hchi4I_verticalIntegrable (hdec : HardyChi4Decay) :
    VerticalIntegrable (mellin hchi4I_K) (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := hdec
  set Kc := 24 * Real.exp (Real.pi / 4) / (Real.pi / 4) ^ 4
  show Integrable (fun y : ℝ => mellin hchi4I_K (((3 / 4 : ℝ) : ℂ) + y * I))
  have hcont : Continuous (fun y : ℝ => mellin hchi4I_K (((3 / 4 : ℝ) : ℂ) + y * I)) := by
    simp_rw [hchi4I_mellin_eq]
    exact (isStrong_hurwitzOddFEPair _).differentiable_Λ.continuous.comp (by fun_prop)
  refine Integrable.mono'
    ((integrable_inv_one_add_sq.comp_mul_left' two_ne_zero).const_mul (Real.sqrt 2 * (|C| * Kc)))
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h2n : ‖(2 : ℂ) ^ (1 / 2 + ((2 * y : ℝ) : ℂ) * I)‖ = Real.sqrt 2 := by
    have := norm_cpow_eq_rpow_re_of_pos (two_pos : (0 : ℝ) < 2) (1 / 2 + ((2 * y : ℝ) : ℂ) * I)
    rw [ofReal_ofNat] at this
    rw [this, Real.sqrt_eq_rpow]
    congr 1
    simp
  rw [hchi4I_mellin_vertical, norm_mul, h2n]
  have hb : ‖chi4Xi (1 / 2 + ((2 * y : ℝ) : ℂ) * I)‖ ≤ |C| * Kc * (1 + (2 * y) ^ 2)⁻¹ :=
    calc ‖chi4Xi (1 / 2 + ((2 * y : ℝ) : ℂ) * I)‖
        ≤ C * (1 + |2 * y|) ^ 2 * Real.exp (-(Real.pi / 4) * |2 * y|) := hC (2 * y)
      _ ≤ |C| * ((1 + |2 * y|) ^ 2 * Real.exp (-(Real.pi / 4) * |2 * y|)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (Kc * (1 + (2 * y) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hchi4I_poly_exp_bound (2 * y)) (abs_nonneg C)
      _ = |C| * Kc * (1 + (2 * y) ^ 2)⁻¹ := by ring
  calc Real.sqrt 2 * ‖chi4Xi (1 / 2 + ((2 * y : ℝ) : ℂ) * I)‖
      ≤ Real.sqrt 2 * (|C| * Kc * (1 + (2 * y) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * (|C| * Kc) * (1 + (2 * y) ^ 2)⁻¹ := by ring

/-! ### Mellin inversion and the substitution `x = 4 e^{-2u}`, `t = 2y` -/

/-- `Φ₀(iu) = 4 e^{-3u/2} ψ(e^{-2u})`: the moment `hardyChi4Phi 0` agrees with `hardyChi4G`
on the imaginary axis. -/
theorem hardyChi4Phi_zero_imag (hdec : HardyChi4Decay) (u : ℝ) :
    hardyChi4Phi 0 (I * u) = hardyChi4G (I * u) := by
  set x := 4 * Real.exp (-2 * u) with hxdef
  have hx : 0 < x := by positivity
  have hconv : MellinConvergent hchi4I_K ((3 / 4 : ℝ) : ℂ) :=
    ((isStrong_hurwitzOddFEPair _).hasMellin _).1
  have hcontK : ContinuousAt hchi4I_K x :=
    continuous_ofReal.continuousAt.comp
      ((continuousOn_oddKernel _).continuousAt (Ioi_mem_nhds hx))
  have hinv := mellinInv_mellin_eq (3 / 4 : ℝ) hchi4I_K hx hconv
    (hchi4I_verticalIntegrable hdec) hcontK
  have hlogx : Real.log x = 2 * Real.log 2 - 2 * u := by
    rw [hxdef, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hhalf : cexp (-((Real.log 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    push_cast
    ring
  set G : ℝ → ℂ := fun t => (1 / 2 * cexp (3 * (u : ℂ) / 2)) *
    (chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ 0 * cexp (I * u * t)) with hG
  have e1 : (fun y : ℝ => (x : ℂ) ^ (-(((3 / 4 : ℝ) : ℂ) + y * I)) •
      mellin hchi4I_K (((3 / 4 : ℝ) : ℂ) + y * I)) = fun y => G (2 * y) := by
    funext y
    rw [smul_eq_mul, hchi4I_cpow hx, hchi4I_mellin_vertical, hchi4I_two_cpow, hlogx,
      ← mul_assoc, ← Complex.exp_add]
    have hE : cexp (((2 * Real.log 2 - 2 * u : ℝ) : ℂ) * -(((3 / 4 : ℝ) : ℂ) + y * I) +
        ((Real.log 2 : ℝ) : ℂ) * (1 / 2 + ((2 * y : ℝ) : ℂ) * I)) =
        cexp (-((Real.log 2 : ℝ) : ℂ)) * cexp (3 * (u : ℂ) / 2) *
          cexp (I * u * ((2 * y : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hE, hhalf]
    simp only [hG, pow_zero, mul_one]
    ring
  have e2 : (∫ y : ℝ, G (2 * y)) = |(2 : ℝ)⁻¹| • ∫ t : ℝ, G t :=
    Measure.integral_comp_mul_left G 2
  have e3 : (∫ t : ℝ, G t) = (1 / 2 * cexp (3 * (u : ℂ) / 2)) *
      ∫ t : ℝ, chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ 0 * cexp (I * u * t) :=
    integral_const_mul _ _
  have hL : mellinInv (3 / 4 : ℝ) (mellin hchi4I_K) x =
      1 / 4 * cexp (3 * (u : ℂ) / 2) * hardyChi4Phi 0 (I * u) := by
    rw [mellinInv, e1, e2, e3, hardyChi4Phi, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hL] at hinv
  have hK : hchi4I_K x = chi4Psi (Real.exp (-2 * u) : ℂ) := by
    rw [chi4Psi_ofReal _ (Real.exp_pos _)]
    rfl
  rw [hK] at hinv
  have hx2 : cexp (2 * I * (I * u)) = ((Real.exp (-2 * u) : ℝ) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (u : ℂ)) * I_sq
  have hx3 : cexp (3 * I * (I * u) / 2) = cexp (-(3 * (u : ℂ) / 2)) := by
    congr 1
    linear_combination (3 * (u : ℂ) / 2) * I_sq
  have hP : cexp (3 * (u : ℂ) / 2) * cexp (-(3 * (u : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hardyChi4G, hx2, hx3]
  linear_combination (4 * cexp (-(3 * (u : ℂ) / 2))) * hinv - hardyChi4Phi 0 (I * u) * hP

end RiemannLab

end
