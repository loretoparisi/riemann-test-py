import RiemannLab.HardyChi4.Defs

/-!
# Hardy's theorem for `L(s, χ₋₄)`: reality and symmetry of `Ξ`

* `chi4Xi_one_sub`: `Ξ(1 - s) = Ξ(s)` (the root number of `χ₋₄` is `1`).
* `conj_chi4Xi`: `conj (Ξ s) = Ξ (conj s)` (Schwarz reflection, identity theorem from `Re s > 1`).
* `conj_chi4Xi_half`, `chi4Xi_half_neg`: `Ξ` is real and even on the critical line.
* `differentiable_chi4Xi`, `continuous_chi4Xi_half`.
* `chi4Xi_half_eq_zero_iff`: zeros of `Ξ` on the critical line are those of `L(s, χ₋₄)`.

Numerically (mpmath): `Ξ(1/2 ± 3i) = 0.23247652405…`, real.

**Status.** Proved.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_zero chi4_one chi4_two chi4_three chi4_ne_one chi4_isPrimitive)

private lemma hchi4R_odd : chi4.Odd := by
  show chi4 (-1) = -1
  rw [show (-1 : ZMod 4) = 3 by decide, chi4_three]

private lemma hchi4R_not_even : ¬ chi4.Even := hchi4R_odd.not_even

private lemma hchi4R_inv : chi4⁻¹ = chi4 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv

private lemma hchi4R_gaussSum : gaussSum chi4 ZMod.stdAddChar = 2 * I := by
  rw [gaussSum]
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have s1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, show ZMod.val (1 : ZMod 4) = 1 from rfl]
    have : 2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = Real.pi / 2 * I := by
      push_cast; ring
    rw [this, exp_pi_div_two_mul_I]
  have s3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, show ZMod.val (3 : ZMod 4) = 3 from rfl]
    have : 2 * (Real.pi : ℂ) * I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        Real.pi / 2 * I + Real.pi * I := by
      push_cast; ring
    rw [this, Complex.exp_add, exp_pi_div_two_mul_I, exp_pi_mul_I]
    ring
  rw [chi4_zero, chi4_one, chi4_two, chi4_three, s1, s3]
  ring

private lemma hchi4R_log_four : Complex.log ((4 : ℕ) : ℂ) = 2 * Complex.log 2 := by
  rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← ofReal_log (by norm_num), ← ofReal_log (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

private lemma hchi4R_four_cpow_half : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
  rw [cpow_def_of_ne_zero (by norm_num), hchi4R_log_four,
    show 2 * Complex.log 2 * (1 / 2) = Complex.log 2 by ring, exp_log (by norm_num)]

open scoped Classical in
private lemma hchi4R_rootNumber : DirichletCharacter.rootNumber chi4 = 1 := by
  rw [DirichletCharacter.rootNumber,
    show (if chi4.Even then 0 else 1) = 1 by simp [hchi4R_not_even], hchi4R_gaussSum, pow_one,
    hchi4R_four_cpow_half]
  field_simp

private lemma hchi4R_pow (s : ℂ) :
    (2 : ℂ) ^ (1 - s) * ((4 : ℕ) : ℂ) ^ (s - 1 / 2) = (2 : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero (by norm_num),
    cpow_def_of_ne_zero (by norm_num), ← Complex.exp_add]
  rw [hchi4R_log_four]
  congr 1
  ring

theorem chi4Xi_one_sub (s : ℂ) : chi4Xi (1 - s) = chi4Xi s := by
  unfold chi4Xi
  rw [chi4_isPrimitive.completedLFunction_one_sub, hchi4R_rootNumber, hchi4R_inv, mul_one,
    ← mul_assoc, hchi4R_pow]

theorem differentiable_chi4Xi : Differentiable ℂ chi4Xi := by
  unfold chi4Xi
  exact (differentiable_const_cpow_of_neZero 2).mul
    (DirichletCharacter.differentiable_completedLFunction chi4_ne_one)

private lemma hchi4R_chi4_conj (a : ZMod 4) : conj (chi4 a) = chi4 a := by
  have h4 : ∀ b : ZMod 4, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide
  rcases h4 a with rfl | rfl | rfl | rfl <;>
    simp only [chi4_zero, chi4_two, chi4_three, map_zero, map_one, map_neg]

private lemma hchi4R_LSeries_conj (s : ℂ) :
    LSeries (fun n => chi4 n) (conj s) = conj (LSeries (fun n => chi4 n) s) := by
  unfold LSeries
  rw [conj_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hchi4R_chi4_conj,
      cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), conj_natCast]

private lemma hchi4R_completed_eq {w : ℂ} (hw : 0 < w.re) :
    DirichletCharacter.completedLFunction chi4 w =
      DirichletCharacter.LFunction chi4 w * Gammaℝ (w + 1) := by
  have hg : Gammaℝ (w + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi4 w (Or.inr (by norm_num)),
    hchi4R_odd.gammaFactor_def, div_mul_cancel₀ _ hg]

private lemma hchi4R_completed_conj (s : ℂ) :
    DirichletCharacter.completedLFunction chi4 (conj s) =
      conj (DirichletCharacter.completedLFunction chi4 s) := by
  have hd : Differentiable ℂ (DirichletCharacter.completedLFunction chi4) :=
    DirichletCharacter.differentiable_completedLFunction chi4_ne_one
  have hf : AnalyticOnNhd ℂ
      (fun z => conj (DirichletCharacter.completedLFunction chi4 (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr (hd (conj z))).differentiableWithinAt)
      isOpen_univ
  have hg : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction chi4) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ => (hd z).differentiableWithinAt) isOpen_univ
  have hev : (fun z => conj (DirichletCharacter.completedLFunction chi4 (conj z)))
      =ᶠ[nhds (2 : ℂ)] DirichletCharacter.completedLFunction chi4 := by
    refine Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by simp)) ?_
    intro z hz
    have hz : 1 < z.re := hz
    have hcz : 1 < (conj z).re := by rwa [conj_re]
    show conj (DirichletCharacter.completedLFunction chi4 (conj z)) =
      DirichletCharacter.completedLFunction chi4 z
    rw [hchi4R_completed_eq (by linarith), hchi4R_completed_eq (by linarith),
      DirichletCharacter.LFunction_eq_LSeries _ hcz, DirichletCharacter.LFunction_eq_LSeries _ hz,
      hchi4R_LSeries_conj, show conj z + 1 = conj (z + 1) by simp, Gammaℝ_conj, map_mul,
      conj_conj, conj_conj]
  have h := congrFun (AnalyticOnNhd.eq_of_eventuallyEq hf hg hev) s
  rw [← h, conj_conj]

theorem conj_chi4Xi (s : ℂ) : conj (chi4Xi s) = chi4Xi (conj s) := by
  unfold chi4Xi
  rw [map_mul, hchi4R_completed_conj, cpow_conj _ _ (by simpa using Real.pi_ne_zero.symm),
    map_ofNat]

theorem conj_chi4Xi_half (t : ℝ) :
    conj (chi4Xi (1 / 2 + t * I)) = chi4Xi (1 / 2 + t * I) := by
  rw [conj_chi4Xi, ← chi4Xi_one_sub (1 / 2 + t * I)]
  congr 1
  apply Complex.ext <;> simp; norm_num

theorem chi4Xi_half_neg (t : ℝ) :
    chi4Xi (1 / 2 + ((-t : ℝ) : ℂ) * I) = chi4Xi (1 / 2 + t * I) := by
  rw [← chi4Xi_one_sub (1 / 2 + t * I)]
  congr 1
  apply Complex.ext <;> simp; norm_num

theorem continuous_chi4Xi_half : Continuous (fun t : ℝ => chi4Xi (1 / 2 + t * I)) :=
  differentiable_chi4Xi.continuous.comp (by fun_prop)

theorem chi4Xi_half_eq_zero_iff (t : ℝ) :
    chi4Xi (1 / 2 + t * I) = 0 ↔ DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0 := by
  have hre : 0 < ((1 : ℂ) / 2 + t * I).re := by simp
  have hg : Gammaℝ ((1 : ℂ) / 2 + t * I + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
  unfold chi4Xi
  rw [hchi4R_completed_eq hre, mul_eq_zero, mul_eq_zero]
  simp only [hg, or_false]
  simp

end RiemannLab

end
