import RiemannLab.UncondExpansion

/-!
# Elementary bounds for `ζ`, `L(s, χ₀)` and `L'(s, χ)` near `Re s = 1`

* `|ζ(s)| ≤ |s|/|s - 1| + |s|/Re s` for `Re s > 1` (`norm_riemannZeta_le`), by Abel summation
  `ζ(s) = s ∫₁^∞ ⌊t⌋ t^{-s-1} dt = s/(s-1) - s ∫₁^∞ (t - ⌊t⌋) t^{-s-1} dt`;
* the same bound times `2^ω(N)` for the trivial character mod `N` (`norm_LFunctionTrivChar_le`),
  hence `|L(1 + x, χ₀)| ≤ D/x` on `0 < x ≤ 1` (`exists_norm_LFunctionTrivChar_real_le`);
* `|L(1 + x + 2iy, χ²)| ≤ D (|y| + 2)` for `0 < x ≤ 1`, `|y| ≥ 1` (`exists_norm_LFunction_sq_le`),
  the factor appearing in the `3-4-1` inequality;
* `|L'(z, χ)| ≤ B (|Im z| + 2)` on `1 ≤ Re z ≤ 2` for `χ ≠ 1` (`exists_norm_deriv_LFunction_le`),
  by Cauchy's estimate on a circle of radius `1/2` and `norm_LFunction_le`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `|ζ(s)| ≤ |s|/|s-1| + |s|/Re s` for `Re s > 1` (Abel summation:
`ζ(s) = s/(s-1) - s ∫₁^∞ {t} t^{-s-1} dt`). -/
theorem norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  have hs0 : 0 < s.re := by linarith
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n ↦ (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO]
  -- remainder `r t = t - ⌊t⌋₊ ∈ [0, 1)`
  set r : ℝ → ℝ := fun t => t - ⌊t⌋₊ with hr
  have hr0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t := fun t ht => by
    simp only [hr]; linarith [Nat.floor_le ht]
  have hr1 : ∀ t : ℝ, r t ≤ 1 := fun t => by
    simp only [hr]; linarith [Nat.lt_floor_add_one t]
  have hrm : Measurable r :=
    measurable_id.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor)
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hcpow_meas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) :=
    (ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans (show (1:ℝ) < t from ht)).ne')).continuousWithinAt)
      measurableSet_Ioi)
  have hbound : ∀ t ∈ Ioi (1:ℝ), ‖((r t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-s.re - 1) :=
    fun t ht => by
      have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr0 t ht0.le)]
      simp only [neg_re, add_re, one_re, neg_add]
      rw [← sub_eq_add_neg]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (hr1 t)
  have hI2 : IntegrableOn (fun t : ℝ => ((r t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    hint.mono' ((measurable_ofReal.comp hrm).aestronglyMeasurable.mul hcpow_meas)
      ((ae_restrict_mem measurableSet_Ioi).mono hbound)
  have hsplit : ∫ t in Ioi (1:ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1))
      = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s)) -
        ∫ t in Ioi (1:ℝ), ((r t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_sub hI1 hI2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans (show (1:ℝ) < t from ht)).ne'
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
      rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one, hr, hpow]
    push_cast
    ring
  have hval : ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  have hle : ‖∫ t in Ioi (1:ℝ), ((r t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
    have hv : ∫ t in Ioi (1:ℝ), t ^ (-s.re - 1) = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg]
    rw [← hv]
    exact norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono hbound)
  rw [hsplit, hval, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, norm_div, norm_one, mul_one_div]
  · rw [norm_mul]
    calc ‖s‖ * ‖∫ t in Ioi (1:ℝ), ((r t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ ‖s‖ * (1 / s.re) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖s‖ / s.re := by ring

omit [NeZero N] in
lemma norm_eulerFactor_prod_le {s : ℂ} (hs : 0 < s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
  rw [norm_prod]
  rw [← Finset.prod_const (s := N.primeFactors) (2:ℝ)]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_natCast_cpow_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)]
  have : (p:ℝ) ^ (-s).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by simp; linarith)
  linarith

theorem norm_LFunctionTrivChar_le {s : ℂ} (hs : 1 < s.re) :
    ‖LFunctionTrivChar N s‖ ≤ 2 ^ N.primeFactors.card * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs
  rw [LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  exact mul_le_mul (norm_eulerFactor_prod_le (by linarith)) (norm_riemannZeta_le hs)
    (norm_nonneg _) (by positivity)

theorem exists_norm_LFunctionTrivChar_real_le :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ‖LFunctionTrivChar N (1 + x)‖ ≤ D / x := by
  refine ⟨2 ^ N.primeFactors.card * 4, by positivity, fun x hx hx1 => ?_⟩
  have hre : (1 + (x : ℂ)).re = 1 + x := by simp
  have h := norm_LFunctionTrivChar_le (N := N) (s := 1 + x) (by rw [hre]; linarith)
  have hn : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hn1 : ‖(1 + (x : ℂ)) - 1‖ = x := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  rw [hn, hn1, hre, div_self (by linarith : (1 + x) ≠ 0)] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ hx, add_mul, div_mul_cancel₀ _ hx.ne']
  nlinarith

theorem exists_norm_LFunction_sq_le (χ : DirichletCharacter ℂ N) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, 0 < x → x ≤ 1 → 1 ≤ |y| →
      ‖LFunction (χ ^ 2) (1 + x + 2 * I * y)‖ ≤ D * (|y| + 2) := by
  have hre : ∀ x y : ℝ, (1 + x + 2 * I * y : ℂ).re = 1 + x := fun x y => by simp
  have him : ∀ x y : ℝ, (1 + x + 2 * I * y : ℂ).im = 2 * y := fun x y => by simp
  have hnorm : ∀ x y : ℝ, 0 < x → x ≤ 1 → ‖(1 + x + 2 * I * y : ℂ)‖ ≤ 2 + 2 * |y| :=
    fun x y hx hx1 => by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre, him, abs_of_pos (by linarith), abs_mul, abs_two]
      linarith
  by_cases h1 : χ ^ 2 = 1
  · refine ⟨2 ^ N.primeFactors.card * 3, by positivity, fun x y hx hx1 hy => ?_⟩
    rw [h1]
    set s : ℂ := 1 + x + 2 * I * y with hsdef
    have hsre : s.re = 1 + x := hre x y
    have h := norm_LFunctionTrivChar_le (N := N) (s := s) (by rw [hsre]; linarith)
    have hns := hnorm x y hx hx1
    have hs1 : 2 * |y| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      rw [sub_im, one_im, sub_zero, him, abs_mul, abs_two] at this
      exact this
    have hA : ‖s‖ / ‖s - 1‖ ≤ 1 + |y| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg s]
    have hB : ‖s‖ / s.re ≤ 2 + 2 * |y| := by
      rw [div_le_iff₀ (by rw [hsre]; linarith)]
      rw [hsre]
      nlinarith [norm_nonneg s]
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [abs_nonneg y]
  · have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine ⟨2 * N, by positivity, fun x y hx hx1 hy => ?_⟩
    have hsre := hre x y
    have h := norm_LFunction_le (χ ^ 2) h1 (s := 1 + x + 2 * I * y) (by rw [hsre]; linarith)
    rw [hsre] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hns := hnorm x y hx hx1
    have : (N:ℝ) * ‖(1 + x + 2 * I * y : ℂ)‖ ≤ N * (2 + 2 * |y|) :=
      mul_le_mul_of_nonneg_left hns hN.le
    have h2 : 0 ≤ 2 * (N:ℝ) * (|y| + 2) := by positivity
    nlinarith [abs_nonneg y, mul_nonneg h2 hx.le]

theorem exists_norm_deriv_LFunction_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → ‖deriv (LFunction χ) z‖ ≤ B * (|z.im| + 2) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨6 * N, by linarith, fun z hz1 hz2 => ?_⟩
  have hC : ∀ w ∈ Metric.sphere z (1/2), ‖LFunction χ w‖ ≤ 2 * N * (3 + |z.im|) := by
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
    have hw0 : 0 < w.re := by linarith
    have hnw : ‖w‖ ≤ 3 + |z.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos hw0]; linarith
    refine (norm_LFunction_le χ hχ hw0).trans ?_
    rw [div_le_iff₀ hw0]
    have h1 : (N:ℝ) * ‖w‖ ≤ N * (3 + |z.im|) := mul_le_mul_of_nonneg_left hnw (by linarith)
    have h2 : (N:ℝ) * (3 + |z.im|) ≤ 2 * N * (3 + |z.im|) * w.re := by
      have : 0 ≤ (N:ℝ) * (3 + |z.im|) := by positivity
      nlinarith
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
    (differentiable_LFunction hχ).diffContOnCl hC
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [abs_nonneg z.im]

end RiemannLab
