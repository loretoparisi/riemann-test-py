import RiemannLab.MeasMix
import RiemannLab.TowerCoeff

/-!
# Exact tower coefficients of a continuous Laplace mixture

Generalises `LaplaceMix.coeff_eq_alt` (`MixExact.lean`) from series to integrals over the nodes
(Fubini against `levelFun`).

The nodes `u` are unbounded, so the per-node bound `|e^{-ux} - 1| ≤ ux` of `MixExact` is replaced
by `|e^{-ux} - 1| ≤ √u √x`: the integrand on `(0,∞)²` is then dominated by
`(√x |e^{-x} λ_m(2x)|) · (‖w(u)‖ √u)`, a product of integrable functions. Likewise
`|q(u)^k - 1| ≤ 2k √u` makes every `G(k)` integrand integrable.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

private lemma measMix_abs_exp_sub_one_le_sqrt {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) - 1| ≤ Real.sqrt t := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)])]
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.exp_pos (-t)
  rcases le_or_gt t 1 with h | h
  · have hs := Real.sq_sqrt ht
    have hs0 := Real.sqrt_nonneg t
    have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr h
    nlinarith
  · have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr h.le
    linarith

private lemma measMix_abs_lagExpErr_le (a : ℝ) (m : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) :
    |lagExpErr a m u x|
      ≤ Real.sqrt x * |Real.exp (-x) * lag a m (2 * x)| * Real.sqrt u := by
  rw [lagExpErr, abs_mul _ (Real.exp _ - 1)]
  have h := measMix_abs_exp_sub_one_le_sqrt (mul_nonneg hu hx.le)
  rw [Real.sqrt_mul hu] at h
  have := abs_nonneg (Real.exp (-x) * lag a m (2 * x))
  calc _ ≤ |Real.exp (-x) * lag a m (2 * x)| * (Real.sqrt u * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h this
    _ = _ := by ring

private lemma measMix_continuous_lag (a : ℝ) (m : ℕ) : Continuous (lag a m) := by
  unfold lag; fun_prop

private lemma measMix_integrableOn_sqrt_mul (a : ℝ) (m : ℕ) :
    IntegrableOn (fun x : ℝ => Real.sqrt x * |Real.exp (-x) * lag a m (2 * x)|) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * lag a m (2 * x)) (Ioi 0) := by
    simpa using integrableOn_exp_mul_lag a m one_pos
  have h2 := integrableOn_mul_exp_mul_lag a m
  have hc := measMix_continuous_lag a m
  refine (h1.norm.add h2.norm).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul, abs_abs]
  have hs0 := Real.sqrt_nonneg x
  have hp := abs_nonneg (Real.exp (-x) * lag a m (2 * x))
  rw [abs_mul] at hp
  have : Real.sqrt x ≤ 1 + |x| := by
    rcases le_or_gt x 0 with h | h
    · rw [Real.sqrt_eq_zero'.mpr h]; positivity
    · have := Real.sq_sqrt h.le; rw [abs_of_pos h]; nlinarith
  rw [abs_of_nonneg hs0]
  nlinarith

private lemma measMix_norm_qOf_pow_sub_one_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    ‖(qOf u : ℂ) ^ k - 1‖ ≤ k * (2 * Real.sqrt u) := by
  have hq1 : qOf u ≤ 1 := qOf_le_one hu
  have hq0 : -1 ≤ qOf u := by rw [qOf, le_div_iff₀ (by linarith)]; linarith
  have hcast : (qOf u : ℂ) ^ k - 1 = ((qOf u ^ k - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← geom_sum_mul, abs_mul]
  have hg : |∑ i ∈ range k, qOf u ^ i| ≤ k := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range k, |qOf u ^ i| ≤ 1 := fun i _ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hq0, hq1⟩)
    simpa using Finset.sum_le_sum this
  have hd : |qOf u - 1| ≤ 2 * Real.sqrt u := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hs := Real.sq_sqrt hu
    have hs0 := Real.sqrt_nonneg u
    have : 1 - qOf u = 2 * u / (1 + u) := by rw [qOf]; field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (Real.sqrt u - 1), mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 1))]
  exact mul_le_mul hg hd (abs_nonneg _) (Nat.cast_nonneg _)

namespace MeasMix

variable (F : MeasMix)

private lemma measMix_integrable_G_term (k : ℕ) :
    Integrable (fun u => F.w u * ((qOf u : ℂ) ^ k - 1)) (volume.restrict (Ioi 0)) := by
  have hm : Measurable fun u : ℝ => (qOf u : ℂ) ^ k - 1 := by
    unfold qOf; fun_prop
  refine (F.half_moment.const_mul (k * 2)).mono' (F.meas.mul hm.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [norm_mul]
  have := measMix_norm_qOf_pow_sub_one_le (le_of_lt hu) k
  calc ‖F.w u‖ * ‖(qOf u : ℂ) ^ k - 1‖ ≤ ‖F.w u‖ * (k * (2 * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

private lemma measMix_integrand_eq (α : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (levelFun α m x : ℂ) * F.f x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)
      = (levelNorm α m : ℂ) *
          ∫ u in Ioi (0 : ℝ), F.w u * (lagExpErr (2 * α - 1) m u x : ℂ) := by
  set ψ := Real.exp (-x) * lag (2 * α - 1) m (2 * x) with hψ
  have hp : x ^ (2 * α - 1) * x ^ (1 - 2 * α) = 1 := by
    rw [← Real.rpow_add hx]; ring_nf; exact Real.rpow_zero x
  have hlev : levelFun α m x * x ^ (1 - 2 * α) = levelNorm α m * ψ := by
    rw [levelFun, hψ]
    calc _ = levelNorm α m * (Real.exp (-x) * lag (2 * α - 1) m (2 * x))
          * (x ^ (2 * α - 1) * x ^ (1 - 2 * α)) := by ring
      _ = _ := by rw [hp, mul_one]
  have ht : ∫ u in Ioi (0 : ℝ), F.w u * (lagExpErr (2 * α - 1) m u x : ℂ)
      = (ψ : ℂ) * ∫ u in Ioi (0 : ℝ), F.w u * g (u * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [lagExpErr, g, hψ]; push_cast; ring
  rw [ht, MeasMix.f]
  calc _ = ((levelFun α m x * x ^ (1 - 2 * α) : ℝ) : ℂ)
        * (∫ u in Ioi (0 : ℝ), F.w u * g (u * x)) := by push_cast; ring
    _ = _ := by rw [hlev]; push_cast; ring

private lemma measMix_integrable_prod (a : ℝ) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ => F.w p.2 * (lagExpErr a m p.2 p.1 : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hc := measMix_continuous_lag a m
  have hdom := (measMix_integrableOn_sqrt_mul a m).mul_prod F.half_moment
  have hcont : Continuous fun p : ℝ × ℝ => (lagExpErr a m p.2 p.1 : ℂ) := by
    unfold lagExpErr; fun_prop
  refine hdom.mono' (F.meas.comp_snd.mul hcont.aestronglyMeasurable) ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (Filter.Eventually.of_forall fun p hp => ?_)
  obtain ⟨hx, hu⟩ := hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := measMix_abs_lagExpErr_le a m (le_of_lt (show (0:ℝ) < p.2 from hu))
    (show (0:ℝ) < p.1 from hx)
  calc ‖F.w p.2‖ * |lagExpErr a m p.2 p.1|
      ≤ ‖F.w p.2‖ * (Real.sqrt p.1 * |Real.exp (-p.1) * lag a m (2 * p.1)|
          * Real.sqrt p.2) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- **L2 for a continuous mixture.** -/
private lemma measMix_coeff_eq_integral (α : ℝ) (m : ℕ) :
    towerCoeffOf F.f α m
      = (levelNorm α m : ℂ) * ∫ u in Ioi (0 : ℝ), F.w u *
            ((∫ x in Ioi (0:ℝ), lagExpErr (2 * α - 1) m u x : ℝ) : ℂ) := by
  set a := 2 * α - 1
  have h1 : towerCoeffOf F.f α m = (levelNorm α m : ℂ) *
      ∫ x in Ioi (0:ℝ), ∫ u in Ioi (0 : ℝ), F.w u * (lagExpErr a m u x : ℂ) := by
    rw [towerCoeffOf, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => measMix_integrand_eq F α m hx
  rw [h1, integral_integral_swap (f := fun x u => F.w u * (lagExpErr a m u x : ℂ))
    (measMix_integrable_prod F a m)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [integral_const_mul, integral_complex_ofReal]

/-- **L3 integrated against `w`.** -/
private lemma measMix_integral_Dm_sub_eq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ u in Ioi (0 : ℝ), F.w u * ((Dm a m (qOf u) - Dm a m 1 : ℝ) : ℂ)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1) := by
  have hs := measMix_integrable_G_term F
  simp_rw [Dm_sub_eq_complex ha]
  have hterm : ∀ u, F.w u * (∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k
        * ((qOf u : ℂ) ^ k - 1) + (-1) ^ m * ((qOf u : ℂ) ^ (m + 1) - 1))
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * (F.w u * ((qOf u : ℂ) ^ k - 1))
        + (-1) ^ m * (F.w u * ((qOf u : ℂ) ^ (m + 1) - 1)) := by
    intro u
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  simp_rw [hterm]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hs k).const_mul _)
      ((hs (m + 1)).const_mul _),
    integral_finsetSum _ fun k _ => (hs k).const_mul _, integral_const_mul]
  simp_rw [integral_const_mul]
  rfl

/-- **Exact tower coefficients** of a continuous Laplace mixture. -/
theorem coeff_eq_alt {α : ℝ} (hα : 1 / 2 < α) (m : ℕ) :
    towerCoeffOf F.f α m
      = ((levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) / 2 : ℝ) : ℂ) *
          (∑ k ∈ Icc 1 m, ((dd (2 * α - 1) m k : ℝ) : ℂ) * (-1) ^ k * F.G k
            + (-1) ^ m * F.G (m + 1)) := by
  have ha : 0 < 2 * α - 1 := by linarith
  have hG : (m : ℝ) + (2 * α - 1) + 1 = m + 2 * α := by ring
  rw [measMix_coeff_eq_integral, ← measMix_integral_Dm_sub_eq F ha m]
  have ht : ∫ u in Ioi (0 : ℝ), F.w u *
        ((∫ x in Ioi (0:ℝ), lagExpErr (2 * α - 1) m u x : ℝ) : ℂ)
      = (((m ! : ℝ) / Real.Gamma (m + 2 * α) / 2 : ℝ) : ℂ)
        * ∫ u in Ioi (0 : ℝ), F.w u
            * ((Dm (2 * α - 1) m (qOf u) - Dm (2 * α - 1) m 1 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [integral_lagExpErr ha (le_of_lt hu), hG]
    push_cast; ring
  rw [ht]
  push_cast
  ring

end MeasMix

end RiemannLab
