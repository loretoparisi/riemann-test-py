import RiemannLab.LaplaceMix
import RiemannLab.TowerCoeff

/-!
# Exact tower coefficients of a Laplace mixture

Generalises `towerCoeff_eq_alt` (`TowerCoeff.lean`) from `fM χ` to any `LaplaceMix`.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

namespace LaplaceMix

variable (F : LaplaceMix)

/-- The integrand of `c_m` against `F.f`, for `x > 0`, as a series of kernel terms. -/
private lemma mix_integrand_eq (α : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (levelFun α m x : ℂ) * F.f x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)
      = (levelNorm α m : ℂ) * ∑' n, F.w n * (lagExpErr (2 * α - 1) m (F.β n) x : ℂ) := by
  set ψ := Real.exp (-x) * lag (2 * α - 1) m (2 * x) with hψ
  have hp : x ^ (2 * α - 1) * x ^ (1 - 2 * α) = 1 := by
    rw [← Real.rpow_add hx]; ring_nf; exact Real.rpow_zero x
  have hlev : levelFun α m x * x ^ (1 - 2 * α) = levelNorm α m * ψ := by
    rw [levelFun, hψ]
    calc _ = levelNorm α m * (Real.exp (-x) * lag (2 * α - 1) m (2 * x))
          * (x ^ (2 * α - 1) * x ^ (1 - 2 * α)) := by ring
      _ = _ := by rw [hp, mul_one]
  have ht : ∑' n, F.w n * (lagExpErr (2 * α - 1) m (F.β n) x : ℂ)
      = (ψ : ℂ) * ∑' n, F.w n * g (F.β n * x) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [lagExpErr, g, hψ]; push_cast; ring
  rw [ht, LaplaceMix.f]
  calc _ = ((levelFun α m x * x ^ (1 - 2 * α) : ℝ) : ℂ)
        * (∑' n, F.w n * g (F.β n * x)) := by push_cast; ring
    _ = _ := by rw [hlev]; push_cast; ring

/-- **L2 for a mixture.** `c_m = K_m Σ_n w_n J(β_n)`. -/
private lemma mix_coeff_eq_tsum_integral (α : ℝ) (m : ℕ) :
    F.coeff α m
      = (levelNorm α m : ℂ) * ∑' n, F.w n *
            ((∫ x in Ioi (0:ℝ), lagExpErr (2 * α - 1) m (F.β n) x : ℝ) : ℂ) := by
  set a := 2 * α - 1
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ → ℂ, H = fun n x => F.w n * (lagExpErr a m (F.β n) x : ℂ) :=
    ⟨_, rfl⟩
  have hb := F.β_nonneg
  have hInt : ∀ n, Integrable (H n) (volume.restrict (Ioi 0)) := by
    intro n
    rw [hH]
    exact (integrableOn_lagExpErr a m (hb n)).ofReal.const_mul _
  have hIF : ∀ n, ∫ x in Ioi (0:ℝ), H n x
      = F.w n * ((∫ x in Ioi (0:ℝ), lagExpErr a m (F.β n) x : ℝ) : ℂ) := by
    intro n
    subst hH
    rw [integral_const_mul, integral_complex_ofReal]
  set C := ∫ x in Ioi (0:ℝ), ‖x * (Real.exp (-x) * lag a m (2 * x))‖
  have hbound : ∀ n, ∫ x in Ioi (0:ℝ), ‖H n x‖ ≤ ‖F.w n‖ * F.β n * C := by
    intro n
    calc ∫ x in Ioi (0:ℝ), ‖H n x‖
        ≤ ∫ x in Ioi (0:ℝ), ‖F.w n‖ * F.β n *
            ‖x * (Real.exp (-x) * lag a m (2 * x))‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrableOn_mul_exp_mul_lag a m).norm.const_mul _) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
            fun x hx => ?_)
          simp only [hH, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using abs_lagExpErr_le a m (hb n) hx)
            (norm_nonneg _)
      _ = ‖F.w n‖ * F.β n * C := integral_const_mul _ _
  have hSum : Summable fun n => ∫ x in Ioi (0:ℝ), ‖H n x‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      ((F.summable_w_beta).mul_right C)
  have hHas := hasSum_integral_of_summable_integral_norm hInt hSum
  have h1 : F.coeff α m = (levelNorm α m : ℂ) * ∫ x in Ioi (0:ℝ), ∑' n, H n x := by
    rw [LaplaceMix.coeff, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mix_integrand_eq F α m hx, hH]
  rw [h1, ← hHas.tsum_eq]
  simp_rw [hIF]

/-- **L3 summed against `w`.** -/
private lemma mix_tsum_Dm_sub_eq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∑' n, F.w n * ((Dm a m (qOf (F.β n)) - Dm a m 1 : ℝ) : ℂ)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1) := by
  have hs : ∀ k, Summable fun n => F.w n * ((qOf (F.β n) : ℂ) ^ k - 1) :=
    fun k => (F.summable_G k).of_norm
  simp_rw [Dm_sub_eq_complex ha]
  have hterm : ∀ n, F.w n * (∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k
        * ((qOf (F.β n) : ℂ) ^ k - 1) + (-1) ^ m * ((qOf (F.β n) : ℂ) ^ (m + 1) - 1))
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * (F.w n * ((qOf (F.β n) : ℂ) ^ k - 1))
        + (-1) ^ m * (F.w n * ((qOf (F.β n) : ℂ) ^ (m + 1) - 1)) := by
    intro n
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  simp_rw [hterm]
  rw [Summable.tsum_add (summable_sum fun k _ => (hs k).mul_left _) ((hs (m + 1)).mul_left _),
    Summable.tsum_finsetSum fun k _ => (hs k).mul_left _, tsum_mul_left]
  simp_rw [tsum_mul_left]
  rfl


/-- **Exact tower coefficients** of a Laplace mixture. -/
theorem coeff_eq_alt {α : ℝ} (hα : 1 / 2 < α) (m : ℕ) :
    F.coeff α m
      = ((levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) / 2 : ℝ) : ℂ) *
          (∑ k ∈ Icc 1 m, ((dd (2 * α - 1) m k : ℝ) : ℂ) * (-1) ^ k * F.G k
            + (-1) ^ m * F.G (m + 1)) := by
  have ha : 0 < 2 * α - 1 := by linarith
  have hG : (m : ℝ) + (2 * α - 1) + 1 = m + 2 * α := by ring
  rw [mix_coeff_eq_tsum_integral, ← mix_tsum_Dm_sub_eq F ha m]
  simp_rw [integral_lagExpErr ha (F.β_nonneg _), hG]
  have ht : ∑' n, F.w n * (((m ! : ℝ) / Real.Gamma (m + 2 * α) / 2
        * (Dm (2 * α - 1) m (qOf (F.β n)) - Dm (2 * α - 1) m 1) : ℝ) : ℂ)
      = (((m ! : ℝ) / Real.Gamma (m + 2 * α) / 2 : ℝ) : ℂ)
        * ∑' n, F.w n * ((Dm (2 * α - 1) m (qOf (F.β n)) - Dm (2 * α - 1) m 1 : ℝ) : ℂ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by push_cast; ring
  rw [ht]
  push_cast
  ring

end LaplaceMix

end RiemannLab
