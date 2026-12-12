import RiemannLab.Converse
import RiemannLab.MajoranaComplete

/-!
# The Majorana tower is bounded iff the norm of `M_χ` is finite

`c_m = towerCoeff χ α m` are the coefficients of `f_χ = M_χ − C_χ e^{-x}` in Majorana's Laguerre
level basis. For `0 < α < 1`:

* `normFinite_of_tower_bounded`: bounded partial sums `Σ_{m<n} |c_m|²` give `NormFinite χ α`
  (completeness of the level basis, `memLp_fVecFun_of_bounded`, then `integrableOn_M_of_fM`).
* `tower_bounded_of_normFinite`: conversely `NormFinite χ α` bounds the partial sums (Bessel).
* `tower_bounded_iff_normFinite`: the two together.
* `tower_tendsto_atTop_of_not_normFinite`: if `NormFinite χ α` fails, the partial sums tend to `+∞`.

With the strict endpoint this gives `tower_tendsto_atTop_of_zero` (`ConverseEndpoint.lean`) as a special case,
and `tower_bounded_iff_normFinite` turns every statement about `NormFinite χ α` into one about the tower.

No hypothesis on GRH is used.
-/

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Bounded tower partial sums imply `NormFinite`** for `0 < α < 1`. -/
theorem normFinite_of_tower_bounded (χ : DirichletCharacter ℂ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {C : ℝ} (hb : ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ C) :
    NormFinite χ α := by
  have hF := memLp_fVecFun_of_bounded χ hα0 hb
  have hw : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
    have h := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    exact IntegrableOn.congr_fun h (fun x hx => norm_fVecFun_sq χ α hx) measurableSet_Ioi
  exact integrableOn_M_of_fM χ hα1 hw

/-- Finite norm of `M_χ` gives finite norm of `f_χ` (they differ by `C_χ e^{-x}`). -/
lemma integrableOn_fM_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1)
    (hfin : NormFinite χ α) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hsum : IntegrableOn (fun x : ℝ => 2 * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      + 2 * ‖Cχ χ‖ ^ 2 * (Real.exp (-x) * x ^ ((2 - 2 * α) - 1))) (Ioi 0) :=
    (hfin.const_mul 2).add (hexp.const_mul _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_fM χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show (0:ℝ) < x from hx)))
  refine hsum.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx
  have hpow' : x ^ ((2 - 2 * α) - 1) = x ^ (1 - 2 * α) := by congr 1; ring
  have hp0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
  have he : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-x)]
  have hsq : ‖fM χ x‖ ^ 2 ≤ 2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
    rw [fM_eq_M_sub]
    have h1 := norm_sub_le (M χ x) (Cχ χ * (Real.exp (-x) : ℂ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h0 := norm_nonneg (M χ x - Cχ χ * (Real.exp (-x) : ℂ))
    nlinarith [sq_nonneg (‖M χ x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (M χ x),
      norm_nonneg (Cχ χ), Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow']
  have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
  calc ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ (2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hp0
    _ ≤ (2 * ‖M χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x)) * x ^ (1 - 2 * α) := by
        gcongr
    _ = _ := by ring

/-- **Bessel for the tower.** If `NormFinite χ α` with `0 < α < 1`, the tower partial sums are
bounded by the weighted norm `∫₀^∞ |f_χ(x)|² x^{1-2α} dx`. -/
theorem tower_bounded_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hfin : NormFinite χ α) (n : ℕ) :
    ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2
      ≤ ∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
  have hw := integrableOn_fM_of_normFinite χ hα1 hfin
  have hF : MemLp (fVecFun χ α) 2 νpos := by
    have hc : ContinuousOn (fVecFun χ α) (Ioi 0) := by
      have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * α) / 2)) (Ioi 0) :=
        continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
      exact (Complex.continuous_ofReal.comp_continuousOn h2).mul (continuousOn_fM χ)
    have hm : AEStronglyMeasurable (fVecFun χ α) νpos :=
      hc.aestronglyMeasurable measurableSet_Ioi
    rw [memLp_two_iff_integrable_sq_norm hm]
    exact IntegrableOn.congr_fun hw (fun x hx => (norm_fVecFun_sq χ α hx).symm) measurableSet_Ioi
  set v : Lp ℂ 2 νpos := hF.toLp _ with hv
  have hnorm : ‖v‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
    rw [L2_norm_sq_eq']
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [hv, h1, norm_fVecFun_sq χ α hx]
  have hB := Orthonormal.sum_inner_products_le (s := Finset.range n) v (levelVec_orthonormal hα0)
  rw [hnorm] at hB
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hB
  congr 2
  rw [inner_levelVec, towerCoeff_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hv, hx]

/-- **Tower ↔ norm.** For `0 < α < 1`, the tower partial sums are bounded iff `NormFinite χ α`. -/
theorem tower_bounded_iff_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ C) ↔ NormFinite χ α :=
  ⟨fun ⟨_, hC⟩ => normFinite_of_tower_bounded χ hα0 hα1 hC,
    fun h => ⟨_, tower_bounded_of_normFinite χ hα0 hα1 h⟩⟩

/-- **Generic divergence.** If the norm of `M_χ` at `α` is infinite (`0 < α < 1`), the Majorana
tower partial sums diverge to `+∞`. -/
theorem tower_tendsto_atTop_of_not_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (h : ¬ NormFinite χ α) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2) atTop atTop := by
  have hmono : Monotone (fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2) :=
    monotone_nat_of_le_succ fun n => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
  by_contra hb
  push Not at hb
  exact h (normFinite_of_tower_bounded χ hα0 hα1 (C := b) fun n => (hb n).le)

end RiemannLab
