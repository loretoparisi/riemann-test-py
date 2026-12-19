import RiemannLab.ZetaEndpoint
import RiemannLab.ConverseTower

/-!
# The Majorana tower for `ζ`

The ζ analogue of `ConverseTower.lean` and of the tower part of `Endpoint.lean`.
`c_m^ζ(α) = ∫₀^∞ ψ_m(x) M_ζ(x) x^{1-2α} dx` (for `ζ` there is no `C_χ e^{-x}` term, since
`1/ζ(1) = 0`).

* `towerZeta_bounded_iff_normFiniteZeta`: for `0 < α < 1`, bounded partial sums ⇔ `NormFiniteZeta α`.
* `towerZeta_tendsto_atTop_of_not_normFiniteZeta`: otherwise the partial sums tend to `+∞`.
* `riemannHypothesis_iff_towerZeta_bounded`: RH ⇔ the tower is bounded for every `α ∈ (3/4, 1)`.
* `towerZeta_hasSum_countertermZeta_one`: Parseval at `α = 1`, unconditionally.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace RiemannLab

/-- The tower coefficient of `M_ζ`. -/
def towerCoeffZeta (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (levelFun α m x : ℂ) * Mzeta x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

/-! ### The weighted vector of `M_ζ` and its admissibility -/

/-- The weighted vector `x^{(1-2α)/2} M_ζ(x)`. -/
def fVecZetaT (α : ℝ) (x : ℝ) : ℂ := ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * Mzeta x

private lemma norm_fVecZetaT_sq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖fVecZetaT α x‖ ^ 2 = ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α) := by
  rw [fVecZetaT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    mul_pow, sq (x ^ ((1 - 2 * α) / 2)), rpow_half_sq hx]
  ring

private lemma continuousOn_fVecZetaT (α : ℝ) : ContinuousOn (fVecZetaT α) (Ioi 0) := by
  have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * α) / 2)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  exact (Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_Mzeta'

private lemma norm_Mzeta_le_exp_T {x : ℝ} (hx : 0 < x) :
    ‖Mzeta x‖ ≤ (2 * Z 1) * Real.exp (x / 2) := by
  have h1 := norm_Mt_le (1 : DirichletCharacter ℂ 1) hx one_pos le_rfl
  rw [Real.rpow_one] at h1
  have hZ := Z_nonneg 1
  have e1 : x ≤ 2 * Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  calc ‖Mzeta x‖ ≤ Z 1 * x := h1
    _ ≤ Z 1 * (2 * Real.exp (x / 2)) := mul_le_mul_of_nonneg_left e1 hZ
    _ = (2 * Z 1) * Real.exp (x / 2) := by ring

private lemma bound_wfun_fVecZetaT (α : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖(wfun α j x : ℂ) * fVecZetaT α x‖ ≤ (2 * Z 1) * (x ^ j * Real.exp (-(1 / 2 * x))) := by
  have hn : ‖(wfun α j x : ℂ) * fVecZetaT α x‖ = x ^ j * Real.exp (-x) * ‖Mzeta x‖ := by
    rw [fVecZetaT, ← mul_assoc, ← Complex.ofReal_mul, wfun_mul_rpow α j hx, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ j * Real.exp (-x))]
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(1 / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hn]
  calc x ^ j * Real.exp (-x) * ‖Mzeta x‖
      ≤ x ^ j * Real.exp (-x) * ((2 * Z 1) * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left (norm_Mzeta_le_exp_T hx) (by positivity)
    _ = (2 * Z 1) * (x ^ j * Real.exp (-(1 / 2 * x))) := by
        rw [← he]
        ring

/-- `x^{(1-2α)/2} M_ζ` is admissible for every `α`, with no hypothesis. -/
private lemma admissible_fVecZetaT (α : ℝ) : TowerAdmissible α (fVecZetaT α) where
  int j := integrable_of_le_pow_exp
    (((continuousOn_wfun α j).mul (continuousOn_fVecZetaT α)).aestronglyMeasurable
      measurableSet_Ioi) (by norm_num : (0 : ℝ) < 1 / 2) fun x hx => bound_wfun_fVecZetaT α j hx
  memL2 := memLp_of_le_pow_exp
    (((continuousOn_wfun α 1).mul (continuousOn_fVecZetaT α)).aestronglyMeasurable
      measurableSet_Ioi) (by norm_num : (0 : ℝ) < 1 / 2) fun x hx => bound_wfun_fVecZetaT α 1 hx
  intExp := by
    refine integrable_of_le_pow_exp (n := 1) (c := 1 / 4) (A := 2 * Z 1)
      (((continuousOn_wfun_exp α).mul (continuousOn_fVecZetaT α)).aestronglyMeasurable
        measurableSet_Ioi) (by norm_num) fun x hx => ?_
    have h := bound_wfun_fVecZetaT α 1 hx
    have he : Real.exp (x / 4) * Real.exp (-(1 / 2 * x)) = Real.exp (-(1 / 4 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ) * fVecZetaT α x‖
        = Real.exp (x / 4) * ‖(wfun α 1 x : ℂ) * fVecZetaT α x‖ := by
          rw [Complex.ofReal_mul, mul_comm (wfun α 1 x : ℂ), mul_assoc,
            norm_mul (Real.exp (x / 4) : ℂ),
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (x / 4) * ((2 * Z 1) * (x ^ 1 * Real.exp (-(1 / 2 * x)))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (2 * Z 1) * (x ^ 1 * Real.exp (-(1 / 4 * x))) := by
          rw [← he]
          ring

/-- The ζ tower coefficient as an `L²((0,∞), dx)` pairing. -/
lemma towerCoeffZeta_eq_integral (α : ℝ) (m : ℕ) :
    towerCoeffZeta α m = ∫ x, levelVecFun α m x * fVecZetaT α x ∂νpos := by
  unfold towerCoeffZeta
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  simp only [levelVecFun, fVecZetaT]
  rw [← rpow_half_sq hx0 (1 - 2 * α)]
  push_cast
  ring

/-- Bounded ζ tower sums imply `x^{(1-2α)/2} M_ζ ∈ L²(0, ∞)`. -/
lemma memLp_fVecZetaT_of_bounded {α : ℝ} (hα : 0 < α) {C : ℝ}
    (hb : ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C) :
    MemLp (fVecZetaT α) 2 νpos := by
  have hsum : Summable fun m => ‖towerCoeffZeta α m‖ ^ 2 :=
    summable_of_sum_range_le (fun m => by positivity) hb
  have hsum' : Summable fun m => ‖towerCoeffZeta α m‖ ^ (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hsum
  have hmem : Memℓp (towerCoeffZeta α) 2 := memℓp_gen hsum'
  obtain ⟨G, hGdef⟩ : ∃ G : Lp ℂ 2 νpos,
      G = (levelBasis hα).repr.symm (⟨towerCoeffZeta α, hmem⟩ : lp (fun _ : ℕ => ℂ) 2) :=
    ⟨_, rfl⟩
  have hG : ∀ m, ∫ x, levelVecFun α m x * G x ∂νpos = towerCoeffZeta α m := by
    intro m
    rw [← inner_levelVec hα m G, ← levelBasis_coe hα, ← HilbertBasis.repr_apply_apply, hGdef,
      LinearIsometryEquiv.apply_symm_apply]
  have hGadm := admissible_of_memLp hα (Lp.memLp G)
  have hFadm := admissible_fVecZetaT α
  have horth : ∀ m, ∫ x, levelVecFun α m x * (fVecZetaT α - ⇑G) x ∂νpos = 0 := by
    intro m
    have e1 := (integral_levelVecFun_mul hFadm m).1
    have e2 := (integral_levelVecFun_mul hGadm m).1
    calc ∫ x, levelVecFun α m x * (fVecZetaT α - ⇑G) x ∂νpos
        = ∫ x, (levelVecFun α m x * fVecZetaT α x - levelVecFun α m x * G x) ∂νpos := by
          simp only [Pi.sub_apply, mul_sub]
      _ = 0 := by
          rw [integral_sub e1 e2, hG m, ← towerCoeffZeta_eq_integral, sub_self]
  have hae := ae_eq_zero_of_admissible hα (hFadm.sub hGadm) horth
  have hFG : (G : ℝ → ℂ) =ᵐ[νpos] fVecZetaT α := by
    filter_upwards [hae] with x hx
    have h : fVecZetaT α x - G x = 0 := hx
    exact (sub_eq_zero.mp h).symm
  exact MemLp.ae_eq hFG (Lp.memLp G)

private lemma normFiniteZeta_of_towerZeta_bounded {α : ℝ} (hα0 : 0 < α) {C : ℝ}
    (hb : ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C) : NormFiniteZeta α := by
  have hF := memLp_fVecZetaT_of_bounded hα0 hb
  have h := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  exact IntegrableOn.congr_fun h (fun x hx => norm_fVecZetaT_sq α hx) measurableSet_Ioi

private lemma memLp_fVecZetaT_of_integrable {α : ℝ}
    (hw : IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0)) :
    MemLp (fVecZetaT α) 2 νpos := by
  have hm : AEStronglyMeasurable (fVecZetaT α) νpos :=
    (continuousOn_fVecZetaT α).aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact IntegrableOn.congr_fun hw (fun x hx => (norm_fVecZetaT_sq α hx).symm) measurableSet_Ioi

/-- Bessel for the ζ tower. -/
private lemma towerZeta_bounded_of_normFiniteZeta {α : ℝ} (hα0 : 0 < α) (hfin : NormFiniteZeta α)
    (n : ℕ) :
    ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2
      ≤ ∫ x in Ioi (0 : ℝ), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α) := by
  have hF := memLp_fVecZetaT_of_integrable hfin
  set v : Lp ℂ 2 νpos := hF.toLp _ with hv
  have hnorm : ‖v‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α) := by
    rw [L2_norm_sq_eq']
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [hv, h1, norm_fVecZetaT_sq α hx]
  have hB := Orthonormal.sum_inner_products_le (s := Finset.range n) v (levelVec_orthonormal hα0)
  rw [hnorm] at hB
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hB
  congr 2
  rw [inner_levelVec, towerCoeffZeta_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hv, hx]


theorem towerZeta_bounded_iff_normFiniteZeta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C) ↔ NormFiniteZeta α :=
  ⟨fun ⟨_, hC⟩ => normFiniteZeta_of_towerZeta_bounded hα0 hC,
    fun h => ⟨_, towerZeta_bounded_of_normFiniteZeta hα0 h⟩⟩

theorem towerZeta_tendsto_atTop_of_not_normFiniteZeta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : ¬ NormFiniteZeta α) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2) atTop atTop := by
  have hmono : Monotone (fun n => ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2) :=
    monotone_nat_of_le_succ fun n => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
  by_contra hb
  push Not at hb
  exact h (normFiniteZeta_of_towerZeta_bounded hα0 (C := b) fun n => (hb n).le)

/-- **RH ⇔ bounded Majorana tower for `ζ`.** -/
theorem riemannHypothesis_iff_towerZeta_bounded :
    RiemannHypothesis ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1,
      ∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeffZeta α m‖ ^ 2 ≤ C := by
  rw [riemannHypothesis_iff_finite_norm_zeta]
  refine forall₂_congr fun α hα => ?_
  exact (towerZeta_bounded_iff_normFiniteZeta (by linarith [hα.1]) hα.2).symm

/-- **Parseval for the ζ tower at `α = 1`**, unconditionally: `Σ_m |c_m^ζ(1)|² = 𝓒_ζ(1)`. -/
theorem towerZeta_hasSum_countertermZeta_one :
    HasSum (fun m => ‖towerCoeffZeta 1 m‖ ^ 2) (countertermZeta 1) := by
  have hα0 : (0 : ℝ) < 1 := one_pos
  have hF : MemLp (fVecZetaT 1) 2 νpos := by
    refine memLp_fVecZetaT_of_integrable ?_
    refine integrableOn_Mzeta_endpoint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    norm_num
  obtain ⟨v, hv⟩ : ∃ v : Lp ℂ 2 νpos, v = hF.toLp (fVecZetaT 1) := ⟨_, rfl⟩
  have hcoe : (v : ℝ → ℂ) =ᵐ[νpos] fVecZetaT 1 := by
    rw [hv]
    exact hF.coeFn_toLp
  have hc : ∀ m, (levelBasis hα0).repr v m = towerCoeffZeta 1 m := by
    intro m
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe, inner_levelVec, towerCoeffZeta_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  have hn : ‖v‖ ^ 2 = countertermZeta 1 := by
    rw [L2_norm_sq_eq', ← normMzeta_eq_countertermZeta_one]
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [h1, norm_fVecZetaT_sq 1 hx]
    norm_num
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((levelBasis hα0).repr v)
  rw [LinearIsometryEquiv.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hc] at h
  rwa [hn] at h

end RiemannLab
