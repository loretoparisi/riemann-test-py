import RiemannLab.GRHIff
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The single-`α` converse

`LFunction_ne_zero_of_finiteNorms` (`GRHFromNorm.lean`) assumes the weighted norm
`∫₀^∞ |M_χ(x)|² x^{1-2α} dx` is finite for *every* `α ∈ (3/4, 1)`. Here we make it quantitative
with a single `α`:

* `LFunction_ne_zero_of_normFinite`: a finite norm at `α < 1` excludes zeros of `L(·, χ)` with
  `Re w > 2α - 1`. The proof is the one of `GRHFromNorm.lean`, with the strip
  `-1 < Re s < 1/4` replaced by `-1 < Re s < 1 - α`.
* `not_normFinite_of_one_le`: the norm is infinite for `α ≥ 1`, since
  `M_χ(0+) = 1/L(1, χ) ≠ 0` and `x^{1-2α}` is not integrable at `0` for `1 - 2α ≤ -1`.
* `not_normFinite_of_zero`, `not_normFinite_of_zero_reflect`: a nontrivial zero `ρ` makes the
  norm infinite for `α < (1 + Re ρ)/2`, and (for primitive `χ`, via the functional equation) for
  `α < (2 - Re ρ)/2`.
* `re_le_of_normFinite`: a finite norm at `α` forces `α < 1` and `Re ρ ≤ 2α - 1` for every
  nontrivial zero `ρ`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The weighted norm `∫₀^∞ |M_χ(x)|² x^{1-2α} dx` is finite at this `α`. -/
def NormFinite (χ : DirichletCharacter ℂ N) (α : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0)

/-- Sanity check: `FiniteNorms` (all `α ∈ (3/4, 1)`) gives `NormFinite` at each such `α`. -/
lemma normFinite_of_finiteNorms (χ : DirichletCharacter ℂ N) (hfin : FiniteNorms χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) : NormFinite χ α :=
  hfin α hα

/-- A finite norm at `α` gives integrability of `x^{σ-1} M_χ` on `(1, ∞)` for `σ < 1 - α`. -/
lemma integrableOn_M_Ioi_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ}
    (hfin : NormFinite χ α) {σ : ℝ} (hσ : σ < 1 - α) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖M χ t‖) (Ioi 1) := by
  have hA := (show NormFinite χ α from hfin).mono_set (Ioi_subset_Ioi zero_le_one)
  have hB : IntegrableOn (fun t : ℝ => t ^ (2 * (σ - 1 - (1 - 2 * α) / 2))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ‖M χ t‖) (Ioi 1) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (zero_lt_one.trans hx))).mul
      ((continuousOn_M χ).norm.mono (Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' (hA.add hB) (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
  have h := amgm_rpow (m := ‖M χ t‖) (p := (1 - 2 * α) / 2) (q := σ - 1 - (1 - 2 * α) / 2) ht0
    (norm_nonneg _)
  rw [show (1 - 2 * α) / 2 + (σ - 1 - (1 - 2 * α) / 2) = σ - 1 by ring,
    show 2 * ((1 - 2 * α) / 2) = 1 - 2 * α by ring] at h
  simpa only [Pi.add_apply] using h

/-- `I₁` is holomorphic on `Re s < 1 - α` under a finite norm at `α`. -/
lemma differentiableAt_I1_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ}
    (hfin : NormFinite χ α) {s : ℂ} (hs : s.re < 1 - α) : DifferentiableAt ℂ (I1 χ) s := by
  unfold I1
  refine mellinOn_differentiableAt measurableSet_Ioi
    (fun t ht => (zero_lt_one.trans ht : (0:ℝ) < t))
    (((continuousOn_M χ).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)
    (v := (1 - α - s.re) / 4) (by linarith) ?_
  intro j hj
  exact integrableOn_M_Ioi_of_normFinite χ hfin (by linarith [hj.2])

lemma differentiableAt_Kc_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ}
    (hfin : NormFinite χ α) {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 1 - α) :
    DifferentiableAt ℂ (Kc χ) s :=
  ((differentiableAt_id (x := s)).mul ((differentiableAt_I0 χ h1).add
    (differentiableAt_I1_of_normFinite χ hfin h2))).add_const (Cχ χ)

/-- For `-1 < Re s < 0` and `α < 1`: `𝓜M̃_χ(s) = I₀(s) + I₁(s) + C_χ / s`. -/
lemma mellin_Mt_split_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1)
    (hfin : NormFinite χ α) {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    mellin (Mt χ) s = I0 χ s + I1 χ s + Cχ χ / s := by
  have hmeas : AEStronglyMeasurable (Mt χ) (volume.restrict (Ioi 0)) :=
    (continuousOn_Mt χ).aestronglyMeasurable measurableSet_Ioi
  have hmeasM : AEStronglyMeasurable (M χ) (volume.restrict (Ioi 0)) :=
    (continuousOn_M χ).aestronglyMeasurable measurableSet_Ioi
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • Mt χ t) (Ioi 0) := by
    have h := mellinConvergent_Mt χ h1 h0
    unfold MellinConvergent at h
    rw [mellin_convergent_iff_norm le_rfl measurableSet_Ioi hmeas] at h ⊢
    simpa only [ofReal_re] using h
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • M χ t) (Ioi 1) :=
    (mellin_convergent_iff_norm (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi hmeasM).mpr
      (integrableOn_M_Ioi_of_normFinite χ hfin (by linarith))
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hMt : ∀ t, Mt χ t = M χ t - Cχ χ := fun t => by simp [M, Cχ]
  have hsplit : ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • Mt χ t
      = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • M χ t) + Cχ χ / s := by
    calc ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • Mt χ t
        = ∫ t in Ioi (1:ℝ), ((t : ℂ) ^ (s - 1) • M χ t - Cχ χ * (t : ℂ) ^ (s - 1)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [hMt, smul_eq_mul]
          ring
      _ = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • M χ t)
            - Cχ χ * ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) := by
          rw [integral_sub hint1 (hint2.const_mul (Cχ χ)), integral_const_mul]
      _ = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • M χ t) + Cχ χ / s := by
          rw [integral_Ioi_cpow_of_lt (a := s - 1) (by simp; linarith) zero_lt_one]
          simp only [ofReal_one, one_cpow, sub_add_cancel]
          ring
  simp only [I0, I1, mellinOn]
  rw [mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one)),
    hsplit, add_assoc]

/-- For `-1 < Re s < 0`: `K(s) L(1-2s, χ) = Γ(s+1)`, under a finite norm at one `α < 1`. -/
lemma K_mul_LFunction_eq_of_normFinite (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α < 1) (hfin : NormFinite χ α) {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    Kc χ s * LFunction χ (1 - 2 * s) = Gamma (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at h0
    exact lt_irrefl _ h0
  have hre : 1 < (1 - 2 * s).re := by simp; linarith
  have hL : LFunction χ (1 - 2 * s) = LSeries ↗χ (1 - 2 * s) := LFunction_eq_LSeries χ hre
  have hL0 : LFunction χ (1 - 2 * s) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre.le
  have hK : Kc χ s = s * mellin (Mt χ) s := by
    rw [mellin_Mt_split_of_normFinite χ hα hfin h1 h0, Kc, mul_add s (I0 χ s + I1 χ s),
      mul_div_cancel₀ _ hs0]
  rw [hK, mellin_Mt χ h1 h0, ← hL, Gamma_add_one s hs0, mul_assoc, div_mul_cancel₀ _ hL0]

/-- **Single-α converse.** A finite norm at `α` excludes zeros of `L(·, χ)` with `Re w > 2α - 1`. -/
theorem LFunction_ne_zero_of_normFinite (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α < 1) (hfin : NormFinite χ α) {w : ℂ} (hw : 2 * α - 1 < w.re) :
    LFunction χ w ≠ 0 := by
  rcases le_or_gt 1 w.re with hw1 | hw1
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hw1
  set U : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < 1 - α} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (r := -1)).inter
      (convex_halfSpace_re_lt (r := 1 - α))).isPreconnected
  have hGamma : ∀ s ∈ U, DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1)) s := by
    intro s hs
    refine (differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1)
    have h1 : -1 < s.re := hs.1
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => Kc χ s * LFunction χ (1 - 2 * s)) U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    refine ((differentiableAt_Kc_of_normFinite χ hfin hs.1 hs.2).mul ?_).differentiableWithinAt
    exact hLd.differentiableAt.comp s
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => Gamma (s + 1)) U :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hGamma s hs).differentiableWithinAt) hUo
  set V : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < 0} with hV
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hz0V : (-1 / 2 : ℂ) ∈ V := by
    constructor
    · show (-1 : ℝ) < (-1 / 2 : ℂ).re
      norm_num
    · show (-1 / 2 : ℂ).re < 0
      norm_num
  have hz0U : (-1 / 2 : ℂ) ∈ U := by
    have h2 : (-1 / 2 : ℂ).re < 0 := hz0V.2
    exact ⟨hz0V.1, show (-1 / 2 : ℂ).re < 1 - α by linarith⟩
  have hfg : (fun s : ℂ => Kc χ s * LFunction χ (1 - 2 * s)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      (fun s : ℂ => Gamma (s + 1)) :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hz0V)
      (fun s hs => K_mul_LFunction_eq_of_normFinite χ hχ hα hfin hs.1 hs.2)
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0U hfg
  set s : ℂ := (1 - w) / 2 with hs
  have hsre : s.re = (1 - w.re) / 2 := by
    rw [hs, div_ofNat_re, sub_re, one_re]
  have hsU : s ∈ U := ⟨by show -1 < s.re; rw [hsre]; linarith,
    by show s.re < 1 - α; rw [hsre]; linarith⟩
  have h := heq hsU
  have hw' : 1 - 2 * s = w := by rw [hs]; ring
  simp only [hw'] at h
  intro hL
  rw [hL, mul_zero] at h
  exact Gamma_ne_zero_of_re_pos (by rw [add_re, one_re, hsre]; linarith) h.symm

/-- The norm is infinite for `α ≥ 1`: `M_χ(0+) = 1/L(1, χ) ≠ 0`. -/
theorem not_normFinite_of_one_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : 1 ≤ α) : ¬ NormFinite χ α := by
  intro hfin
  set c : ℝ := ‖Cχ χ‖ with hc
  have hc0 : 0 < c := by
    rw [hc, norm_pos_iff, Cχ, one_div]
    exact inv_ne_zero (LFunction_apply_one_ne_zero hχ)
  set d0 : ℝ := min 1 (c / (2 * (Z 1 + 1))) with hd0
  have hZ := Z_nonneg 1
  have hd00 : 0 < d0 := lt_min one_pos (div_pos hc0 (by linarith))
  -- On `(0, d0)`, `‖M_χ(x)‖ ≥ c/2`.
  have hlow : ∀ x ∈ Ioo (0:ℝ) d0, c / 2 ≤ ‖M χ x‖ := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.le.trans (min_le_left _ _)
    have hx2 : x ≤ c / (2 * (Z 1 + 1)) := hx.2.le.trans (min_le_right _ _)
    have hMt : ‖Mt χ x‖ ≤ Z 1 * x := by
      simpa only [Real.rpow_one] using norm_Mt_le χ hx.1 one_pos le_rfl
    have hZx : Z 1 * x ≤ c / 2 := by
      have h2 : (Z 1 + 1) * x ≤ c / 2 := by
        rw [le_div_iff₀ (by linarith)] at hx2
        linarith
      nlinarith [hx.1]
    have hMeq : Cχ χ = M χ x - Mt χ x := by simp [M, Cχ]
    have := norm_sub_le (M χ x) (Mt χ x)
    rw [← hMeq] at this
    linarith
  have hsub : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioo 0 d0) :=
    hfin.mono_set Ioo_subset_Ioi_self
  have hpow : IntegrableOn (fun x : ℝ => (c / 2) ^ 2 * x ^ (1 - 2 * α)) (Ioo 0 d0) := by
    refine Integrable.mono' hsub ?_
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx => ?_))
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Ioo (0:ℝ) d0) =>
        Or.inl (ne_of_gt hx.1))).aestronglyMeasurable measurableSet_Ioo)
    · have hxp : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx.1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hxp)]
      have h1 := hlow x hx
      have h2 : (c / 2) ^ 2 ≤ ‖M χ x‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      exact mul_le_mul_of_nonneg_right h2 hxp
  have hpow' : IntegrableOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioo 0 d0) := by
    have h := hpow.const_mul ((c / 2) ^ 2)⁻¹
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hd00).mp hpow'
  linarith

/-- A nontrivial zero `ρ` makes the norm infinite for `α < (1 + Re ρ)/2`. -/
theorem not_normFinite_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α : ℝ} (hα : α < (1 + ρ.re) / 2) : ¬ NormFinite χ α := by
  intro hfin
  rcases le_or_gt 1 α with h1 | h1
  · exact not_normFinite_of_one_le χ hχ h1 hfin
  · exact LFunction_ne_zero_of_normFinite χ hχ h1 hfin (by linarith) hρ.2.2

/-- Functional-equation reflection of nontrivial zeros. -/
lemma conj_one_sub_mem_zeros (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : ρ ∈ zeros χ) : (starRingEnd ℂ) (1 - ρ) ∈ zeros χ := by
  obtain ⟨h0, h1, hρ⟩ := hρ
  have hΛ := completedLFunction_eq_zero χ h0 hρ
  have hfe := hprim.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel, hΛ] at hfe
  have hN : ((N : ℂ) ^ (1 - ρ - 1 / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne N)) h.1
  have hΛ' : completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hN
      · exact absurd h' (rootNumber_ne_zero hprim)
    · exact h
  have hre1 : 0 < (1 - ρ).re := by rw [sub_re, one_re]; linarith
  have hre2 : (1 - ρ).re < 1 := by rw [sub_re, one_re]; linarith
  have hL' : LFunction χ⁻¹ (1 - ρ) = 0 := by
    have hne0 : (1 - ρ) ≠ 0 := by
      intro h
      rw [h, zero_re] at hre1
      exact lt_irrefl _ hre1
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl hne0), hΛ', zero_div]
  rw [LFunction_inv_conj χ hχ, map_eq_zero] at hL'
  exact ⟨by rwa [conj_re], by rwa [conj_re], hL'⟩

/-- A nontrivial zero `ρ` of a primitive `χ` makes the norm infinite for `α < (2 - Re ρ)/2`. -/
theorem not_normFinite_of_zero_reflect (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zeros χ) {α : ℝ} (hα : α < (2 - ρ.re) / 2) :
    ¬ NormFinite χ α := by
  refine not_normFinite_of_zero χ hχ (conj_one_sub_mem_zeros χ hprim hχ hρ) ?_
  rw [conj_re, sub_re, one_re]
  linarith

/-- Summary: a finite norm at `α` forces `α < 1` and `Re ρ ≤ 2α - 1` for every nontrivial zero. -/
theorem re_le_of_normFinite (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hfin : NormFinite χ α) : α < 1 ∧ ∀ ρ ∈ zeros χ, ρ.re ≤ 2 * α - 1 := by
  refine ⟨?_, fun ρ hρ => ?_⟩
  · by_contra h
    exact not_normFinite_of_one_le χ hχ (not_lt.mp h) hfin
  · by_contra h
    exact not_normFinite_of_zero χ hχ hρ (by linarith [not_le.mp h]) hfin

end RiemannLab
