import RiemannLab.DirSeqMellin

/-!
# The single-`α` converse for a `DirSeq`

Generalises `LFunction_ne_zero_of_normFinite` (`Converse.lean`, with `I0`, `I1`, `Kc`,
`mellin_Mt_split` and `K_mul_LFunction_eq` from `GRHFromNorm.lean`) from `L(·, χ)` to the entire
function `D` of a `DirSeq`: a finite norm of `M_A` at `α < 1` excludes zeros of `D` with
`Re w > 2α - 1`. The proof is the same: `𝓜 M̃_A = I₀ + I₁ + C_A/s` on `-1 < Re s < 0`,
`K(s) = s (I₀ + I₁) + C_A` is holomorphic on `-1 < Re s < 1 - α`, `K(s) D(1 - 2s) = Γ(s + 1)` on
`-1 < Re s < 0`, and the identity theorem extends it to `-1 < Re s < 1 - α`.

**Proved here (no `sorry`).** `integrableOn_M_Ioi_of_normFinite`, `mellin_Mt_split_of_normFinite`,
`K_mul_D_eq_of_normFinite`, `D_ne_zero_of_normFinite`, `not_normFinite_of_zero`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

namespace DirSeq

variable (A : DirSeq)

/-- `I₀(s) = ∫₀¹ x^{s-1} M̃_A(x) dx`. -/
def I0 : ℂ → ℂ := mellinOn (Ioc 0 1) A.Mt

/-- `I₁(s) = ∫₁^∞ x^{s-1} M_A(x) dx`. -/
def I1 : ℂ → ℂ := mellinOn (Ioi 1) A.M

/-- `K(s) = s (I₀(s) + I₁(s)) + C_A`. -/
def Kc (s : ℂ) : ℂ := s * (A.I0 s + A.I1 s) + A.Cd

lemma integrableOn_M_Ioi_of_normFinite {α : ℝ} (hfin : A.NormFinite α) {σ : ℝ}
    (hσ : σ < 1 - α) : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖A.M t‖) (Ioi 1) := by
  have hA := (show A.NormFinite α from hfin).mono_set (Ioi_subset_Ioi zero_le_one)
  have hB : IntegrableOn (fun t : ℝ => t ^ (2 * (σ - 1 - (1 - 2 * α) / 2))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ‖A.M t‖) (Ioi 1) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (zero_lt_one.trans hx))).mul
      (A.continuousOn_M.norm.mono (Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' (hA.add hB) (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
  have h := amgm_rpow (m := ‖A.M t‖) (p := (1 - 2 * α) / 2) (q := σ - 1 - (1 - 2 * α) / 2) ht0
    (norm_nonneg _)
  rw [show (1 - 2 * α) / 2 + (σ - 1 - (1 - 2 * α) / 2) = σ - 1 by ring,
    show 2 * ((1 - 2 * α) / 2) = 1 - 2 * α by ring] at h
  simpa only [Pi.add_apply] using h

private lemma dsConv_integrableOn_Mt_Ioc {σ : ℝ} (hσ : -1 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖A.Mt t‖) (Ioc 0 1) := by
  have hint : IntegrableOn (fun t : ℝ => A.Z 1 * t ^ (σ - 1 + 1)) (Ioc 0 1) :=
    Integrable.const_mul (intervalIntegral.intervalIntegrable_rpow' (r := σ - 1 + 1)
      (by linarith)).1 _
  have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ‖A.Mt t‖) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).mul A.continuousOn_Mt.norm
  refine Integrable.mono' hint
    ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
  exact rpow_mul_bound ht.1 (A.Z_nonneg _) (A.norm_Mt_le ht.1 one_pos le_rfl)

private lemma dsConv_differentiableAt_I0 {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ A.I0 s := by
  unfold I0
  refine mellinOn_differentiableAt measurableSet_Ioc (fun t ht => ht.1)
    ((A.continuousOn_Mt.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (v := (s.re + 1) / 4) (by linarith) ?_
  intro j hj
  exact A.dsConv_integrableOn_Mt_Ioc (by linarith [hj.1])

private lemma dsConv_differentiableAt_I1 {α : ℝ} (hfin : A.NormFinite α) {s : ℂ}
    (hs : s.re < 1 - α) : DifferentiableAt ℂ A.I1 s := by
  unfold I1
  refine mellinOn_differentiableAt measurableSet_Ioi
    (fun t ht => (zero_lt_one.trans ht : (0:ℝ) < t))
    ((A.continuousOn_M.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)
    (v := (1 - α - s.re) / 4) (by linarith) ?_
  intro j hj
  exact A.integrableOn_M_Ioi_of_normFinite hfin (by linarith [hj.2])

private lemma dsConv_differentiableAt_Kc {α : ℝ} (hfin : A.NormFinite α) {s : ℂ}
    (h1 : -1 < s.re) (h2 : s.re < 1 - α) : DifferentiableAt ℂ A.Kc s :=
  ((differentiableAt_id (x := s)).mul ((A.dsConv_differentiableAt_I0 h1).add
    (A.dsConv_differentiableAt_I1 hfin h2))).add_const A.Cd

/-- For `-1 < Re s < 0` and `α < 1`: `𝓜M̃_A(s) = I₀(s) + I₁(s) + C_A / s`. -/
lemma mellin_Mt_split_of_normFinite {α : ℝ} (hα : α < 1) (hfin : A.NormFinite α) {s : ℂ}
    (h1 : -1 < s.re) (h0 : s.re < 0) :
    mellin A.Mt s = A.I0 s + A.I1 s + A.Cd / s := by
  have hmeas : AEStronglyMeasurable A.Mt (volume.restrict (Ioi 0)) :=
    A.continuousOn_Mt.aestronglyMeasurable measurableSet_Ioi
  have hmeasM : AEStronglyMeasurable A.M (volume.restrict (Ioi 0)) :=
    A.continuousOn_M.aestronglyMeasurable measurableSet_Ioi
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • A.Mt t) (Ioi 0) := by
    have h := A.mellinConvergent_Mt h1 h0
    unfold MellinConvergent at h
    rw [mellin_convergent_iff_norm le_rfl measurableSet_Ioi hmeas] at h ⊢
    simpa only [ofReal_re] using h
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • A.M t) (Ioi 1) :=
    (mellin_convergent_iff_norm (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi hmeasM).mpr
      (A.integrableOn_M_Ioi_of_normFinite hfin (by linarith))
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hMt : ∀ t, A.Mt t = A.M t - A.Cd := fun t => by simp [M]
  have hsplit : ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • A.Mt t
      = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • A.M t) + A.Cd / s := by
    calc ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • A.Mt t
        = ∫ t in Ioi (1:ℝ), ((t : ℂ) ^ (s - 1) • A.M t - A.Cd * (t : ℂ) ^ (s - 1)) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [hMt, smul_eq_mul]
          ring
      _ = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • A.M t)
            - A.Cd * ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) := by
          rw [integral_sub hint1 (hint2.const_mul A.Cd), integral_const_mul]
      _ = (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • A.M t) + A.Cd / s := by
          rw [integral_Ioi_cpow_of_lt (a := s - 1) (by simp; linarith) zero_lt_one]
          simp only [ofReal_one, one_cpow, sub_add_cancel]
          ring
  simp only [I0, I1, mellinOn]
  rw [mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one)),
    hsplit, add_assoc]

/-- For `-1 < Re s < 0`: `K(s) D(1 - 2s) = Γ(s + 1)`, under a finite norm at one `α < 1`. -/
lemma K_mul_D_eq_of_normFinite {α : ℝ} (hα : α < 1) (hfin : A.NormFinite α) {s : ℂ}
    (h1 : -1 < s.re) (h0 : s.re < 0) :
    A.Kc s * A.D (1 - 2 * s) = Gamma (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at h0
    exact lt_irrefl _ h0
  have hre : 1 < (1 - 2 * s).re := by simp; linarith
  have hL0 : A.D (1 - 2 * s) ≠ 0 := A.D_ne_zero_of_one_lt hre
  have hK : A.Kc s = s * mellin A.Mt s := by
    rw [A.mellin_Mt_split_of_normFinite hα hfin h1 h0, Kc, mul_add s (A.I0 s + A.I1 s),
      mul_div_cancel₀ _ hs0]
  rw [hK, A.mellin_Mt h1 h0, Gamma_add_one s hs0, mul_assoc, div_mul_cancel₀ _ hL0]

/-- **Single-α converse for a `DirSeq`.** A finite norm at `α < 1` excludes zeros of `D`
with `Re w > 2α - 1`. -/
theorem D_ne_zero_of_normFinite {α : ℝ} (hα : α < 1) (hfin : A.NormFinite α) {w : ℂ}
    (hw : 2 * α - 1 < w.re) : A.D w ≠ 0 := by
  rcases le_or_gt w.re 1 with hw1 | hw1
  swap
  · exact A.D_ne_zero_of_one_lt hw1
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
  have hLd : Differentiable ℂ A.D := A.differentiable
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => A.Kc s * A.D (1 - 2 * s)) U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    refine ((A.dsConv_differentiableAt_Kc hfin hs.1 hs.2).mul ?_).differentiableWithinAt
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
  have hfg : (fun s : ℂ => A.Kc s * A.D (1 - 2 * s)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      (fun s : ℂ => Gamma (s + 1)) :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hz0V)
      (fun s hs => A.K_mul_D_eq_of_normFinite hα hfin hs.1 hs.2)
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

/-- A zero `ρ` of `D` makes the norm infinite for every `α < (1 + Re ρ)/2`. -/
theorem not_normFinite_of_zero {ρ : ℂ} (hρ : A.D ρ = 0) {α : ℝ} (hα : α < (1 + ρ.re) / 2)
    (hα1 : α < 1) : ¬ A.NormFinite α := by
  intro hfin
  exact A.D_ne_zero_of_normFinite hα1 hfin (by linarith) hρ

end DirSeq

end RiemannLab
