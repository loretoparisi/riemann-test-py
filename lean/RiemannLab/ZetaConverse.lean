import RiemannLab.ZFRTrunc
import RiemannLab.ZetaBasics

/-!
# Finite weighted norms of `M_ζ` imply RH

`M_ζ = Mt 1` (trivial character mod 1). A finite weighted norm
`∫₀^∞ |M_ζ(x)|² x^{1-2α} dx` at one `α < 1` makes
`F(s) = ∫₀¹ x^{s-1} M_ζ + ∫₁^∞ x^{s-1} M_ζ` holomorphic on `-1 < Re s < 1 - α`. On
`-1 < Re s < 0`, `F(s) = Γ(s)/ζ(1-2s)`, i.e. `F(s) ζ₁(1-2s) = -2 Γ(s+1)` with the entire
`ζ₁(w) = (w-1) ζ(w)`. The identity theorem extends this to the strip, and `Γ(s+1) ≠ 0` there
excludes zeros of `ζ` with `Re w > 2α - 1`, `w ≠ 1`. Reflection by the functional equation then
gives RH from finite norms for all `α ∈ (3/4, 1)`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation

noncomputable section


namespace RiemannLab

/-- The weighted norm of `M_ζ` at `α` is finite. -/
def NormFiniteZeta (α : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0)

lemma Mzeta_eq : Mzeta = Mt (1 : DirichletCharacter ℂ 1) := rfl

lemma continuousOn_Mzeta' : ContinuousOn Mzeta (Ioi 0) :=
  continuousOn_Mt (1 : DirichletCharacter ℂ 1)

/-- A finite norm at `α` gives integrability of `x^{σ-1} M_ζ` on `(1, ∞)` for `σ < 1 - α`. -/
lemma integrableOn_Mzeta_Ioi_of_normFinite {α : ℝ} (hfin : NormFiniteZeta α) {σ : ℝ}
    (hσ : σ < 1 - α) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖Mzeta t‖) (Ioi 1) := by
  have hA := hfin.mono_set (Ioi_subset_Ioi zero_le_one)
  have hB : IntegrableOn (fun t : ℝ => t ^ (2 * (σ - 1 - (1 - 2 * α) / 2))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hc : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ‖Mzeta t‖) (Ioi 1) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (zero_lt_one.trans hx))).mul
      (continuousOn_Mzeta'.norm.mono (Ioi_subset_Ioi zero_le_one))
  refine Integrable.mono' (hA.add hB) (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
  have h := amgm_rpow (m := ‖Mzeta t‖) (p := (1 - 2 * α) / 2) (q := σ - 1 - (1 - 2 * α) / 2) ht0
    (norm_nonneg _)
  rw [show (1 - 2 * α) / 2 + (σ - 1 - (1 - 2 * α) / 2) = σ - 1 by ring,
    show 2 * ((1 - 2 * α) / 2) = 1 - 2 * α by ring] at h
  simpa only [Pi.add_apply] using h

/-- The continued Mellin transform of `M_ζ`. -/
def Fzeta (s : ℂ) : ℂ := mellinOn (Ioc 0 1) Mzeta s + mellinOn (Ioi 1) Mzeta s

lemma differentiableAt_Fzeta {α : ℝ} (hfin : NormFiniteZeta α) {s : ℂ} (h1 : -1 < s.re)
    (h2 : s.re < 1 - α) : DifferentiableAt ℂ Fzeta s := by
  refine DifferentiableAt.add ?_ ?_
  · refine mellinOn_differentiableAt measurableSet_Ioc (fun t ht => ht.1)
      ((continuousOn_Mzeta'.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (v := (s.re + 1) / 4) (by linarith) ?_
    intro j hj
    exact integrableOn_Mt_Ioc (1 : DirichletCharacter ℂ 1) (by linarith [hj.1])
  · refine mellinOn_differentiableAt measurableSet_Ioi
      (fun t ht => (zero_lt_one.trans ht : (0:ℝ) < t))
      ((continuousOn_Mzeta'.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi)
      (v := (1 - α - s.re) / 4) (by linarith) ?_
    intro j hj
    exact integrableOn_Mzeta_Ioi_of_normFinite hfin (by linarith [hj.2])

lemma mellin_Mzeta_eq_Fzeta {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    mellin Mzeta s = Fzeta s := by
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • Mzeta t) (Ioi 0) := by
    rw [Mzeta_eq]
    exact mellinConvergent_Mt' (1 : DirichletCharacter ℂ 1) h1 h0
  rw [Fzeta, mellinOn, mellinOn, mellin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hconv.mono_set Ioc_subset_Ioi_self) (hconv.mono_set (Ioi_subset_Ioi zero_le_one))]

/-- For `-1 < Re s < 0`: `F(s) ζ₁(1 - 2s) = -2 Γ(s+1)`. -/
lemma Fzeta_mul_eq {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    Fzeta s * riemannZeta₁ (1 - 2 * s) = -2 * Gamma (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at h0
    exact lt_irrefl _ h0
  have hre : 1 < (1 - 2 * s).re := by simp; linarith
  have hw1 : (1 - 2 * s) ≠ 1 := by
    intro h; rw [h, one_re] at hre; exact lt_irrefl _ hre
  have hζ : LSeries ↗(1 : DirichletCharacter ℂ 1) (1 - 2 * s) = riemannZeta (1 - 2 * s) := by
    rw [← LFunction_eq_LSeries _ hre, LFunction_modOne_eq]
  have hζ0 : riemannZeta (1 - 2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hζ1 : riemannZeta₁ (1 - 2 * s) = (-2 * s) * riemannZeta (1 - 2 * s) := by
    rw [riemannZeta_eq_inv_sub_mul hw1, show (1 - 2 * s - 1) = -2 * s by ring, ← mul_assoc,
      mul_inv_cancel₀ (by simpa using hs0), one_mul]
  have hM : mellin Mzeta s = Gamma s / riemannZeta (1 - 2 * s) := by
    rw [← hζ, Mzeta_eq]; exact mellin_Mt (1 : DirichletCharacter ℂ 1) h1 h0
  rw [← mellin_Mzeta_eq_Fzeta h1 h0, hM, hζ1, Gamma_add_one s hs0]
  field_simp

/-- Step 1 threshold for ζ: a finite norm at one `α < 1` excludes zeros with `Re w > 2α − 1`. -/
theorem riemannZeta_ne_zero_of_normFiniteZeta {α : ℝ} (hα : α < 1) (hfin : NormFiniteZeta α)
    {w : ℂ} (hw : 2 * α - 1 < w.re) (hw1 : w ≠ 1) : riemannZeta w ≠ 0 := by
  rcases le_or_gt 1 w.re with hwr | hwr
  · exact riemannZeta_ne_zero_of_one_le_re hwr
  set U : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < 1 - α} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (r := -1)).inter
      (convex_halfSpace_re_lt (r := 1 - α))).isPreconnected
  have hGamma : ∀ s ∈ U, DifferentiableAt ℂ (fun s : ℂ => -2 * Gamma (s + 1)) s := by
    intro s hs
    refine (differentiableAt_const _).mul
      ((differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1))
    have h1 : -1 < s.re := hs.1
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => Fzeta s * riemannZeta₁ (1 - 2 * s)) U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    refine ((differentiableAt_Fzeta hfin hs.1 hs.2).mul ?_).differentiableWithinAt
    exact differentiable_riemannZeta₁.differentiableAt.comp s
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => -2 * Gamma (s + 1)) U :=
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
  have hfg : (fun s : ℂ => Fzeta s * riemannZeta₁ (1 - 2 * s)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      (fun s : ℂ => -2 * Gamma (s + 1)) :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hz0V) (fun s hs => Fzeta_mul_eq hs.1 hs.2)
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0U hfg
  set s : ℂ := (1 - w) / 2 with hs
  have hsre : s.re = (1 - w.re) / 2 := by
    rw [hs, div_ofNat_re, sub_re, one_re]
  have hsU : s ∈ U := ⟨by show -1 < s.re; rw [hsre]; linarith,
    by show s.re < 1 - α; rw [hsre]; linarith⟩
  have h := heq hsU
  have hw' : 1 - 2 * s = w := by rw [hs]; ring
  simp only [hw'] at h
  intro hz
  have hz1 : riemannZeta₁ w = 0 := by
    have := riemannZeta_eq_inv_sub_mul hw1
    rw [hz] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact absurd (inv_eq_zero.mp h') (sub_ne_zero.mpr hw1)
    · exact h'
  rw [hz1, mul_zero] at h
  have hG : Gamma (s + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, one_re, hsre]; linarith)
  exact hG (by linear_combination (-1 / 2 : ℂ) * h.symm)

/-- Finite norms for all `α ∈ (3/4, 1)` imply RH (Hardy–Littlewood direction "norm ⇒ RH"). -/
theorem riemannHypothesis_of_finite_norm_zeta (h : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, NormFiniteZeta α) :
    RiemannHypothesis := by
  -- no zeros with `1/2 < Re w`, `w ≠ 1`
  have key : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1
    rcases le_or_gt 1 w.re with hwr | hwr
    · exact riemannZeta_ne_zero_of_one_le_re hwr
    set α : ℝ := (5 + 2 * w.re) / 8 with hα
    have ha3 : α < 1 := by rw [hα]; linarith
    have ha4 : 2 * α - 1 < w.re := by rw [hα]; linarith
    have ha1 : 3 / 4 < α := by rw [hα]; linarith
    exact riemannZeta_ne_zero_of_normFiniteZeta ha3 (h α ⟨by linarith, ha3⟩) ha4 hw1
  intro ρ hρ htriv hρ1
  rcases le_or_gt ρ.re 0 with h0 | h0
  · exact absurd ((riemannZeta_eq_zero_iff_of_re_nonpos h0).mp hρ) htriv
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hn : ∀ n : ℕ, ρ ≠ -n := by
      intro n hn
      have := congrArg re hn
      simp only [neg_re, natCast_re] at this
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h1 := riemannZeta_one_sub hn hρ1
    rw [hρ, mul_zero] at h1
    refine key (1 - ρ) (by rw [sub_re, one_re]; linarith) ?_ h1
    intro h'
    have := congrArg re h'
    rw [sub_re, one_re] at this
    norm_num at this
    linarith
  · exact heq
  · exact absurd hρ (key ρ hgt hρ1)

end RiemannLab
