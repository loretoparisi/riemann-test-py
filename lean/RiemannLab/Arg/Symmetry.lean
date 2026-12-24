import RiemannLab.Arg.Principle
import RiemannLab.EM.Chi4

/-!
# Reflection symmetry `s ↦ 1 − s̄` of the nontrivial zeros (Step 4, Track 2, PR 4; §2.2)

* Generic: `analyticOrderAt` is invariant under `s ↦ conj s` for functions with
  `F (conj s) = conj (F s)`, and under `s ↦ 1 − s` for `F (1 − s) = h s * F s` with `h`
  analytic and nonzero (locally).
* `ζ`: zeros with `0 < Re ρ < 1` are symmetric under `ρ ↦ 1 − ρ̄`, with equal order
  (`completedRiemannZeta_one_sub`, `completedRiemannZeta_conj`, `riemannZeta_def_of_ne_zero`,
  `Gammaℝ` analytic and nonzero on `Re > 0`). Also `ord ζ₁ = ord ζ` off `s = 1`.
* `χ₋₄`: `L(s̄) = conj L(s)` (new: identity theorem from the Dirichlet series on `Re s > 1`,
  as in Mathlib's `riemannZeta_conj`), `χ₋₄⁻¹ = χ₋₄`, and
  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` (`chi4_isPrimitive`; only
  `rootNumber_ne_zero` is used, not the value `ε = 1`).
* **Key lemma** `eq_half_and_simple_of_count_eq_one`: if a rectangle symmetric about
  `Re s = 1/2` (`z.re + w.re = 1`) whose zero set is closed under the reflection contains zeros
  of total multiplicity 1, the zero is simple and on the critical line.

**Status.** Proved.
-/

namespace RiemannLab.Arg

open Complex Set Filter Topology DirichletCharacter RiemannLab.EM
open scoped ComplexConjugate

/-! ### Generic order invariance -/

private theorem symm_eventually_conj {P : ℂ → Prop} {ρ : ℂ} (h : ∀ᶠ z in 𝓝 ρ, P z) :
    ∀ᶠ z in 𝓝 (conj ρ), P (conj z) := by
  have ht : Tendsto (fun z : ℂ => conj z) (𝓝 (conj ρ)) (𝓝 ρ) := by
    simpa using (Complex.continuous_conj.tendsto (conj ρ))
  exact ht.eventually h

private theorem symm_analyticAt_conj {g : ℂ → ℂ} {ρ : ℂ} (hg : AnalyticAt ℂ g ρ) :
    AnalyticAt ℂ (fun s => conj (g (conj s))) (conj ρ) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [symm_eventually_conj hg] with z hz
  have := hz.conj_conj
  simpa [Function.comp_def] using this

private theorem symm_order_conj (F : ℂ → ℂ) (ρ : ℂ) :
    analyticOrderAt (fun s => conj (F (conj s))) (conj ρ) = analyticOrderAt F ρ := by
  by_cases hF : AnalyticAt ℂ F ρ
  · by_cases htop : analyticOrderAt F ρ = ⊤
    · rw [htop]
      rw [analyticOrderAt_eq_top] at htop ⊢
      filter_upwards [symm_eventually_conj htop] with z hz
      simp [hz]
    · obtain ⟨n, h⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← h]
      replace h := h.symm
      obtain ⟨g, hg, hg0, hfg⟩ := hF.analyticOrderAt_eq_natCast.1 h
      refine (symm_analyticAt_conj hF).analyticOrderAt_eq_natCast.2
        ⟨fun s => conj (g (conj s)), symm_analyticAt_conj hg, by simpa using hg0, ?_⟩
      filter_upwards [symm_eventually_conj hfg] with z hz
      rw [hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj]
  · rw [analyticOrderAt_of_not_analyticAt hF, analyticOrderAt_of_not_analyticAt]
    intro h
    apply hF
    have := symm_analyticAt_conj h
    simpa using this

/-- Order is invariant under the conjugation symmetry `F (conj s) = conj (F s)`. -/
theorem analyticOrderAt_conj_eq {F : ℂ → ℂ} (hF : ∀ s, F (conj s) = conj (F s)) (ρ : ℂ) :
    analyticOrderAt F (conj ρ) = analyticOrderAt F ρ := by
  have : (fun s => conj (F (conj s))) = F := funext fun s => by rw [hF, conj_conj]
  rw [← symm_order_conj F ρ, this]

/-- Order is invariant under `s ↦ 1 − s` when `F (1 − s) = h s * F s` near `ρ`, `h` analytic and
nonzero at `ρ`. -/
theorem analyticOrderAt_one_sub_eq {F h : ℂ → ℂ} {ρ : ℂ}
    (hFh : ∀ᶠ s in 𝓝 ρ, F (1 - s) = h s * F s) (hh : AnalyticAt ℂ h ρ) (hh0 : h ρ ≠ 0)
    (hF : AnalyticAt ℂ F ρ) (hF' : AnalyticAt ℂ F (1 - ρ)) :
    analyticOrderAt F (1 - ρ) = analyticOrderAt F ρ := by
  have _hF' := hF'
  have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ := by fun_prop
  have hd : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
    rw [deriv_const_sub, deriv_id'']; norm_num
  have h1 := analyticOrderAt_comp_of_deriv_ne_zero (f := F) hg hd
  rw [← h1, analyticOrderAt_congr (show (F ∘ fun s => 1 - s) =ᶠ[𝓝 ρ] h * F from hFh),
    analyticOrderAt_mul hh hF, analyticOrderAt_eq_zero.2 (.inr hh0), zero_add]

/-! ### Riemann zeta -/

theorem completedRiemannZeta_one_sub_conj (s : ℂ) :
    completedRiemannZeta (1 - conj s) = conj (completedRiemannZeta s) := by
  rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj]

/-- Zeros with `Im ≠ 0` lie in the open strip. -/
theorem riemannZeta_zero_re_mem {s : ℂ} (hz : riemannZeta s = 0) (him : s.im ≠ 0) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.1 h)).1 hz
    apply him
    rw [hn]
    simp
  · by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) hz

private theorem symm_analyticAt_completedZeta {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    AnalyticAt ℂ completedRiemannZeta ρ := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have hopen : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  filter_upwards [hopen.mem_nhds (by simp [h0, h1])] with z hz
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  exact differentiableAt_completedZeta hz.1 hz.2

private theorem symm_analyticAt_zeta {ρ : ℂ} (h1 : ρ ≠ 1) : AnalyticAt ℂ riemannZeta ρ := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_compl_singleton.mem_nhds h1] with z hz
  exact differentiableAt_riemannZeta hz

/-- In `Re > 0`, `s ≠ 1`, the order of `ζ` equals the order of `Λ = completedRiemannZeta`. -/
theorem analyticOrderAt_riemannZeta_eq_completed {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ = analyticOrderAt completedRiemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hev : riemannZeta =ᶠ[𝓝 ρ] completedRiemannZeta * fun s => (Gammaℝ s)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hρ0] with z hz
    simp [riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  have hG : AnalyticAt ℂ (fun s => (Gammaℝ s)⁻¹) ρ :=
    differentiable_Gammaℝ_inv.analyticAt ρ
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (symm_analyticAt_completedZeta hρ0 h1) hG,
    (analyticOrderAt_eq_zero (f := fun s => (Gammaℝ s)⁻¹)).2 (.inr (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))), add_zero]

/-- **Reflection of zeros of `ζ`** in the critical strip. -/
theorem riemannZeta_one_sub_conj_eq_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hρ : riemannZeta ρ = 0) : riemannZeta (1 - conj ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have h0' : 0 < (1 - conj ρ).re := by simp; linarith
  have hσ0 : 1 - conj ρ ≠ 0 := by rintro h; rw [h] at h0'; simp at h0'
  rw [riemannZeta_def_of_ne_zero hρ0, div_eq_zero_iff] at hρ
  have hΛ : completedRiemannZeta ρ = 0 := hρ.resolve_right (Gammaℝ_ne_zero_of_re_pos h0)
  rw [riemannZeta_def_of_ne_zero hσ0, completedRiemannZeta_one_sub_conj, hΛ, map_zero, zero_div]

/-- **Equal multiplicity** under the reflection. -/
theorem analyticOrderAt_riemannZeta_one_sub_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt riemannZeta (1 - conj ρ) = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  have h0' : 0 < (1 - conj ρ).re := by simp; linarith
  have hσ1 : 1 - conj ρ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hc : 1 - conj ρ = conj (1 - ρ) := by simp
  have hτ0 : 1 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hτ1 : 1 - ρ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [analyticOrderAt_riemannZeta_eq_completed h0' hσ1,
    analyticOrderAt_riemannZeta_eq_completed h0 hρ1, hc,
    analyticOrderAt_conj_eq completedRiemannZeta_conj]
  refine analyticOrderAt_one_sub_eq (h := fun _ => 1) (Eventually.of_forall fun s => ?_)
    analyticAt_const one_ne_zero (symm_analyticAt_completedZeta hρ0 hρ1)
    (symm_analyticAt_completedZeta hτ0 hτ1)
  rw [completedRiemannZeta_one_sub, one_mul]

/-- Off `s = 1`, `ζ₁ = (s - 1) ζ` has the same zeros and orders as `ζ`. -/
theorem analyticOrderAt_riemannZeta₁_eq {ρ : ℂ} (h1 : ρ ≠ 1) :
    analyticOrderAt riemannZeta₁ ρ = analyticOrderAt riemannZeta ρ := by
  have hev : riemannZeta₁ =ᶠ[𝓝 ρ] (fun s => s - 1) * riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds h1] with z hz
    have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
    simp only [Pi.mul_apply, riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ hz',
      one_mul]
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop) (symm_analyticAt_zeta h1),
    (analyticOrderAt_eq_zero (f := fun s : ℂ => s - 1)).2 (.inr (sub_ne_zero.2 h1)), zero_add]

theorem riemannZeta₁_eq_zero_iff {s : ℂ} (h1 : s ≠ 1) :
    riemannZeta₁ s = 0 ↔ riemannZeta s = 0 := by
  rw [riemannZeta_eq_inv_sub_mul h1, mul_eq_zero, inv_eq_zero]
  simp [sub_ne_zero.2 h1]

/-! ### `L(s, χ₋₄)` -/

theorem chi4_inv : chi4⁻¹ = chi4 := by
  refine MulChar.ext' fun a => ?_
  rw [MulChar.inv_apply_eq_inv']
  fin_cases a
  · exact (show chi4 0 = 0 from chi4_zero) ▸ inv_zero
  · exact (show chi4 1 = 1 from chi4_one) ▸ inv_one
  · exact (show chi4 2 = 0 from chi4_two) ▸ inv_zero
  · exact (show chi4 3 = -1 from chi4_three) ▸ by norm_num

theorem chi4_odd : chi4.Odd := by
  show chi4 (-1) = -1
  rw [show (-1 : ZMod 4) = 3 from rfl, chi4_three]

private theorem symm_conj_of_re_gt {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → F (conj s) = conj (F s)) (s : ℂ) :
    F (conj s) = conj (F s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (F (conj z))) univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hF _)).differentiableWithinAt) isOpen_univ
  have hgz (z : ℂ) (hz : c + 1 < z.re) : conj (F (conj z)) = F z := by
    rw [h z (by linarith), conj_conj]
  have heq : EqOn (fun z ↦ conj (F (conj z))) F univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq (hF.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ ((c + 2 : ℝ) : ℂ))
      (eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show c + 1 < ((c + 2 : ℝ) : ℂ).re by rw [ofReal_re]; linarith)) hgz)
  have := heq (mem_univ s)
  simp only at this
  rw [← this, conj_conj]

private theorem symm_chi4_conj_apply (n : ℕ) : conj (chi4 n) = chi4 n := by
  simp only [chi4, MulChar.ringHomComp_apply]
  exact map_intCast _ _

/-- `L(conj s, χ₋₄) = conj (L(s, χ₋₄))` (real character). -/
theorem LFunction_chi4_conj (s : ℂ) :
    LFunction chi4 (conj s) = conj (LFunction chi4 s) := by
  refine symm_conj_of_re_gt differentiable_LFunction_chi4 1 (fun z hz => ?_) s
  have hz' : 1 < (conj z).re := by rwa [conj_re]
  rw [LFunction_eq_LSeries _ hz, LFunction_eq_LSeries _ hz', LSeries, LSeries, conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [LSeries.term]
  split_ifs with hn
  · simp
  · rw [map_div₀, symm_chi4_conj_apply, ← conj_natCast n,
      conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_conj, conj_natCast]

private theorem symm_L_eq (s : ℂ) :
    LFunction chi4 s = completedLFunction chi4 s / Gammaℝ (s + 1) := by
  rw [LFunction_eq_completed_div_gammaFactor chi4 s (.inr (by norm_num)),
    chi4_odd.gammaFactor_def]

private theorem symm_Gammaℝ_ne {s : ℂ} (hs : -1 < s.re) : Gammaℝ (s + 1) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private theorem symm_completed_eq {s : ℂ} (hs : -1 < s.re) :
    completedLFunction chi4 s = LFunction chi4 s * Gammaℝ (s + 1) := by
  rw [symm_L_eq, div_mul_cancel₀ _ (symm_Gammaℝ_ne hs)]

theorem completedLFunction_chi4_conj (s : ℂ) :
    completedLFunction chi4 (conj s) = conj (completedLFunction chi4 s) := by
  refine symm_conj_of_re_gt (differentiable_completedLFunction chi4_ne_one) 0
    (fun z hz => ?_) s
  have hz' : -1 < (conj z).re := by rw [conj_re]; linarith
  rw [symm_completed_eq hz', symm_completed_eq (by linarith), map_mul, LFunction_chi4_conj,
    ← Gammaℝ_conj, map_add, map_one]

/-- The functional equation for `χ₋₄`, with `χ₋₄⁻¹ = χ₋₄`. -/
theorem completedLFunction_chi4_one_sub (s : ℂ) :
    completedLFunction chi4 (1 - s) =
      (4 : ℂ) ^ (s - 1 / 2) * rootNumber chi4 * completedLFunction chi4 s := by
  rw [chi4_isPrimitive.completedLFunction_one_sub s, chi4_inv, Nat.cast_ofNat]

/-- Zeros with `Im ≠ 0` lie in the open strip. -/
theorem LFunction_chi4_zero_re_mem {s : ℂ} (hz : LFunction chi4 s = 0) (him : s.im ≠ 0) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨hg, -⟩ := (LFunction_eq_zero_iff_of_re_nonpos chi4_isPrimitive (not_lt.1 h)).mp hz
    obtain ⟨n, hn⟩ := (gammaFactor_eq_zero_iff_of_odd chi4_odd).1 hg
    have : s = -(2 * n) - 1 := by rw [← hn]; ring
    apply him
    rw [this]; simp
  · by_contra h
    exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (not_lt.1 h) hz

theorem LFunction_chi4_one_sub_conj_eq_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hρ : LFunction chi4 ρ = 0) : LFunction chi4 (1 - conj ρ) = 0 := by
  have hΛ : completedLFunction chi4 ρ = 0 := by
    rw [symm_completed_eq (by linarith), hρ, zero_mul]
  rw [symm_L_eq, completedLFunction_chi4_one_sub, completedLFunction_chi4_conj, hΛ, map_zero,
    mul_zero, zero_div]

theorem analyticOrderAt_LFunction_chi4_one_sub_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (LFunction chi4) (1 - conj ρ) = analyticOrderAt (LFunction chi4) ρ := by
  have hΛd := differentiable_completedLFunction chi4_ne_one
  have hGd : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hLe : LFunction chi4 = completedLFunction chi4 * fun s => (Gammaℝ (s + 1))⁻¹ := by
    funext s; rw [symm_L_eq, Pi.mul_apply, div_eq_mul_inv]
  have hord : ∀ τ : ℂ, -1 < τ.re →
      analyticOrderAt (LFunction chi4) τ = analyticOrderAt (completedLFunction chi4) τ := by
    intro τ hτ
    rw [hLe, analyticOrderAt_mul (hΛd.analyticAt τ) (hGd.analyticAt τ),
      (analyticOrderAt_eq_zero (f := fun s : ℂ => (Gammaℝ (s + 1))⁻¹)).2
        (.inr (inv_ne_zero (symm_Gammaℝ_ne hτ))), add_zero]
  have hc : 1 - conj ρ = conj (1 - ρ) := by simp
  rw [hord _ (by simp; linarith), hord _ (by linarith), hc,
    analyticOrderAt_conj_eq completedLFunction_chi4_conj]
  have hhd : Differentiable ℂ (fun s : ℂ => (4 : ℂ) ^ (s - 1 / 2) * rootNumber chi4) :=
    fun s => ((differentiableAt_id.sub_const _).const_cpow (.inl (by norm_num))).mul_const _
  refine analyticOrderAt_one_sub_eq (h := fun s : ℂ => (4 : ℂ) ^ (s - 1 / 2) * rootNumber chi4)
    (Eventually.of_forall fun s => completedLFunction_chi4_one_sub s) (hhd.analyticAt ρ)
    (mul_ne_zero (fun h => by rw [cpow_eq_zero_iff] at h; norm_num at h)
      (rootNumber_ne_zero chi4_isPrimitive)) (hΛd.analyticAt ρ) (hΛd.analyticAt _)

/-! ### Symmetric rectangles -/

theorem one_sub_conj_mem_openRect {z w p : ℂ} (hsym : z.re + w.re = 1)
    (hp : p ∈ openRect z w) : 1 - conj p ∈ openRect z w := by
  simp only [openRect, mem_reProdIm, mem_Ioo, sub_re, one_re, conj_re, sub_im, one_im, conj_im,
    zero_sub, neg_neg] at hp ⊢
  refine ⟨⟨?_, ?_⟩, hp.2⟩ <;> linarith [hp.1.1, hp.1.2]

/-- **Key lemma.** In a rectangle symmetric about `Re s = 1/2` whose zero set is closed under
`s ↦ 1 − s̄`, total multiplicity 1 forces a single simple zero on the critical line. -/
theorem eq_half_and_simple_of_count_eq_one {f : ℂ → ℂ} {z w : ℂ} (hsym : z.re + w.re = 1)
    (hf : AnalyticOnNhd ℂ f (closedRect z w))
    (htop : ∀ p ∈ openRect z w, analyticOrderAt f p ≠ ⊤)
    (hrefl : ∀ p ∈ openRect z w, f p = 0 → f (1 - conj p) = 0)
    (hcount : rectZeroCount f z w = 1) :
    ∃ ρ : ℂ, {s | s ∈ openRect z w ∧ f s = 0} = {ρ} ∧ ρ.re = 1 / 2 ∧
      analyticOrderNatAt f ρ = 1 := by
  set Z : Set ℂ := {s | s ∈ openRect z w ∧ f s = 0} with hZdef
  have hcount' : ∑ᶠ p ∈ Z, analyticOrderNatAt f p = 1 := hcount
  have hone : ∀ p ∈ Z, 1 ≤ analyticOrderNatAt f p := fun p hp =>
    one_le_analyticOrderNatAt (hf p (openRect_subset_closedRect _ _ hp.1)) (htop p hp.1) hp.2
  have hfin : Z.Finite := by
    by_contra hinf
    have hsub : Z ∩ Function.support (fun p => analyticOrderNatAt f p) = Z := by
      refine inter_eq_left.2 fun p hp => ?_
      exact Nat.one_le_iff_ne_zero.1 (hone p hp)
    rw [finsum_mem_eq_zero_of_infinite (by rwa [hsub])] at hcount'
    exact zero_ne_one hcount'
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount'
  have hcard : hfin.toFinset.card ≤ 1 := by
    calc hfin.toFinset.card = ∑ _p ∈ hfin.toFinset, 1 := by simp
      _ ≤ ∑ p ∈ hfin.toFinset, analyticOrderNatAt f p :=
          Finset.sum_le_sum fun p hp => hone p (hfin.mem_toFinset.1 hp)
      _ = 1 := hcount'
  have hne : hfin.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hcount'
    exact zero_ne_one hcount'
  obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 hne))
  have hZ : Z = {ρ} := by
    rw [← hfin.coe_toFinset, hρ, Finset.coe_singleton]
  rw [hρ, Finset.sum_singleton] at hcount'
  have hρZ : ρ ∈ Z := by rw [hZ]; rfl
  have hmir : 1 - conj ρ ∈ Z :=
    ⟨one_sub_conj_mem_openRect hsym hρZ.1, hrefl ρ hρZ.1 hρZ.2⟩
  rw [hZ, mem_singleton_iff] at hmir
  have hre := congrArg Complex.re hmir
  simp only [sub_re, one_re, conj_re] at hre
  exact ⟨ρ, hZ, by linarith, hcount'⟩

end RiemannLab.Arg
