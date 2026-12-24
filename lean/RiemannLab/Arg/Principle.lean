import RiemannLab.Arg.Basic
import RiemannLab.RectResidue

/-!
# Argument principle for rectangles (Step 4, Track 2, PR 4; plan §2.3)

Let `f` be analytic on (a neighbourhood of) the closed rectangle `R` with corners `z`, `w`
(`z.re ≤ w.re`, `z.im ≤ w.im`) and nonvanishing on `∂R`. Then the zeros of `f` in `R` are finitely
many, all of finite order, all in the open rectangle, and

`rectBdryInt (fun s => deriv f s / f s) z w = 2πi · Σ_{ρ zero in R} analyticOrderNatAt f ρ`.

Proof route: `RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto` with
`S` = the zero set and `c p = analyticOrderNatAt f p`; the residue hypothesis is
`(s - p) • f'(s)/f(s) → m` (local factorization `f = (· - p)^m • g`, `g p ≠ 0`).

**Status.** Proved, no `sorry`.
-/

namespace RiemannLab.Arg

open Complex Set Filter Topology
open scoped Interval Real

/-- The lower left corner always lies on the boundary. -/
theorem corner_mem_rectBoundary (z w : ℂ) : z ∈ rectBoundary z w := by
  refine ⟨mem_reProdIm.2 ⟨left_mem_uIcc, left_mem_uIcc⟩, fun h => ?_⟩
  obtain ⟨⟨h1, h2⟩, _⟩ := mem_reProdIm.1 h
  rcases le_total z.re w.re with hle | hle
  · rw [min_eq_left hle] at h1; exact lt_irrefl _ h1
  · rw [max_eq_left hle] at h2; exact lt_irrefl _ h2

theorem openRect_subset_closedRect (z w : ℂ) : openRect z w ⊆ closedRect z w :=
  reProdIm_subset_iff'.2 (.inl ⟨Ioo_subset_Icc_self.trans Icc_subset_uIcc,
    Ioo_subset_Icc_self.trans Icc_subset_uIcc⟩)

/-- With `z.re ≤ w.re`, `z.im ≤ w.im`: closed rectangle = open rectangle ∪ boundary (disjoint). -/
theorem mem_openRect_of_not_mem_boundary {z w s : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hs : s ∈ closedRect z w) (hb : s ∉ rectBoundary z w) : s ∈ openRect z w := by
  have hU : s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) := by
    by_contra h; exact hb ⟨hs, h⟩
  rwa [min_eq_left hre, max_eq_right hre, min_eq_left him, max_eq_right him] at hU

theorem isCompact_closedRect (z w : ℂ) : IsCompact (closedRect z w) :=
  isCompact_uIcc.reProdIm isCompact_uIcc

theorem isPreconnected_closedRect (z w : ℂ) : IsPreconnected (closedRect z w) :=
  (((convex_uIcc z.re w.re).linear_preimage reLm).inter
    ((convex_uIcc z.im w.im).linear_preimage imLm)).isPreconnected

/-- No zero of infinite order: if `f` is analytic on `R` and nonzero at one boundary point (the
corner `z`), then `f` is not locally zero anywhere on `R`. -/
theorem analyticOrderAt_ne_top_of_rect {f : ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedRect z w)) (hbd : ∀ s ∈ rectBoundary z w, f s ≠ 0) :
    ∀ p ∈ closedRect z w, analyticOrderAt f p ≠ ⊤ := by
  intro p hp htop
  have h0 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_closedRect z w) hp
    (analyticOrderAt_eq_top.1 htop)
  have hz := corner_mem_rectBoundary z w
  exact hbd z hz (h0 hz.1)

/-- Zeros in the closed rectangle are finite. -/
theorem finite_zeros_closedRect {f : ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedRect z w)) (hbd : ∀ s ∈ rectBoundary z w, f s ≠ 0) :
    {s | s ∈ closedRect z w ∧ f s = 0}.Finite := by
  set Z := {s | s ∈ closedRect z w ∧ f s = 0} with hZ
  have hZc : IsClosed Z :=
    hf.continuousOn.preimage_isClosed_of_isClosed (isCompact_closedRect z w).isClosed
      isClosed_singleton
  have hZk : IsCompact Z := (isCompact_closedRect z w).of_isClosed_subset hZc fun _ h => h.1
  obtain ⟨t, -, ht⟩ := hZk.elim_nhds_subcover (fun p => {s | s ≠ p → f s ≠ 0}) fun p hp => by
    rcases (hf p hp.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.2 h) (analyticOrderAt_ne_top_of_rect hf hbd p hp.1)
    · exact eventually_nhdsWithin_iff.1 h
  refine t.finite_toSet.subset fun s hs => ?_
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.1 (ht hs)
  by_cases h : s = p
  · exact h ▸ hp
  · exact absurd hs.2 (hsp h)

/-- A zero `p` of finite order has positive `analyticOrderNatAt`. -/
theorem one_le_analyticOrderNatAt {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (htop : analyticOrderAt f p ≠ ⊤) (h0 : f p = 0) : 1 ≤ analyticOrderNatAt f p := by
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  rcases ENat.toNat_eq_zero.1 h with h | h
  · rcases analyticOrderAt_eq_zero.1 h with h | h
    · exact h hf
    · exact h h0
  · exact htop h

/-- Residue of the logarithmic derivative at a zero (or regular point) of finite order:
`(s - p) • f'(s)/f(s) → m` on the punctured neighbourhood, `m = analyticOrderNatAt f p`. -/
theorem tendsto_sub_smul_logDeriv {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (htop : analyticOrderAt f p ≠ ⊤) :
    Tendsto (fun s => (s - p) • (deriv f s / f s)) (𝓝[≠] p)
      (𝓝 (analyticOrderNatAt f p : ℂ)) := by
  obtain ⟨g, hg, hgp, hfe⟩ := hf.analyticOrderAt_ne_top.1 htop
  set m := analyticOrderNatAt f p
  have hlim : Tendsto (fun s => (m : ℂ) + (s - p) * (deriv g s / g s)) (𝓝 p) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun s => (m : ℂ) + (s - p) * (deriv g s / g s)) p :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        (hg.deriv.continuousAt.div hg.continuousAt hgp))
    simpa using hc.tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have h1 := hg.eventually_analyticAt
  have h2 := hg.continuousAt.eventually_ne hgp
  have h3 := hfe.eventually_nhds
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and h3)), self_mem_nhdsWithin]
    with s ⟨hgs, hgs0, hfs⟩ hsp
  have hsp' : s - p ≠ 0 := sub_ne_zero.2 hsp
  have hd : DifferentiableAt ℂ (fun z => z - p) s := differentiableAt_id.sub_const p
  have hpow : (fun z => (z - p) ^ m) s ≠ 0 := pow_ne_zero _ hsp'
  change _ = (s - p) * logDeriv f s
  rw [(logDeriv_congr_nhds hfs).eq_of_nhds]
  simp only [smul_eq_mul]
  have hm := logDeriv_fun_mul (f := fun z => (z - p) ^ m) (g := g) s hpow hgs0 (hd.pow m)
    hgs.differentiableAt
  have hp := logDeriv_fun_pow hd m
  
  rw [hm, hp]
  rw [logDeriv_apply, logDeriv_apply, deriv_sub_const, deriv_id'']
  field_simp

/-- `f'/f` is complex differentiable on `R` minus the zeros. -/
theorem differentiableOn_logDeriv_rect {f : ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedRect z w)) {S : Finset ℂ}
    (hS : ∀ s, s ∈ S ↔ s ∈ closedRect z w ∧ f s = 0) :
    DifferentiableOn ℂ (fun s => deriv f s / f s) (closedRect z w \ S) := by
  intro s hs
  have hne : f s ≠ 0 := fun h => hs.2 (Finset.mem_coe.2 ((hS s).2 ⟨hs.1, h⟩))
  exact ((hf s hs.1).deriv.differentiableAt.div (hf s hs.1).differentiableAt hne).differentiableWithinAt

/-- **Argument principle for rectangles**, finite-set form. `S` is the (finite) set of zeros of
`f` in the closed rectangle; they all lie in the open rectangle because `f ≠ 0` on `∂R`. -/
theorem rectBdryInt_logDeriv_eq_sum {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hf : AnalyticOnNhd ℂ f (closedRect z w))
    (hbd : ∀ s ∈ rectBoundary z w, f s ≠ 0) {S : Finset ℂ}
    (hS : ∀ s, s ∈ S ↔ s ∈ closedRect z w ∧ f s = 0) :
    rectBdryInt (fun s => deriv f s / f s) z w =
      2 * π * I * ∑ p ∈ S, (analyticOrderNatAt f p : ℂ) := by
  have h := RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto
    (f := fun s => deriv f s / f s) (c := fun p => (analyticOrderNatAt f p : ℂ)) (S := S)
    (z := z) (w := w)
    (fun p hp => mem_openRect_of_not_mem_boundary hre him ((hS p).1 hp).1
      (fun hb => hbd p hb ((hS p).1 hp).2))
    (differentiableOn_logDeriv_rect hf hS)
    (fun p hp => tendsto_sub_smul_logDeriv (hf p ((hS p).1 hp).1)
      (analyticOrderAt_ne_top_of_rect hf hbd p ((hS p).1 hp).1))
  rw [rectBdryInt_def]
  exact h.trans (smul_eq_mul _ _)

/-- **Argument principle**, counting form: the boundary integral is `2πi` times the number of
zeros in the open rectangle, with multiplicity. -/
theorem rectBdryInt_logDeriv_eq_count {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hf : AnalyticOnNhd ℂ f (closedRect z w))
    (hbd : ∀ s ∈ rectBoundary z w, f s ≠ 0) :
    rectBdryInt (fun s => deriv f s / f s) z w = 2 * π * I * (rectZeroCount f z w : ℂ) := by
  have hfin := finite_zeros_closedRect hf hbd
  have hset : {s | s ∈ openRect z w ∧ f s = 0} = (hfin.toFinset : Set ℂ) := by
    ext s
    simp only [Finite.coe_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨openRect_subset_closedRect z w h.1, h.2⟩,
      fun h => ⟨mem_openRect_of_not_mem_boundary hre him h.1 (fun hb => hbd s hb h.2), h.2⟩⟩
  rw [rectBdryInt_logDeriv_eq_sum hre him hf hbd (S := hfin.toFinset)
    (fun s => hfin.mem_toFinset), rectZeroCount, hset, finsum_mem_coe_finset, Nat.cast_sum]

/-- Winding-number form: `(2πi)⁻¹ ∮_{∂R} f'/f = #zeros`. -/
theorem winding_eq_count {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (closedRect z w)) (hbd : ∀ s ∈ rectBoundary z w, f s ≠ 0) :
    (2 * π * I)⁻¹ * rectBdryInt (fun s => deriv f s / f s) z w = (rectZeroCount f z w : ℂ) := by
  rw [rectBdryInt_logDeriv_eq_count hre him hf hbd]
  exact inv_mul_cancel_left₀ two_pi_I_ne_zero _

end RiemannLab.Arg
