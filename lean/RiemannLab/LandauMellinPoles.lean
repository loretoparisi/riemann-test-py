import RiemannLab.LandauMellinDefect

/-!
# Landau's theorem with poles: a one-sided bound forces cancellation of zeros

Pole variant of the one-sided Mellin form of Landau's theorem (`LandauMellin.lean`).

Let `a ≥ 0` with `S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`) and
`LSeries a = 1/(s-1) - E₁'/E₁ + E₂'/E₂` on `Re s > 1`, with `E₁, E₂` holomorphic on `Re s > β`,
`E₁ ≠ 0` on the real ray `(β, ∞)` and `E₂ 2 ≠ 0`. Then (`analyticOrderAt_eq_of_partialSum_le`)
`E₁` and `E₂` have the **same order of vanishing** at every point of `Re s > β`.

The zeros of `E₂` enter `LSeries a` with the "wrong" sign: they are simple poles of the defect
series `D(s) = Σ (n + C n^β - S(n)) n^{-1-s}` with residue `-ord/ρ`, so they can cancel zeros of
`E₁` off the axis, and `ne_zero_of_partialSum_le` (`E₂ = 1`) does not apply.

**Proof.**
* `D` has nonnegative coefficients and `E₁ E₂ D` continues to `Re s > β` (`defect_setup`).
* *Sign lemma* (`not_eventually_nonneg_sub_logDeriv`): at a real zero `x₀` of `E₂` at or right of
  the abscissa `t` of `D`, `x D(x) = K(x) - E₂'(x)/E₂(x)` with `K` continuous, so
  `(x - x₀) x D(x) → -ord < 0` as `x → x₀⁺`, contradicting `D(x) ≥ 0`. Hence `E₂ ≠ 0` on `[t, ∞)`,
  so `D` is holomorphic near the real ray `(t - δ, ∞)`, and Landau (`LandauNonneg.lean`) gives
  `t ≤ β`.
* Then `LSeries a = 1/(s-1) + G` with `G` holomorphic on `Re s > β`, so the Wronskian identity
  `E₁' E₂ - E₁ E₂' + G E₁ E₂ = 0` holds on `Re s > β`, and it forces equal orders
  (`analyticOrderAt_eq_of_wronskian`).

This is the discrete counterpart of the classical "Landau's lemma for Dirichlet integrals of one
sign, with simple poles" (residues on the real axis of the good sign force all residues in the
half-plane to vanish). Ideas only; nothing was copied from any external development.

**Honesty label.** Classical type, newly formalised. It is a *conditional bridge*: the one-sided
bound is an input, not proved. See `LandauMellinNonsplit.lean` for the application to non-split
primes (candidate B).
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- **Wronskian ⇒ equal orders.** If `E₁, E₂, G` are analytic at `s₀`, `E₁, E₂` have finite
order at `s₀`, and `E₁' E₂ - E₁ E₂' + G E₁ E₂ = 0` near `s₀`, then `E₁` and `E₂` have the same
order of vanishing at `s₀`. -/
theorem analyticOrderAt_eq_of_wronskian {E₁ E₂ G : ℂ → ℂ} {s₀ : ℂ}
    (h₁ : AnalyticAt ℂ E₁ s₀) (h₂ : AnalyticAt ℂ E₂ s₀) (hG : AnalyticAt ℂ G s₀)
    (h₁t : analyticOrderAt E₁ s₀ ≠ ⊤) (h₂t : analyticOrderAt E₂ s₀ ≠ ⊤)
    (hW : ∀ᶠ z in 𝓝 s₀, deriv E₁ z * E₂ z - E₁ z * deriv E₂ z + G z * E₁ z * E₂ z = 0) :
    analyticOrderAt E₁ s₀ = analyticOrderAt E₂ s₀ := by
  -- local factorisation and derivative formula
  have key : ∀ {E : ℂ → ℂ}, AnalyticAt ℂ E s₀ → analyticOrderAt E s₀ ≠ ⊤ →
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s₀ ∧ g s₀ ≠ 0 ∧
        (∀ᶠ z in 𝓝 s₀, E z = (z - s₀) ^ analyticOrderNatAt E s₀ * g z) ∧
        (∀ᶠ z in 𝓝 s₀, (z - s₀) * deriv E z =
          (z - s₀) ^ analyticOrderNatAt E s₀ *
            ((analyticOrderNatAt E s₀ : ℂ) * g z + (z - s₀) * deriv g z)) := by
    intro E hE hEt
    obtain ⟨g, hg, hg0, hEv⟩ := hE.analyticOrderAt_ne_top.mp hEt
    set m := analyticOrderNatAt E s₀
    simp only [smul_eq_mul] at hEv
    refine ⟨g, hg, hg0, hEv, ?_⟩
    filter_upwards [hEv.eventuallyEq_nhds, hg.eventually_analyticAt] with z hz hgz
    rw [hz.deriv_eq]
    have hd : HasDerivAt (fun x => (x - s₀) ^ m * g x)
        ((m : ℂ) * (z - s₀) ^ (m - 1) * 1 * g z + (z - s₀) ^ m * deriv g z) z :=
      (((hasDerivAt_id z).sub_const s₀).pow m).mul hgz.differentiableAt.hasDerivAt
    rw [hd.deriv]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm]; simp
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  obtain ⟨g₁, hg₁, hg₁0, hE₁, hD₁⟩ := key h₁ h₁t
  obtain ⟨g₂, hg₂, hg₂0, hE₂, hD₂⟩ := key h₂ h₂t
  set m₁ := analyticOrderNatAt E₁ s₀
  set m₂ := analyticOrderNatAt E₂ s₀
  set B : ℂ → ℂ := fun z => ((m₁ : ℂ) - m₂) * g₁ z * g₂ z +
    (z - s₀) * (deriv g₁ z * g₂ z - g₁ z * deriv g₂ z + G z * g₁ z * g₂ z) with hBdef
  have hBev : ∀ᶠ z in 𝓝 s₀, (z - s₀) ^ (m₁ + m₂) * B z = 0 := by
    filter_upwards [hW, hE₁, hE₂, hD₁, hD₂] with z hw e1 e2 d1 d2
    have : (z - s₀) * (deriv E₁ z * E₂ z - E₁ z * deriv E₂ z + G z * E₁ z * E₂ z) = 0 := by
      rw [hw, mul_zero]
    have h' : (z - s₀) * (deriv E₁ z * E₂ z - E₁ z * deriv E₂ z + G z * E₁ z * E₂ z) =
        ((z - s₀) * deriv E₁ z) * E₂ z - E₁ z * ((z - s₀) * deriv E₂ z)
          + (z - s₀) * G z * E₁ z * E₂ z := by ring
    rw [h', d1, d2, e1, e2] at this
    rw [← this, hBdef, pow_add]
    ring
  have hBpunct : ∀ᶠ z in 𝓝[≠] s₀, B z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hBev, self_mem_nhdsWithin] with z hz hne
    have : (z - s₀) ^ (m₁ + m₂) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    exact (mul_eq_zero.mp hz).resolve_left this
  have hBc : ContinuousAt B s₀ := by
    have c1 := hg₁.continuousAt
    have c2 := hg₂.continuousAt
    have c1' := hg₁.deriv.continuousAt
    have c2' := hg₂.deriv.continuousAt
    have cG := hG.continuousAt
    simp only [hBdef]
    fun_prop
  have hB0 : B s₀ = 0 :=
    tendsto_nhds_unique (hBc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hBpunct.mono fun z hz => hz.symm))
  simp only [hBdef, sub_self, zero_mul, add_zero] at hB0
  have hm : (m₁ : ℂ) - m₂ = 0 := by
    rcases mul_eq_zero.mp hB0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hg₁0
    · exact absurd h hg₂0
  have hmn : m₁ = m₂ := by exact_mod_cast sub_eq_zero.mp hm
  rw [← Nat.cast_analyticOrderNatAt h₁t, ← Nat.cast_analyticOrderNatAt h₂t]
  exact congrArg _ hmn

/-- **Sign lemma.** At a real zero `x₀` of finite order of `E`, the function `K - E'/E`
(with `K` continuous at `x₀`) has a pole with negative residue, so its real part cannot stay
`≥ 0` on the right of `x₀`. -/
theorem not_eventually_nonneg_sub_logDeriv {E K : ℂ → ℂ} {x₀ : ℝ}
    (hE : AnalyticAt ℂ E x₀) (hEt : analyticOrderAt E x₀ ≠ ⊤) (hE0 : E x₀ = 0)
    (hK : ContinuousAt K x₀) :
    ¬ ∀ᶠ x : ℝ in 𝓝[>] x₀, 0 ≤ (K x - deriv E x / E x).re := by
  intro hpos
  obtain ⟨h, hh, hh0, hEq⟩ := (hE.analyticOrderNatAt_eq_iff hEt).mp rfl
  set m := analyticOrderNatAt E (x₀ : ℂ) with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have := hEq.self_of_nhds
    rw [h0, hE0] at this
    simp at this
    exact hh0 this.symm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  -- the regular part
  set G : ℂ → ℂ := fun z => (z - x₀) * K z - m - (z - x₀) * deriv h z / h z with hG
  have hGc : ContinuousAt G x₀ := by
    have h1 : ContinuousAt h x₀ := hh.continuousAt
    have h2 : ContinuousAt (deriv h) x₀ := hh.deriv.continuousAt
    simp only [hG]
    fun_prop (disch := exact hh0)
  have hGx : G x₀ = -m := by simp [hG]
  -- identity near x₀
  have hev : ∀ᶠ z : ℂ in 𝓝 (x₀ : ℂ), z ≠ (x₀ : ℂ) →
      (z - x₀) * (K z - deriv E z / E z) = G z := by
    have hne : ∀ᶠ z in 𝓝 (x₀ : ℂ), h z ≠ 0 := hh.continuousAt.eventually_ne hh0
    have han : ∀ᶠ z in 𝓝 (x₀ : ℂ), AnalyticAt ℂ h z := hh.eventually_analyticAt
    have hEq' := hEq.eventually_nhds
    filter_upwards [hne, han, hEq', hEq] with z hz1 hz2 hz3 hz4 hzx
    have hd : deriv E z = deriv (fun w => (w - x₀) ^ m * h w) z := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hz3] with w hw
      simpa using hw
    have hdiff : HasDerivAt (fun w => (w - x₀) ^ m * h w)
        ((m : ℂ) * (z - x₀) ^ (m - 1) * 1 * h z + (z - x₀) ^ m * deriv h z) z := by
      apply HasDerivAt.mul
      · exact ((hasDerivAt_id z).sub_const _).pow m
      · exact hz2.differentiableAt.hasDerivAt
    rw [hd, hdiff.deriv, hz4]
    have hzx' : z - x₀ ≠ 0 := sub_ne_zero.mpr hzx
    simp only [hG, smul_eq_mul, hn]
    field_simp
    push_cast
    simp only [Nat.succ_eq_add_one, pow_succ]
    ring
  -- pass to the real right neighbourhood
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] x₀) (𝓝 (x₀ : ℂ)) :=
    (continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => (G x).re) (𝓝[>] x₀) (𝓝 (-(m : ℝ))) := by
    have := (continuous_re.tendsto _).comp ((hGc.tendsto).comp hof)
    rw [hGx] at this
    simpa [Function.comp_def] using this
  have hge : ∀ᶠ x : ℝ in 𝓝[>] x₀, 0 ≤ (G x).re := by
    filter_upwards [hpos, hof.eventually hev, self_mem_nhdsWithin] with x hx1 hx2 hx3
    have hxne : (x : ℂ) ≠ x₀ := by
      intro h'; exact (ne_of_gt (show x₀ < x from hx3)) (ofReal_injective h')
    rw [← hx2 hxne]
    have : ((x : ℂ) - x₀) = ((x - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [this, re_ofReal_mul]
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hx3)) hx1
  have := ge_of_tendsto hlim hge
  have hm1 : (1 : ℝ) ≤ m := by rw [hn]; push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  linarith

/-- A Dirichlet series with nonnegative coefficients is `≥ 0` at real points of absolute
convergence. -/
lemma LSeries_re_nonneg_of_nonneg {d : ℕ → ℂ} (hd : 0 ≤ d) {y : ℝ}
    (hy : LSeries.abscissaOfAbsConv d < y) : 0 ≤ (LSeries d y).re := by
  have hsum : LSeriesSummable d y :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hy)
  rw [LSeries, Complex.re_tsum hsum]
  exact tsum_nonneg fun n => (Complex.nonneg_iff.mp (LSeries.term_nonneg (hd n) y)).1

/-- **Landau's theorem with poles, one-sided partial-sum form.** Let `a ≥ 0` with
`S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`), and suppose
`LSeries a = 1/(s-1) - E₁'/E₁ + E₂'/E₂` on `Re s > 1` (written without division), with `E₁, E₂`
holomorphic on `Re s > β`, `E₁` nonzero on the real ray `(β, ∞)` and `E₂ 2 ≠ 0`. Then `E₁` and
`E₂` have the same order of vanishing at every point of `Re s > β`. In particular `E₂` has no
real zeros in `(β, ∞)`: the zeros of `E₂` (which enter `LSeries a` with the "wrong" sign and give
poles of the defect series with positive residue) are not allowed on the real axis, and off the
axis they must cancel the zeros of `E₁` exactly. -/
theorem analyticOrderAt_eq_of_partialSum_le {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β)
    {E₁ E₂ : ℂ → ℂ} (hE₁ : DifferentiableOn ℂ E₁ {s | β < s.re})
    (hE₂ : DifferentiableOn ℂ E₂ {s | β < s.re})
    (hreal : ∀ x : ℝ, β < x → E₁ x ≠ 0) (hE₂2 : E₂ 2 ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E₁ s * E₂ s * LSeries a s =
      E₁ s * E₂ s / (s - 1) - deriv E₁ s * E₂ s + E₁ s * deriv E₂ s) :
    ∀ s : ℂ, β < s.re → analyticOrderAt E₁ s = analyticOrderAt E₂ s := by
  set Ω : Set ℂ := {s | β < s.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt β).isPreconnected
  have h2Ω : (2 : ℂ) ∈ Ω := by show β < (2 : ℂ).re; simp; linarith
  have hE₁a : AnalyticOnNhd ℂ E₁ Ω := hE₁.analyticOnNhd hΩo
  have hE₂a : AnalyticOnNhd ℂ E₂ Ω := hE₂.analyticOnNhd hΩo
  have hE₁2 : E₁ 2 ≠ 0 := by simpa using hreal 2 (by linarith)
  have hE₁t : ∀ s ∈ Ω, analyticOrderAt E₁ s ≠ ⊤ := fun s hs =>
    hE₁a.analyticOrderAt_ne_top_of_isPreconnected hΩc h2Ω hs
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hE₁2)]; exact ENat.zero_ne_top)
  have hE₂t : ∀ s ∈ Ω, analyticOrderAt E₂ s ≠ ⊤ := fun s hs =>
    hE₂a.analyticOrderAt_ne_top_of_isPreconnected hΩc h2Ω hs
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hE₂2)]; exact ENat.zero_ne_top)
  obtain ⟨d, hdnn, hdfin, ⟨R, hRd, hLd⟩, hGex⟩ := defect_setup ha hβ0 hβ1 hC hS
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  have hs0 : ∀ s ∈ Ω, s ≠ 0 := by
    intro s hs h
    have hsβ : β < s.re := hs
    rw [h, zero_re] at hsβ; linarith
  have hζshift : DifferentiableOn ℂ (fun s => riemannZeta (s + 1 - β)) Ω := by
    intro s hs
    have hs' : s + 1 - β ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hsβ : β < s.re := hs
      linarith
    exact ((differentiableAt_riemannZeta hs').comp s
      (((differentiableAt_id.add_const 1).sub_const (β : ℂ)))).differentiableWithinAt
  set B : ℂ → ℂ := fun s => Z₀ s + 1 / s + C * riemannZeta (s + 1 - β) - R s with hB
  have hBd : DifferentiableOn ℂ B Ω := by
    have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) Ω :=
      (differentiableOn_const 1).div differentiableOn_id hs0
    refine (((hZ₀d.differentiableOn).add hinv).add
      ((differentiableOn_const _).mul hζshift)).sub (hRd.mono ?_)
    intro s (hs : β < s.re); show 0 < s.re; linarith
  set P : ℂ → ℂ := fun s => E₁ s * E₂ s with hP
  have hPd : DifferentiableOn ℂ P Ω := hE₁.mul hE₂
  have hE₁' : DifferentiableOn ℂ (deriv E₁) Ω := hE₁.deriv hΩo
  have hE₂' : DifferentiableOn ℂ (deriv E₂) Ω := hE₂.deriv hΩo
  set Q : ℂ → ℂ := fun s => P s * B s + (deriv E₁ s * E₂ s - E₁ s * deriv E₂ s) / s with hQ
  have hQd : DifferentiableOn ℂ Q Ω :=
    (hPd.mul hBd).add (((hE₁'.mul hE₂).sub (hE₁.mul hE₂')).div differentiableOn_id hs0)
  have hrel : ∀ s : ℂ, 1 < s.re → P s * LSeries d s = Q s := by
    intro s hs
    have hsne : s ≠ 0 := hs0 s (show β < s.re by linarith)
    have hs1 : s - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hζ := hZ₀ s (fun h => hs1 (by rw [h, sub_self]))
    have key : 1 / (s - 1) - 1 / (s - 1) / s - 1 / s = 0 := by
      field_simp; ring
    rw [hLd s hs, hζ, hQ, hP, hB]
    simp only
    linear_combination (-(1 : ℂ) / s) * hlog s hs + E₁ s * E₂ s * key
  have hrelW := mul_LSeries_eq_of_rel hdfin hPd hQd hrel
  -- Landau with poles: the abscissa of the defect series is `≤ β`
  have hdβ : LSeries.abscissaOfAbsConv d ≤ β := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht⟩ : ∃ t : ℝ, LSeries.abscissaOfAbsConv d = t := by
      induction h : LSeries.abscissaOfAbsConv d with
      | bot => rw [h] at hlt; exact absurd hlt (not_lt_bot)
      | top => rw [h] at hdfin; exact absurd (lt_of_le_of_lt hdfin (EReal.coe_lt_top 1)) (lt_irrefl _)
      | coe t => exact ⟨t, rfl⟩
    have htβ : β < t := by rw [ht] at hlt; exact_mod_cast hlt
    -- `E₂` has no real zero `x ≥ t`
    have hnz : ∀ x : ℝ, t ≤ x → E₂ x ≠ 0 := by
      intro x hx hx0
      have hxβ : β < x := lt_of_lt_of_le htβ hx
      have hxΩ : (x : ℂ) ∈ Ω := show β < (x : ℂ).re by simpa using hxβ
      have hxn : Ω ∈ 𝓝 (x : ℂ) := hΩo.mem_nhds hxΩ
      have hK : ContinuousAt (fun s => s * B s + deriv E₁ s / E₁ s) (x : ℂ) :=
        ((continuousAt_id.mul ((hBd.differentiableAt hxn).continuousAt)).add
          (((hE₁'.differentiableAt hxn).continuousAt).div
            ((hE₁.differentiableAt hxn).continuousAt) (hreal x hxβ)))
      refine not_eventually_nonneg_sub_logDeriv (hE₂a _ hxΩ) (hE₂t _ hxΩ) hx0 hK ?_
      have hne : ∀ᶠ z in 𝓝[≠] (x : ℂ), E₂ z ≠ 0 := by
        rcases (hE₂a _ hxΩ).eventually_eq_zero_or_eventually_ne_zero with h | h
        · exact absurd (analyticOrderAt_eq_top.mpr h) (hE₂t _ hxΩ)
        · exact h
      have hne1 : ∀ᶠ z in 𝓝 (x : ℂ), E₁ z ≠ 0 :=
        (hE₁.differentiableAt hxn).continuousAt.eventually_ne (hreal x hxβ)
      have hmap : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] x) (𝓝[≠] (x : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousWithinAt.tendsto) ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
        exact fun h => (ne_of_gt hy) (by exact_mod_cast (Set.mem_singleton_iff.mp h))
      filter_upwards [hmap.eventually hne, ((Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds).eventually
          (hne1.and hxn),
        self_mem_nhdsWithin] with y hy2 ⟨hy1, hyΩ⟩ (hyx : x < y)
      have hyt : t < y := lt_of_le_of_lt hx hyx
      have hyβ : β < y := lt_trans htβ hyt
      have hyabs : LSeries.abscissaOfAbsConv d < ((y : ℂ).re : EReal) := by
        rw [ht]; simpa using hyt
      have hrely := hrelW (y : ℂ) hyΩ hyabs
      have hy0 : (y : ℂ) ≠ 0 := by
        exact_mod_cast (show y ≠ 0 by linarith)
      have hLy : (y : ℂ) * LSeries d y =
          (y : ℂ) * B y + deriv E₁ y / E₁ y - deriv E₂ y / E₂ y := by
        have hPy : P y ≠ 0 := mul_ne_zero hy1 hy2
        have : LSeries d y = Q y / P y := by
          rw [← hrely, mul_div_cancel_left₀ _ hPy]
        rw [this, hQ, hP]
        simp only
        field_simp
        ring
      rw [← hLy]
      have := LSeries_re_nonneg_of_nonneg hdnn (y := y) (by rw [ht]; exact_mod_cast hyt)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by linarith) this
    -- so `E₂ ≠ 0` on a ball around `t`
    have htΩ : (t : ℂ) ∈ Ω := show β < (t : ℂ).re by simpa using htβ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      ((hE₂.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton)) (t : ℂ)
      ⟨htΩ, hnz t le_rfl⟩
    set σ : ℝ := max β (t - δ / 2) with hσ
    have hσt : σ < t := max_lt htβ (by linarith)
    have hUo : IsOpen (Ω ∩ P ⁻¹' {0}ᶜ) :=
      hPd.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
    have hray : ∀ x : ℝ, σ < x → (x : ℂ) ∈ Ω ∩ P ⁻¹' {0}ᶜ := by
      intro x hx
      have hxβ : β < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxΩ : (x : ℂ) ∈ Ω := show β < (x : ℂ).re by simpa using hxβ
      refine ⟨hxΩ, show P x ≠ 0 from mul_ne_zero (hreal x hxβ) ?_⟩
      rcases le_or_gt t x with h | h
      · exact hnz x h
      · have hxt : t - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx
        have : (x : ℂ) ∈ Metric.ball (t : ℂ) δ := by
          rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        exact (hball this).2
    have hle : LSeries.abscissaOfAbsConv d ≤ σ := by
      refine LSeries.abscissaOfAbsConv_le_of_real_ray hdnn hUo hray
        (f := fun s => Q s / P s) ((hQd.mono inter_subset_left).div
          (hPd.mono inter_subset_left) fun s hs => hs.2) ?_ (lt_of_le_of_lt hdfin (EReal.coe_lt_top _))
      intro s hs hsc
      show Q s / P s = _
      rw [← hrelW s hs.1 hsc, mul_div_cancel_left₀ _ hs.2]
    rw [ht] at hle
    have : t ≤ σ := by exact_mod_cast hle
    linarith
  obtain ⟨G, hGd, hLa⟩ := hGex hdβ
  -- the Wronskian identity on `Re s > β`
  set W : ℂ → ℂ := fun s => deriv E₁ s * E₂ s - E₁ s * deriv E₂ s + G s * E₁ s * E₂ s with hWdef
  have hWd : DifferentiableOn ℂ W Ω :=
    ((hE₁'.mul hE₂).sub (hE₁.mul hE₂')).add ((hGd.mul hE₁).mul hE₂)
  have hW0 : Set.EqOn W 0 Ω := by
    refine (hWd.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc h2Ω ?_
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 1 < (2 : ℂ).re by simp)] with s hs
    have h := hlog s hs
    rw [hLa s hs] at h
    show W s = 0
    simp only [hWdef]
    linear_combination h
  intro s hs
  have hsn : Ω ∈ 𝓝 s := hΩo.mem_nhds hs
  refine analyticOrderAt_eq_of_wronskian (hE₁a s hs) (hE₂a s hs)
    (hGd.analyticAt hsn) (hE₁t s hs) (hE₂t s hs) ?_
  filter_upwards [hsn] with z hz using hW0 hz

end RiemannLab
