import RiemannLab.PickRegularity

/-!
# The counterterm never vanishes

**Unconditional.** For every Dirichlet character `χ ≠ 1` and every `α < 1`,
`𝓒ᴱ(α) = (1/2π) ∫⁻ |H(1-α+iy)|² dy > 0` (`countertermE_pos`).
The positivity is in `[0, ∞]`: unconditionally it says `𝓒ᴱ(α) ≠ 0`; real-valued positivity
needs finiteness, which is available only under GRH (equivalently `PickHypF`).

Proof. On the line `s = 1 - α + iy` (so `Re s > 0`, `s ≠ 0`, `Γ(s+1) ≠ 0`),
`H(s) = Γ(s+1)(φ(s) − φ(0))/s` with `φ(s) = 1/L(1−2s)`, and `φ(0) = 1/L(1) ≠ 0`; hence
`H(s) = 0` forces `L(1 − 2s) = L(1)`. If `𝓒ᴱ(α) = 0`, this holds for almost every `y`, so the
entire function `L(·, χ) − L(1, χ)` vanishes on a set accumulating at a point of the line
`Re w = 2α − 1`; by the identity theorem `L(·, χ) ≡ L(1, χ)`. But `L(·, χ)` has a trivial zero
(at `−2` if `χ` is even, at `−1` if `χ` is odd), so `L(1, χ) = 0`, contradicting
`LFunction_apply_one_ne_zero`.

**Consequence** (`countertermE_pos_logConvex_of_pickHypF`): under `PickHypF χ` (primitive
`χ ≠ 1`) the zero branch of `countertermE_zero_or_logConvex_of_pickHypF` is impossible, so `𝓒ᴱ`
is finite, strictly positive and log-convex on `(3/4, 1)`.

Honesty: this is a small regularity lemma. It is not progress on `PickHypF` or GRH.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- A property holding for almost every real number holds frequently in every punctured
neighbourhood. -/
lemma frequently_nhdsNE_of_ae_real {P : ℝ → Prop} (hP : ∀ᵐ y : ℝ, P y) (y₀ : ℝ) :
    ∃ᶠ y in 𝓝[≠] y₀, P y := by
  intro hnot
  -- `¬P` holds on a punctured neighbourhood, which contains an interval `(y₀, y₀ + ε)`.
  obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin.mp hnot |> fun ⟨U, hUo, hy₀U, hsub⟩ =>
    (⟨U, hUo.mem_nhds hy₀U, hsub⟩ : ∃ U ∈ 𝓝 y₀, U ∩ {y₀}ᶜ ⊆ {y | ¬P y})
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsub : Ioo y₀ (y₀ + ε) ⊆ {y | ¬P y} := by
    intro y hy
    refine hUP ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hy.1])]
      linarith [hy.2]
    · exact ne_of_gt hy.1
  have hnull : volume {y | ¬P y} = 0 := by
    rw [ae_iff] at hP; exact hP
  have : volume (Ioo y₀ (y₀ + ε)) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo] at this
  have : (0 : ℝ) < y₀ + ε - y₀ := by linarith
  exact (ENNReal.ofReal_pos.mpr this).ne' ‹_›

/-- On the line `Re s = 1 - α > 0`, a zero of `H` forces `L(1 − 2s) = L(1)`. -/
lemma LFunction_eq_one_of_H_eq_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (hH : H χ s = 0) : LFunction χ (1 - 2 * s) = LFunction χ 1 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  have hG : Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hL1 := LFunction_apply_one_ne_zero hχ
  rw [H, dslope_of_ne _ hs0, slope_def_module, mul_eq_zero] at hH
  rcases hH with h | h
  · exact absurd h hG
  · rw [smul_eq_zero] at h
    rcases h with h | h
    · simp [sub_zero] at h; exact absurd h hs0
    · have h' : phi χ s = phi χ 0 := sub_eq_zero.mp h
      simp only [phi, mul_zero, sub_zero] at h'
      exact inv_injective h'

/-- `L(·, χ)` is not constant: it has a trivial zero, while `L(1, χ) ≠ 0`. -/
lemma exists_LFunction_ne_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ w : ℂ, LFunction χ w ≠ LFunction χ 1 := by
  have hL1 := LFunction_apply_one_ne_zero hχ
  rcases χ.even_or_odd with he | ho
  · refine ⟨-(2 * ((0 : ℕ) + 1)), ?_⟩
    rw [he.LFunction_neg_two_mul_nat_add_one 0]; exact hL1.symm
  · refine ⟨-(2 * (0 : ℕ)) - 1, ?_⟩
    rw [ho.LFunction_neg_two_mul_nat_sub_one 0]; exact hL1.symm

/-- **The counterterm is strictly positive** (unconditional): for `χ ≠ 1` and `α < 1`,
`0 < 𝓒ᴱ(α)`. -/
theorem countertermE_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ} (hα : α < 1) :
    0 < countertermE χ α := by
  rw [pos_iff_ne_zero]
  intro h0
  have hc : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [countertermE, mul_eq_zero] at h0
  have hI : ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 = 0 := h0.resolve_left hc
  have hmeas : Measurable fun y : ℝ => ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 :=
    ((measurable_H χ hχ).comp (measurable_const.add
      (Complex.measurable_ofReal.mul measurable_const))).eNorm.pow_const 2
  have hae : ∀ᵐ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 = 0 :=
    (lintegral_eq_zero_iff hmeas).mp hI
  -- the line map `y ↦ w(y) = 1 − 2(1 − α + iy)`
  set w : ℝ → ℂ := fun y => 1 - 2 * (((1 - α : ℝ) : ℂ) + y * I) with hw
  have hzero : ∀ᵐ y : ℝ, LFunction χ (w y) - LFunction χ 1 = 0 := by
    filter_upwards [hae] with y hy
    have hH : H χ ((1 - α : ℝ) + y * I) = 0 := by
      simpa [pow_eq_zero_iff, eNorm_eq_zero] using hy
    have hre : 0 < (((1 - α : ℝ) : ℂ) + y * I).re := by simp; linarith
    rw [sub_eq_zero]
    exact LFunction_eq_one_of_H_eq_zero χ hχ hre hH
  have hfreq := frequently_nhdsNE_of_ae_real hzero 0
  -- transport to `𝓝[≠] w 0` in `ℂ`
  have hwinj : Function.Injective w := by
    intro a b hab
    have := congrArg Complex.im hab
    simp [hw] at this
    exact this
  have hwcont : Continuous w := by
    simp only [hw]; fun_prop
  have htend : Tendsto w (𝓝[≠] 0) (𝓝[≠] (w 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hwcont.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => hy (hwinj h)
  have hfreqC : ∃ᶠ z in 𝓝[≠] (w 0), LFunction χ z - LFunction χ 1 = 0 :=
    htend.frequently hfreq
  have hd : Differentiable ℂ (fun z => LFunction χ z - LFunction χ 1) :=
    (differentiable_LFunction hχ).sub_const _
  obtain ⟨z, hz⟩ := exists_LFunction_ne_one χ hχ
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ => hd.analyticAt z) isPreconnected_univ (mem_univ (w 0)) hfreqC (mem_univ z)
  exact hz (sub_eq_zero.mp (by simpa using hall))

/-- **Under `PickHypF`, the counterterm is finite, strictly positive and log-convex** on
`(3/4, 1)` (primitive `χ ≠ 1`): the zero branch of the dichotomy is excluded by
`countertermE_pos`. -/
theorem countertermE_pos_logConvex_of_pickHypF (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (hP : PickHypF χ) :
    (∀ α ∈ Ioo (3 / 4 : ℝ) 1, 0 < (countertermE χ α).toReal) ∧
      ConvexOn ℝ (Ioo (3 / 4 : ℝ) 1) (fun α => Real.log (countertermE χ α).toReal) := by
  rcases countertermE_zero_or_logConvex_of_pickHypF χ hprim hχ hP with h0 | h
  · exfalso
    have hm : (7 / 8 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hpos := countertermE_pos χ hχ (α := 7 / 8) (by norm_num)
    have hfin := countertermE_lt_top_of_pickHypF χ hprim hχ hP hm
    exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne' (h0 _ hm)
  · exact h

end RiemannLab
