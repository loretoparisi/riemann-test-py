import RiemannLab.InvLBound
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Zeros of `L(w, χ)` in a window, and heights where `1/L` is not too large

Step 1–3 of `docs/ZERO_EXPANSION_PLAN.md`.

* `sum_divisor_LFunction_le` (zero count): Jensen's inequality (Mathlib,
  `AnalyticOnNhd.sum_divisor_le`) on the disc with centre `4 + iτ`, inner radius `19/5`, outer
  radius `39/10`. On the outer circle `Re w ≥ 1/10`, so `|L| ≤ 10 N (|τ| + 8)` by Abel summation
  (`norm_LFunction_le`); at the centre `|L| ≥ 1/Z` (`one_le_norm_LFunction_mul_Z`). The number of
  zeros (with multiplicity) in the inner disc is at most `log(10 N (|τ| + 8) Z) / log(39/38)`.
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Zero count in a window.** The zeros of `L(·, χ)` in the closed disc of radius `19/5` around
`4 + iτ`, counted with multiplicity, number at most `log (10 N (|τ| + 8) Z) / log (39/38)`. -/
theorem sum_divisor_LFunction_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor (LFunction χ) (closedBall ((4 : ℂ) + τ * I) |(19 / 5 : ℝ)|) u
      : ℤ) : ℝ) ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log ((39 / 10) / (19 / 5)) := by
  set c : ℂ := 4 + τ * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have hlow := one_le_norm_LFunction_mul_Z χ hcre
  have hLc : LFunction χ c ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlow
    linarith
  have hLcpos : 0 < ‖LFunction χ c‖ := norm_pos_iff.mpr hLc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg (LFunction χ c)]
  set M : ℝ := 10 * N * (|τ| + 8) with hM
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := abs_nonneg τ
    nlinarith
  have hbound : ∀ z ∈ sphere c |(39 / 10 : ℝ)|, ‖LFunction χ z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 39 / 10)] at hz
    have h1 := abs_re_le_norm (z - c)
    rw [sub_re, hcre, hz] at h1
    have hre : (1 / 10 : ℝ) ≤ z.re := by linarith [neg_abs_le (z.re - 4)]
    have hre0 : 0 < z.re := by linarith
    have hcn : ‖c‖ ≤ 4 + |τ| := by
      calc ‖c‖ ≤ ‖(4 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
        _ = 4 + |τ| := by simp
    have hnorm : ‖z‖ ≤ |τ| + 8 := by
      have := norm_le_norm_add_norm_sub' z c
      linarith
    refine (norm_LFunction_le χ hχ hre0).trans ?_
    rw [div_le_iff₀ hre0, hM]
    have hτ8 : (0 : ℝ) ≤ 10 * N * (|τ| + 8) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnorm hN0, mul_le_mul_of_nonneg_left hre hτ8]
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 5) (R := 39 / 10) (M := M)
    (by norm_num) (by norm_num) hM1
    (fun z _ => (differentiable_LFunction hχ).analyticAt z) hLc hbound
  refine hJ.trans ?_
  have hlog : 0 < Real.log ((39 / 10 : ℝ) / (19 / 5)) := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog.le
  refine Real.log_le_log (div_pos (by linarith) hLcpos) ?_
  rw [div_le_iff₀ hLcpos]
  nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ M)]

/-! ### Factoring out the zeros on a closed disc -/

/-- **Factoring out the zeros.** If `f` is entire and `f c ≠ 0`, then on the closed disc
`closedBall c ρ` it factors as `∏ᶠ u, (w - u)^{d(u)} · g(w)`, with `d` the divisor of `f` on the disc
and `g` analytic and zero-free there; the identity holds at every point of the open disc. -/
theorem exists_factor_zeros {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hf : Differentiable ℂ f)
    (hfc : f c ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c ρ) ∧ (∀ u ∈ closedBall c ρ, g u ≠ 0) ∧
      ∀ w ∈ ball c ρ,
        f w = (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f (closedBall c ρ) u) w * g w := by
  set U : Set ℂ := closedBall c ρ with hU
  have hfu : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfm : MeromorphicOn f U := fun z _ => (hf.analyticAt z).meromorphicAt
  have hc : meromorphicOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).meromorphicOrderAt_eq,
      (hf.analyticAt c).analyticOrderAt_eq_zero.mpr hfc]
    simp
  have h₂ : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := fun u =>
    hfu.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ c) (mem_univ (u : ℂ)) hc
  have h₃ : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c ρ)
  obtain ⟨g, hg, hg0, heq⟩ := hfm.extract_zeros_poles h₂ h₃
  refine ⟨g, hg, fun u hu => hg0 ⟨u, hu⟩, fun w hw => ?_⟩
  have hwU : w ∈ U := ball_subset_closedBall hw
  have hD : 0 ≤ MeromorphicOn.divisor f U w :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (U := U) (fun z _ => hf.analyticAt z) w
  have hP : AnalyticAt ℂ (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) w :=
    Function.FactorizedRational.analyticAt hD
  have hPg : AnalyticAt ℂ ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) • g) w :=
    hP.smul (hg w hwU)
  have h1 : f =ᶠ[𝓝[U \ {w}] w] ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) • g) :=
    (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsWithin.mp heq) w hwU
  have hUn : U ∈ 𝓝[≠] w := mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
  rw [diff_eq, nhdsWithin_inter_of_mem hUn] at h1
  have h2 := ((hf.analyticAt w).frequently_eq_iff_eventually_eq hPg).mp h1.frequently
  simpa using h2.self_of_nhds

/-! ### Lower bound for a zero-free function (Borel–Carathéodory) -/

/-- **A zero-free holomorphic function is not too small.** If `g` is holomorphic and zero-free on
`ball c ρ` with `|g| ≤ e^M` there, then for `‖w - c‖ ≤ r < ρ`,
`|1/g(w)| ≤ exp ((2 M r + (|log |g c|| + π)(ρ + r)) / (ρ - r))`. -/
theorem norm_inv_le_of_zeroFree {g : ℂ → ℂ} {c w : ℂ} {ρ r M : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball c ρ)) (hg0 : ∀ z ∈ ball c ρ, g z ≠ 0)
    (hgM : ∀ z ∈ ball c ρ, ‖g z‖ ≤ Real.exp M) (hw : ‖w - c‖ ≤ r) :
    ‖(g w)⁻¹‖ ≤
      Real.exp ((2 * M * r + (|Real.log ‖g c‖| + Real.pi) * (ρ + r)) / (ρ - r)) := by
  have hρ : 0 < ρ := by linarith
  obtain ⟨F, hFd, hFc, hFexp⟩ := exists_log_on_ball hρ hg hg0
  have hReF : ∀ z ∈ ball c ρ, (F z).re ≤ M := by
    intro z hz
    have h := hgM z hz
    rw [← hFexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_exp.mp h
  set f' : ℂ → ℂ := fun z => F (c + z) with hf'
  have hmaps : MapsTo (fun z : ℂ => c + z) (ball 0 ρ) (ball c ρ) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    simpa using hz
  have hf'd : DifferentiableOn ℂ f' (ball 0 ρ) :=
    hFd.comp ((differentiableOn_const _).add differentiableOn_id) hmaps
  have hf'maps : MapsTo f' (ball 0 ρ) {z | z.re ≤ M} := fun z hz => hReF _ (hmaps hz)
  set z0 : ℂ := w - c with hz0
  have hz0mem : z0 ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hbc := Complex.borelCaratheodory hM hf'd hf'maps hρ hz0mem
  have hf'z0 : f' z0 = F w := by simp [hf', hz0]
  have hf'0 : f' 0 = F c := by simp [hf']
  rw [hf'z0, hf'0] at hbc
  have hwmem : w ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hcmem : c ∈ ball c ρ := mem_ball_self hρ
  set a : ℝ := |Real.log ‖g c‖| + Real.pi with ha
  have hFc_le : ‖F c‖ ≤ a := by
    rw [hFc]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im, ha]
    linarith [abs_arg_le_pi (g c)]
  have ha0 : 0 ≤ a := by positivity
  set t : ℝ := ‖z0‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have htr : t ≤ r := hw
  have hden : 0 < ρ - t := by linarith
  have hFw : ‖F w‖ ≤ (2 * M * r + a * (ρ + r)) / (ρ - r) := by
    refine hbc.trans ?_
    rw [← add_div]
    refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
    have h1 : ‖F c‖ * (ρ + t) ≤ a * (ρ + r) :=
      mul_le_mul hFc_le (by linarith) (by linarith) ha0
    nlinarith
  have hinv : ‖(g w)⁻¹‖ = Real.exp (-(F w).re) := by
    rw [← hFexp w hwmem, ← Complex.exp_neg, Complex.norm_exp, neg_re]
  rw [hinv]
  refine Real.exp_le_exp.mpr ?_
  have := abs_re_le_norm (F w)
  linarith [neg_abs_le (F w).re]

/-! ### Avoiding finitely many points, and bounds for the zero factor -/

/-- **A point far from a finite set.** Every interval `[a, a + ℓ]` contains a point at distance
at least `ℓ / (2 (|S| + 1))` from every point of a finite set `S ⊆ ℝ`. -/
theorem exists_far_point (S : Finset ℝ) {a ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ x ∈ Icc a (a + ℓ), ∀ s ∈ S, ℓ / (2 * (S.card + 1)) ≤ |x - s| := by
  set δ : ℝ := ℓ / (2 * (S.card + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  by_contra h
  push_neg at h
  have hsub : Icc a (a + ℓ) ⊆ ⋃ s ∈ S, ball s δ := by
    intro x hx
    obtain ⟨s, hs, hlt⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨s, hs, by rw [mem_ball, Real.dist_eq]; exact hlt⟩
  have h1 := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub).trans
    (MeasureTheory.measure_biUnion_finset_le S (fun s => ball s δ))
  simp only [Real.volume_Icc, Real.volume_ball, Finset.sum_const, nsmul_eq_mul] at h1
  rw [show a + ℓ - a = ℓ by ring, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hc : (S.card : ℝ) * (2 * δ) = ℓ * (S.card / (S.card + 1)) := by
    rw [hδ]
    field_simp
  have hlt : (S.card : ℝ) / (S.card + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [hc] at h1
  nlinarith

/-- **Bounds for the zero factor.** If `D ≥ 0` has support in the finite set `s` and
`δ ≤ ‖w - u‖ ≤ K` for `u ∈ s`, with `0 < δ`, then `‖∏ᶠ u, (w - u)^{D u}‖` lies between `δ^n` and
`K^n`, where `n = Σ_{u ∈ s} D u`. -/
theorem norm_finprod_zpow_bounds {D : ℂ → ℤ} {s : Finset ℂ} {w : ℂ} {δ K : ℝ}
    (hsupp : ∀ u, D u ≠ 0 → u ∈ s) (hD : ∀ u, 0 ≤ D u) (hδ : 0 < δ)
    (hfar : ∀ u ∈ s, δ ≤ ‖w - u‖) (hnear : ∀ u ∈ s, ‖w - u‖ ≤ K) :
    δ ^ (∑ u ∈ s, (D u).toNat) ≤ ‖∏ᶠ u, (w - u) ^ D u‖ ∧
      ‖∏ᶠ u, (w - u) ^ D u‖ ≤ K ^ (∑ u ∈ s, (D u).toNat) := by
  have hprod : ∏ᶠ u, (w - u) ^ D u = ∏ u ∈ s, (w - u) ^ (D u).toNat := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := s)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hD u)]
    · intro u hu
      by_contra hus
      have h0 : D u = 0 := by
        by_contra h
        exact hus (hsupp u h)
      exact hu (by simp [h0])
  rw [hprod, norm_prod]
  simp only [norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  constructor
  · exact Finset.prod_le_prod (fun u _ => by positivity)
      (fun u hu => pow_le_pow_left₀ hδ.le (hfar u hu) _)
  · exact Finset.prod_le_prod (fun u _ => by positivity)
      (fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hnear u hu) _)

end RiemannLab
