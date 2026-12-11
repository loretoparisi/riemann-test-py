import RiemannLab.InvLBound
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Zeros of `L(w, χ)` in a window, and heights where `1/L` is not too large

Step 1–3 of `docs/ZERO_EXPANSION_PLAN.md`.

* `sum_divisor_LFunction_le` (zero count): Jensen's inequality (Mathlib,
  `AnalyticOnNhd.sum_divisor_le`) on the disc with centre `4 + iτ`, inner radius `19/5`, outer
  radius `39/10`. On the outer circle `Re w ≥ 1/10`, so `|L| ≤ 10 N (|τ| + 8)` by Abel summation
  (`norm_LFunction_le`); at the centre `|L| ≥ 1/Z` (`one_le_norm_LFunction_mul_Z`). The number of
  zeros (with multiplicity) in a disc of radius `r ≤ 77/20` is at most
  `log(10 N (|τ| + 8) Z) / log(78/77)`.
* `exists_factor_zeros`: an entire function factors on a closed disc as
  `∏ (w - u)^{d(u)} · g(w)` with `g` zero-free (Mathlib's `extract_zeros_poles`).
* `norm_inv_le_of_zeroFree`: Borel–Carathéodory lower bound for a zero-free function.
* `exists_far_point`: an interval contains a point far from a finite set (measure argument).
* `exists_good_height`: for every `τ₀` there is `τ ∈ [τ₀ - 1/2, τ₀ + 1/2]` with `L(σ + iτ) ≠ 0` and
  `|1/L(σ + iτ)| ≤ exp(goodExp χ τ₀)` for all `1/4 ≤ σ ≤ 3`, `goodExp = O(log²(|τ₀| + 8))`.
  No hypothesis on the zeros of `L`.
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### Heights where `1/L` is not too large -/

lemma analyticOnNhd_LFunction (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (U : Set ℂ) :
    AnalyticOnNhd ℂ (LFunction χ) U :=
  fun z _ => (differentiable_LFunction hχ).analyticAt z

/-- The divisor of `L(·, χ)` on a set `U` is nonzero exactly at the zeros in `U`. -/
lemma divisor_LFunction_ne_zero_iff (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {U : Set ℂ}
    {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor (LFunction χ) U u ≠ 0 ↔ LFunction χ u = 0 := by
  have ha := analyticOnNhd_LFunction χ hχ U
  have hu' := analyticOnNhd_LFunction χ hχ univ
  have h2 : LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := 2) (Or.inl hχ) (by norm_num)
  have htop : analyticOrderAt (LFunction χ) u ≠ ⊤ :=
    hu'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ u)
      (by rw [(hu' 2 (mem_univ 2)).analyticOrderAt_eq_zero.mpr h2]; simp)
  have hz := (ha u hu).analyticOrderAt_eq_zero
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hu]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at hz ⊢
  simp only [ENat.map_natCast, WithTop.untop₀_coe, ne_eq, Nat.cast_eq_zero]
  constructor
  · intro h
    by_contra h'
    exact h (by exact_mod_cast hz.mpr h')
  · intro h h0
    exact (hz.mp (by simp [h0])) h

/-- `|L(z, χ)| ≤ 10 N (|τ| + 8)` on the closed disc of radius `77/20` around `4 + iτ`. -/
lemma norm_LFunction_le_near (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) {z : ℂ}
    (hz : ‖z - (4 + τ * I)‖ ≤ 77 / 20) : ‖LFunction χ z‖ ≤ 10 * N * (|τ| + 8) := by
  set c : ℂ := 4 + τ * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have h1 := abs_re_le_norm (z - c)
  rw [sub_re, hcre] at h1
  have hre : (1 / 10 : ℝ) ≤ z.re := by linarith [neg_abs_le (z.re - 4)]
  have hre0 : 0 < z.re := by linarith
  have hcn : ‖c‖ ≤ 4 + |τ| := by
    calc ‖c‖ ≤ ‖(4 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
      _ = 4 + |τ| := by simp
  have hnorm : ‖z‖ ≤ |τ| + 8 := by
    have := norm_le_norm_add_norm_sub' z c
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (norm_LFunction_le χ hχ hre0).trans ?_
  rw [div_le_iff₀ hre0]
  have hτ8 : (0 : ℝ) ≤ 10 * N * (|τ| + 8) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hnorm hN0, mul_le_mul_of_nonneg_left hre hτ8]

/-- The exponent in the good-height bound: `O(log²(|τ| + 8))`. -/
def goodExp (_χ : DirichletCharacter ℂ N) (τ : ℝ) : ℝ :=
  2000 * (Real.log (10 * N * (|τ| + 8)) + |Real.log (Z (3 / 2))| + 5 +
    (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1) *
      Real.log (400 * (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1)))

/-- **Zero count in a window.** For `0 < r ≤ 77/20`, the zeros of `L(·, χ)` in the closed disc of
radius `r` around `4 + iτ`, counted with multiplicity, number at most
`log (10 N (|τ| + 8) Z) / log (78/77)`. -/
theorem sum_divisor_LFunction_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 77 / 20) :
    ((∑ᶠ u, MeromorphicOn.divisor (LFunction χ) (closedBall ((4 : ℂ) + τ * I) r) u : ℤ) : ℝ) ≤
      Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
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
    push Not at h
    nlinarith [norm_nonneg (LFunction χ c)]
  set M : ℝ := 10 * N * (|τ| + 8) with hM
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := abs_nonneg τ
    nlinarith
  have hLcM : ‖LFunction χ c‖ ≤ M :=
    norm_LFunction_le_near χ hχ τ (by rw [← hc, sub_self, norm_zero]; norm_num)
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
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := 39 / 10) (M := M)
    (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 39 / 10)]; linarith) hM1
    (fun z _ => (differentiable_LFunction hχ).analyticAt z) hLc hbound
  rw [abs_of_pos hr] at hJ
  refine hJ.trans ?_
  have hX0 : 0 ≤ Real.log (M / ‖LFunction χ c‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hLcpos, one_mul]; exact hLcM)
  have hXX : Real.log (M / ‖LFunction χ c‖) ≤ Real.log (M * Z (3 / 2)) := by
    refine Real.log_le_log (div_pos (by linarith) hLcpos) ?_
    rw [div_le_iff₀ hLcpos]
    nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ M)]
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hlogR : Real.log ((78 : ℝ) / 77) ≤ Real.log ((39 / 10) / r) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hr]
    linarith
  calc Real.log (M / ‖LFunction χ c‖) / Real.log ((39 / 10) / r)
      ≤ Real.log (M * Z (3 / 2)) / Real.log ((39 / 10) / r) :=
        div_le_div_of_nonneg_right hXX (hlog0.le.trans hlogR)
    _ ≤ Real.log (M * Z (3 / 2)) / Real.log (78 / 77) :=
        div_le_div_of_nonneg_left (hX0.trans hXX) hlog0 hlogR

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
  rw [sdiff_eq, nhdsWithin_inter_of_mem hUn] at h1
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
  push Not at h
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
  · gcongr with u hu
    exact hfar u hu
  · gcongr with u hu
    exact hnear u hu

/-- The separation of a good height from the zeros on the critical line:
`1 / (2 (log (10 N (|τ| + 8) Z) / log (78/77) + 1))`, of order `1 / log (|τ| + 8)`. -/
def goodSep (_χ : DirichletCharacter ℂ N) (τ : ℝ) : ℝ :=
  1 / (2 * (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1))

set_option maxHeartbeats 4000000 in
/-- **Good heights.** For every `τ₀` there is a height `τ ∈ [τ₀ - 1/2, τ₀ + 1/2]` such that on the
whole horizontal segment `1/4 ≤ σ ≤ 3`, `L(σ + iτ, χ) ≠ 0` and
`|1/L(σ + iτ, χ)| ≤ exp (goodExp χ τ₀)`, where `goodExp χ τ₀ = O(log²(|τ₀| + 8))`. No hypothesis
on the zeros is used. -/
theorem exists_good_height_sep (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ₀ : ℝ) :
    ∃ τ ∈ Icc (τ₀ - 1 / 2) (τ₀ + 1 / 2), (∀ σ ∈ Icc (1 / 4 : ℝ) 3,
      LFunction χ (σ + τ * I) ≠ 0 ∧
        ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ Real.exp (goodExp χ τ₀)) ∧
      ∀ u : ℂ, LFunction χ u = 0 → u.re = 1 / 2 → goodSep χ τ₀ ≤ |τ - u.im| := by
  set L : ℂ → ℂ := LFunction χ with hLdef
  set c : ℂ := 4 + τ₀ * I with hc
  set B : ℝ := 10 * N * (|τ₀| + 8) with hB
  set Z' : ℝ := Z (3 / 2) with hZ'
  set K : ℝ := Real.log (B * Z') / Real.log (78 / 77) with hK
  have hLd : Differentiable ℂ L := differentiable_LFunction hχ
  have hcre : c.re = 4 := by simp [hc]
  have hcim : c.im = τ₀ := by simp [hc]
  have hlow : 1 ≤ ‖L c‖ * Z' := one_le_norm_LFunction_mul_Z χ hcre
  have hLc : L c ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlow
    linarith
  have hLcpos : 0 < ‖L c‖ := norm_pos_iff.mpr hLc
  have hZ : 0 < Z' := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (L c)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hB1 : 1 ≤ B := by
    have := abs_nonneg τ₀
    nlinarith
  have hLnear : ∀ z : ℂ, ‖z - c‖ ≤ 77 / 20 → ‖L z‖ ≤ B := fun z hz =>
    norm_LFunction_le_near χ hχ τ₀ hz
  have hLcB : ‖L c‖ ≤ B := hLnear c (by rw [sub_self, norm_zero]; norm_num)
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by
    refine div_nonneg (Real.log_nonneg ?_) hlog0.le
    nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ B)]
  -- the zeros in the big disc
  set D0 := MeromorphicOn.divisor L (closedBall c (77 / 20)) with hD0
  have hT : (⇑D0).support.Finite := D0.finiteSupport (isCompact_closedBall _ _)
  set T : Finset ℂ := hT.toFinset with hTdef
  have hTmem : ∀ u, u ∈ T ↔ u ∈ closedBall c (77 / 20) ∧ L u = 0 := by
    intro u
    rw [hTdef, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro h
      have hu : u ∈ closedBall c (77 / 20) := D0.supportWithinDomain h
      exact ⟨hu, (divisor_LFunction_ne_zero_iff χ hχ hu).mp h⟩
    · rintro ⟨hu, h0⟩
      exact (divisor_LFunction_ne_zero_iff χ hχ hu).mpr h0
  have hD0nn : ∀ u, 0 ≤ D0 u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (analyticOnNhd_LFunction χ hχ _)
  have hTcard : (T.card : ℝ) ≤ K := by
    have hJ := sum_divisor_LFunction_le χ hχ τ₀ (r := 77 / 20) (by norm_num) le_rfl
    rw [finsum_eq_sum_of_support_subset (s := T) _ (by rw [hTdef, hT.coe_toFinset])] at hJ
    have hcard : (T.card : ℤ) ≤ ∑ u ∈ T, D0 u := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have h1 : D0 u ≠ 0 := by
        rw [hTdef, Set.Finite.mem_toFinset, Function.mem_support] at hu
        exact hu
      have := hD0nn u
      push_cast
      omega
    have := (Int.cast_le (R := ℝ)).mpr hcard
    push_cast at this hJ
    linarith
  -- zeros of `L` have real part `< 1`, so they are at distance `> 3` from `c`
  have hfar_c : ∀ u, L u = 0 → 3 ≤ ‖c - u‖ := by
    intro u hu
    have hre : u.re < 1 := by
      by_contra h
      push Not at h
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := u) (Or.inl hχ) h hu
    have := abs_re_le_norm (c - u)
    rw [sub_re, hcre] at this
    linarith [le_abs_self (4 - u.re)]
  -- choose the radius
  set S1 : Finset ℝ := T.image fun u => ‖u - c‖ with hS1
  obtain ⟨ρ, hρI, hρfar⟩ := exists_far_point S1 (a := 381 / 100) (ℓ := 1 / 25) (by norm_num)
  set δ1 : ℝ := 1 / 25 / (2 * (S1.card + 1)) with hδ1
  have hS1card : (S1.card : ℝ) ≤ K :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hTcard
  have hδ1pos : 0 < δ1 := by positivity
  have hδ1le : δ1 ≤ 1 / 50 := by
    rw [hδ1, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ S1.card := Nat.cast_nonneg _
    nlinarith
  have hρ1 : 381 / 100 ≤ ρ := hρI.1
  have hρ2 : ρ ≤ 77 / 20 := by linarith [hρI.2]
  have hρpos : 0 < ρ := by linarith
  -- choose the height
  set S2 : Finset ℝ := T.image fun u => u.im with hS2
  obtain ⟨τ, hτI, hτfar⟩ := exists_far_point S2 (a := τ₀ - 1 / 2) (ℓ := 1) one_pos
  set δ2 : ℝ := 1 / (2 * (S2.card + 1)) with hδ2
  have hS2card : (S2.card : ℝ) ≤ K :=
    (Nat.cast_le.mpr Finset.card_image_le).trans hTcard
  have hδ2pos : 0 < δ2 := by positivity
  have hsep : ∀ u : ℂ, L u = 0 → u.re = 1 / 2 → goodSep χ τ₀ ≤ |τ - u.im| := by
    intro u hu hre
    have hgs : goodSep χ τ₀ ≤ 1 / 2 := by
      rw [goodSep, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ Real.log (10 * N * (|τ₀| + 8) * Z (3 / 2)) / Real.log (78 / 77) := hK0
      linarith
    by_cases huT : u ∈ T
    · have hf2 := hτfar u.im (Finset.mem_image_of_mem _ huT)
      refine le_trans ?_ hf2
      rw [goodSep, hδ2]
      gcongr
      exact hS2card
    · have hnot : ¬ (u ∈ closedBall c (77 / 20)) := fun h => huT ((hTmem u).mpr ⟨h, hu⟩)
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      have hsq : (77 / 20 : ℝ) ^ 2 < ‖u - c‖ ^ 2 := by
        exact pow_lt_pow_left₀ hnot (by norm_num) (by norm_num)
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simp only [sub_re, sub_im, hcre, hcim, hre] at hsq
      have him : (8 / 5 : ℝ) ^ 2 < (u.im - τ₀) ^ 2 := by nlinarith
      have habs : 8 / 5 < |u.im - τ₀| := by
        nlinarith [sq_abs (u.im - τ₀), abs_nonneg (u.im - τ₀)]
      have h1 := hτI.1
      have h2 := hτI.2
      rcases le_or_gt 0 (u.im - τ₀) with h | h
      · rw [abs_of_nonneg h] at habs
        rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg h] at habs
        rw [abs_of_pos (by linarith)]; linarith
  refine ⟨τ, ⟨hτI.1, by linarith [hτI.2]⟩, ?_, hsep⟩
  intro σ hσ
  -- factor out the zeros in `closedBall c ρ`
  obtain ⟨g, hg, hg0, hfac⟩ := exists_factor_zeros (c := c) (ρ := ρ) hLd hLc
  set Dρ := MeromorphicOn.divisor L (closedBall c ρ) with hDρ
  have hDρnn : ∀ u, 0 ≤ Dρ u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (analyticOnNhd_LFunction χ hχ _)
  have hDρfin : (⇑Dρ).support.Finite := Dρ.finiteSupport (isCompact_closedBall _ _)
  set s : Finset ℂ := T.filter fun u => Dρ u ≠ 0 with hs
  have hsupp : ∀ u, Dρ u ≠ 0 → u ∈ s := by
    intro u hu
    have hmem : u ∈ closedBall c ρ := Dρ.supportWithinDomain hu
    have hL0 : L u = 0 := (divisor_LFunction_ne_zero_iff χ hχ hmem).mp hu
    rw [hs, Finset.mem_filter, hTmem]
    exact ⟨⟨closedBall_subset_closedBall hρ2 hmem, hL0⟩, hu⟩
  have hs_props : ∀ u ∈ s, L u = 0 ∧ ‖u - c‖ ≤ ρ - δ1 ∧ |τ - u.im| ≥ δ2 := by
    intro u hu
    rw [hs, Finset.mem_filter] at hu
    have huT := hu.1
    have hmem : u ∈ closedBall c ρ := Dρ.supportWithinDomain hu.2
    rw [mem_closedBall, dist_eq_norm] at hmem
    have hf1 := hρfar (‖u - c‖) (Finset.mem_image_of_mem _ huT)
    have hf2 := hτfar u.im (Finset.mem_image_of_mem _ huT)
    refine ⟨((hTmem u).mp huT).2, ?_, hf2⟩
    have := le_abs_self (ρ - ‖u - c‖)
    rcases le_or_gt ‖u - c‖ (ρ - δ1) with h | h
    · exact h
    · exfalso
      rw [abs_of_nonneg (show (0 : ℝ) ≤ ρ - ‖u - c‖ by linarith)] at hf1
      linarith
  set n : ℕ := ∑ u ∈ s, (Dρ u).toNat with hn
  have hnK : (n : ℝ) ≤ K := by
    have hJ := sum_divisor_LFunction_le χ hχ τ₀ (r := ρ) hρpos hρ2
    rw [finsum_eq_sum_of_support_subset (s := s) _ (fun u hu => hsupp u hu)] at hJ
    have he : (∑ u ∈ s, Dρ u : ℤ) = (n : ℤ) := by
      rw [hn, Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ => (Int.toNat_of_nonneg (hDρnn u)).symm
    rw [he, Int.cast_natCast] at hJ
    exact hJ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the factorisation as a pointwise product
  have hfac' : ∀ w ∈ ball c ρ, L w = (∏ᶠ u, (w - u) ^ Dρ u) * g w := by
    intro w hw
    rw [hfac w hw, Function.FactorizedRational.finprod_eq_fun hDρfin]
  -- upper bound for `g` on the smaller disc
  set ρ' : ℝ := ρ - δ1 / 2 with hρ'
  have hρ'1 : 38 / 10 ≤ ρ' := by linarith
  have hρ'2 : ρ' < ρ := by linarith
  have hgd : DifferentiableOn ℂ g (closedBall c ρ) := fun z hz => (hg z hz).differentiableWithinAt
  have hgbound : ∀ z ∈ closedBall c ρ', ‖g z‖ ≤ B * (2 / δ1) ^ n := by
    have hfront : ∀ z ∈ frontier (ball c ρ'), ‖g z‖ ≤ B * (2 / δ1) ^ n := by
      intro z hz
      rw [frontier_ball c (by linarith : ρ' ≠ 0), mem_sphere, dist_eq_norm] at hz
      have hzb : z ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
      have hfar_z : ∀ u ∈ s, δ1 / 2 ≤ ‖z - u‖ := by
        intro u hu
        have h1 := (hs_props u hu).2.1
        have h2 := norm_sub_norm_le (z - c) (u - c)
        rw [show z - c - (u - c) = z - u by ring] at h2
        linarith
      have hnear_z : ∀ u ∈ s, ‖z - u‖ ≤ 8 := by
        intro u hu
        have h1 := (hs_props u hu).2.1
        have h2 := norm_sub_le (z - c) (u - c)
        rw [show z - c - (u - c) = z - u by ring] at h2
        linarith
      have hP := norm_finprod_zpow_bounds hsupp hDρnn (half_pos hδ1pos) hfar_z hnear_z
      have hPpos : 0 < ‖∏ᶠ u, (z - u) ^ Dρ u‖ :=
        lt_of_lt_of_le (pow_pos (half_pos hδ1pos) _) hP.1
      have hLz : ‖L z‖ ≤ B := hLnear z (by linarith)
      have heq := hfac' z hzb
      have hgz : ‖g z‖ = ‖L z‖ / ‖∏ᶠ u, (z - u) ^ Dρ u‖ := by
        rw [heq, norm_mul, mul_div_cancel_left₀ _ hPpos.ne']
      rw [hgz, div_le_iff₀ hPpos]
      calc ‖L z‖ ≤ B := hLz
        _ = B * (2 / δ1) ^ n * (δ1 / 2) ^ n := by
          rw [mul_assoc, ← mul_pow, show 2 / δ1 * (δ1 / 2) = 1 by field_simp, one_pow, mul_one]
        _ ≤ B * (2 / δ1) ^ n * ‖∏ᶠ u, (z - u) ^ Dρ u‖ := by
          gcongr
          exact hP.1
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ hfront
      (by rwa [closure_ball c (by linarith : ρ' ≠ 0)])
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c (by linarith : ρ' ≠ 0)]
    exact hgd.mono (closedBall_subset_closedBall hρ'2.le)
  -- the point
  set w : ℂ := σ + τ * I with hw
  have hwre : w.re = σ := by simp [hw]
  have hwim : w.im = τ := by simp [hw]
  have hwc : ‖w - c‖ ≤ 379 / 100 := by
    have hsq : ‖w - c‖ ^ 2 = (σ - 4) ^ 2 + (τ - τ₀) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, hwre, hwim, hcre, hcim]
      ring
    have h1 : (σ - 4) ^ 2 ≤ (15 / 4) ^ 2 := by
      have : 1 / 4 ≤ σ := hσ.1
      have : σ ≤ 3 := hσ.2
      nlinarith
    have h2 : (τ - τ₀) ^ 2 ≤ (1 / 2) ^ 2 := by
      have := hτI.1
      have := hτI.2
      nlinarith
    nlinarith [norm_nonneg (w - c)]
  have hwb : w ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  -- bound for `g` at `c`
  have hfar_cs : ∀ u ∈ s, (1 : ℝ) ≤ ‖c - u‖ := fun u hu => by
    linarith [hfar_c u (hs_props u hu).1]
  have hnear_cs : ∀ u ∈ s, ‖c - u‖ ≤ 4 := fun u hu => by
    have h1 := (hs_props u hu).2.1
    rw [norm_sub_rev] at h1
    linarith
  have hPc := norm_finprod_zpow_bounds hsupp hDρnn one_pos hfar_cs hnear_cs
  rw [one_pow] at hPc
  have hcb : c ∈ ball c ρ := mem_ball_self hρpos
  have hgc : ‖g c‖ = ‖L c‖ / ‖∏ᶠ u, (c - u) ^ Dρ u‖ := by
    rw [hfac' c hcb, norm_mul, mul_div_cancel_left₀ _ (by linarith [hPc.1])]
  set a : ℝ := |Real.log ‖g c‖| + Real.pi with ha
  have hlogLc : |Real.log ‖L c‖| ≤ Real.log B + |Real.log Z'| := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / Z') ≤ Real.log ‖L c‖ := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hZ]
        exact hlow
      rw [one_div, Real.log_inv] at h1
      have := Real.log_nonneg hB1
      linarith [le_abs_self (Real.log Z')]
    · have := Real.log_le_log hLcpos hLcB
      linarith [abs_nonneg (Real.log Z')]
  have hlogPc : 0 ≤ Real.log ‖∏ᶠ u, (c - u) ^ Dρ u‖ ∧
      Real.log ‖∏ᶠ u, (c - u) ^ Dρ u‖ ≤ n * Real.log 4 := by
    constructor
    · exact Real.log_nonneg hPc.1
    · rw [← Real.log_pow]
      exact Real.log_le_log (by linarith [hPc.1]) hPc.2
  have ha_le : a ≤ Real.log B + |Real.log Z'| + n * Real.log 4 + Real.pi := by
    rw [ha, hgc, Real.log_div hLcpos.ne' (by linarith [hPc.1])]
    have := abs_sub (Real.log ‖L c‖) (Real.log ‖∏ᶠ u, (c - u) ^ Dρ u‖)
    rw [abs_of_nonneg hlogPc.1] at this
    linarith [hlogPc.2]
  have ha0 : 0 ≤ a := by positivity
  -- Borel–Carathéodory for `g`
  set Mx : ℝ := Real.log (B * (2 / δ1) ^ n) + 1 with hMx
  have hBδ : 1 ≤ B * (2 / δ1) ^ n := by
    have : 1 ≤ (2 / δ1) ^ n := one_le_pow₀ (by rw [le_div_iff₀ hδ1pos]; linarith)
    nlinarith
  have hMx0 : 0 < Mx := by
    have := Real.log_nonneg hBδ
    linarith
  have hginv := norm_inv_le_of_zeroFree (g := g) (c := c) (w := w) (ρ := ρ') (r := 379 / 100)
    (M := Mx) (by norm_num) (by linarith) hMx0
    (hgd.mono (fun z hz => closedBall_subset_closedBall hρ'2.le (ball_subset_closedBall hz)))
    (fun z hz => hg0 z (closedBall_subset_closedBall hρ'2.le (ball_subset_closedBall hz)))
    (fun z hz => by
      refine (hgbound z (ball_subset_closedBall hz)).trans ?_
      rw [hMx, Real.exp_add, Real.exp_log (by linarith)]
      have := Real.add_one_le_exp 1
      nlinarith [Real.exp_pos 1])
    hwc
  -- the zero factor at `w`
  have hfar_w : ∀ u ∈ s, δ2 ≤ ‖w - u‖ := fun u hu => by
    have h1 := (hs_props u hu).2.2
    have h2 := abs_im_le_norm (w - u)
    rw [sub_im, hwim] at h2
    linarith
  have hnear_w : ∀ u ∈ s, ‖w - u‖ ≤ 8 := fun u hu => by
    have h1 := (hs_props u hu).2.1
    have h2 := norm_sub_le (w - c) (u - c)
    rw [show w - c - (u - c) = w - u by ring] at h2
    linarith
  have hPw := norm_finprod_zpow_bounds hsupp hDρnn hδ2pos hfar_w hnear_w
  have hPwpos : 0 < ‖∏ᶠ u, (w - u) ^ Dρ u‖ := lt_of_lt_of_le (pow_pos hδ2pos _) hPw.1
  have hgw0 : g w ≠ 0 := hg0 w (ball_subset_closedBall hwb)
  have hLw := hfac' w hwb
  refine ⟨?_, ?_⟩
  · rw [hLw]
    exact mul_ne_zero (norm_pos_iff.mp hPwpos) hgw0
  -- final estimate
  rw [hLw, mul_inv, norm_mul]
  have hPinv : ‖(∏ᶠ u, (w - u) ^ Dρ u)⁻¹‖ ≤ Real.exp (n * Real.log (1 / δ2)) := by
    rw [norm_inv, ← Real.log_pow, Real.exp_log (pow_pos (one_div_pos.mpr hδ2pos) _), one_div_pow,
      one_div]
    exact inv_anti₀ (pow_pos hδ2pos _) hPw.1
  refine (mul_le_mul hPinv hginv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- arithmetic
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  set L400 : ℝ := Real.log (400 * (K + 1)) with hL400
  have hL400_0 : 0 ≤ L400 := Real.log_nonneg (by nlinarith)
  have hδ2log : Real.log (1 / δ2) ≤ L400 := by
    rw [hδ2, one_div_div, div_one]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hδ1log : Real.log (2 / δ1) + Real.log 4 ≤ L400 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [hδ1]
    field_simp
    nlinarith
  have hMx_eq : Mx = Real.log B + n * Real.log (2 / δ1) + 1 := by
    rw [hMx, Real.log_mul (by linarith) (pow_pos (div_pos two_pos hδ1pos) _).ne', Real.log_pow]
  have hlog2δ1 : 0 ≤ Real.log (2 / δ1) := Real.log_nonneg (by rw [le_div_iff₀ hδ1pos]; linarith)
  have hBC : (2 * Mx * (379 / 100) + a * (ρ' + 379 / 100)) / (ρ' - 379 / 100) ≤
      758 * Mx + 764 * a := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hnL : (n : ℝ) * L400 ≤ (K + 1) * L400 := by nlinarith
  have hgoal : goodExp χ τ₀ = 2000 * (Real.log B + |Real.log Z'| + 5 + (K + 1) * L400) := by
    simp only [goodExp, hB, hZ', hK, hL400]
  rw [hgoal]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  nlinarith [mul_le_mul_of_nonneg_left hδ2log hn0, mul_le_mul_of_nonneg_left hδ1log hn0,
    abs_nonneg (Real.log Z')]

/-- **Good heights** (bound only). -/
theorem exists_good_height (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ₀ : ℝ) :
    ∃ τ ∈ Icc (τ₀ - 1 / 2) (τ₀ + 1 / 2), ∀ σ ∈ Icc (1 / 4 : ℝ) 3,
      LFunction χ (σ + τ * I) ≠ 0 ∧
        ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ Real.exp (goodExp χ τ₀) := by
  obtain ⟨τ, hτ, hb, -⟩ := exists_good_height_sep χ hχ τ₀
  exact ⟨τ, hτ, hb⟩

end RiemannLab
