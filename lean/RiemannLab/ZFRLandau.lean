import RiemannLab.ZeroCount

/-!
# Landau's lemma for the logarithmic derivative

If `f` is analytic on `closedBall z₀ R`, `f z₀ ≠ 0` and `‖f z‖ ≤ e^M ‖f z₀‖` on that disc, then on
`closedBall z₀ (R/4)` the logarithmic derivative `f'/f` equals the sum of `m_u / (z - u)` over the
zeros `u` of `f` in `closedBall z₀ (R/2)` (with integer weights `m_u ≥ 1`), up to an error `K (M + 1) / R` with an
absolute constant `K`.

Proof: factor `f = P · g` on the closed disc, `P = ∏_{u ∈ S} (z - u)^{m_u}` over the zeros in the
half disc, `g` analytic and zero-free on the half disc. On the circle of radius `R`,
`|P(z₀)| ≤ |P(z)|`, so `|g| ≤ e^M |g(z₀)|` there and (maximum modulus) on the disc. A holomorphic
logarithm `H` of `g / g(z₀)` on the half disc has `Re H ≤ M`, `H z₀ = 0`; Borel–Carathéodory gives
`|H| ≤ 6 (M + 1)` on radius `3R/8`, and the Cauchy estimate `|H'| ≤ 48 (M + 1) / R` on radius `R/4`.
Finally `H' = g'/g = f'/f - Σ m_u/(z - u)`. So `K = 48`.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace RiemannLab

/-- **Factoring out all zeros on a closed disc** (for a function analytic only on the disc). -/
private lemma landau_factor {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ T : Finset ℂ, ∃ d : ℂ → ℕ, ∃ g₁ : ℂ → ℂ, AnalyticOnNhd ℂ g₁ (closedBall z₀ R) ∧
      (∀ u ∈ closedBall z₀ R, g₁ u ≠ 0) ∧
      (∀ u ∈ T, u ∈ closedBall z₀ R ∧ f u = 0 ∧ 1 ≤ d u) ∧
      (∀ u ∈ closedBall z₀ R, f u = 0 → u ∈ T) ∧
      ∀ w ∈ closedBall z₀ R, f w = (∏ u ∈ T, (w - u) ^ d u) * g₁ w := by
  set U : Set ℂ := closedBall z₀ R with hU
  have hz₀U : z₀ ∈ U := mem_closedBall_self hR.le
  have hUc : IsPreconnected U := (convex_closedBall z₀ R).isPreconnected
  have hfm : MeromorphicOn f U := fun z hz => (hf z hz).meromorphicAt
  have hc : meromorphicOrderAt f z₀ ≠ ⊤ := by
    rw [(hf z₀ hz₀U).meromorphicOrderAt_eq, (hf z₀ hz₀U).analyticOrderAt_eq_zero.mpr hf0]
    simp
  have h₂ : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := fun u =>
    hfm.meromorphicOrderAt_ne_top_of_isPreconnected hUc hz₀U u.2 hc
  have h₃ : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall z₀ R)
  obtain ⟨g, hg, hg0, heq⟩ := hfm.extract_zeros_poles h₂ h₃
  set D := MeromorphicOn.divisor f U with hD
  have hDnn : ∀ u, 0 ≤ D u := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf
  -- `D u ≠ 0 ↔ f u = 0` on `U`
  have hiff : ∀ u ∈ U, D u ≠ 0 ↔ f u = 0 := by
    intro u hu
    have htop : analyticOrderAt f u ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected hUc hz₀U hu
        (by rw [(hf z₀ hz₀U).analyticOrderAt_eq_zero.mpr hf0]; simp)
    have hz := (hf u hu).analyticOrderAt_eq_zero
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn] at hz ⊢
    simp only [ENat.map_natCast, WithTop.untop₀_coe, ne_eq, Nat.cast_eq_zero]
    constructor
    · intro h
      by_contra h'
      exact h (by exact_mod_cast hz.mpr h')
    · intro h h0
      exact (hz.mp (by simp [h0])) h
  set T : Finset ℂ := h₃.toFinset with hT
  have hTmem : ∀ u, u ∈ T ↔ D u ≠ 0 := by
    intro u
    rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  refine ⟨T, fun u => (D u).toNat, g, hg, fun u hu => hg0 ⟨u, hu⟩, ?_, ?_, ?_⟩
  · intro u huT
    have h1 := (hTmem u).mp huT
    have hu : u ∈ U := D.supportWithinDomain h1
    refine ⟨hu, (hiff u hu).mp h1, ?_⟩
    have := hDnn u
    show 1 ≤ (D u).toNat
    omega
  · intro u hu h0
    exact (hTmem u).mpr ((hiff u hu).mpr h0)
  · -- pointwise identity on the open disc, then by continuity on the closed disc
    have hball : EqOn f (fun w => (∏ u ∈ T, (w - u) ^ (D u).toNat) * g w) (ball z₀ R) := by
      intro w hw
      have hwU : w ∈ U := ball_subset_closedBall hw
      have hDw : 0 ≤ D w := hDnn w
      have hP : AnalyticAt ℂ (∏ᶠ u, (· - u) ^ D u) w :=
        Function.FactorizedRational.analyticAt hDw
      have hPg : AnalyticAt ℂ ((∏ᶠ u, (· - u) ^ D u) • g) w := hP.smul (hg w hwU)
      have h1 : f =ᶠ[𝓝[U \ {w}] w] ((∏ᶠ u, (· - u) ^ D u) • g) :=
        (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsWithin.mp heq) w hwU
      have hUn : U ∈ 𝓝[≠] w := mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
      rw [Set.sdiff_eq, nhdsWithin_inter_of_mem hUn] at h1
      have h2 := ((hf w hwU).frequently_eq_iff_eventually_eq hPg).mp h1.frequently
      have h3 : f w = (∏ᶠ u, (· - u) ^ D u) w * g w := by simpa using h2.self_of_nhds
      rw [h3, Function.FactorizedRational.finprod_eq_fun h₃]
      congr 1
      show ∏ᶠ u, (w - u) ^ D u = _
      rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
      · refine Finset.prod_congr rfl fun u _ => ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
      · intro u hu
        by_contra hus
        have h0 : D u = 0 := by
          by_contra h
          exact hus ((hTmem u).mpr h)
        exact hu (by simp [h0])
    have hcont : ContinuousOn (fun w => (∏ u ∈ T, (w - u) ^ (D u).toNat) * g w) U :=
      (Continuous.continuousOn (by fun_prop)).mul hg.continuousOn
    exact hball.of_subset_closure hf.continuousOn hcont ball_subset_closedBall
      (by rw [closure_ball z₀ hR.ne'])

/-- **Landau's lemma**, with the explicit constant `K = 48`. -/
theorem landau_logDeriv_const48 : ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ∀ z ∈ closedBall z₀ (R / 4), f z ≠ 0 →
        ‖deriv f z / f z - ∑ u ∈ S, (m u : ℂ) / (z - u)‖ ≤ 48 * (M + 1) / R := by
  intro f z₀ R M hR hM hf hf0 hfM
  obtain ⟨T, d, g₁, hg₁, hg₁0, hT, hTall, hfac⟩ := landau_factor hR hf hf0
  set U : Set ℂ := closedBall z₀ R with hU
  set S : Finset ℂ := T.filter (fun u => ‖u - z₀‖ ≤ R / 2) with hS
  set S' : Finset ℂ := T.filter (fun u => ¬ ‖u - z₀‖ ≤ R / 2) with hS'
  set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ d u with hP
  set g : ℂ → ℂ := fun z => (∏ u ∈ S', (z - u) ^ d u) * g₁ z with hg
  have hfPg : ∀ w ∈ U, f w = P w * g w := by
    intro w hw
    rw [hfac w hw, hP, hg, ← mul_assoc, hS, hS', Finset.prod_filter_mul_prod_filter_not]
  refine ⟨S, d, ?_, ?_, ?_⟩
  · intro u hu
    rw [hS, Finset.mem_filter] at hu
    exact ⟨(hT u hu.1).2.1, hu.2, (hT u hu.1).2.2⟩
  · intro u hu h0
    rw [hS, Finset.mem_filter]
    have huU : u ∈ U := closedBall_subset_closedBall (by linarith) hu
    rw [mem_closedBall, dist_eq_norm] at hu
    exact ⟨hTall u huU h0, hu⟩
  intro z hz hfz
  -- basic properties of `g`
  have hQd : Differentiable ℂ (fun z => ∏ u ∈ S', (z - u) ^ d u) := by fun_prop
  have hgd : DifferentiableOn ℂ g U := hQd.differentiableOn.mul hg₁.differentiableOn
  have hg0 : ∀ w ∈ closedBall z₀ (R / 2), g w ≠ 0 := by
    intro w hw
    have hwU : w ∈ U := closedBall_subset_closedBall (by linarith) hw
    refine mul_ne_zero ?_ (hg₁0 w hwU)
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    rw [hS', Finset.mem_filter] at hu
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    rw [mem_closedBall, dist_eq_norm] at hw
    exact hu.2 hw
  have hz₀U : z₀ ∈ U := mem_closedBall_self hR.le
  have hgz₀ : g z₀ ≠ 0 := hg0 z₀ (mem_closedBall_self (by linarith))
  have hgz₀pos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hgz₀
  -- bound on the circle of radius `R`
  have hsphere : ∀ w ∈ frontier (ball z₀ R), ‖g w‖ ≤ Real.exp M * ‖g z₀‖ := by
    intro w hw
    rw [frontier_ball z₀ hR.ne', mem_sphere, dist_eq_norm] at hw
    have hwU : w ∈ U := by rw [hU, mem_closedBall, dist_eq_norm, hw]
    have hfar : ∀ u ∈ S, R / 2 ≤ ‖w - u‖ := by
      intro u hu
      rw [hS, Finset.mem_filter] at hu
      have h2 := norm_sub_norm_le (w - z₀) (u - z₀)
      rw [show w - z₀ - (u - z₀) = w - u by ring] at h2
      linarith [hu.2]
    have hPle : ‖P z₀‖ ≤ ‖P w‖ := by
      simp only [hP, norm_prod, norm_pow]
      gcongr with u hu
      have h1 := hfar u hu
      rw [hS, Finset.mem_filter] at hu
      rw [norm_sub_rev]
      linarith [hu.2]
    have hPpos : 0 < ‖P w‖ := by
      rw [norm_pos_iff, hP, Finset.prod_ne_zero_iff]
      intro u hu
      refine pow_ne_zero _ fun h => ?_
      have h1 := hfar u hu
      rw [h, norm_zero] at h1
      linarith
    have h1 := hfM w hwU
    rw [hfPg w hwU, hfPg z₀ hz₀U, norm_mul (P w) (g w), norm_mul (P z₀) (g z₀)] at h1
    have h2 : ‖P w‖ * ‖g w‖ ≤ ‖P w‖ * (Real.exp M * ‖g z₀‖) := by
      calc ‖P w‖ * ‖g w‖ ≤ Real.exp M * (‖P z₀‖ * ‖g z₀‖) := h1
        _ ≤ Real.exp M * (‖P w‖ * ‖g z₀‖) := by gcongr
        _ = ‖P w‖ * (Real.exp M * ‖g z₀‖) := by ring
    exact le_of_mul_le_mul_left h2 hPpos
  have hgbound : ∀ w ∈ U, ‖g w‖ ≤ Real.exp M * ‖g z₀‖ := by
    intro w hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hgd.diffContOnCl_ball subset_rfl) hsphere ?_
    rwa [closure_ball z₀ hR.ne']
  -- a holomorphic logarithm on the half disc
  have hR2 : 0 < R / 2 := by linarith
  obtain ⟨F, hFd, hFc, hFexp⟩ := exists_log_on_ball hR2
    (hgd.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (fun w hw => hg0 w (ball_subset_closedBall hw))
  set H : ℂ → ℂ := fun w => F w - F z₀ with hH
  have hHd : DifferentiableOn ℂ H (ball z₀ (R / 2)) := hFd.sub (differentiableOn_const _)
  have hReF : ∀ w ∈ ball z₀ (R / 2), Real.exp (F w).re = ‖g w‖ := by
    intro w hw
    rw [← hFexp w hw, Complex.norm_exp]
  have hReH : ∀ w ∈ ball z₀ (R / 2), (H w).re ≤ M + 1 := by
    intro w hw
    have hz₀b : z₀ ∈ ball z₀ (R / 2) := mem_ball_self hR2
    have h1 : Real.exp (H w).re ≤ Real.exp M := by
      rw [hH, sub_re, Real.exp_sub, hReF w hw, hReF z₀ hz₀b, div_le_iff₀ hgz₀pos]
      exact hgbound w (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith)) hw)
    linarith [Real.exp_le_exp.mp h1]
  -- Borel–Carathéodory: `‖H‖ ≤ 6 (M + 1)` on `closedBall z₀ (3R/8)`
  have hHbound : ∀ w ∈ closedBall z₀ (3 * R / 8), ‖H w‖ ≤ 6 * (M + 1) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    set h' : ℂ → ℂ := fun x => H (z₀ + x) with hh'
    have hmaps : MapsTo (fun x : ℂ => z₀ + x) (ball 0 (R / 2)) (ball z₀ (R / 2)) := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      simpa using hx
    have hh'd : DifferentiableOn ℂ h' (ball 0 (R / 2)) :=
      hHd.comp ((differentiableOn_const _).add differentiableOn_id) hmaps
    have hh'maps : MapsTo h' (ball 0 (R / 2)) {x | x.re ≤ M + 1} :=
      fun x hx => hReH _ (hmaps hx)
    have hxmem : w - z₀ ∈ ball (0 : ℂ) (R / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero (by linarith) hh'd hh'maps hR2 hxmem
      (by simp [hh', hH])
    have hh'w : h' (w - z₀) = H w := by simp [hh']
    rw [hh'w] at hbc
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z₀)]
  -- Cauchy estimate at `z`
  rw [mem_closedBall, dist_eq_norm] at hz
  have hR8 : 0 < R / 8 := by linarith
  have hsub : closedBall z (R / 8) ⊆ ball z₀ (R / 2) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    have := norm_add_le (x - z) (z - z₀)
    rw [show x - z + (z - z₀) = x - z₀ by ring] at this
    linarith
  have hcauchy : ‖deriv H z‖ ≤ 6 * (M + 1) / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR8
      (hHd.diffContOnCl_ball hsub) fun x hx => hHbound x ?_
    rw [mem_sphere, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    have := norm_add_le (x - z) (z - z₀)
    rw [show x - z + (z - z₀) = x - z₀ by ring] at this
    linarith
  -- the identity `f'/f - Σ m/(z - u) = H'`
  have hzb : z ∈ ball z₀ (R / 2) := hsub (mem_closedBall_self hR8.le)
  have hzU : z ∈ ball z₀ R := by
    rw [mem_ball, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hzb; linarith
  have hFdz : DifferentiableAt ℂ F z := (hFd z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
  have hderivH : deriv H z = deriv F z := by
    rw [hH]
    exact deriv_sub_const _
  have hgz : g z ≠ 0 := hg0 z (ball_subset_closedBall hzb)
  have hPz : P z ≠ 0 := by
    intro h
    exact hfz (by rw [hfPg z (ball_subset_closedBall hzU), h, zero_mul])
  have hgdz : DifferentiableAt ℂ g z :=
    (hgd z (ball_subset_closedBall hzU)).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hzU) ball_subset_closedBall)
  have hPdz : DifferentiableAt ℂ P z := by
    have : Differentiable ℂ P := by rw [hP]; fun_prop
    exact this z
  have hev : f =ᶠ[𝓝 z] P * g := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with x hx
    exact hfPg x (ball_subset_closedBall hx)
  have hlogf : logDeriv f z = logDeriv P z + logDeriv g z := by
    rw [(logDeriv_congr_nhds hev).self_of_nhds]
    exact logDeriv_mul z hPz hgz hPdz hgdz
  have hlogP : logDeriv P z = ∑ u ∈ S, (d u : ℂ) / (z - u) := by
    have hne : ∀ u ∈ S, (z - u) ^ d u ≠ 0 := by
      intro u hu
      rw [hP, Finset.prod_ne_zero_iff] at hPz
      exact hPz u hu
    rw [hP, logDeriv_fun_prod hne (fun u _ => by fun_prop)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hlogg : logDeriv g z = deriv F z := by
    have hev' : g =ᶠ[𝓝 z] Complex.exp ∘ F := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
      exact (hFexp x hx).symm
    rw [(logDeriv_congr_nhds hev').self_of_nhds,
      logDeriv_comp Complex.differentiable_exp.differentiableAt hFdz]
    simp [logDeriv_apply, Complex.exp_ne_zero]
  have hid : deriv f z / f z - ∑ u ∈ S, (d u : ℂ) / (z - u) = deriv H z := by
    rw [hderivH, ← logDeriv_apply, hlogf, hlogP, hlogg]
    ring
  rw [hid]
  refine hcauchy.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Landau's lemma at the centre**, with the constant `32/7`: Borel–Carathéodory and the Cauchy
estimate on radius `R/16` around `z₀` only. -/
theorem landau_logDeriv_center : ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ‖deriv f z₀ / f z₀ - ∑ u ∈ S, (m u : ℂ) / (z₀ - u)‖ ≤ 32 / 7 * (M + 1) / R := by
  intro f z₀ R M hR hM hf hf0 hfM
  obtain ⟨T, d, g₁, hg₁, hg₁0, hT, hTall, hfac⟩ := landau_factor hR hf hf0
  set U : Set ℂ := closedBall z₀ R with hU
  set S : Finset ℂ := T.filter (fun u => ‖u - z₀‖ ≤ R / 2) with hS
  set S' : Finset ℂ := T.filter (fun u => ¬ ‖u - z₀‖ ≤ R / 2) with hS'
  set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ d u with hP
  set g : ℂ → ℂ := fun z => (∏ u ∈ S', (z - u) ^ d u) * g₁ z with hg
  have hfPg : ∀ w ∈ U, f w = P w * g w := by
    intro w hw
    rw [hfac w hw, hP, hg, ← mul_assoc, hS, hS', Finset.prod_filter_mul_prod_filter_not]
  refine ⟨S, d, ?_, ?_, ?_⟩
  · intro u hu
    rw [hS, Finset.mem_filter] at hu
    exact ⟨(hT u hu.1).2.1, hu.2, (hT u hu.1).2.2⟩
  · intro u hu h0
    rw [hS, Finset.mem_filter]
    have huU : u ∈ U := closedBall_subset_closedBall (by linarith) hu
    rw [mem_closedBall, dist_eq_norm] at hu
    exact ⟨hTall u huU h0, hu⟩
  set z := z₀ with hzz
  have hfz : f z ≠ 0 := hf0
  -- basic properties of `g`
  have hQd : Differentiable ℂ (fun z => ∏ u ∈ S', (z - u) ^ d u) := by fun_prop
  have hgd : DifferentiableOn ℂ g U := hQd.differentiableOn.mul hg₁.differentiableOn
  have hg0 : ∀ w ∈ closedBall z₀ (R / 2), g w ≠ 0 := by
    intro w hw
    have hwU : w ∈ U := closedBall_subset_closedBall (by linarith) hw
    refine mul_ne_zero ?_ (hg₁0 w hwU)
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    rw [hS', Finset.mem_filter] at hu
    refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    rw [mem_closedBall, dist_eq_norm] at hw
    exact hu.2 hw
  have hz₀U : z₀ ∈ U := mem_closedBall_self hR.le
  have hgz₀ : g z₀ ≠ 0 := hg0 z₀ (mem_closedBall_self (by linarith))
  have hgz₀pos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hgz₀
  -- bound on the circle of radius `R`
  have hsphere : ∀ w ∈ frontier (ball z₀ R), ‖g w‖ ≤ Real.exp M * ‖g z₀‖ := by
    intro w hw
    rw [frontier_ball z₀ hR.ne', mem_sphere, dist_eq_norm] at hw
    have hwU : w ∈ U := by rw [hU, mem_closedBall, dist_eq_norm, hw]
    have hfar : ∀ u ∈ S, R / 2 ≤ ‖w - u‖ := by
      intro u hu
      rw [hS, Finset.mem_filter] at hu
      have h2 := norm_sub_norm_le (w - z₀) (u - z₀)
      rw [show w - z₀ - (u - z₀) = w - u by ring] at h2
      linarith [hu.2]
    have hPle : ‖P z₀‖ ≤ ‖P w‖ := by
      simp only [hP, norm_prod, norm_pow]
      gcongr with u hu
      have h1 := hfar u hu
      rw [hS, Finset.mem_filter] at hu
      rw [norm_sub_rev]
      linarith [hu.2]
    have hPpos : 0 < ‖P w‖ := by
      rw [norm_pos_iff, hP, Finset.prod_ne_zero_iff]
      intro u hu
      refine pow_ne_zero _ fun h => ?_
      have h1 := hfar u hu
      rw [h, norm_zero] at h1
      linarith
    have h1 := hfM w hwU
    rw [hfPg w hwU, hfPg z₀ hz₀U, norm_mul (P w) (g w), norm_mul (P z₀) (g z₀)] at h1
    have h2 : ‖P w‖ * ‖g w‖ ≤ ‖P w‖ * (Real.exp M * ‖g z₀‖) := by
      calc ‖P w‖ * ‖g w‖ ≤ Real.exp M * (‖P z₀‖ * ‖g z₀‖) := h1
        _ ≤ Real.exp M * (‖P w‖ * ‖g z₀‖) := by gcongr
        _ = ‖P w‖ * (Real.exp M * ‖g z₀‖) := by ring
    exact le_of_mul_le_mul_left h2 hPpos
  have hgbound : ∀ w ∈ U, ‖g w‖ ≤ Real.exp M * ‖g z₀‖ := by
    intro w hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hgd.diffContOnCl_ball subset_rfl) hsphere ?_
    rwa [closure_ball z₀ hR.ne']
  -- a holomorphic logarithm on the half disc
  have hR2 : 0 < R / 2 := by linarith
  obtain ⟨F, hFd, hFc, hFexp⟩ := exists_log_on_ball hR2
    (hgd.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (fun w hw => hg0 w (ball_subset_closedBall hw))
  set H : ℂ → ℂ := fun w => F w - F z₀ with hH
  have hHd : DifferentiableOn ℂ H (ball z₀ (R / 2)) := hFd.sub (differentiableOn_const _)
  have hReF : ∀ w ∈ ball z₀ (R / 2), Real.exp (F w).re = ‖g w‖ := by
    intro w hw
    rw [← hFexp w hw, Complex.norm_exp]
  have hReH : ∀ w ∈ ball z₀ (R / 2), (H w).re ≤ M + 1 := by
    intro w hw
    have hz₀b : z₀ ∈ ball z₀ (R / 2) := mem_ball_self hR2
    have h1 : Real.exp (H w).re ≤ Real.exp M := by
      rw [hH, sub_re, Real.exp_sub, hReF w hw, hReF z₀ hz₀b, div_le_iff₀ hgz₀pos]
      exact hgbound w (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith)) hw)
    linarith [Real.exp_le_exp.mp h1]
  -- Borel–Carathéodory: `‖H‖ ≤ 2/7 (M + 1)` on `closedBall z₀ (R/16)`
  have hHbound : ∀ w ∈ closedBall z₀ (R / 16), ‖H w‖ ≤ 2 / 7 * (M + 1) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    set h' : ℂ → ℂ := fun x => H (z₀ + x) with hh'
    have hmaps : MapsTo (fun x : ℂ => z₀ + x) (ball 0 (R / 2)) (ball z₀ (R / 2)) := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      simpa using hx
    have hh'd : DifferentiableOn ℂ h' (ball 0 (R / 2)) :=
      hHd.comp ((differentiableOn_const _).add differentiableOn_id) hmaps
    have hh'maps : MapsTo h' (ball 0 (R / 2)) {x | x.re ≤ M + 1} :=
      fun x hx => hReH _ (hmaps hx)
    have hxmem : w - z₀ ∈ ball (0 : ℂ) (R / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero (by linarith) hh'd hh'maps hR2 hxmem
      (by simp [hh', hH])
    have hh'w : h' (w - z₀) = H w := by simp [hh']
    rw [hh'w] at hbc
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z₀)]
  -- Cauchy estimate at `z₀`
  have hR8 : 0 < R / 16 := by linarith
  have hsub : closedBall z (R / 16) ⊆ ball z₀ (R / 2) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    linarith
  have hcauchy : ‖deriv H z‖ ≤ 2 / 7 * (M + 1) / (R / 16) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR8
      (hHd.diffContOnCl_ball hsub) fun x hx => hHbound x ?_
    rw [mem_sphere, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    linarith
  -- the identity `f'/f - Σ m/(z - u) = H'`
  have hzb : z ∈ ball z₀ (R / 2) := hsub (mem_closedBall_self hR8.le)
  have hzU : z ∈ ball z₀ R := by
    rw [mem_ball, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hzb; linarith
  have hFdz : DifferentiableAt ℂ F z := (hFd z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
  have hderivH : deriv H z = deriv F z := by
    rw [hH]
    exact deriv_sub_const _
  have hgz : g z ≠ 0 := hg0 z (ball_subset_closedBall hzb)
  have hPz : P z ≠ 0 := by
    intro h
    exact hfz (by rw [hfPg z (ball_subset_closedBall hzU), h, zero_mul])
  have hgdz : DifferentiableAt ℂ g z :=
    (hgd z (ball_subset_closedBall hzU)).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hzU) ball_subset_closedBall)
  have hPdz : DifferentiableAt ℂ P z := by
    have : Differentiable ℂ P := by rw [hP]; fun_prop
    exact this z
  have hev : f =ᶠ[𝓝 z] P * g := by
    filter_upwards [isOpen_ball.mem_nhds hzU] with x hx
    exact hfPg x (ball_subset_closedBall hx)
  have hlogf : logDeriv f z = logDeriv P z + logDeriv g z := by
    rw [(logDeriv_congr_nhds hev).self_of_nhds]
    exact logDeriv_mul z hPz hgz hPdz hgdz
  have hlogP : logDeriv P z = ∑ u ∈ S, (d u : ℂ) / (z - u) := by
    have hne : ∀ u ∈ S, (z - u) ^ d u ≠ 0 := by
      intro u hu
      rw [hP, Finset.prod_ne_zero_iff] at hPz
      exact hPz u hu
    rw [hP, logDeriv_fun_prod hne (fun u _ => by fun_prop)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  have hlogg : logDeriv g z = deriv F z := by
    have hev' : g =ᶠ[𝓝 z] Complex.exp ∘ F := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
      exact (hFexp x hx).symm
    rw [(logDeriv_congr_nhds hev').self_of_nhds,
      logDeriv_comp Complex.differentiable_exp.differentiableAt hFdz]
    simp [logDeriv_apply, Complex.exp_ne_zero]
  have hid : deriv f z / f z - ∑ u ∈ S, (d u : ℂ) / (z - u) = deriv H z := by
    rw [hderivH, ← logDeriv_apply, hlogf, hlogP, hlogg]
    ring
  rw [hid]
  refine hcauchy.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Landau's lemma.** -/
theorem landau_logDeriv : ∃ K : ℝ, 0 < K ∧ ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ∀ z ∈ closedBall z₀ (R / 4), f z ≠ 0 →
        ‖deriv f z / f z - ∑ u ∈ S, (m u : ℂ) / (z - u)‖ ≤ K * (M + 1) / R :=
  ⟨48, by norm_num, landau_logDeriv_const48⟩

end RiemannLab
