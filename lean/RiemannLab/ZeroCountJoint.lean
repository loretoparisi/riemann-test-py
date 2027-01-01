import RiemannLab.ZeroCount

/-!
# One good height for `χ` and `χ⁻¹` simultaneously

**Honesty label.** CLASSICAL batch; unconditional; finite-height; a lemma about the location of
zeros of `L(s, χ)` and `L(s, χ⁻¹)` near a height, proved by the same Jensen zero count and
measure (gap) argument as `exists_good_height_sep` (`ZeroCount.lean`), run on the union of the
two zero sets (at most `2K` points instead of `K`). Not PickHypF, not ZeroFreeRe, not GRH.

* `joint_zero_finset`: the zeros of `L(·, χ)` in `closedBall (4 + iτ₀) (77/20)` form a finite set
  of cardinality `≤ K = log (10 N (|τ₀| + 8) Z) / log (78/77)`.
* `joint_bound_of_sep`: if `τ ∈ [τ₀ − 1/2, τ₀ + 1/2]` is at vertical distance `≥ δ` from every zero
  of `L(·, χ)` in that disc, with `log (1/δ) ≤ log (400 (2K + 1))`, then `L(σ + iτ, χ) ≠ 0` and
  `‖1/L(σ + iτ, χ)‖ ≤ exp (joint_goodExp2 χ τ₀)` for `1/4 ≤ σ ≤ 3`.
* `joint_exists_good_height`: for `χ ≠ 1` and every `τ₀` there is one `τ ∈ [τ₀ − 1/2, τ₀ + 1/2]`
  good for both `χ` and `χ⁻¹` with the explicit exponent
  `joint_goodExp2 χ τ₀ = 2000 (log B + |log Z| + 5 + (K + 1) log (400 (2K + 1)))`,
  `B = 10 N (|τ₀| + 8)`, which is `O(log²(|τ₀| + 8))`.
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The exponent of the joint good-height bound (the zero count `K` of `goodExp` is replaced by
`2K` inside the logarithm): `O(log²(|τ| + 8))`. It does not depend on `χ`. -/
def joint_goodExp2 (_χ : DirichletCharacter ℂ N) (τ : ℝ) : ℝ :=
  2000 * (Real.log (10 * N * (|τ| + 8)) + |Real.log (Z (3 / 2))| + 5 +
    (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1) *
      Real.log (400 * (2 * (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77)) + 1)))

omit [NeZero N] in
/-- `joint_goodExp2` does not depend on the character. -/
lemma joint_goodExp2_inv (χ : DirichletCharacter ℂ N) (τ : ℝ) :
    joint_goodExp2 χ⁻¹ τ = joint_goodExp2 χ τ := rfl

/-- `0 ≤ K`, where `K = log (10 N (|τ| + 8) Z) / log (78/77)` is the zero count. -/
lemma joint_K_nonneg (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) :
    0 ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set c : ℂ := 4 + τ * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have hlow : 1 ≤ ‖LFunction χ c‖ * Z (3 / 2) := one_le_norm_LFunction_mul_Z χ hcre
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (LFunction χ c)]
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  refine div_nonneg (Real.log_nonneg ?_) hlog0.le
  have hLcB : ‖LFunction χ c‖ ≤ 10 * N * (|τ| + 8) :=
    norm_LFunction_le_near χ hχ τ (by rw [← hc, sub_self, norm_zero]; norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hLcB hZ.le]

/-- **The zeros near `4 + iτ₀` form a small finite set.** -/
theorem joint_zero_finset (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ₀ : ℝ) :
    ∃ T : Finset ℂ, (∀ u, u ∈ T ↔
        u ∈ closedBall ((4 : ℂ) + τ₀ * I) (77 / 20) ∧ LFunction χ u = 0) ∧
      (T.card : ℝ) ≤ Real.log (10 * N * (|τ₀| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set L : ℂ → ℂ := LFunction χ with hLdef
  set c : ℂ := 4 + τ₀ * I with hc
  set K : ℝ := Real.log (10 * N * (|τ₀| + 8) * Z (3 / 2)) / Real.log (78 / 77) with hK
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
  exact ⟨T, hTmem, hTcard⟩

set_option maxHeartbeats 4000000 in
/-- **A height far from the zeros is good.** If `τ ∈ [τ₀ − 1/2, τ₀ + 1/2]` has vertical distance
`≥ δ2` from every zero of `L(·, χ)` in `closedBall (4 + iτ₀) (77/20)`, and
`log (1/δ2) ≤ log (400 (2K + 1))`, then on `1/4 ≤ σ ≤ 3`, `L(σ + iτ, χ) ≠ 0` and
`‖1/L(σ + iτ, χ)‖ ≤ exp (joint_goodExp2 χ τ₀)`. Same proof as `exists_good_height_sep`, with the
height supplied from outside. -/
theorem joint_bound_of_sep (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {τ₀ τ δ2 : ℝ}
    (hτI : τ ∈ Icc (τ₀ - 1 / 2) (τ₀ + 1 / 2)) (hδ2pos : 0 < δ2)
    (hδ2log : Real.log (1 / δ2) ≤ Real.log (400 * (2 * (Real.log (10 * N * (|τ₀| + 8) *
      Z (3 / 2)) / Real.log (78 / 77)) + 1)))
    (hfarτ : ∀ u, u ∈ closedBall ((4 : ℂ) + τ₀ * I) (77 / 20) → LFunction χ u = 0 →
      δ2 ≤ |τ - u.im|) :
    ∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ (σ + τ * I) ≠ 0 ∧
      ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ Real.exp (joint_goodExp2 χ τ₀) := by
  obtain ⟨T, hTmem, hTcard⟩ := joint_zero_finset χ hχ τ₀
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
    have hf2 := hfarτ u ((hTmem u).mp huT).1 ((hTmem u).mp huT).2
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
  set L400 : ℝ := Real.log (400 * (2 * K + 1)) with hL400
  have hL400_0 : 0 ≤ L400 := Real.log_nonneg (by nlinarith)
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
  have hgoal : joint_goodExp2 χ τ₀ =
      2000 * (Real.log B + |Real.log Z'| + 5 + (K + 1) * L400) := by
    simp only [joint_goodExp2, hB, hZ', hK, hL400]
  rw [hgoal]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  nlinarith [mul_le_mul_of_nonneg_left hδ2log hn0, mul_le_mul_of_nonneg_left hδ1log hn0,
    abs_nonneg (Real.log Z')]

/-- **One good height for `χ` and `χ⁻¹`.** For `χ ≠ 1` mod `N` and every `τ₀` there is
`τ ∈ [τ₀ − 1/2, τ₀ + 1/2]` such that for all `1/4 ≤ σ ≤ 3`, `L(σ + iτ, χ) ≠ 0`,
`L(σ + iτ, χ⁻¹) ≠ 0`, and both `‖1/L(σ + iτ, χ)‖` and `‖1/L(σ + iτ, χ⁻¹)‖` are at most
`exp (joint_goodExp2 χ τ₀)`, `joint_goodExp2 χ τ₀ = O(log²(|τ₀| + 8))` explicit. No hypothesis on the
zeros. -/
theorem joint_exists_good_height (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ₀ : ℝ) :
    ∃ τ ∈ Icc (τ₀ - 1 / 2) (τ₀ + 1 / 2), ∀ σ ∈ Icc (1 / 4 : ℝ) 3,
      (LFunction χ (σ + τ * I) ≠ 0 ∧
        ‖(LFunction χ (σ + τ * I))⁻¹‖ ≤ Real.exp (joint_goodExp2 χ τ₀)) ∧
      (LFunction χ⁻¹ (σ + τ * I) ≠ 0 ∧
        ‖(LFunction χ⁻¹ (σ + τ * I))⁻¹‖ ≤ Real.exp (joint_goodExp2 χ τ₀)) := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨T1, hT1mem, hT1card⟩ := joint_zero_finset χ hχ τ₀
  obtain ⟨T2, hT2mem, hT2card⟩ := joint_zero_finset χ⁻¹ hχ' τ₀
  set K : ℝ := Real.log (10 * N * (|τ₀| + 8) * Z (3 / 2)) / Real.log (78 / 77) with hK
  have hK0 : 0 ≤ K := joint_K_nonneg χ hχ τ₀
  set S : Finset ℝ := (T1 ∪ T2).image fun u => u.im with hS
  have hScard : (S.card : ℝ) ≤ 2 * K := by
    have h1 : S.card ≤ T1.card + T2.card :=
      Finset.card_image_le.trans (Finset.card_union_le _ _)
    have h2 : (S.card : ℝ) ≤ T1.card + T2.card := by exact_mod_cast h1
    linarith
  obtain ⟨τ, hτI, hτfar⟩ := exists_far_point S (a := τ₀ - 1 / 2) (ℓ := 1) one_pos
  set δ2 : ℝ := 1 / (2 * (S.card + 1)) with hδ2
  have hδ2pos : 0 < δ2 := by positivity
  have hδ2log : Real.log (1 / δ2) ≤ Real.log (400 * (2 * K + 1)) := by
    rw [hδ2, one_div_div, div_one]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hτI' : τ ∈ Icc (τ₀ - 1 / 2) (τ₀ + 1 / 2) := ⟨hτI.1, by linarith [hτI.2]⟩
  have hb1 := joint_bound_of_sep χ hχ hτI' hδ2pos hδ2log (fun u hu h0 =>
    hτfar u.im (Finset.mem_image_of_mem _ (Finset.mem_union_left _ ((hT1mem u).mpr ⟨hu, h0⟩))))
  have hb2 := joint_bound_of_sep χ⁻¹ hχ' hτI' hδ2pos hδ2log (fun u hu h0 =>
    hτfar u.im (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ((hT2mem u).mpr ⟨hu, h0⟩))))
  exact ⟨τ, hτI', fun σ hσ => ⟨hb1 σ hσ, hb2 σ hσ⟩⟩

end RiemannLab
