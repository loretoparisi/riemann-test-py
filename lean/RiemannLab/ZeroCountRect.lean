import RiemannLab.ZeroCount
import RiemannLab.ZetaInvBound

/-!
# Zeros in unit-height rectangles: `N(T + 1) − N(T) = O(log T)` (rectangle form)

CLASSICAL (Riemann–von Mangoldt local count; a formalisation of a known result, Step 5 batch).

* `sum_order_le_of_jensen`: if `f` is analytic on `closedBall c (39/10)`, `|f| ≤ M` on the sphere,
  `|f(c)| ≤ M` and `1 ≤ |f(c)| Z₀`, then the zeros of `f` in `closedBall c (77/20)`, counted with
  multiplicity (`analyticOrderNatAt`), number at most `log (M Z₀) / log (78/77)`. Jensen's
  inequality (Mathlib, `AnalyticOnNhd.sum_divisor_le`).
* `LFunction_rect_sum_order_le`, `LFunction_rect_card_le`: for `χ ≠ 1` mod `N` and every real
  `T`, the zeros of `L(s, χ)` in the rectangle `1/4 ≤ Re s ≤ 1`, `T ≤ Im s ≤ T + 1`, counted with
  multiplicity, number at most `log (10 N (|T + 1/2| + 8) Z(3/2)) / log (78/77)`.
* `riemannZeta_rect_sum_order_le`, `riemannZeta_rect_card_le`: the same for `ζ` when
  `|T + 1/2| ≥ 8`, with bound `log (11 (|T + 1/2| + 8) Z(3/2)) / log (78/77)`.
* `sum_order_le_of_windows`, `LFunction_strip_sum_order_le`, `riemannZeta_strip_sum_order_le`:
  summing the windows, `N(T) = O(T log T)`: the zeros in `1/4 ≤ Re s ≤ 1`, `|Im s| ≤ T` (for `ζ`,
  `9 ≤ |Im s| ≤ T`) number at most `(2T + 2) log (10 N (T + 10) Z(3/2)) / log (78/77)`
  (constant `11` for `ζ`).

No hypothesis on the zeros. This says nothing about the location of the zeros (RH/GRH).
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

/-- **Jensen count with multiplicity.** -/
theorem sum_order_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {M Z₀ : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c (39 / 10))) (hM : 1 ≤ M)
    (hb : ∀ z ∈ sphere c (39 / 10), ‖f z‖ ≤ M) (hcM : ‖f c‖ ≤ M) (hlow : 1 ≤ ‖f c‖ * Z₀)
    (s : Finset ℂ) (hs : ∀ u ∈ s, u ∈ closedBall c (77 / 20)) :
    (∑ u ∈ s, (analyticOrderNatAt f u : ℝ)) ≤ Real.log (M * Z₀) / Real.log (78 / 77) := by
  have hfc : f c ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlow
    linarith
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hZ : 0 < Z₀ := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (f c)]
  set U : Set ℂ := closedBall c (77 / 20) with hU
  have hUsub : U ⊆ closedBall c (39 / 10) := closedBall_subset_closedBall (by norm_num)
  have hfU : AnalyticOnNhd ℂ f U := hf.mono hUsub
  have hcU : c ∈ closedBall c (39 / 10) := mem_closedBall_self (by norm_num)
  -- the order is finite at every point of the big disc
  have htop : ∀ u ∈ closedBall c (39 / 10), analyticOrderAt f u ≠ ⊤ := by
    intro u hu
    exact hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c _).isPreconnected
      hcU hu (by rw [(hf c hcU).analyticOrderAt_eq_zero.mpr hfc]; simp)
  have hdiv : ∀ u ∈ U, MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfU hu]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (htop u (hUsub hu))
    rw [← hn]
    simp [analyticOrderNatAt, ← hn]
  -- Jensen
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 77 / 20) (R := 39 / 10) (M := M)
    (by norm_num) (by norm_num) hM
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 39 / 10)]; exact hf) hfc
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 39 / 10)]; exact hb)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 77 / 20)] at hJ
  -- partial sum ≤ finsum
  have hnn : ∀ u, 0 ≤ MeromorphicOn.divisor f U u := fun u =>
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfU) u
  have hfin : (Function.support (MeromorphicOn.divisor f U)).Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c _)
  have hpart : ∑ u ∈ s, MeromorphicOn.divisor f U u ≤ ∑ᶠ u, MeromorphicOn.divisor f U u := by
    rw [finsum_eq_sum_of_support_subset (s := s ∪ hfin.toFinset) _
      (by intro x hx; simp only [Finset.coe_union, Finite.coe_toFinset]; exact Or.inr hx)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun u _ _ => hnn u)
  have hsum : (∑ u ∈ s, (analyticOrderNatAt f u : ℝ)) =
      ((∑ u ∈ s, MeromorphicOn.divisor f U u : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hdiv u (hs u hu)]
    simp
  rw [hsum]
  refine (Int.cast_le.mpr hpart).trans (hJ.trans ?_)
  have hX0 : 0 ≤ Real.log (M / ‖f c‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hfcpos, one_mul]; exact hcM)
  have hXX : Real.log (M / ‖f c‖) ≤ Real.log (M * Z₀) := by
    refine Real.log_le_log (div_pos (by linarith) hfcpos) ?_
    rw [div_le_iff₀ hfcpos]
    nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ M)]
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hlogR : Real.log ((39 : ℝ) / 10 / (77 / 20)) = Real.log (78 / 77) := by norm_num
  rw [hlogR]
  exact div_le_div_of_nonneg_right hXX hlog0.le

/-- **Card version.** If moreover every point of `s` is a zero of `f`, then `#s` obeys the same
bound. -/
theorem card_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {M Z₀ : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c (39 / 10))) (hM : 1 ≤ M)
    (hb : ∀ z ∈ sphere c (39 / 10), ‖f z‖ ≤ M) (hcM : ‖f c‖ ≤ M) (hlow : 1 ≤ ‖f c‖ * Z₀)
    (s : Finset ℂ) (hs : ∀ u ∈ s, u ∈ closedBall c (77 / 20) ∧ f u = 0) :
    (s.card : ℝ) ≤ Real.log (M * Z₀) / Real.log (78 / 77) := by
  refine le_trans ?_ (sum_order_le_of_jensen hf hM hb hcM hlow s fun u hu => (hs u hu).1)
  have hfc : f c ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlow
    linarith
  have hcU : c ∈ closedBall c (39 / 10) := mem_closedBall_self (by norm_num)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' : u ∈ closedBall c (39 / 10) :=
    closedBall_subset_closedBall (by norm_num) (hs u hu).1
  have htop : analyticOrderAt f u ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c _).isPreconnected
      hcU hu' (by rw [(hf c hcU).analyticOrderAt_eq_zero.mpr hfc]; simp)
  have h0 : analyticOrderAt f u ≠ 0 := (hf u hu').analyticOrderAt_ne_zero.mpr (hs u hu).2
  have : analyticOrderNatAt f u ≠ 0 := by
    intro h
    rcases ENat.toNat_eq_zero.mp h with h | h
    · exact h0 h
    · exact htop h
  have : (1 : ℝ) ≤ analyticOrderNatAt f u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  simpa using this

/-- The rectangle `1/4 ≤ Re u ≤ 1`, `T ≤ Im u ≤ T + 1` lies in the closed disc of radius `77/20`
around `4 + i (T + 1/2)`. -/
lemma rect_mem_closedBall {T : ℝ} {u : ℂ} (h1 : 1 / 4 ≤ u.re) (h2 : u.re ≤ 1) (h3 : T ≤ u.im)
    (h4 : u.im ≤ T + 1) : u ∈ closedBall ((4 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I) (77 / 20) := by
  rw [mem_closedBall, dist_eq_norm]
  set z := u - ((4 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I) with hz
  have hre : z.re = u.re - 4 := by simp [hz]
  have him : z.im = u.im - (T + 1 / 2) := by simp [hz]
  have hsq : ‖z‖ ^ 2 ≤ (77 / 20) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  nlinarith [norm_nonneg z]

/-- Points of the closed disc of radius `39/10` around `4 + iτ`: `Re z ≥ 1/10`, `|z| ≤ |τ| + 8`,
`|Im z - τ| ≤ 39/10`. -/
lemma closedBall_props {τ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((4 : ℂ) + τ * I) (39 / 10)) :
    1 / 10 ≤ z.re ∧ ‖z‖ ≤ |τ| + 8 ∧ |z.im - τ| ≤ 39 / 10 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  set c : ℂ := 4 + τ * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have hcim : c.im = τ := by simp [hc]
  have h1 := abs_re_le_norm (z - c)
  have h2 := abs_im_le_norm (z - c)
  rw [sub_re, hcre] at h1
  rw [sub_im, hcim] at h2
  have hcn : ‖c‖ ≤ 4 + |τ| := by
    calc ‖c‖ ≤ ‖(4 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
      _ = 4 + |τ| := by simp
  have := norm_le_norm_add_norm_sub' z c
  refine ⟨by linarith [neg_abs_le (z.re - 4)], by linarith, by linarith⟩

variable {N : ℕ} [NeZero N]

/-- `|L(z, χ)| ≤ 10 N (|τ| + 8)` on the closed disc of radius `39/10` around `4 + iτ`. -/
lemma norm_LFunction_le_closedBall (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) {z : ℂ}
    (hz : z ∈ closedBall ((4 : ℂ) + τ * I) (39 / 10)) : ‖LFunction χ z‖ ≤ 10 * N * (|τ| + 8) := by
  obtain ⟨hre, hnorm, -⟩ := closedBall_props hz
  have hre0 : 0 < z.re := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (norm_LFunction_le χ hχ hre0).trans ?_
  rw [div_le_iff₀ hre0]
  have hτ8 : (0 : ℝ) ≤ 10 * N * (|τ| + 8) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hnorm hN0, mul_le_mul_of_nonneg_left hre hτ8]

/-- **Local zero count for `L(s, χ)`, with multiplicity.** For `χ ≠ 1` and every real `T`, the
zeros of `L(·, χ)` in `1/4 ≤ Re s ≤ 1`, `T ≤ Im s ≤ T + 1`, counted with multiplicity, number at
most `log (10 N (|T + 1/2| + 8) Z(3/2)) / log (78/77)`. -/
theorem LFunction_rect_sum_order_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ)
    (s : Finset ℂ) (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ T ≤ u.im ∧ u.im ≤ T + 1) :
    (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ)) ≤
      Real.log (10 * N * (|T + 1 / 2| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set τ : ℝ := T + 1 / 2 with hτ
  set c : ℂ := 4 + τ * I with hc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hM1 : 1 ≤ 10 * N * (|τ| + 8) := by
    have := abs_nonneg τ
    nlinarith
  have hcre : c.re = 4 := by simp [hc]
  refine sum_order_le_of_jensen (c := c) (fun z _ => (differentiable_LFunction hχ).analyticAt z)
    hM1 (fun z hz => norm_LFunction_le_closedBall χ hχ τ (sphere_subset_closedBall hz))
    (norm_LFunction_le_closedBall χ hχ τ (mem_closedBall_self (by norm_num)))
    (one_le_norm_LFunction_mul_Z χ hcre) s fun u hu => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs u hu
  exact rect_mem_closedBall h1 h2 h3 h4

/-- **Local zero count for `L(s, χ)`, distinct zeros.** -/
theorem LFunction_rect_card_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ)
    (s : Finset ℂ)
    (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ T ≤ u.im ∧ u.im ≤ T + 1 ∧ LFunction χ u = 0) :
    (s.card : ℝ) ≤ Real.log (10 * N * (|T + 1 / 2| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set τ : ℝ := T + 1 / 2 with hτ
  set c : ℂ := 4 + τ * I with hc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hM1 : 1 ≤ 10 * N * (|τ| + 8) := by
    have := abs_nonneg τ
    nlinarith
  have hcre : c.re = 4 := by simp [hc]
  refine card_le_of_jensen (c := c) (fun z _ => (differentiable_LFunction hχ).analyticAt z)
    hM1 (fun z hz => norm_LFunction_le_closedBall χ hχ τ (sphere_subset_closedBall hz))
    (norm_LFunction_le_closedBall χ hχ τ (mem_closedBall_self (by norm_num)))
    (one_le_norm_LFunction_mul_Z χ hcre) s fun u hu => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs u hu
  exact ⟨rect_mem_closedBall h1 h2 h3 h4, h5⟩

/-! ### The Riemann zeta function -/

/-- On the closed disc of radius `39/10` around `4 + iτ` with `|τ| ≥ 8`: `z ≠ 1` and
`|ζ(z)| ≤ 11 (|τ| + 8)`. -/
lemma riemannZeta_closedBall {τ : ℝ} (hτ : 8 ≤ |τ|) {z : ℂ}
    (hz : z ∈ closedBall ((4 : ℂ) + τ * I) (39 / 10)) :
    z ≠ 1 ∧ ‖riemannZeta z‖ ≤ 11 * (|τ| + 8) := by
  obtain ⟨hre, hnorm, him⟩ := closedBall_props hz
  have hfar : 1 ≤ ‖z - 1‖ := by
    have h2 := abs_im_le_norm (z - 1)
    have h3 : (z - 1).im = z.im := by simp
    rw [h3] at h2
    have h4 : |τ| ≤ |z.im| + |z.im - τ| := by
      calc |τ| = |z.im - (z.im - τ)| := by ring_nf
        _ ≤ |z.im| + |z.im - τ| := abs_sub _ _
    linarith
  have hne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hfar
    linarith
  refine ⟨hne, ?_⟩
  have hre0 : 0 < z.re := by linarith
  refine (norm_riemannZeta_le_of_re_pos hre0 hne).trans ?_
  have e1 : ‖z‖ / ‖z - 1‖ ≤ ‖z‖ := div_le_self (norm_nonneg _) hfar
  have e2 : ‖z‖ / z.re ≤ 10 * ‖z‖ := by
    rw [div_le_iff₀ hre0]
    nlinarith [norm_nonneg z]
  linarith

lemma analyticOnNhd_riemannZeta_closedBall {τ : ℝ} (hτ : 8 ≤ |τ|) :
    AnalyticOnNhd ℂ riemannZeta (closedBall ((4 : ℂ) + τ * I) (39 / 10)) := by
  intro z hz
  have hne := (riemannZeta_closedBall hτ hz).1
  refine DifferentiableOn.analyticAt (s := {w : ℂ | w ≠ 1}) (fun w hw => ?_)
    (isOpen_ne.mem_nhds hne)
  exact (differentiableAt_riemannZeta hw).differentiableWithinAt

/-- **Local zero count for `ζ`, with multiplicity.** For `|T + 1/2| ≥ 8`, the zeros of `ζ` in
`1/4 ≤ Re s ≤ 1`, `T ≤ Im s ≤ T + 1`, counted with multiplicity, number at most
`log (11 (|T + 1/2| + 8) Z(3/2)) / log (78/77)`. -/
theorem riemannZeta_rect_sum_order_le {T : ℝ} (hT : 8 ≤ |T + 1 / 2|) (s : Finset ℂ)
    (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ T ≤ u.im ∧ u.im ≤ T + 1) :
    (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ)) ≤
      Real.log (11 * (|T + 1 / 2| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set τ : ℝ := T + 1 / 2 with hτ
  set c : ℂ := 4 + τ * I with hc
  have hM1 : 1 ≤ 11 * (|τ| + 8) := by
    have := abs_nonneg τ
    nlinarith
  have hcre : c.re = 4 := by simp [hc]
  refine sum_order_le_of_jensen (c := c) (analyticOnNhd_riemannZeta_closedBall hT)
    hM1 (fun z hz => (riemannZeta_closedBall hT (sphere_subset_closedBall hz)).2)
    (riemannZeta_closedBall hT (mem_closedBall_self (by norm_num))).2
    (one_le_norm_riemannZeta_mul_Z hcre) s fun u hu => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs u hu
  exact rect_mem_closedBall h1 h2 h3 h4

/-- **Local zero count for `ζ`, distinct zeros.** -/
theorem riemannZeta_rect_card_le {T : ℝ} (hT : 8 ≤ |T + 1 / 2|) (s : Finset ℂ)
    (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ T ≤ u.im ∧ u.im ≤ T + 1 ∧ riemannZeta u = 0) :
    (s.card : ℝ) ≤ Real.log (11 * (|T + 1 / 2| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  set τ : ℝ := T + 1 / 2 with hτ
  set c : ℂ := 4 + τ * I with hc
  have hM1 : 1 ≤ 11 * (|τ| + 8) := by
    have := abs_nonneg τ
    nlinarith
  have hcre : c.re = 4 := by simp [hc]
  refine card_le_of_jensen (c := c) (analyticOnNhd_riemannZeta_closedBall hT)
    hM1 (fun z hz => (riemannZeta_closedBall hT (sphere_subset_closedBall hz)).2)
    (riemannZeta_closedBall hT (mem_closedBall_self (by norm_num))).2
    (one_le_norm_riemannZeta_mul_Z hcre) s fun u hu => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs u hu
  exact ⟨rect_mem_closedBall h1 h2 h3 h4, h5⟩

/-! ### Convergence of `∑ m(ρ) / (1 + γ²)` -/

/-- For `t ∈ [k, k + 1]` with `k ∈ ℤ`: `1 / (1 + t²) ≤ 3 / (1 + k²)`. -/
lemma inv_one_add_sq_le_floor {k : ℤ} {t : ℝ} (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) :
    1 / (1 + t ^ 2) ≤ 3 / (1 + (k : ℝ) ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hsq := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ -((k : ℝ) + 1))
      (by linarith : -((k : ℝ) + 1) ≤ -t)
    nlinarith [sq_nonneg ((k : ℝ) + 3 / 2)]

/-- **Grouping by unit windows.** If on each window `k ≤ Im u ≤ k + 1` the multiplicities of the
points of every subset of `s` sum to at most `B k`, then
`∑_{u ∈ s} m(u) / (1 + (Im u)²) ≤ ∑'_{k ∈ ℤ} 3 B(k) / (1 + k²)`. -/
theorem sum_weight_le_tsum (f : ℂ → ℂ) (B : ℤ → ℝ) (hB0 : ∀ k, 0 ≤ B k)
    (hBs : Summable fun k : ℤ => 3 * B k / (1 + (k : ℝ) ^ 2)) (s : Finset ℂ)
    (hrect : ∀ k : ℤ, ∀ t ⊆ s, (∀ u ∈ t, (k : ℝ) ≤ u.im ∧ u.im ≤ k + 1) →
      (∑ u ∈ t, (analyticOrderNatAt f u : ℝ)) ≤ B k) :
    (∑ u ∈ s, (analyticOrderNatAt f u : ℝ) / (1 + u.im ^ 2)) ≤
      ∑' k : ℤ, 3 * B k / (1 + (k : ℝ) ^ 2) := by
  set K : Finset ℤ := s.image fun u => ⌊u.im⌋ with hK
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℂ => ⌊u.im⌋) (t := K)
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (hBs.sum_le_tsum K fun k _ => by have := hB0 k; positivity)
  set t := s.filter fun u => ⌊u.im⌋ = k with ht
  have hwin : ∀ u ∈ t, (k : ℝ) ≤ u.im ∧ u.im ≤ k + 1 := by
    intro u hu
    have hk := (Finset.mem_filter.mp hu).2
    refine ⟨by rw [← hk]; exact Int.floor_le _, ?_⟩
    have := Int.lt_floor_add_one u.im
    rw [hk] at this
    linarith
  calc (∑ u ∈ t, (analyticOrderNatAt f u : ℝ) / (1 + u.im ^ 2))
      ≤ ∑ u ∈ t, (analyticOrderNatAt f u : ℝ) * (3 / (1 + (k : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (inv_one_add_sq_le_floor (hwin u hu).1 (hwin u hu).2)
          (Nat.cast_nonneg _)
    _ = (∑ u ∈ t, (analyticOrderNatAt f u : ℝ)) * (3 / (1 + (k : ℝ) ^ 2)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ B k * (3 / (1 + (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (hrect k t (Finset.filter_subset _ _) hwin) (by positivity)
    _ = 3 * B k / (1 + (k : ℝ) ^ 2) := by ring

/-- If `0 ≤ B k ≤ D √(|k| + 9)`, then `∑ 3 B(k) / (1 + k²)` converges over `ℤ`. -/
theorem summable_of_le_sqrt (B : ℤ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hB0 : ∀ k, 0 ≤ B k)
    (hB : ∀ k : ℤ, B k ≤ D * √(|(k : ℝ)| + 9)) :
    Summable fun k : ℤ => 3 * B k / (1 + (k : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)).mul_left (12 * D)) ?_
  have hfin : {k : ℤ | k = 0}.Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hk0 : k ≠ 0 := hk
  have hka : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  set a : ℝ := |(k : ℝ)| with ha
  have ha0 : 0 < a := by linarith
  have hsq : (k : ℝ) ^ 2 = a ^ 2 := (sq_abs _).symm
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hB0 k; positivity)]
  -- `√(a + 9) ≤ 4 √a`
  have hs9 : √(a + 9) ≤ 4 * √a := by
    rw [show (4 : ℝ) * √a = √(16 * a) by
      rw [Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  -- `a ^ (-3/2) = 1 / (a √a)`
  have hrp : a ^ (-(3 / 2 : ℝ)) = 1 / (a * √a) := by
    rw [Real.rpow_neg ha0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add ha0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
  have hsa2 : √a * √a = a := Real.mul_self_sqrt ha0.le
  rw [div_le_iff₀ (by positivity), hsq]
  have hBk := (hB k).trans (mul_le_mul_of_nonneg_left hs9 hD)
  have key : 3 * B k ≤ 12 * D * √a := by nlinarith
  calc 3 * B k ≤ 12 * D * √a := key
    _ = 12 * D * (1 / (a * √a)) * (a * √a * √a) := by field_simp
    _ ≤ 12 * D * (1 / (a * √a)) * (1 + a ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc, hsa2]
        nlinarith

/-- `log x ≤ 2 √x` for `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- The window bound, made nonnegative, is `≤ D √(|k| + 9)`. -/
lemma window_bound_le_sqrt {A : ℝ} (hA : 0 < A) (k : ℤ) :
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 ≤
      (2 * √A / Real.log (78 / 77)) * √(|(k : ℝ)| + 9) := by
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hτ : |(k : ℝ) + 1 / 2| + 8 ≤ |(k : ℝ)| + 9 := by
    have := abs_add_le (k : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  have hx : 0 < A * (|(k : ℝ) + 1 / 2| + 8) := by
    have := abs_nonneg ((k : ℝ) + 1 / 2)
    positivity
  refine max_le ?_ (by positivity)
  have h1 := log_le_two_sqrt hx
  have h2 : √(A * (|(k : ℝ) + 1 / 2| + 8)) ≤ √A * √(|(k : ℝ)| + 9) := by
    rw [← Real.sqrt_mul hA.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ hA.le)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog0.le

/-- **`∑ m(ρ) / (1 + γ²)` converges for `L(s, χ)`, `χ ≠ 1`** (zeros with `1/4 ≤ Re ρ ≤ 1`). There
is `C` such that for every finite set `s` of points with `1/4 ≤ Re u ≤ 1`,
`∑_{u ∈ s} m(u) / (1 + (Im u)²) ≤ C`, where `m(u)` is the order of the zero of `L(·, χ)` at `u`
(`0` if `L(u, χ) ≠ 0`). -/
theorem LFunction_sum_order_weight_bdd (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1) →
      (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) / (1 + u.im ^ 2)) ≤ C := by
  have hc : (4 : ℂ).re = 4 := by simp
  have hlow := one_le_norm_LFunction_mul_Z χ hc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (LFunction χ 4)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set A : ℝ := 10 * N * Z (3 / 2) with hA
  have hA0 : 0 < A := by positivity
  set B : ℤ → ℝ := fun k =>
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 with hB
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hBs := summable_of_le_sqrt B (D := 2 * √A / Real.log (78 / 77)) (by positivity)
    (fun k => le_max_right _ _) (fun k => window_bound_le_sqrt hA0 k)
  refine ⟨∑' k : ℤ, 3 * B k / (1 + (k : ℝ) ^ 2), fun s hs => ?_⟩
  refine sum_weight_le_tsum _ B (fun k => le_max_right _ _) hBs s fun k t hts hwin => ?_
  refine (LFunction_rect_sum_order_le χ hχ k t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 2
  rw [hA]
  ring

/-- **`∑ m(ρ) / (1 + γ²)` converges for `ζ`** (zeros with `1/4 ≤ Re ρ ≤ 1` and `|Im ρ| ≥ 9`). -/
theorem riemannZeta_sum_order_weight_bdd :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|) →
      (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) / (1 + u.im ^ 2)) ≤ C := by
  have hc : ((4 : ℂ) + ((0 : ℝ) : ℂ) * I).re = 4 := by simp
  have hlow := one_le_norm_riemannZeta_mul_Z hc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (riemannZeta ((4 : ℂ) + ((0 : ℝ) : ℂ) * I))]
  set A : ℝ := 11 * Z (3 / 2) with hA
  have hA0 : 0 < A := by positivity
  set B : ℤ → ℝ := fun k =>
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 with hB
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hBs := summable_of_le_sqrt B (D := 2 * √A / Real.log (78 / 77)) (by positivity)
    (fun k => le_max_right _ _) (fun k => window_bound_le_sqrt hA0 k)
  refine ⟨∑' k : ℤ, 3 * B k / (1 + (k : ℝ) ^ 2), fun s hs => ?_⟩
  refine sum_weight_le_tsum _ B (fun k => le_max_right _ _) hBs s fun k t hts hwin => ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp only [Finset.sum_empty]
    exact le_max_right _ _
  have hT : 8 ≤ |(k : ℝ) + 1 / 2| := by
    obtain ⟨-, -, h9⟩ := hs u₀ (hts hu₀)
    obtain ⟨h1, h2⟩ := hwin u₀ hu₀
    rcases le_or_gt 0 u₀.im with h0 | h0
    · rw [abs_of_nonneg h0] at h9
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg h0] at h9
      rw [abs_of_neg (by linarith)]
      linarith
  refine (riemannZeta_rect_sum_order_le hT t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2.1, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 2
  rw [hA]
  ring


/-! ### Global count: `N(T) = O(T log T)` -/

/-- **Summing unit windows.** If every subset of `s` lying in a window `k ≤ Im u ≤ k + 1` has
total multiplicity at most `B`, and every point of `s` has `|Im u| ≤ T`, then the total
multiplicity of `s` is at most `(2T + 2) B`. -/
theorem sum_order_le_of_windows (f : ℂ → ℂ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (s : Finset ℂ)
    (hs : ∀ u ∈ s, |u.im| ≤ T)
    (hrect : ∀ k : ℤ, ∀ t ⊆ s, (∀ u ∈ t, (k : ℝ) ≤ u.im ∧ u.im ≤ k + 1) →
      (∑ u ∈ t, (analyticOrderNatAt f u : ℝ)) ≤ B) :
    (∑ u ∈ s, (analyticOrderNatAt f u : ℝ)) ≤ (2 * T + 2) * B := by
  set K : Finset ℤ := s.image fun u => ⌊u.im⌋ with hK
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℂ => ⌊u.im⌋) (t := K)
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  have hfib : ∀ k ∈ K, (∑ u ∈ s with ⌊u.im⌋ = k, (analyticOrderNatAt f u : ℝ)) ≤ B := by
    intro k _
    refine hrect k _ (Finset.filter_subset _ _) fun u hu => ?_
    have hk := (Finset.mem_filter.mp hu).2
    refine ⟨by rw [← hk]; exact Int.floor_le _, ?_⟩
    have := Int.lt_floor_add_one u.im
    rw [hk] at this
    linarith
  have hKsub : K ⊆ Finset.Icc ⌊-T⌋ ⌊T⌋ := by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    have h := abs_le.mp (hs u hu)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono h.1, Int.floor_mono h.2⟩
  have hcard : (K.card : ℝ) ≤ 2 * T + 2 := by
    have h1 : K.card ≤ (Finset.Icc ⌊-T⌋ ⌊T⌋).card := Finset.card_le_card hKsub
    rw [Int.card_Icc] at h1
    have hnn : 0 ≤ ⌊T⌋ + 1 - ⌊-T⌋ := by
      have := Int.floor_mono (show -T ≤ T by linarith)
      omega
    have h2 : (K.card : ℤ) ≤ ⌊T⌋ + 1 - ⌊-T⌋ := by
      have := Int.toNat_of_nonneg hnn
      omega
    have h3 : ((K.card : ℤ) : ℝ) ≤ ((⌊T⌋ + 1 - ⌊-T⌋ : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Int.floor_le T
    have h5 := Int.lt_floor_add_one (-T)
    linarith
  calc (∑ k ∈ K, ∑ u ∈ s with ⌊u.im⌋ = k, (analyticOrderNatAt f u : ℝ))
      ≤ ∑ _k ∈ K, B := Finset.sum_le_sum hfib
    _ = K.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * T + 2) * B := mul_le_mul_of_nonneg_right hcard hB

/-- **Global zero count for `L(s, χ)`, `χ ≠ 1`, with multiplicity: `N(T) = O(T log T)`.** For
`T ≥ 0`, the zeros of `L(·, χ)` in `1/4 ≤ Re s ≤ 1`, `|Im s| ≤ T`, counted with multiplicity,
number at most `(2T + 2) log (10 N (T + 10) Z(3/2)) / log (78/77)`. -/
theorem LFunction_strip_sum_order_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T : ℝ}
    (hT : 0 ≤ T) (s : Finset ℂ) (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ |u.im| ≤ T) :
    (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ)) ≤
      (2 * T + 2) * (Real.log (10 * N * (T + 10) * Z (3 / 2)) / Real.log (78 / 77)) := by
  have hc : (4 : ℂ).re = 4 := by simp
  have hlow := one_le_norm_LFunction_mul_Z χ hc
  have hL4 : ‖LFunction χ 4‖ ≤ 10 * N * (|(0 : ℝ)| + 8) :=
    norm_LFunction_le_closedBall χ hχ 0 (by simpa using mem_closedBall_self (x := (4 : ℂ)) (by norm_num : (0 : ℝ) ≤ 39 / 10))
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (LFunction χ 4)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ 10 * N * (T + 10) * Z (3 / 2) := by
    simp only [abs_zero, zero_add] at hL4
    have h1 : ‖LFunction χ 4‖ * Z (3 / 2) ≤ 10 * N * 8 * Z (3 / 2) :=
      mul_le_mul_of_nonneg_right hL4 hZ.le
    have h2 : 10 * N * 8 * Z (3 / 2) ≤ 10 * N * (T + 10) * Z (3 / 2) := by
      have : (0 : ℝ) ≤ 10 * N * Z (3 / 2) := by positivity
      nlinarith
    linarith
  refine sum_order_le_of_windows _ (div_nonneg (Real.log_nonneg hA1) hlog0.le) hT s
    (fun u hu => (hs u hu).2.2) fun k t hts hwin => ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp only [Finset.sum_empty]
    exact div_nonneg (Real.log_nonneg hA1) hlog0.le
  refine (LFunction_rect_sum_order_le χ hχ k t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2.1, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine div_le_div_of_nonneg_right ?_ hlog0.le
  have hk : |(k : ℝ) + 1 / 2| + 8 ≤ T + 10 := by
    have h9 := abs_le.mp (hs u₀ (hts hu₀)).2.2
    obtain ⟨h1, h2⟩ := hwin u₀ hu₀
    have : |(k : ℝ) + 1 / 2| ≤ T + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hpos : 0 < 10 * N * (|(k : ℝ) + 1 / 2| + 8) * Z (3 / 2) := by
    have := abs_nonneg ((k : ℝ) + 1 / 2)
    positivity
  refine Real.log_le_log hpos ?_
  have : (0 : ℝ) ≤ 10 * N := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk this) hZ.le


/-- **Global zero count for `ζ`, with multiplicity: `N(T) = O(T log T)`.** For `T ≥ 9`, the zeros
of `ζ` in `1/4 ≤ Re s ≤ 1`, `9 ≤ |Im s| ≤ T`, counted with multiplicity, number at most
`(2T + 2) log (11 (T + 10) Z(3/2)) / log (78/77)`. The window `|Im s| < 9` around the pole is
excluded because the Jensen discs must avoid `s = 1`. -/
theorem riemannZeta_strip_sum_order_le {T : ℝ} (hT : 9 ≤ T) (s : Finset ℂ)
    (hs : ∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im| ∧ |u.im| ≤ T) :
    (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ)) ≤
      (2 * T + 2) * (Real.log (11 * (T + 10) * Z (3 / 2)) / Real.log (78 / 77)) := by
  have hc : ((4 : ℂ) + ((9 : ℝ) : ℂ) * I).re = 4 := by simp
  have hlow := one_le_norm_riemannZeta_mul_Z hc
  have h9 : (8 : ℝ) ≤ |(9 : ℝ)| := by norm_num [abs_of_pos]
  have hz9 := (riemannZeta_closedBall h9
    (mem_closedBall_self (x := (4 : ℂ) + ((9 : ℝ) : ℂ) * I) (by norm_num : (0 : ℝ) ≤ 39 / 10))).2
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (riemannZeta ((4 : ℂ) + ((9 : ℝ) : ℂ) * I))]
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ 11 * (T + 10) * Z (3 / 2) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9)] at hz9
    have h1 : ‖riemannZeta ((4 : ℂ) + ((9 : ℝ) : ℂ) * I)‖ * Z (3 / 2) ≤ 11 * (9 + 8) * Z (3 / 2) :=
      mul_le_mul_of_nonneg_right hz9 hZ.le
    nlinarith
  refine sum_order_le_of_windows _ (div_nonneg (Real.log_nonneg hA1) hlog0.le) (by linarith) s
    (fun u hu => (hs u hu).2.2.2) fun k t hts hwin => ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp only [Finset.sum_empty]
    exact div_nonneg (Real.log_nonneg hA1) hlog0.le
  obtain ⟨-, -, h9u, hTu⟩ := hs u₀ (hts hu₀)
  obtain ⟨h1, h2⟩ := hwin u₀ hu₀
  have hk8 : 8 ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 u₀.im with h0 | h0
    · rw [abs_of_nonneg h0] at h9u
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg h0] at h9u
      rw [abs_of_neg (by linarith)]
      linarith
  refine (riemannZeta_rect_sum_order_le hk8 t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2.1, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine div_le_div_of_nonneg_right ?_ hlog0.le
  have hk : |(k : ℝ) + 1 / 2| + 8 ≤ T + 10 := by
    have hT' := abs_le.mp hTu
    have : |(k : ℝ) + 1 / 2| ≤ T + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hpos : 0 < 11 * (|(k : ℝ) + 1 / 2| + 8) * Z (3 / 2) := by
    have := abs_nonneg ((k : ℝ) + 1 / 2)
    positivity
  refine Real.log_le_log hpos ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hZ.le

end RiemannLab
