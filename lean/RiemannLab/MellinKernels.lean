import Mathlib

/-!
# Mellin / Abel kernels for a partial-summation form of Landau's theorem

Analytic toolkit (Step 5). For `n : ℕ` and `s : ℂ` let

* `w n s = n^{-s} - (n+1)^{-s}` (Abel kernel),
* `g n s = n^{-(s+1)} - w n s / s` (second-order kernel),
* `S b n = Σ_{1 ≤ k ≤ n} b k` (partial sums).

Results:

* `norm_w_le`: `‖w_n(s)‖ ≤ ‖s‖ n^{-Re s - 1}` (`n ≥ 1`, `Re s > 0`; mean value theorem).
* `norm_g_le`: `‖g_n(s)‖ ≤ ‖s + 1‖ n^{-Re s - 2}` (`n ≥ 1`, `Re s > 0`; mean value theorem
  applied twice, via `s g_n(s) = (n+1)^{-s} - n^{-s} + s n^{-s-1}`).
* `differentiableOn_tsum_w`, `differentiableOn_tsum_g`: the weighted series `Σ c_n w_n(s)` and
  `Σ c_n g_n(s)` are holomorphic on `Re s > θ` (resp. `Re s > 0`), by locally uniform
  convergence (`differentiableOn_tsum_of_summable_norm`).
* `LSeries_eq_tsum_S_mul_w` (Abel summation): `L(b, s) = Σ S(n) w_n(s)` for `Re s > 1`, when
  `‖S(n)‖ ≤ K n` and `L(b, ·)` converges absolutely at `s`; `LSeries_eq_tsum_S_mul_w_of_bounded`
  drops the summability hypothesis for bounded `b`. Summability: `summable_S_mul_w`.
* `tsum_S_mul_cpow_eq` (split identity): `Σ S(n) n^{-(s+1)} = L(b, s)/s + Σ S(n) g_n(s)`.

**Note on hypotheses.** `‖S(n)‖ ≤ K n` alone does not make `L(b, s)` absolutely convergent on
`1 < Re s ≤ 2` (e.g. `S(n) = (-1)^n n`), and Mathlib's `LSeries` is a `tsum`, which is `0` for
non-summable series; hence the extra hypothesis `LSeriesSummable b s` in the Abel identity.

**Honesty label.** Classical (Abel summation and elementary kernel bounds); newly formalised here.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab.MellinKernels

/-- Abel kernel `w_n(s) = n^{-s} - (n+1)^{-s}`. -/
def w (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)
/-- Second-order kernel `g_n(s) = n^{-(s+1)} - w_n(s)/s`. -/
def g (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-(s + 1)) - w n s / s
/-- Partial sums `S(n) = Σ_{1 ≤ k ≤ n} b k`. -/
def S (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, b k

/-- Mean value bound `‖(a+h)^{-z} - a^{-z}‖ ≤ ‖z‖ a^{-Re z - 1} h` for `a > 0`, `h ≥ 0`,
`Re z ≥ -1`. -/
lemma norm_cpow_add_sub_le {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {z : ℂ} (hz : -1 ≤ z.re) :
    ‖((a + h : ℝ) : ℂ) ^ (-z) - (a : ℂ) ^ (-z)‖ ≤ ‖z‖ * a ^ (-z.re - 1) * h := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hs0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hder : ∀ t ∈ Icc a (a + h),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-z)) (-z * (t : ℂ) ^ (-z - 1))
        (Icc a (a + h)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hs0).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico a (a + h), ‖-z * (t : ℂ) ^ (-z - 1)‖ ≤ ‖z‖ * a ^ (-z.re - 1) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
      (norm_nonneg _)
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (a + h)
    ⟨by linarith, le_rfl⟩
  calc _ ≤ ‖z‖ * a ^ (-z.re - 1) * (a + h - a) := h'
    _ = _ := by ring

lemma w_eq (n : ℕ) (s : ℂ) :
    w n s = (((n : ℝ) : ℂ)) ^ (-s) - ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) := by
  simp [w]

/-- Mean value bound for the Abel kernel. -/
theorem norm_w_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖w n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [w_eq, norm_sub_rev]
  simpa using norm_cpow_add_sub_le hn0 zero_le_one (z := s) (by linarith)

lemma g_mul_eq (n : ℕ) {s : ℂ} (hs : s ≠ 0) :
    s * g n s = (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((n : ℝ) : ℂ) ^ (-s)
      + s * (((n : ℝ) + 1 - n : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-s - 1) := by
  rw [g, w_eq, mul_sub, mul_div_cancel₀ _ hs]
  have : -(s + 1) = -s - 1 := by ring
  rw [this]
  push_cast
  ring

lemma norm_g_aux {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ‖(((a + 1 : ℝ)) : ℂ) ^ (-s) - (a : ℂ) ^ (-s)
      + s * (((a + 1 - a : ℝ)) : ℂ) * (a : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ * (‖s + 1‖ * a ^ (-s.re - 2)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  set c : ℂ := ((a : ℝ) : ℂ) ^ (-s - 1) with hc_def
  set φ : ℝ → ℂ := fun u => (u : ℂ) ^ (-s) - (a : ℂ) ^ (-s) + s * ((u - a : ℝ) : ℂ) * c
    with hφ_def
  have hs0' : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hder : ∀ u ∈ Icc a (a + 1),
      HasDerivWithinAt φ (-s * (u : ℂ) ^ (-s - 1) + s * c) (Icc a (a + 1)) u := by
    intro u hu
    have h1 := hasDerivAt_ofReal_cpow_const (ha.trans_le hu.1).ne' hs0'
    have h2 := (((hasDerivAt_id u).sub_const a).ofReal_comp.const_mul s).mul_const c
    have h3 := (h1.sub_const ((a : ℂ) ^ (-s))).add h2
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h3 using 1
    · funext y
      simp [hφ_def]
    · simp
  have hbd : ∀ u ∈ Ico a (a + 1), ‖-s * (u : ℂ) ^ (-s - 1) + s * c‖ ≤
      ‖s‖ * (‖s + 1‖ * a ^ (-s.re - 2)) := by
    intro u hu
    have e : -s * (u : ℂ) ^ (-s - 1) + s * c =
        -(s * ((((a + (u - a)) : ℝ) : ℂ) ^ (-(s + 1)) - (a : ℂ) ^ (-(s + 1)))) := by
      rw [hc_def, show -(s + 1) = -s - 1 by ring, show a + (u - a) = u by ring]
      ring
    rw [e, norm_neg, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb := norm_cpow_add_sub_le ha (sub_nonneg.mpr hu.1) (z := s + 1)
      (by simp; linarith)
    have hre : -(s + 1).re - 1 = -s.re - 2 := by simp; ring
    rw [hre] at hb
    refine hb.trans ?_
    have : u - a ≤ 1 := by linarith [hu.2]
    have hp : 0 ≤ ‖s + 1‖ * a ^ (-s.re - 2) := by positivity
    nlinarith
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (a + 1)
    ⟨by linarith, le_rfl⟩
  have hφa : φ a = 0 := by simp [hφ_def]
  rw [hφa, sub_zero, show a + 1 - a = 1 by ring, mul_one] at hmv
  simpa [hφ_def, hc_def] using hmv

/-- Second-order bound for `g`. -/
theorem norm_g_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖g n s‖ ≤ ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have ha : (0 : ℝ) < n := by exact_mod_cast hn
  have h := norm_g_aux ha hs
  rw [← g_mul_eq n hs0, norm_mul] at h
  exact le_of_mul_le_mul_left h hsn

/-! ### Holomorphy of weighted kernel series -/

lemma differentiableAt_w {n : ℕ} (hn : n ≠ 0) (s : ℂ) : DifferentiableAt ℂ (w n) s := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))

lemma differentiableAt_g {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (g n) s := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  exact ((differentiableAt_id.add_const 1).neg.const_cpow (Or.inl h1)).sub
    ((differentiableAt_w hn s).div differentiableAt_id hs)

/-- `Σ c_n w_n(s)` is holomorphic on `Re s > θ` when `Σ ‖c_n‖ n^{-σ-1}` converges for all
`σ > θ ≥ 0`. -/
theorem differentiableOn_tsum_w {c : ℕ → ℂ} (hc0 : c 0 = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsum : ∀ σ : ℝ, θ < σ → Summable fun n : ℕ => ‖c n‖ * (n : ℝ) ^ (-σ - 1)) :
    DifferentiableOn ℂ (fun s => ∑' n, c n * w n s) {s | θ < s.re} := by
  intro s₀ hs₀
  have hs₀' : θ < s₀.re := hs₀
  set a : ℝ := (θ + s₀.re) / 2 with ha_def
  set R : ℝ := ‖s₀‖ + 1 with hR_def
  have hθa : θ < a := by linarith
  have ha : 0 < a := by linarith
  set U : Set ℂ := {s | a < s.re} ∩ {s | ‖s‖ < R} with hU_def
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s₀ ∈ U := ⟨show a < s₀.re by linarith, show ‖s₀‖ < R by linarith⟩
  have hd : DifferentiableOn ℂ (fun s => ∑' n, c n * w n s) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n => R * (‖c n‖ * (n : ℝ) ^ (-a - 1))) ((hsum a hθa).mul_left R)
      (fun n => ?_) hU (fun n s hs => ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · have : (fun s => c 0 * w 0 s) = fun _ => 0 := by
          funext s
          simp [hc0]
        rw [this]
        exact differentiableOn_const 0
      · exact fun s _ => ((differentiableAt_w hn s).const_mul _).differentiableWithinAt
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [hc0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hsre : a < s.re := hs.1
        have hsR : ‖s‖ < R := hs.2
        rw [norm_mul]
        have h1 := norm_w_le hn1 (ha.trans hsre)
        have h2 : (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-a - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        have h3 : 0 ≤ (n : ℝ) ^ (-s.re - 1) := by positivity
        calc ‖c n‖ * ‖w n s‖ ≤ ‖c n‖ * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) := by gcongr
          _ ≤ ‖c n‖ * (R * (n : ℝ) ^ (-a - 1)) := by
            gcongr
          _ = _ := by ring
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- `Σ c_n g_n(s)` is holomorphic on `Re s > 0` when `‖c_n‖ ≤ K n`. -/
theorem differentiableOn_tsum_g {c : ℕ → ℂ} (hc0 : c 0 = 0) {K : ℝ}
    (hK : ∀ n, ‖c n‖ ≤ K * n) :
    DifferentiableOn ℂ (fun s => ∑' n, c n * g n s) {s | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set a : ℝ := s₀.re / 2 with ha_def
  set R : ℝ := ‖s₀‖ + 1 with hR_def
  have ha : 0 < a := by positivity
  set U : Set ℂ := {s | a < s.re} ∩ {s | ‖s‖ < R} with hU_def
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s₀ ∈ U := ⟨show a < s₀.re by linarith, show ‖s₀‖ < R by linarith⟩
  have hsum : Summable fun n : ℕ => |K| * (R + 1) * (n : ℝ) ^ (-a - 1) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hd : DifferentiableOn ℂ (fun s => ∑' n, c n * g n s) U := by
    refine differentiableOn_tsum_of_summable_norm hsum (fun n => ?_) hU (fun n s hs => ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · have : (fun s => c 0 * g 0 s) = fun _ => 0 := by
          funext s
          simp [hc0]
        rw [this]
        exact differentiableOn_const 0
      · intro s hs
        have hs0 : s ≠ 0 := by
          rintro rfl
          have : a < (0 : ℂ).re := hs.1
          simp at this
          linarith
        exact ((differentiableAt_g hn hs0).const_mul _).differentiableWithinAt
    · rcases eq_or_ne n 0 with rfl | hn
      · simp only [hc0, zero_mul, norm_zero]
        have : 0 ≤ R := by positivity
        positivity
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hsre : a < s.re := hs.1
        have hsR : ‖s‖ < R := hs.2
        rw [norm_mul]
        have h1 := norm_g_le hn1 (ha.trans hsre)
        have h2 : (n : ℝ) ^ (-s.re - 2) ≤ (n : ℝ) ^ (-a - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        have h3 : 0 ≤ (n : ℝ) ^ (-s.re - 2) := by positivity
        have h4 : ‖s + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by simp; linarith)
        have h5 : ‖c n‖ ≤ |K| * n :=
          (hK n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) hnpos.le)
        have h6 : (n : ℝ) ^ (-a - 1) = (n : ℝ) ^ (-a - 2) * n := by
          rw [← Real.rpow_add_one hnpos.ne']
          ring_nf
        calc ‖c n‖ * ‖g n s‖ ≤ (|K| * n) * (‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by
              gcongr
          _ ≤ (|K| * n) * ((R + 1) * (n : ℝ) ^ (-a - 2)) := by
            gcongr
          _ = _ := by rw [h6]; ring
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-! ### Abel summation -/

@[simp] lemma S_zero (b : ℕ → ℂ) : S b 0 = 0 := by simp [S]

lemma S_succ (b : ℕ → ℂ) (N : ℕ) : S b (N + 1) = S b N + b (N + 1) := by
  simp only [S]
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- Finite Abel summation:
`Σ_{n ≤ N} b_n n^{-s} = S(N) (N+1)^{-s} + Σ_{n ≤ N} S(n) w_n(s)`. -/
lemma sum_range_term_eq (b : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), LSeries.term b s n =
      S b N * ((N + 1 : ℕ) : ℂ) ^ (-s) + ∑ n ∈ Finset.range (N + 1), S b n * w n s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun n => LSeries.term b s n) (N + 1), ih,
      Finset.sum_range_succ (fun n => S b n * w n s) (N + 1), S_succ,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero N)]
    have hw : w (N + 1) s = ((N + 1 : ℕ) : ℂ) ^ (-s) - ((N + 1 + 1 : ℕ) : ℂ) ^ (-s) := rfl
    rw [hw, div_eq_mul_inv, ← cpow_neg]
    ring

lemma norm_S_le_abs {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n) (n : ℕ) :
    ‖S b n‖ ≤ |K| * n :=
  (hK n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg n))

/-- `Σ S(n) w_n(s)` converges absolutely for `Re s > 1` when `‖S(n)‖ ≤ K n`. -/
theorem summable_S_mul_w {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n)
    {s : ℂ} (hs : 1 < s.re) : Summable fun n => S b n * w n s := by
  refine ((Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).mul_left
    (|K| * ‖s‖)).of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [S_zero, zero_mul, norm_zero]
    positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul]
    have h6 : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (-s.re - 1) * n := by
      rw [← Real.rpow_add_one hnpos.ne']
      ring_nf
    calc ‖S b n‖ * ‖w n s‖ ≤ (|K| * n) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul (norm_S_le_abs hK n) (norm_w_le hn1 (by linarith)) (norm_nonneg _)
            (by positivity)
      _ = _ := by rw [h6]; ring

/-- `S(N) (N+1)^{-s} → 0` for `Re s > 1` when `‖S(n)‖ ≤ K n`. -/
lemma tendsto_S_mul_cpow {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => S b N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => |K| * ((N + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul |K|
    simpa using this
  refine squeeze_zero_norm (fun N => ?_) hlim
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos N), neg_re,
    show -(s.re - 1) = -s.re + 1 by ring, Real.rpow_add_one hpos.ne']
  have h1 := norm_S_le_abs hK N
  have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
  calc ‖S b N‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (|K| * ((N + 1 : ℕ) : ℝ)) *
        ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))) h3
    _ = _ := by ring

/-- Abel summation: `L(b, s) = Σ_n S(n) w_n(s)` for `Re s > 1`, when `‖S(n)‖ ≤ K n` and the
`L`-series converges absolutely at `s`. -/
theorem LSeries_eq_tsum_S_mul_w {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n)
    {s : ℂ} (hs : 1 < s.re) (hb : LSeriesSummable b s) :
    LSeries b s = ∑' n, S b n * w n s := by
  have hT : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), LSeries.term b s n) atTop
      (𝓝 (LSeries b s)) :=
    hb.LSeriesHasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hW : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), S b n * w n s) atTop
      (𝓝 (∑' n, S b n * w n s)) :=
    (summable_S_mul_w hK hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), LSeries.term b s n) atTop
      (𝓝 (0 + ∑' n, S b n * w n s)) :=
    ((tendsto_S_mul_cpow hK hs).add hW).congr fun N => (sum_range_term_eq b s N).symm
  rw [zero_add] at h2
  exact tendsto_nhds_unique hT h2

/-- `‖S(n)‖ ≤ B n` when `‖b_k‖ ≤ B` for all `k`. -/
lemma norm_S_le_of_bounded {b : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖b n‖ ≤ B) (n : ℕ) :
    ‖S b n‖ ≤ B * n := by
  calc ‖S b n‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖b k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, B := Finset.sum_le_sum fun k _ => hB k
    _ = B * n := by simp [mul_comm]

/-- Abel summation for bounded coefficients (no separate summability hypothesis). -/
theorem LSeries_eq_tsum_S_mul_w_of_bounded {b : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖b n‖ ≤ B)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries b s = ∑' n, S b n * w n s :=
  LSeries_eq_tsum_S_mul_w (norm_S_le_of_bounded hB) hs
    (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hB n) hs)

/-! ### Split identity -/

lemma summable_S_mul_cpow {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n)
    {s : ℂ} (hs : 1 < s.re) : Summable fun n => S b n * (n : ℂ) ^ (-(s + 1)) := by
  refine ((Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).mul_left
    |K|).of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [S_zero, zero_mul, norm_zero]
    positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, norm_natCast_cpow_of_pos hn1]
    have h6 : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (-(s + 1)).re * n := by
      rw [← Real.rpow_add_one hnpos.ne']
      congr 1
      simp
    calc ‖S b n‖ * (n : ℝ) ^ (-(s + 1)).re ≤ (|K| * n) * (n : ℝ) ^ (-(s + 1)).re :=
          mul_le_mul_of_nonneg_right (norm_S_le_abs hK n) (by positivity)
      _ = _ := by rw [h6]; ring

/-- `Σ S(n) g_n(s)` converges for `Re s > 1` when `‖S(n)‖ ≤ K n`. -/
theorem summable_S_mul_g {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n)
    {s : ℂ} (hs : 1 < s.re) : Summable fun n => S b n * g n s :=
  ((summable_S_mul_cpow hK hs).sub ((summable_S_mul_w hK hs).div_const s)).congr fun n => by
    simp only [g]
    ring

/-- Split identity: `Σ S(n) n^{-(s+1)} = L(b, s)/s + Σ S(n) g_n(s)` for `Re s > 1`. -/
theorem tsum_S_mul_cpow_eq {b : ℕ → ℂ} {K : ℝ} (hK : ∀ n, ‖S b n‖ ≤ K * n) {s : ℂ}
    (hs : 1 < s.re) (hb : LSeriesSummable b s) :
    ∑' n, S b n * (n : ℂ) ^ (-(s + 1)) = LSeries b s / s + ∑' n, S b n * g n s := by
  calc ∑' n, S b n * (n : ℂ) ^ (-(s + 1)) = ∑' n, (S b n * w n s / s + S b n * g n s) :=
        tsum_congr fun n => by simp only [g]; ring
    _ = (∑' n, S b n * w n s / s) + ∑' n, S b n * g n s :=
        ((summable_S_mul_w hK hs).div_const s).tsum_add (summable_S_mul_g hK hs)
    _ = _ := by rw [tsum_div_const, ← LSeries_eq_tsum_S_mul_w hK hs hb]

end RiemannLab.MellinKernels
