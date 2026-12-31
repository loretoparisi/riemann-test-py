import Mathlib

/-!
# `ζ(σ) < 0` for real `0 < σ < 1`

We prove, unconditionally, that the Riemann zeta value `ζ(σ)` is a negative real number for every
real `σ ∈ (0, 1)` (`riemannZeta_real_neg`), hence nonzero (`riemannZeta_real_ne_zero`).

**Route (Dirichlet eta function).** `η(s) = Σ_{k ≥ 0} ((2k+1)^{-s} - (2k+2)^{-s})` converges
locally uniformly on `Re s > 0` (mean value bound `|a^{-s} - (a + 1)^{-s}| ≤ |s| · a^{-Re s - 1}`),
so it is holomorphic there. On `Re s > 1`, splitting `ζ(s) = Σ (n+1)^{-s}` into odd and even
terms gives `η(s) = (1 - 2 · 2^{-s}) ζ(s)`. By the identity theorem on the convex open quadrant
`{Re s > 0, Im s > 0}` (which avoids the pole at `s = 1`) the identity holds there, and it
extends to real `σ ∈ (0, 1)` by continuity (approach `σ` along `σ + i t`, `t → 0⁺`). For real
`σ > 0` every term of `η(σ)` is real and strictly positive, while `1 - 2^{1-σ} < 0` for `σ < 1`.

**Honesty label.** This is a classical result (`ζ` has no zeros on the real segment `(0, 1)`);
it is newly formalised here. It says nothing about non-real zeros: this file does **not** prove
the Riemann Hypothesis.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

namespace ZetaRealNeg

/-- The `k`-th term `(2k+1)^{-s} - (2k+2)^{-s}` of the Dirichlet eta series. -/
def term (n : ℕ) (s : ℂ) : ℂ :=
  (((2 * (n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s) - (((2 * (n : ℝ) + 2 : ℝ)) : ℂ) ^ (-s)

/-- The Dirichlet eta function `η(s) = Σ_k ((2k+1)^{-s} - (2k+2)^{-s})`. -/
def eta (s : ℂ) : ℂ := ∑' n, term n s

/-- Mean value bound: `‖a^{-s} - (a + 1)^{-s}‖ ≤ ‖s‖ · a^{-Re s - 1}` for `a > 0`, `Re s > 0`. -/
lemma norm_cpow_sub_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs
    simp at hs
  have hder : ∀ t ∈ Icc a (a + 1),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1))
        (Icc a (a + 1)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hs0).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico a (a + 1), ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
      (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (a + 1)
    ⟨by linarith, le_rfl⟩
  rw [norm_sub_rev]
  calc _ ≤ ‖s‖ * a ^ (-s.re - 1) * (a + 1 - a) := h
    _ = _ := by ring

lemma norm_term_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖term n s‖ ≤ ‖s‖ * (2 * (n : ℝ) + 1) ^ (-s.re - 1) := by
  have e : (2 * (n : ℝ) + 2) = (2 * (n : ℝ) + 1) + 1 := by ring
  rw [term, e]
  exact norm_cpow_sub_le (by positivity) hs

lemma summable_rpow {q : ℝ} (hq : 0 < q) :
    Summable fun n : ℕ => (2 * (n : ℝ) + 1) ^ (-q - 1) := by
  have hs : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q - 1) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 (q + 1)).2 (by linarith)).congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos, one_div, show -q - 1 = -(q + 1) by ring, Real.rpow_neg hpos.le]
  refine hs.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) fun n => ?_
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    (by linarith)

lemma differentiableAt_term (n : ℕ) (w : ℂ) : DifferentiableAt ℂ (term n) w := by
  have h1 : (((2 * (n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h3 : (((2 * (n : ℝ) + 2 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h3))

lemma differentiableAt_eta {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ eta s := by
  set c : ℝ := s.re / 2 with hc_def
  set R : ℝ := ‖s‖ + 1 with hR_def
  have hc : 0 < c := by positivity
  have hR : 0 < R := by positivity
  set U : Set ℂ := {w | c < w.re} ∩ {w | ‖w‖ < R} with hU_def
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨show c < s.re by linarith, show ‖s‖ < R by linarith⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' n, term n w) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => R * ((2 * (n : ℝ) + 1) ^ (-c - 1) + (2 * (n : ℝ) + 1) ^ (-R - 1)))
      (((summable_rpow hc).add (summable_rpow hR)).mul_left _)
      (fun n w _ => (differentiableAt_term n w).differentiableWithinAt) hU ?_
    intro n w hw
    have hwc : c < w.re := hw.1
    have hwR : ‖w‖ < R := hw.2
    have hw0 : 0 < w.re := hc.trans hwc
    have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hexp : (2 * (n : ℝ) + 1) ^ (-w.re - 1) ≤
        (2 * (n : ℝ) + 1) ^ (-c - 1) + (2 * (n : ℝ) + 1) ^ (-R - 1) := by
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
      have := Real.rpow_le_rpow_of_exponent_le h1 (show -w.re - 1 ≤ -c - 1 by linarith)
      have := Real.rpow_nonneg hpos.le (-R - 1)
      linarith
    calc ‖term n w‖ ≤ ‖w‖ * (2 * (n : ℝ) + 1) ^ (-w.re - 1) := norm_term_le n hw0
      _ ≤ R * ((2 * (n : ℝ) + 1) ^ (-c - 1) + (2 * (n : ℝ) + 1) ^ (-R - 1)) :=
        mul_le_mul hwR.le hexp (Real.rpow_nonneg hpos.le _) hR.le
  exact hd.differentiableAt (hU.mem_nhds hsU)

/-- `η(s) = (1 - 2 · 2^{-s}) ζ(s)` on `Re s > 1`. -/
lemma eta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun k => (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-s) with hf_def
  have hfeq : ∀ k : ℕ, f k = 1 / ((k : ℂ) + 1) ^ s := by
    intro k
    simp only [f, cpow_neg, one_div]
    push_cast
    rfl
  have hfsum : HasSum f (riemannZeta s) := by
    have hsum : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp_rw [funext hfeq]
    exact hsum.hasSum
  have hodd : HasSum (fun k => f (2 * k + 1)) ((2 : ℂ) ^ (-s) * riemannZeta s) := by
    refine (hfsum.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun k => ?_
    simp only [f]
    have e : (((2 * k + 1 : ℕ) : ℝ) + 1 : ℝ) = (2 : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
    rw [e, ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    norm_num
  have heven_s : Summable fun k => f (2 * k) :=
    hfsum.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have htot := heven_s.hasSum.even_add_odd hodd
  have hA : ∑' k, f (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    linear_combination htot.unique hfsum
  have hterm : ∀ n, term n s = f (2 * n) - f (2 * n + 1) := by
    intro n
    simp only [term, f]
    push_cast
    ring_nf
  rw [eta, tsum_congr hterm, (heven_s.hasSum.sub hodd).tsum_eq, hA]
  ring

/-- The open quadrant `{Re s > 0, Im s > 0}`. -/
def Q : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}

lemma eta_eq_on_Q {s : ℂ} (hs : s ∈ Q) :
    eta s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have hQo : IsOpen Q :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hne : ∀ w ∈ Q, w ≠ 1 := by
    intro w hw h
    have : (0 : ℝ) < w.im := hw.2
    rw [h, one_im] at this
    exact lt_irrefl 0 this
  have h1 : AnalyticOnNhd ℂ eta Q :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_eta hw.1).differentiableWithinAt)
      hQo
  have h2 : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) Q := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hQo
    exact (((differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))).const_mul 2).const_sub
      1 |>.mul (differentiableAt_riemannZeta (hne w hw))).differentiableWithinAt
  have hz : (2 + I : ℂ) ∈ Q := by simp [Q]
  have hev : eta =ᶠ[𝓝 (2 + I : ℂ)] fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 + I : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by simp)] with w hw
    exact eta_eq_of_one_lt_re hw
  have hconv : Convex ℝ Q := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hconv.isPreconnected hz hev hs

/-- `η(σ) = (1 - 2 · 2^{-σ}) ζ(σ)` for real `σ ∈ (0, 1)` (continuity from the quadrant). -/
lemma eta_eq_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    eta σ = (1 - 2 * (2 : ℂ) ^ (-(σ : ℂ))) * riemannZeta σ := by
  set φ : ℝ → ℂ := fun t => (σ : ℂ) + t * I with hφ
  have hφt : Tendsto φ (𝓝[>] 0) (𝓝 (σ : ℂ)) := by
    have hc : Continuous φ := continuous_const.add (continuous_ofReal.mul continuous_const)
    have := hc.tendsto 0
    simp only [φ, ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hσ1 : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hcL : ContinuousAt eta σ := (differentiableAt_eta (by simpa using h0)).continuousAt
  have hcR : ContinuousAt (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) σ :=
    ((((differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))).const_mul 2).const_sub
      1).mul (differentiableAt_riemannZeta hσ1)).continuousAt
  have hev : (eta ∘ φ) =ᶠ[𝓝[>] 0]
      ((fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) ∘ φ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact eta_eq_on_Q ⟨by simpa [φ] using h0, by simpa [φ] using ht⟩
  exact tendsto_nhds_unique ((hcL.tendsto.comp hφt).congr' hev) (hcR.tendsto.comp hφt)

lemma eta_ofReal_pos {σ : ℝ} (hσ : 0 < σ) : ∃ r : ℝ, 0 < r ∧ eta σ = r := by
  set g : ℕ → ℝ := fun n => (2 * (n : ℝ) + 1) ^ (-σ) - (2 * (n : ℝ) + 2) ^ (-σ) with hg_def
  have hg : ∀ n, term n σ = (g n : ℂ) := by
    intro n
    have h1 : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
    simp only [term, g]
    rw [ofReal_sub, ofReal_cpow h1, ofReal_cpow h3, ofReal_neg]
  have gpos : ∀ n, 0 < g n := fun n =>
    sub_pos.2 (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith))
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hsumC : Summable fun n => term n σ :=
    ((summable_rpow hσ').mul_left ‖(σ : ℂ)‖).of_norm_bounded fun n => norm_term_le n hσ'
  have hsum : Summable g := by
    simp_rw [hg] at hsumC
    exact Complex.summable_ofReal.1 hsumC
  refine ⟨∑' n, g n, hsum.tsum_pos (fun n => (gpos n).le) 0 (gpos 0), ?_⟩
  rw [Complex.ofReal_tsum, eta]
  exact tsum_congr hg

end ZetaRealNeg

open ZetaRealNeg

/-- For real `0 < σ < 1`, `ζ(σ)` is a negative real number. -/
theorem riemannZeta_real_neg {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ∃ r : ℝ, r < 0 ∧ riemannZeta (σ : ℂ) = r := by
  obtain ⟨e, he, hE⟩ := eta_ofReal_pos h0
  set c : ℝ := 1 - 2 * (2 : ℝ) ^ (-σ) with hc_def
  have hc : c < 0 := by
    have : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this
    simp only [c]
    linarith
  have hcC : (1 - 2 * (2 : ℂ) ^ (-(σ : ℂ))) = (c : ℂ) := by
    simp only [c]
    rw [ofReal_sub, ofReal_mul, ofReal_cpow (by norm_num), ofReal_neg]
    norm_num
  have key := eta_eq_real h0 h1
  rw [hE, hcC] at key
  refine ⟨e / c, div_neg_of_pos_of_neg he hc, ?_⟩
  rw [ofReal_div, key, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hc.ne)]

/-- For real `0 < σ < 1`, `ζ(σ) ≠ 0`. -/
theorem riemannZeta_real_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  obtain ⟨r, hr, h⟩ := riemannZeta_real_neg h0 h1
  rw [h]
  exact ofReal_ne_zero.mpr hr.ne

end RiemannLab
