import RiemannLab.LandauZeroFree
import RiemannLab.EM.Chi4

/-!
# `L(σ, χ₋₄) > 0` for real `σ > 0`

For the non-principal character `χ₋₄` mod 4 we prove, unconditionally, that `L(σ, χ₋₄)` is a
positive real number for every real `σ > 0` (`LFunction_chi4_real_pos`), hence nonzero
(`LFunction_chi4_real_ne_zero`).

**Route.** `F(s) = Σ_{k ≥ 0} ((k + 1/4)^{-s} - (k + 3/4)^{-s})` converges locally uniformly on
`Re s > 0` (mean value bound `|a^{-s} - (a + 1/2)^{-s}| ≤ |s|/2 · a^{-Re s - 1}`), so it is
holomorphic there; on `Re s > 1` it equals `ζ(s, 1/4) - ζ(s, 3/4)`, so `L(s, χ₋₄) = 4^{-s} F(s)`
there (`LFunction_chi4_eq`), and by the identity theorem on all of `Re s > 0`
(`LFunction_chi4_eq_four_cpow_mul`). For real `σ > 0` every term of `F(σ)` is real and strictly
positive.

**Honesty label.** This is classical (`L(s, χ₋₄)` has no real zeros in `s > 0`: it is the
alternating series `1 - 3^{-s} + 5^{-s} - …` with decreasing terms); it is newly formalised
here. It discharges the real-axis hypothesis `hreal` of the Landau criterion
(`LandauZeroFree.lean`) for `χ₋₄` and every `β ≥ 0` (`zeroFreeRe_chi4_of_nonneg_LSeries`,
`LFunction_chi4_zero_imp_of_nonneg_LSeries`, `counterterm_pick_psd_chi4_of_nonneg_LSeries`).
The remaining hypothesis (a zero-free `G` on the whole half-plane `Re s > β`) is untouched:
this file does **not** prove GRH for `χ₋₄`, nor `PickHypF`.
-/

open Complex Set Filter Topology DirichletCharacter HurwitzZeta
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one LFunction_chi4_eq)

namespace Chi4RealPos

/-- The `k`-th term `(k + 1/4)^{-s} - (k + 3/4)^{-s}`. -/
def term (n : ℕ) (s : ℂ) : ℂ :=
  ((((n : ℝ) + 1 / 4 : ℝ)) : ℂ) ^ (-s) - ((((n : ℝ) + 3 / 4 : ℝ)) : ℂ) ^ (-s)

/-- `F(s) = Σ_k ((k + 1/4)^{-s} - (k + 3/4)^{-s})`. -/
def F (s : ℂ) : ℂ := ∑' n, term n s

/-- Mean value bound: `‖a^{-s} - (a + 1/2)^{-s}‖ ≤ ‖s‖/2 · a^{-Re s - 1}` for `a > 0`,
`Re s > 0`. -/
lemma norm_cpow_sub_le {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - ((a + 1 / 2 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ / 2 * a ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs
    simp at hs
  have hder : ∀ t ∈ Icc a (a + 1 / 2),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1))
        (Icc a (a + 1 / 2)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hs0).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico a (a + 1 / 2), ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
      (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd (a + 1 / 2)
    ⟨by linarith, le_rfl⟩
  rw [norm_sub_rev]
  calc _ ≤ ‖s‖ * a ^ (-s.re - 1) * (a + 1 / 2 - a) := h
    _ = _ := by ring

lemma norm_term_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖term n s‖ ≤ ‖s‖ / 2 * ((n : ℝ) + 1 / 4) ^ (-s.re - 1) := by
  have e : ((n : ℝ) + 3 / 4) = ((n : ℝ) + 1 / 4) + 1 / 2 := by ring
  rw [term, e]
  exact norm_cpow_sub_le (by positivity) hs

lemma summable_rpow {q : ℝ} (hq : 0 < q) :
    Summable fun n : ℕ => ((n : ℝ) + 1 / 4) ^ (-q - 1) := by
  refine ((Real.summable_one_div_nat_add_rpow (1 / 4) (q + 1)).2 (by linarith)).congr
    fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [abs_of_pos hpos, one_div, show -q - 1 = -(q + 1) by ring, Real.rpow_neg hpos.le]

lemma differentiableAt_term (n : ℕ) (w : ℂ) : DifferentiableAt ℂ (term n) w := by
  have h1 : ((((n : ℝ) + 1 / 4 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h3 : ((((n : ℝ) + 3 / 4 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h3))

lemma differentiableAt_F {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ F s := by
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
      (u := fun n : ℕ => R / 2 * (((n : ℝ) + 1 / 4) ^ (-c - 1) + ((n : ℝ) + 1 / 4) ^ (-R - 1)))
      (((summable_rpow hc).add (summable_rpow hR)).mul_left _)
      (fun n w _ => (differentiableAt_term n w).differentiableWithinAt) hU ?_
    intro n w hw
    have hwc : c < w.re := hw.1
    have hwR : ‖w‖ < R := hw.2
    have hw0 : 0 < w.re := hc.trans hwc
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
    have hexp : ((n : ℝ) + 1 / 4) ^ (-w.re - 1) ≤
        ((n : ℝ) + 1 / 4) ^ (-c - 1) + ((n : ℝ) + 1 / 4) ^ (-R - 1) := by
      rcases le_or_gt 1 ((n : ℝ) + 1 / 4) with h1 | h1
      · have := Real.rpow_le_rpow_of_exponent_le h1 (show -w.re - 1 ≤ -c - 1 by linarith)
        have := Real.rpow_nonneg hpos.le (-R - 1)
        linarith
      · have hre : w.re ≤ R := (le_abs_self _).trans ((abs_re_le_norm w).trans hwR.le)
        have := Real.rpow_le_rpow_of_exponent_ge hpos h1.le
          (show -R - 1 ≤ -w.re - 1 by linarith)
        have := Real.rpow_nonneg hpos.le (-c - 1)
        linarith
    calc ‖term n w‖ ≤ ‖w‖ / 2 * ((n : ℝ) + 1 / 4) ^ (-w.re - 1) := norm_term_le n hw0
      _ ≤ R / 2 * (((n : ℝ) + 1 / 4) ^ (-c - 1) + ((n : ℝ) + 1 / 4) ^ (-R - 1)) :=
        mul_le_mul (by linarith) hexp (Real.rpow_nonneg hpos.le _) (by linarith)
  exact hd.differentiableAt (hU.mem_nhds hsU)

lemma LFunction_chi4_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    LFunction chi4 s = (4 : ℂ) ^ (-s) * F s := by
  rw [LFunction_chi4_eq]
  congr 1
  have h1 := hasSum_hurwitzZeta_of_one_lt_re (a := 1 / 4) ⟨by norm_num, by norm_num⟩ hs
  have h3 := hasSum_hurwitzZeta_of_one_lt_re (a := 3 / 4) ⟨by norm_num, by norm_num⟩ hs
  rw [← (h1.sub h3).tsum_eq, F]
  refine tsum_congr fun n => ?_
  simp only [term, cpow_neg, one_div]
  push_cast
  rfl

/-- `L(s, χ₋₄) = 4^{-s} F(s)` on `Re s > 0` (identity theorem). -/
theorem LFunction_chi4_eq_four_cpow_mul {s : ℂ} (hs : 0 < s.re) :
    LFunction chi4 s = (4 : ℂ) ^ (-s) * F s := by
  have hVo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : AnalyticOnNhd ℂ (LFunction chi4) {s : ℂ | 0 < s.re} :=
    (differentiable_LFunction chi4_ne_one).differentiableOn.analyticOnNhd hVo
  have h2 : AnalyticOnNhd ℂ (fun s => (4 : ℂ) ^ (-s) * F s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hVo
    exact ((differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))).mul
      (differentiableAt_F hw)).differentiableWithinAt
  have hz : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
  have hev : LFunction chi4 =ᶠ[𝓝 (2 : ℂ)] fun s => (4 : ℂ) ^ (-s) * F s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by norm_num)] with w hw
    exact LFunction_chi4_eq_of_one_lt_re hw
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_halfSpace_re_gt 0).isPreconnected
    hz hev hs

lemma F_ofReal_pos {σ : ℝ} (hσ : 0 < σ) : ∃ r : ℝ, 0 < r ∧ F σ = r := by
  set g : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 4) ^ (-σ) - ((n : ℝ) + 3 / 4) ^ (-σ) with hg_def
  have hg : ∀ n, term n σ = (g n : ℂ) := by
    intro n
    have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 / 4 := by positivity
    have h3 : (0 : ℝ) ≤ (n : ℝ) + 3 / 4 := by positivity
    simp only [term, g]
    rw [ofReal_sub, ofReal_cpow h1, ofReal_cpow h3, ofReal_neg]
  have gpos : ∀ n, 0 < g n := fun n =>
    sub_pos.2 (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith))
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hsumC : Summable fun n => term n σ :=
    ((summable_rpow hσ').mul_left (‖(σ : ℂ)‖ / 2)).of_norm_bounded
      fun n => norm_term_le n hσ'
  have hsum : Summable g := by
    simp_rw [hg] at hsumC
    exact Complex.summable_ofReal.1 hsumC
  refine ⟨∑' n, g n, hsum.tsum_pos (fun n => (gpos n).le) 0 (gpos 0), ?_⟩
  rw [Complex.ofReal_tsum, F]
  exact tsum_congr hg

end Chi4RealPos

open Chi4RealPos

/-- `L(σ, χ₋₄)` is a positive real number for every real `σ > 0`. -/
theorem LFunction_chi4_eq_pos_real {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ LFunction chi4 σ = r := by
  obtain ⟨r, hr, hF⟩ := F_ofReal_pos hσ
  refine ⟨(4 : ℝ) ^ (-σ) * r, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hr, ?_⟩
  rw [LFunction_chi4_eq_four_cpow_mul (by simpa using hσ), hF, ofReal_mul,
    ofReal_cpow (by norm_num), ofReal_neg]
  norm_num

/-- `Re L(σ, χ₋₄) > 0` and `Im L(σ, χ₋₄) = 0` for every real `σ > 0`. -/
theorem LFunction_chi4_real_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (LFunction chi4 σ).re ∧ (LFunction chi4 σ).im = 0 := by
  obtain ⟨r, hr, h⟩ := LFunction_chi4_eq_pos_real hσ
  rw [h]
  exact ⟨by simpa using hr, ofReal_im r⟩

/-- `L(σ, χ₋₄) ≠ 0` for every real `σ > 0`. -/
theorem LFunction_chi4_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : LFunction chi4 σ ≠ 0 := by
  intro h
  have := (LFunction_chi4_real_pos hσ).1
  rw [h, zero_re] at this
  exact lt_irrefl 0 this

lemma chi4_hreal {β : ℝ} (hβ : 0 ≤ β) : ∀ x : ℝ, β < x → x < 1 → LFunction chi4 x ≠ 0 :=
  fun _ hx _ => LFunction_chi4_real_ne_zero (hβ.trans_lt hx)

/-- `LFunction_zero_imp_of_nonneg_LSeries` for `χ₋₄`, `β ≥ 0`, without the real-axis
hypothesis. -/
theorem LFunction_chi4_zero_imp_of_nonneg_LSeries {β x₀ : ℝ} (hβ : 0 ≤ β)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction chi4 s * _root_.LSeries c s = G s) :
    LSeries.abscissaOfAbsConv c ≤ β ∧ ∀ w : ℂ, β < w.re → LFunction chi4 w = 0 → G w = 0 :=
  LFunction_zero_imp_of_nonneg_LSeries chi4 chi4_ne_one hc hx₀ hG hrel (chi4_hreal hβ)

/-- `zeroFreeRe_of_nonneg_LSeries` for `χ₋₄`, `β ≥ 0`, without the real-axis hypothesis. -/
theorem zeroFreeRe_chi4_of_nonneg_LSeries {β x₀ : ℝ} (hβ : 0 ≤ β)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction chi4 s * _root_.LSeries c s = G s)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0) :
    ZeroFreeRe chi4 β :=
  zeroFreeRe_of_nonneg_LSeries chi4 chi4_ne_one hc hx₀ hG hrel (chi4_hreal hβ) hGne

/-- `counterterm_pick_psd_of_nonneg_LSeries` for `χ₋₄`, without the real-axis hypothesis. -/
theorem counterterm_pick_psd_chi4_of_nonneg_LSeries
    {β x₀ : ℝ} (hβ : β ∈ Ico (1 / 2 : ℝ) 1)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction chi4 s * _root_.LSeries c s = G s)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + β) / 2) 1 ∩ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) :=
  counterterm_pick_psd_of_nonneg_LSeries chi4 chi4_ne_one hβ hc hx₀ hG hrel
    (chi4_hreal (by linarith [hβ.1])) hGne a ξ ha

end RiemannLab
