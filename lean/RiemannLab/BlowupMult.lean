import RiemannLab.ContourShiftMult
import RiemannLab.BlowupLimit

/-!
# The blow-up with zeros of any multiplicity

If every zero has multiplicity `≤ K`, the zero expansion (`zeroExpansionMult_of_GRH`) writes `M_χ` on
`x > 1` as `Σ_ρ x^{-(1-ρ)/2} P_ρ(log x)` plus a square integrable remainder, with `deg P_ρ < K`. The
weighted norm then blows up like `(α - 3/4)^{-(2K-1)}`:

  `(α - 3/4)^{2K-1} ‖M_χ‖²_α → ((2K-2)!/2^{2K-1}) Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²`.

The engine is a mean-value lemma for `P(x) = Σ_a c_a (log x)^{n_a} x^{s_a}` with `Re s_a = -1/4`,
`n_a < K` and `(s_a, n_a)` distinct: each pair `(a, b)` contributes, by
`∫₁^∞ (log x)^m x^w dx = m!/(-(w+1))^{m+1}` (`integral_log_pow_cpow`), the term
`c_a c̄_b (n_a+n_b)!/(2h - i(Im s_a - Im s_b))^{n_a+n_b+1}`; times `h^{2K-1}` it is bounded and
tends to `0` unless `a = b` and `n_a = K - 1`.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Nat

noncomputable section

namespace RiemannLab

/-! ### `∫₁^∞ (log x)^m x^w dx` -/

lemma log_pow_le_rpow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ m ≤ x ^ (δ * m) * δ⁻¹ ^ m := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ
  calc Real.log x ^ m ≤ (x ^ δ / δ) ^ m := pow_le_pow_left₀ (Real.log_nonneg hx) hlog m
    _ = x ^ (δ * m) * δ⁻¹ ^ m := by
        rw [div_eq_mul_inv, mul_pow, ← Real.rpow_mul_natCast hx0.le]

lemma norm_log_pow_cpow (m : ℕ) (w : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖(Real.log x : ℂ) ^ m * (x : ℂ) ^ w‖ = Real.log x ^ m * x ^ w.re := by
  have hx0 : 0 < x := by linarith
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx.le),
    norm_cpow_eq_rpow_re_of_pos hx0]

lemma continuousAt_log_pow_cpow (m : ℕ) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (Real.log x : ℂ) ^ m * (x : ℂ) ^ w) x :=
  ((continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx.ne')).pow m).mul
    ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).comp continuous_ofReal.continuousAt)

/-- A choice of `δ > 0` with `δ m + Re w < -1`. -/
lemma exists_log_exponent (m : ℕ) {w : ℂ} (hw : w.re < -1) :
    ∃ δ : ℝ, 0 < δ ∧ δ * m + w.re < (-1 + w.re) / 2 := by
  refine ⟨(-1 - w.re) / (2 * ((m : ℝ) + 1)), div_pos (by linarith) (by positivity), ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h : (-1 - w.re) / (2 * ((m : ℝ) + 1)) * m < (-1 - w.re) / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

lemma integrableOn_log_pow_cpow (m : ℕ) {w : ℂ} (hw : w.re < -1) :
    IntegrableOn (fun x : ℝ => (Real.log x : ℂ) ^ m * (x : ℂ) ^ w) (Ioi 1) := by
  obtain ⟨δ, hδ0, hexp⟩ := exists_log_exponent m hw
  have hint : IntegrableOn (fun x : ℝ => δ⁻¹ ^ m * x ^ (δ * m + w.re)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (fun x (hx : 1 < x) =>
      (continuousAt_log_pow_cpow m w (by linarith)).continuousWithinAt) measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
    have hx0 : 0 < x := by linarith
    rw [norm_log_pow_cpow m w hx, Real.rpow_add hx0]
    calc Real.log x ^ m * x ^ w.re ≤ (x ^ (δ * m) * δ⁻¹ ^ m) * x ^ w.re :=
          mul_le_mul_of_nonneg_right (log_pow_le_rpow m hδ0 hx.le) (by positivity)
      _ = δ⁻¹ ^ m * (x ^ (δ * m) * x ^ w.re) := by ring

lemma tendsto_log_pow_cpow_atTop (m : ℕ) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ m * (x : ℂ) ^ w) atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, hexp⟩ := exists_log_exponent m (w := w - 1) (by simp; linarith)
  have hexp' : δ * m + w.re < 0 := by simp at hexp; linarith
  have hlim : Tendsto (fun x : ℝ => δ⁻¹ ^ m * x ^ (-(-(δ * m + w.re)))) atTop (𝓝 (δ⁻¹ ^ m * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  rw [norm_log_pow_cpow m w hx, neg_neg, Real.rpow_add hx0]
  calc Real.log x ^ m * x ^ w.re ≤ (x ^ (δ * m) * δ⁻¹ ^ m) * x ^ w.re :=
        mul_le_mul_of_nonneg_right (log_pow_le_rpow m hδ0 hx.le) (by positivity)
    _ = δ⁻¹ ^ m * (x ^ (δ * m) * x ^ w.re) := by ring

/-- `∫₁^∞ (log x)^m x^w dx = m! / (-(w+1))^{m+1}` for `Re w < -1`. -/
theorem integral_log_pow_cpow (m : ℕ) {w : ℂ} (hw : w.re < -1) :
    ∫ x in Ioi (1:ℝ), (Real.log x : ℂ) ^ m * (x : ℂ) ^ w = (m ! : ℂ) / (-(w + 1)) ^ (m + 1) := by
  have hw1 : w + 1 ≠ 0 := fun h => by
    have := congrArg re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_Ioi_cpow_of_lt hw one_pos, ofReal_one, one_cpow, div_neg, neg_div]
  | succ m ih =>
    have hu : ∀ x ∈ Ioi (1:ℝ), HasDerivAt (fun x : ℝ => (Real.log x : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (Real.log x : ℂ) ^ m * ((x⁻¹ : ℝ) : ℂ)) x := by
      intro x hx
      have hx0 : x ≠ 0 := by have : (1 : ℝ) < x := hx; linarith
      have h1 := ((Real.hasDerivAt_log hx0).ofReal_comp).pow (m + 1)
      convert h1 using 1
      simp
    have hv : ∀ x ∈ Ioi (1:ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (w + 1) / (w + 1)) ((x : ℂ) ^ w) x := by
      intro x hx
      have hx0 : x ≠ 0 := by have : (1 : ℝ) < x := hx; linarith
      exact hasDerivAt_ofReal_cpow_const' hx0 (fun h => hw1 (by rw [h]; ring))
    have hEq : EqOn (fun x : ℝ => ((m + 1 : ℕ) : ℂ) * (Real.log x : ℂ) ^ m * ((x⁻¹ : ℝ) : ℂ) *
        ((x : ℂ) ^ (w + 1) / (w + 1)))
        (fun x : ℝ => ((m + 1 : ℕ) : ℂ) / (w + 1) * ((Real.log x : ℂ) ^ m * (x : ℂ) ^ w)) (Ioi 1) := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by have : (1 : ℝ) < x := hx; linarith)
      simp only
      rw [cpow_add _ _ hx0, cpow_one, ofReal_inv]
      field_simp
      try ring
    have huv' : IntegrableOn (fun x : ℝ => (Real.log x : ℂ) ^ (m + 1) * (x : ℂ) ^ w) (Ioi 1) :=
      integrableOn_log_pow_cpow (m + 1) hw
    have hu'v : IntegrableOn (fun x : ℝ => ((m + 1 : ℕ) : ℂ) * (Real.log x : ℂ) ^ m *
        ((x⁻¹ : ℝ) : ℂ) * ((x : ℂ) ^ (w + 1) / (w + 1))) (Ioi 1) :=
      IntegrableOn.congr_fun ((integrableOn_log_pow_cpow m hw).const_mul _) hEq.symm
        measurableSet_Ioi
    have hzero : Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ (m + 1) * ((x : ℂ) ^ (w + 1) / (w + 1)))
        (𝓝[>] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => (Real.log x : ℂ) ^ (m + 1) *
          ((x : ℂ) ^ (w + 1) / (w + 1))) 1 := by
        refine ((continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log one_ne_zero)).pow (m + 1)).mul (ContinuousAt.div_const ?_ _)
        exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr one_pos)).comp
          continuous_ofReal.continuousAt
      have := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using this
    have hinf : Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ (m + 1) * ((x : ℂ) ^ (w + 1) / (w + 1)))
        atTop (𝓝 0) := by
      have h := (tendsto_log_pow_cpow_atTop (m + 1) (w := w + 1)
        (by simp only [add_re, one_re]; linarith)).div_const (w + 1)
      rw [zero_div] at h
      exact h.congr fun x => mul_div_assoc _ _ _
    have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
    rw [key, setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul, ih]
    rw [Nat.factorial_succ]
    push_cast
    have hw1' : -(w + 1) ≠ 0 := neg_ne_zero.mpr hw1
    field_simp
    try ring

end RiemannLab
