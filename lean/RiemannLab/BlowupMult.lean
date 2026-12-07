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
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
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

/-! ### The mean value with logarithmic weights -/

section MeanValueL

open scoped Classical

variable {κ : Type*} {c s : κ → ℂ} {n : κ → ℕ}

/-- `P(x) = Σ_a c_a (log x)^{n_a} x^{s_a}`. -/
def PsumL (c s : κ → ℂ) (n : κ → ℕ) (x : ℝ) : ℂ :=
  ∑' a, c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)

/-- The `(a, b)` term of `|P|² x^{1-2α}`. -/
def FtermL (c s : κ → ℂ) (n : κ → ℕ) (α : ℝ) (p : κ × κ) (x : ℝ) : ℂ :=
  c p.1 * (starRingEnd ℂ) (c p.2) * ((Real.log x : ℂ) ^ (n p.1 + n p.2) *
    (x : ℂ) ^ (s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ)))

lemma norm_termL_le {K : ℕ} (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K) {x : ℝ}
    (hx : 1 < x) (a : κ) :
    ‖c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)‖ ≤ ‖c a‖ * (4 * ((K : ℝ) + 1)) ^ K := by
  rw [norm_mul, norm_log_pow_cpow _ _ hx, hs]
  exact mul_le_mul_of_nonneg_left (log_pow_mul_rpow_le (hn a).le hx.le) (norm_nonneg _)

lemma summable_PsumL_norm {K : ℕ} (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) {x : ℝ} (hx : 1 < x) :
    Summable fun a => ‖c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_termL_le hs hn hx) (hc.mul_right _)

lemma sq_norm_PsumL_eq {K : ℕ} (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) (α : ℝ) {x : ℝ} (hx : 1 < x) :
    (((‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α) : ℝ)) : ℂ) = ∑' p : κ × κ, FtermL c s n α p x := by
  have hx0 : 0 < x := by linarith
  have hS := summable_PsumL_norm hc hs hn hx
  have hS' : Summable fun a =>
      ‖(starRingEnd ℂ) (c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a))‖ := by
    simpa only [Complex.norm_conj] using hS
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj', Complex.ofReal_cpow hx0.le, PsumL,
    Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hS hS', ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  simp only [FtermL, map_mul, map_pow, Complex.conj_ofReal, conj_cpow_ofReal hx0,
    Complex.cpow_add _ _ hxc, pow_add]
  push_cast
  ring

lemma integrableOn_FtermL (hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : κ × κ) :
    IntegrableOn (FtermL c s n α p) (Ioi 1) :=
  (integrableOn_log_pow_cpow _ (by rw [re_exponent hs]; linarith)).const_mul _

lemma integral_FtermL (hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : κ × κ) :
    ∫ x in Ioi (1:ℝ), FtermL c s n α p x = c p.1 * (starRingEnd ℂ) (c p.2) *
      (((n p.1 + n p.2) ! : ℂ) /
        (-(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1)) ^ (n p.1 + n p.2 + 1)) := by
  simp only [FtermL]
  rw [integral_const_mul, integral_log_pow_cpow _ (by rw [re_exponent hs]; linarith)]

/-- `∫₁^∞ (log x)^m x^{1/2 - 2α} dx`. -/
def Jlog (m : ℕ) (α : ℝ) : ℝ := ∫ x in Ioi (1:ℝ), Real.log x ^ m * x ^ (1 / 2 - 2 * α)

lemma integrableOn_Jlog (m : ℕ) {α : ℝ} (hα : 3 / 4 < α) :
    IntegrableOn (fun x : ℝ => Real.log x ^ m * x ^ (1 / 2 - 2 * α)) (Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ => ‖(Real.log x : ℂ) ^ m * (x : ℂ) ^ ((1 / 2 - 2 * α : ℝ) : ℂ)‖)
      (Ioi 1) :=
    (integrableOn_log_pow_cpow m (w := ((1 / 2 - 2 * α : ℝ) : ℂ))
      (by rw [ofReal_re]; linarith)).norm
  refine IntegrableOn.congr_fun h (fun x (hx : 1 < x) => ?_) measurableSet_Ioi
  try simp only
  rw [norm_log_pow_cpow _ _ hx, ofReal_re]

lemma Jlog_nonneg (m : ℕ) (α : ℝ) : 0 ≤ Jlog m α :=
  setIntegral_nonneg measurableSet_Ioi fun x (hx : 1 < x) =>
    mul_nonneg (pow_nonneg (Real.log_nonneg hx.le) _) (by positivity)

lemma integral_norm_FtermL (hs : ∀ a, (s a).re = -1 / 4) (α : ℝ) (p : κ × κ) :
    ∫ x in Ioi (1:ℝ), ‖FtermL c s n α p x‖ = ‖c p.1‖ * ‖c p.2‖ * Jlog (n p.1 + n p.2) α := by
  have h : ∀ x ∈ Ioi (1:ℝ), ‖FtermL c s n α p x‖ =
      ‖c p.1‖ * ‖c p.2‖ * (Real.log x ^ (n p.1 + n p.2) * x ^ (1 / 2 - 2 * α)) := by
    intro x hx
    rw [FtermL, norm_mul, norm_log_pow_cpow _ _ hx, norm_mul, Complex.norm_conj, re_exponent hs]
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul, Jlog]

/-- The `(a, b)` term after integration, times `(α - 3/4)^{2K-1}`. -/
def DtermL (K : ℕ) (s : κ → ℂ) (n : κ → ℕ) (α : ℝ) (p : κ × κ) : ℂ :=
  ((α - 3 / 4 : ℝ) : ℂ) ^ (2 * K - 1) * (((n p.1 + n p.2) ! : ℂ) /
    (-(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1)) ^ (n p.1 + n p.2 + 1))

lemma re_den (hs : ∀ a, (s a).re = -1 / 4) (α : ℝ) (p : κ × κ) :
    (-(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1)).re = 2 * (α - 3 / 4) := by
  rw [neg_re, add_re, re_exponent hs, one_re]; ring

lemma norm_DtermL_le {K : ℕ} (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K) {α : ℝ}
    (hα : 3 / 4 < α) (hα1 : α < 7 / 4) (p : κ × κ) :
    ‖DtermL K s n α p‖ ≤ ((2 * K) ! : ℝ) := by
  set h := α - 3 / 4 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  have hne : h ≠ 0 := h0.ne'
  have h1 : h ≤ 1 := by rw [hh]; linarith
  set m := n p.1 + n p.2 with hm
  have hmK : m + 1 + (2 * K - 2 - m) = 2 * K - 1 := by
    have := hn p.1; have := hn p.2; omega
  set E := -(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1) with hE
  have hEn : 2 * h ≤ ‖E‖ := by
    have := Complex.abs_re_le_norm E
    rw [hE, re_den hs, abs_of_pos (by linarith)] at this
    rw [hE]; linarith
  have hE0 : 0 < ‖E‖ := lt_of_lt_of_le (by linarith) hEn
  rw [DtermL, ← hE, ← hm, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg h0.le, Complex.norm_natCast]
  have hfac : (m ! : ℝ) ≤ ((2 * K) ! : ℝ) := by
    exact_mod_cast Nat.factorial_le (by have := hn p.1; have := hn p.2; omega)
  calc h ^ (2 * K - 1) * ((m ! : ℝ) / ‖E‖ ^ (m + 1))
      ≤ h ^ (2 * K - 1) * ((m ! : ℝ) / h ^ (m + 1)) := by
        gcongr
        linarith
    _ = (m ! : ℝ) * h ^ (2 * K - 2 - m) := by
        rw [← hmK, pow_add]
        field_simp
    _ ≤ (m ! : ℝ) * 1 := by
        gcongr
        exact pow_le_one₀ h0.le h1
    _ ≤ ((2 * K) ! : ℝ) := by rw [mul_one]; exact hfac

/-- The constant `(2K-2)!/2^{2K-1}`. -/
def topConst (K : ℕ) : ℝ := ((2 * K - 2) ! : ℝ) / 2 ^ (2 * K - 1)

lemma tendsto_DtermL {K : ℕ} (hK : 1 ≤ K) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) (p : κ × κ) :
    Tendsto (fun α => DtermL K s n α p) (𝓝[>] (3 / 4))
      (𝓝 (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)) := by
  have hcs : ∀ a, s a + (starRingEnd ℂ) (s a) = ((-1 / 2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.add_conj, hs]; norm_num
  split_ifs with hA
  · -- the top diagonal: constant
    obtain ⟨hp, hnK⟩ := hA
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : (3:ℝ) / 4 < α := hα
    have hne : ((α - 3 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : α - 3 / 4 ≠ 0)
    have hm : n p.1 + n p.2 = 2 * K - 2 := by rw [← hp]; omega
    have hm1 : 2 * K - 2 + 1 = 2 * K - 1 := by omega
    have hden : -(((-1 / 2 : ℝ) : ℂ) + ((1 - 2 * α : ℝ) : ℂ) + 1) =
        2 * ((α - 3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [DtermL, hm, hm1, ← hp, hcs, topConst, hden, mul_pow]
    generalize ((α - 3 / 4 : ℝ) : ℂ) = t at hne ⊢
    push_cast
    field_simp
  · by_cases hsp : s p.1 = s p.2
    · -- equal exponents, lower log power
      have hm : n p.1 + n p.2 + 1 + (2 * K - 2 - (n p.1 + n p.2)) = 2 * K - 1 ∧
          1 ≤ 2 * K - 2 - (n p.1 + n p.2) := by
        have h1 := hn p.1
        have h2 := hn p.2
        by_cases hp : p.1 = p.2
        · have : n p.1 ≠ K - 1 := fun h => hA ⟨hp, h⟩
          rw [← hp]; omega
        · have : n p.1 ≠ n p.2 := fun h => hp (hinj (Prod.ext hsp h))
          omega
      set m := n p.1 + n p.2 with hmdef
      set e := 2 * K - 2 - m with he
      have hlim : Tendsto (fun α : ℝ => ((m ! : ℂ) / 2 ^ (m + 1)) * ((α - 3 / 4 : ℝ) : ℂ) ^ e)
          (𝓝[>] (3 / 4)) (𝓝 0) := by
        have hc : Continuous fun α : ℝ => ((m ! : ℂ) / 2 ^ (m + 1)) * ((α - 3 / 4 : ℝ) : ℂ) ^ e :=
          continuous_const.mul ((continuous_ofReal.comp (continuous_id.sub continuous_const)).pow e)
        have := (hc.tendsto (3 / 4)).mono_left nhdsWithin_le_nhds
        simpa [zero_pow (by omega : e ≠ 0)] using this
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hα' : (3:ℝ) / 4 < α := hα
      have hne : ((α - 3 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : α - 3 / 4 ≠ 0)
      rw [DtermL, ← hmdef, ← hsp, hcs, ← hm.1, pow_add (((α - 3 / 4 : ℝ) : ℂ)) (m + 1) e]
      have hden : -(((-1 / 2 : ℝ) : ℂ) + ((1 - 2 * α : ℝ) : ℂ) + 1) =
          2 * ((α - 3 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hden, mul_pow]
      generalize ((α - 3 / 4 : ℝ) : ℂ) = t at hne ⊢
      field_simp
    · -- distinct ordinates: the denominator stays away from `0`
      obtain ⟨den, hden⟩ : ∃ den : ℝ → ℂ,
          den = fun α => -(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1) := ⟨_, rfl⟩
      have hne : den (3 / 4) ≠ 0 := by
        intro h0
        rw [hden] at h0
        have him := congrArg Complex.im h0
        simp only [neg_im, add_im, conj_im, ofReal_im, one_im, zero_im, add_zero, neg_eq_zero]
          at him
        apply hsp
        apply Complex.ext
        · rw [hs, hs]
        · linarith
      have hdc : Continuous den := by
        rw [hden]
        exact ((continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).add continuous_const).neg
      have hK1 : 2 * K - 1 ≠ 0 := by omega
      have hc0 : Continuous fun α : ℝ => α - 3 / 4 := continuous_id.sub continuous_const
      have h1 : ContinuousAt (fun α : ℝ => ((α - 3 / 4 : ℝ) : ℂ) ^ (2 * K - 1)) (3 / 4) :=
        ((continuous_ofReal.comp' hc0).pow (2 * K - 1)).continuousAt
      have h2 : ContinuousAt (fun α : ℝ => ((n p.1 + n p.2) ! : ℂ) / den α ^ (n p.1 + n p.2 + 1))
          (3 / 4) :=
        continuousAt_const.div (hdc.continuousAt.pow _) (pow_ne_zero _ hne)
      have hcont := h1.mul h2
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 4)))
      simp only [sub_self, ofReal_zero, zero_pow hK1, zero_mul] at this
      refine this.congr fun α => ?_
      rw [DtermL, hden]

end MeanValueL

end RiemannLab
