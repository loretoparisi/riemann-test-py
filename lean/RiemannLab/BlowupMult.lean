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
    ring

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

set_option maxHeartbeats 400000 in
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
        have := (hc.tendsto (3 / 4)).mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 4)))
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
      obtain ⟨k, hk⟩ : ∃ k, k = n p.1 + n p.2 := ⟨_, rfl⟩
      have hpw : ContinuousAt (fun α : ℝ => den α ^ (k + 1)) (3 / 4) := hdc.continuousAt.pow _
      have hpw0 : den (3 / 4) ^ (k + 1) ≠ 0 := pow_ne_zero _ hne
      have h2 : ContinuousAt (fun α : ℝ => ((k ! : ℕ) : ℂ) / den α ^ (k + 1)) (3 / 4) :=
        ContinuousAt.div (f := fun _ : ℝ => ((k ! : ℕ) : ℂ)) (g := fun α : ℝ => den α ^ (k + 1))
          continuousAt_const hpw hpw0
      have hcont := h1.mul h2
      have h3 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 4)))
      have hv : ((((3 / 4 : ℝ) - 3 / 4 : ℝ) : ℂ) ^ (2 * K - 1) *
          (((k ! : ℕ) : ℂ) / den (3 / 4) ^ (k + 1))) = 0 := by
        rw [sub_self, ofReal_zero, zero_pow hK1, zero_mul]
      have h4 : Tendsto (fun α : ℝ => ((α - 3 / 4 : ℝ) : ℂ) ^ (2 * K - 1) *
          (((k ! : ℕ) : ℂ) / den α ^ (k + 1))) (𝓝[>] (3 / 4)) (𝓝 0) :=
        h3.mono_right (le_of_eq (congrArg nhds hv))
      refine h4.congr fun α => ?_
      rw [DtermL, hden, ← hk]


/-- **Mean-value lemma with logarithmic weights.** If `Σ |c_a| < ∞`, `Re s_a = -1/4`, `n_a < K` and
the pairs `(s_a, n_a)` are distinct, then
`(α - 3/4)^{2K-1} ∫₁^∞ |Σ_a c_a (log x)^{n_a} x^{s_a}|² x^{1-2α} dx →
  ((2K-2)!/2^{2K-1}) Σ_{n_a = K-1} |c_a|²` as `α ↓ 3/4`. -/
theorem tendsto_meanValueL [Countable κ] {K : ℕ} (hK : 1 ≤ K) (hc : Summable fun a => ‖c a‖)
    (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) *
        ∫ x in Ioi (1:ℝ), ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α))
      (𝓝[>] (3 / 4)) (𝓝 (topConst K * ∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0)) := by
  have hcc : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ := by
    have h := summable_mul_of_summable_norm (f := fun a => ‖c a‖) (g := fun a => ‖c a‖)
      (by simpa only [norm_norm] using hc) (by simpa only [norm_norm] using hc)
    exact h
  -- Step 1: the integral as a double series
  have hstep : ∀ α : ℝ, 3 / 4 < α →
      ((((α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioi (1:ℝ), ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α) : ℝ))
        : ℂ) = ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) * DtermL K s n α p := by
    intro α hα
    rw [ofReal_mul, ← integral_complex_ofReal,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => sq_norm_PsumL_eq hc hs hn α hx),
      ← integral_tsum_of_summable_integral_norm (integrableOn_FtermL hs hα) ?_]
    · rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [integral_FtermL hs hα, DtermL]
      push_cast
      ring
    · simp_rw [integral_norm_FtermL hs α]
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Jlog_nonneg _ _))
        (fun p => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun m => Jlog m α) (fun m _ => Jlog_nonneg m α)
            (Finset.mem_range.mpr (by have := hn p.1; have := hn p.2; omega)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (hcc.mul_right (∑ m ∈ Finset.range (2 * K), Jlog m α))
  -- Step 2: dominated convergence
  have hlim : Tendsto (fun α => ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) * DtermL K s n α p)
      (𝓝[>] (3 / 4)) (𝓝 (∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) *
        (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun p => ‖c p.1‖ * ‖c p.2‖ * ((2 * K) ! : ℝ))
      (hcc.mul_right _) (fun p => (tendsto_DtermL hK hs hn hinj p).const_mul _) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (3 / 4 : ℝ) < 7 / 4 by norm_num)] with α hα p
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_DtermL_le hs hn hα.1 hα.2 p)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Step 3: the diagonal
  have hT0 : 0 ≤ topConst K := by unfold topConst; positivity
  have hdiag : ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) *
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)
      = ((topConst K * ∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have hsum : Summable fun p : κ × κ => c p.1 * (starRingEnd ℂ) (c p.2) *
        (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0) := by
      refine Summable.of_norm_bounded (hcc.mul_right (topConst K)) fun p => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hT0]
      · rw [norm_zero]; exact hT0
    rw [hsum.tsum_prod]
    have hin : ∀ i, ∑' j, c (i, j).1 * (starRingEnd ℂ) (c (i, j).2) *
        (if (i, j).1 = (i, j).2 ∧ n (i, j).1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0) =
        ((topConst K * (if n i = K - 1 then ‖c i‖ ^ 2 else 0) : ℝ) : ℂ) := by
      intro i
      rw [tsum_eq_single i (fun j hj => by simp [Ne.symm hj])]
      simp only [true_and]
      split_ifs
      · rw [Complex.mul_conj']
        push_cast
        ring
      · simp
    rw [tsum_congr hin, ← Complex.ofReal_tsum, tsum_mul_left]
  rw [hdiag] at hlim
  have hC : Tendsto (fun α : ℝ =>
      ((((α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioi (1:ℝ), ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α) : ℝ))
        : ℂ)) (𝓝[>] (3 / 4))
      (𝓝 ((topConst K * ∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0 : ℝ) : ℂ)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact (hstep α hα).symm
  have h := (Complex.continuous_re.tendsto _).comp hC
  rw [Complex.ofReal_re] at h
  exact h.congr fun α => Complex.ofReal_re _

lemma continuousOn_PsumL {K : ℕ} (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) : ContinuousOn (PsumL c s n) (Ioi 1) := by
  refine continuousOn_tsum (u := fun a => ‖c a‖ * (4 * ((K : ℝ) + 1)) ^ K) (fun a => ?_)
    (hc.mul_right _) (fun a x hx => norm_termL_le hs hn hx a)
  exact continuousOn_const.mul fun x (hx : 1 < x) =>
    (continuousAt_log_pow_cpow (n a) (s a) (by linarith)).continuousWithinAt

lemma norm_PsumL_le {K : ℕ} (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 < x) :
    ‖PsumL c s n x‖ ≤ (∑' a, ‖c a‖) * (max 1 δ⁻¹ ^ K * x ^ (δ * K - 1 / 4)) := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ a, ‖c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)‖ ≤
      ‖c a‖ * (max 1 δ⁻¹ ^ K * x ^ (δ * K - 1 / 4)) := by
    intro a
    rw [norm_mul, norm_log_pow_cpow _ _ hx, hs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := log_pow_le_rpow (n a) hδ hx.le
    have h2 : δ⁻¹ ^ n a ≤ max 1 δ⁻¹ ^ K :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hn a).le)
    have h3 : x ^ (δ * n a) ≤ x ^ (δ * K) :=
      Real.rpow_le_rpow_of_exponent_le hx.le
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (hn a).le) hδ.le)
    have h4 : x ^ (δ * K - 1 / 4) = x ^ (δ * K) * x ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [h4]
    calc Real.log x ^ n a * x ^ (-1 / 4 : ℝ) ≤ (x ^ (δ * n a) * δ⁻¹ ^ n a) * x ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (x ^ (δ * K) * max 1 δ⁻¹ ^ K) * x ^ (-1 / 4 : ℝ) := by gcongr
      _ = max 1 δ⁻¹ ^ K * (x ^ (δ * K) * x ^ (-1 / 4 : ℝ)) := by ring
  calc ‖PsumL c s n x‖ ≤ ∑' a, ‖c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)‖ :=
        norm_tsum_le_tsum_norm (summable_PsumL_norm hc hs hn hx)
    _ ≤ ∑' a, ‖c a‖ * (max 1 δ⁻¹ ^ K * x ^ (δ * K - 1 / 4)) :=
        (summable_PsumL_norm hc hs hn hx).tsum_le_tsum hterm (hc.mul_right _)
    _ = _ := tsum_mul_right

lemma integrableOn_PsumL_sq {K : ℕ} (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) {α : ℝ} (hα : 3 / 4 < α) :
    IntegrableOn (fun x => ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
  set δ : ℝ := (α - 3 / 4) / ((K : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hδK : δ * K < α - 3 / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  set A := (∑' a, ‖c a‖) * max 1 δ⁻¹ ^ K with hA
  have hint : IntegrableOn (fun x : ℝ => A ^ 2 * x ^ (2 * δ * K + 1 / 2 - 2 * α)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuousOn_PsumL hc hs hn).norm.pow 2).mul ?_
    exact fun x hx => (Real.continuousAt_rpow_const _ _
      (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
    have hx0 : 0 < x := by linarith
    have hw : 0 < x ^ (1 - 2 * α) := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := norm_PsumL_le hc hs hn hδ0 hx
    have h2 : ‖PsumL c s n x‖ ^ 2 ≤ (A * x ^ (δ * K - 1 / 4)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans (le_of_eq ?_)) 2
      rw [hA]; ring
    calc ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α) ≤ (A * x ^ (δ * K - 1 / 4)) ^ 2 * x ^ (1 - 2 * α) :=
          mul_le_mul_of_nonneg_right h2 hw.le
      _ = A ^ 2 * x ^ (2 * δ * K + 1 / 2 - 2 * α) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le, mul_assoc,
            ← Real.rpow_add hx0]
          congr 2
          push_cast
          ring

end MeanValueL

section GeneralL

variable {κ : Type*} {c s : κ → ℂ} {n : κ → ℕ}

/-- The log-weighted mean-value lemma for an arbitrary index type. -/
theorem tendsto_meanValueL' {K : ℕ} (hK : 1 ≤ K) (hc : Summable fun a => ‖c a‖)
    (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) *
        ∫ x in Ioi (1:ℝ), ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α))
      (𝓝[>] (3 / 4)) (𝓝 (topConst K * ∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0)) := by
  classical
  set S := Function.support c
  have hS : S.Countable := by
    have h := hc.countable_support
    have he : Function.support (fun i => ‖c i‖) = S := by ext; simp [S]
    rwa [he] at h
  have : Countable S := hS.to_subtype
  have hP : ∀ x, PsumL c s n x =
      PsumL (fun i : S => c i) (fun i : S => s i) (fun i : S => n i) x := by
    intro x
    rw [PsumL, PsumL,
      tsum_subtype_eq_of_support_subset (f := fun i => c i * ((Real.log x : ℂ) ^ n i * (x : ℂ) ^ s i))]
    intro i hi
    exact fun h0 => hi (by simp [h0])
  have hsq : (∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0) =
      ∑' i : S, if n i = K - 1 then ‖c i‖ ^ 2 else 0 := by
    rw [tsum_subtype_eq_of_support_subset (f := fun a => if n a = K - 1 then ‖c a‖ ^ 2 else 0)]
    intro i hi
    exact fun h0 => hi (by simp [h0])
  simp_rw [hP]
  rw [hsq]
  exact tendsto_meanValueL hK (hc.comp_injective Subtype.val_injective) (fun i => hs i)
    (fun i => hn i) (hinj.comp Subtype.val_injective)

end GeneralL

lemma tendsto_pow_sub_mul_zero {e : ℕ} (he : 1 ≤ e) (Q : ℝ) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ e * Q) (𝓝[>] (3 / 4)) (𝓝 0) := by
  have h : Tendsto (fun α : ℝ => (α - 3 / 4) ^ e * Q) (𝓝 (3 / 4))
      (𝓝 ((3 / 4 - 3 / 4) ^ e * Q)) :=
    ((tendsto_id.sub_const (3 / 4)).pow e).mul_const Q
  rw [sub_self, zero_pow (by omega), zero_mul] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-- **Blow-up from a mean value.** Let `M χ = P + r` on `x > 1`, with `r` square integrable against
`x^{-1/2}`, `P` continuous on `(1, ∞)` with `|P|² x^{1-2α}` integrable for `α > 3/4`, and
`(α - 3/4)^e ∫₁^∞ |P|² x^{1-2α} → B` for some `e ≥ 1`. Then `(α - 3/4)^e ‖M_χ‖²_α → B`. -/
theorem blowup_of_meanValue {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {e : ℕ} (he : 1 ≤ e)
    (P r : ℝ → ℂ) {Bc : ℝ} (hBc0 : 0 ≤ Bc)
    (hr : IntegrableOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1))
    (hMP : ∀ x : ℝ, 1 < x → M χ x = P x + r x)
    (hPc : ContinuousOn P (Ioi 1))
    (hPint : ∀ α : ℝ, 3 / 4 < α → IntegrableOn (fun x => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1))
    (hmean : Tendsto (fun α : ℝ => (α - 3 / 4) ^ e * ∫ x in Ioi (1:ℝ), ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
      (𝓝[>] (3 / 4)) (𝓝 Bc)) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ e * normSq χ α) (𝓝[>] (3 / 4)) (𝓝 Bc) := by
  -- continuity and measurability
  have hMc : ContinuousOn (M χ) (Ioi 1) := (continuousOn_M χ).mono (Ioi_subset_Ioi zero_le_one)
  have hrc : ContinuousOn r (Ioi 1) := by
    refine (hMc.sub hPc).congr fun x hx => ?_
    simp only [Pi.sub_apply]
    rw [hMP x hx]; ring
  have hwc : ∀ α : ℝ, ContinuousOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioi 0) := fun α x hx =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))).continuousWithinAt
  -- constants
  set R0 := ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) with hR0
  have hR00 : 0 ≤ R0 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  set C := Z 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ with hC
  have hMb : ∀ x ∈ Ioc (0:ℝ) 1, ‖M χ x‖ ≤ C := by
    intro x hx
    have h := norm_Mt_le χ hx.1 one_pos le_rfl
    rw [Real.rpow_one] at h
    have hZ := Z_nonneg 1
    calc ‖M χ x‖ ≤ ‖Mt χ x‖ + ‖1 / DirichletCharacter.LFunction χ 1‖ := norm_add_le _ _
      _ ≤ Z 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ := by
          gcongr
          calc ‖Mt χ x‖ ≤ Z 1 * x := h
            _ ≤ Z 1 * 1 := mul_le_mul_of_nonneg_left hx.2 hZ
            _ = Z 1 := mul_one _
  have hC0 : 0 ≤ C := by rw [hC]; exact add_nonneg (Z_nonneg 1) (norm_nonneg _)
  have hK : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  set K := ∫ x in Ioc (0:ℝ) 1, x ^ (-(3 / 4) : ℝ) with hKdef
  -- the pieces, for 3/4 < α < 7/8
  obtain ⟨Hf, hHf⟩ : ∃ f : ℝ → ℝ,
      f = fun α => ∫ x in Ioc (0:ℝ) 1, ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) := ⟨_, rfl⟩
  obtain ⟨Gf, hGf⟩ : ∃ f : ℝ → ℝ,
      f = fun α => ∫ x in Ioi (1:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) := ⟨_, rfl⟩
  obtain ⟨Af, hAf⟩ : ∃ f : ℝ → ℝ,
      f = fun α => ∫ x in Ioi (1:ℝ), ‖P x‖ ^ 2 * x ^ (1 - 2 * α) := ⟨_, rfl⟩
  have hpieces : ∀ α : ℝ, 3 / 4 < α → α < 7 / 8 →
      ∀ t : ℝ, 0 < t →
      normSq χ α = Hf α + Gf α ∧ 0 ≤ Hf α ∧ Hf α ≤ C ^ 2 * K ∧
        |Gf α - Af α| ≤ t * Af α + (1 + 1 / t) * R0 := by
    intro α hα1 hα2 t ht
    have hw1 : ∀ x : ℝ, 1 < x → x ^ (1 - 2 * α) ≤ x ^ (-(1 / 2) : ℝ) := fun x hx =>
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have intR : IntegrableOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
      refine hr.mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((hrc.norm.pow 2).mul ((hwc α).mono (Ioi_subset_Ioi zero_le_one))) measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        have hx0 : (0:ℝ) < x := lt_trans one_pos hx
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))]
        exact mul_le_mul_of_nonneg_left (hw1 x hx) (by positivity)
    have intP := hPint α hα1
    have hbnd : ∀ x : ℝ, 1 < x → ‖‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) - ‖P x‖ ^ 2 * x ^ (1 - 2 * α)‖
        ≤ t * (‖P x‖ ^ 2 * x ^ (1 - 2 * α)) + (1 + 1 / t) * (‖r x‖ ^ 2 * x ^ (1 - 2 * α)) := by
      intro x hx
      have hw : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg (lt_trans one_pos hx).le _
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, hMP x hx]
      have := sq_norm_add_sub_le (P x) (r x) ht
      nlinarith
    have intM1 : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
      have hsum := (intP.const_mul (1 + t)).add (intR.const_mul (1 + 1 / t))
      refine hsum.mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((hMc.norm.pow 2).mul ((hwc α).mono (Ioi_subset_Ioi zero_le_one))) measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        have hx0 : (0:ℝ) < x := lt_trans one_pos hx
        have hw : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
        have h := hbnd x hx
        rw [Real.norm_eq_abs, abs_le] at h
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hw)]
        simp only [Pi.add_apply]
        nlinarith [h.2]
    have intM0 : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioc 0 1) := by
      refine (hK.const_mul (C ^ 2)).mono' ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          (((continuousOn_M χ).mono Ioc_subset_Ioi_self).norm.pow 2 |>.mul
            ((hwc α).mono Ioc_subset_Ioi_self)) measurableSet_Ioc
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
        have hw : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx.1.le _
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hw)]
        have h1 : ‖M χ x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMb x hx) 2
        have h2 : x ^ (1 - 2 * α) ≤ x ^ (-(3 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
        exact mul_le_mul h1 h2 hw (by positivity)
    subst hHf hGf hAf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normSq, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi intM0 intM1]
    · exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
        mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)
    · rw [hKdef, ← integral_const_mul]
      refine setIntegral_mono_on intM0 (hK.const_mul _) measurableSet_Ioc fun x hx => ?_
      have hw : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx.1.le _
      have h1 : ‖M χ x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMb x hx) 2
      have h2 : x ^ (1 - 2 * α) ≤ x ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
      exact mul_le_mul h1 h2 hw (by positivity)
    · rw [← integral_sub intM1 intP, ← Real.norm_eq_abs]
      have hRα : ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (1 - 2 * α) ≤ R0 := by
        refine setIntegral_mono_on intR hr measurableSet_Ioi fun x hx => ?_
        exact mul_le_mul_of_nonneg_left (hw1 x hx) (by positivity)
      calc ‖∫ x in Ioi (1:ℝ), (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) - ‖P x‖ ^ 2 * x ^ (1 - 2 * α))‖
          ≤ ∫ x in Ioi (1:ℝ), (t * (‖P x‖ ^ 2 * x ^ (1 - 2 * α))
              + (1 + 1 / t) * (‖r x‖ ^ 2 * x ^ (1 - 2 * α))) := by
            refine norm_integral_le_of_norm_le ((intP.const_mul t).add (intR.const_mul _)) ?_
            exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbnd)
        _ = t * (∫ x in Ioi (1:ℝ), ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
              + (1 + 1 / t) * ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (1 - 2 * α) := by
            rw [integral_add (intP.const_mul t) (intR.const_mul _), integral_const_mul,
              integral_const_mul]
        _ ≤ t * (∫ x in Ioi (1:ℝ), ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) + (1 + 1 / t) * R0 := by
            gcongr
  have hev : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), 3 / 4 < α ∧ α < 7 / 8 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 7 / 8)) fun α hα => hα
  have hlimA : Tendsto (fun α => (α - 3 / 4) ^ e * Af α) (𝓝[>] (3 / 4)) (𝓝 Bc) := by
    rw [hAf]; exact hmean
  have hH : Tendsto (fun α => (α - 3 / 4) ^ e * Hf α) (𝓝[>] (3 / 4)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_pow_sub_mul_zero he (C ^ 2 * K))
    filter_upwards [hev] with α hα
    obtain ⟨_, h0, h1, _⟩ := hpieces α hα.1 hα.2 1 one_pos
    have hpos : 0 < (α - 3 / 4) ^ e := pow_pos (by linarith [hα.1]) e
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h1 hpos.le
  have hU : Tendsto (fun α => (α - 3 / 4) ^ e * (Gf α - Af α)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hB1 : 0 < Bc + 1 := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * (Bc + 1)) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have e1 : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), (α - 3 / 4) ^ e * Af α < Bc + 1 :=
      hlimA.eventually (gt_mem_nhds (lt_add_one Bc))
    have e2 : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), (α - 3 / 4) ^ e * ((1 + 1 / t) * R0) < ε / 2 :=
      (tendsto_pow_sub_mul_zero he _).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev, e1, e2] with α hα h1 h2
    obtain ⟨_, _, _, h3⟩ := hpieces α hα.1 hα.2 t ht0
    have hpos : 0 < (α - 3 / 4) ^ e := pow_pos (by linarith [hα.1]) e
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    have h5 : t * ((α - 3 / 4) ^ e * Af α) ≤ t * (Bc + 1) := mul_le_mul_of_nonneg_left h1.le ht0.le
    have h6 : t * (Bc + 1) = ε / 2 := by rw [ht]; field_simp
    have h7 : (α - 3 / 4) ^ e * (t * Af α + (1 + 1 / t) * R0)
        = t * ((α - 3 / 4) ^ e * Af α) + (α - 3 / 4) ^ e * ((1 + 1 / t) * R0) := by ring
    linarith
  have hsum := (hH.add hlimA).add hU
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with α hα
  obtain ⟨h0, _, _, _⟩ := hpieces α hα.1 hα.2 1 one_pos
  rw [h0]
  ring


/-- `∑_{y < K} [y < k] f(y) = ∑_{j < k} f(j)` for `k ≤ K`. -/
lemma sum_fin_ite {E : Type*} [AddCommMonoid E] {K k : ℕ} (hk : k ≤ K) (f : ℕ → E) :
    ∑ y : Fin K, (if (y : ℕ) < k then f y else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0) K, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The blow-up constant for multiplicities `≤ K`:
`B_χ^{(K)} = ((2K-2)!/2^{2K-1}) Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²`. -/
def blowupConst {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (K : ℕ) : ℝ :=
  topConst K * ∑' ρ : zeros χ, if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0

set_option maxHeartbeats 1000000 in
/-- **The blow-up with zeros of multiplicity `≤ K`.** For a primitive `χ ≠ 1` with GRH,
multiplicities `≤ K` (`K ≥ 1`) and `Σ_ρ Σ_{j < mult ρ} |zeroCoef χ ρ j| < ∞`,
`(α - 3/4)^{2K-1} ‖M_χ‖²_α → B_χ^{(K)}` as `α ↓ 3/4`. -/
theorem blowup_limit_mult {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * normSq χ α) (𝓝[>] (3 / 4))
      (𝓝 (blowupConst χ K)) := by
  classical
  obtain ⟨r, hr, hM⟩ := zeroExpansionMult_of_GRH χ hprim hχ hGRH hK habsM
  set c : zeros χ × Fin K → ℂ := fun a =>
    if (a.2 : ℕ) < mult χ a.1 then zeroCoef χ a.1 a.2 else 0 with hcdef
  set s : zeros χ × Fin K → ℂ := fun a => -((1 - (a.1 : ℂ)) / 2) with hsdef
  set n : zeros χ × Fin K → ℕ := fun a => (a.2 : ℕ) with hndef
  have hn : ∀ a, n a < K := fun a => a.2.isLt
  have hs : ∀ a, (s a).re = -1 / 4 := by
    intro a
    have h := hGRH (a.1 : ℂ) a.1.2.1 a.1.2.2.1 a.1.2.2.2
    simp [hsdef, h]
    norm_num
  have hinj : Function.Injective fun a => (s a, n a) := by
    intro a b h
    simp only [hsdef, hndef, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (by linear_combination 2 * h.1)) (Fin.ext h.2)
  -- summability
  have hnorm : ∀ ρ : zeros χ, ∑' y : Fin K, ‖c (ρ, y)‖ =
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
    intro ρ
    rw [tsum_fintype, ← sum_fin_ite (hK _ ρ.2) (fun j => ‖zeroCoef χ ρ j‖)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hcdef]
    split_ifs <;> simp
  have hc : Summable fun a => ‖c a‖ := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun ρ => Summable.of_finite, ?_⟩
    simp_rw [hnorm]
    exact habsM
  -- the zero sum is `PsumL c s n`
  have hP : ∀ x : ℝ, 1 < x → (∑' ρ : zeros χ, zeroTerm χ ρ x) = PsumL c s n x := by
    intro x hx
    have hsum := (summable_PsumL_norm hc hs hn hx).of_norm
    rw [PsumL, hsum.tsum_prod]
    refine tsum_congr fun ρ => ?_
    rw [tsum_fintype, zeroTerm, Finset.sum_mul,
      ← sum_fin_ite (hK _ ρ.2) (fun j => zeroCoef χ ρ j * (Real.log x : ℂ) ^ j *
        (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hcdef, hsdef, hndef]
    split_ifs <;> ring
  have hMP : ∀ x : ℝ, 1 < x → M χ x = PsumL c s n x + r x := fun x hx => by
    rw [hM x hx, hP x hx]
  -- the constant
  have hconst : topConst K * (∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0) = blowupConst χ K := by
    rw [blowupConst]
    congr 1
    have hsq : Summable fun a => if n a = K - 1 then ‖c a‖ ^ 2 else 0 := by
      refine Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
        (hc.mul_left (∑' a, ‖c a‖))
      split_ifs
      · rw [sq]
        exact mul_le_mul_of_nonneg_right (hc.le_tsum a (fun _ _ => norm_nonneg _)) (norm_nonneg _)
      · exact mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
    rw [hsq.tsum_prod]
    refine tsum_congr fun ρ => ?_
    rw [tsum_fintype, Fintype.sum_eq_single (⟨K - 1, by omega⟩ : Fin K)]
    · simp only [hndef, hcdef, ite_true]
      have hiff : K - 1 < mult χ ρ ↔ mult χ ρ = K := by
        have := hK _ ρ.2; omega
      by_cases hm : mult χ ρ = K
      · simp only [eq_true (hiff.mpr hm), eq_true hm, ite_true]
      · simp only [eq_false fun h => hm (hiff.mp h), eq_false hm, ite_false, norm_zero]
        norm_num
    · intro y hy
      have : (y : ℕ) ≠ K - 1 := fun h => hy (Fin.ext h)
      simp only [hndef, this, ite_false]
  have hB0 : 0 ≤ blowupConst χ K := by
    rw [← hconst]
    exact mul_nonneg (by unfold topConst; positivity)
      (tsum_nonneg fun a => by split_ifs <;> positivity)
  have hmean := tendsto_meanValueL' hK1 hc hs hn hinj
  rw [hconst] at hmean
  exact blowup_of_meanValue χ (by omega) (PsumL c s n) r hB0 hr hMP
    (continuousOn_PsumL hc hs hn) (fun α hα => integrableOn_PsumL_sq hc hs hn hα) hmean

end RiemannLab

