import RiemannLab.ZFRLandau
import RiemannLab.ZFRDirichlet
import RiemannLab.ZetaBasics

/-!
# Explicit inputs for an effective zero-free region of `ζ`

* `vonMangoldt_sum_le_explicit`: `Σ Λ(n) n^{-σ} ≤ 1/(σ-1) + 1` on `(1, 3]`, from
  `ζ₁(σ) = σ - σ(σ-1) R(σ)` with `R(σ) = ∫₁^∞ {x} x^{-σ-1} dx`.
* `norm_riemannZeta_strip_le_explicit`: `‖ζ(s)‖ ≤ 11 (|Im s| + 3)` on `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1/4`.
* `landau_logDeriv_48`: Landau's lemma with the constant `K = 48`.
* `riemannZeta₁_ne_zero_low`: `ζ₁(w) ≠ 0` for `Re w ≥ 9/10`, `|Im w| ≤ 1/2`.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace RiemannLab

open MeasureTheory
open scoped LSeries.notation

/-! ### Helpers for `R(σ)` on the real axis -/

private lemma zE_frac_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t - ⌊t⌋₊ :=
  sub_nonneg.mpr (Nat.floor_le ht)

private lemma zE_frac_le_one (t : ℝ) : t - ⌊t⌋₊ ≤ 1 := by
  linarith [Nat.lt_floor_add_one t]

/-- `r(σ) = ∫₁^∞ t^{-σ-1} {t} dt`. -/
private def zE_r (σ : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), t ^ (-σ - 1) * (t - ⌊t⌋₊)

private lemma zE_r_eq (σ : ℝ) : zetaFracIntegral σ = (zE_r σ : ℂ) := by
  rw [zetaFracIntegral_eq, zE_r, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [smul_eq_mul, ofReal_mul, ofReal_cpow ht0.le]
  push_cast
  ring_nf

private lemma zE_integrable {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (-σ - 1) * (t - ⌊t⌋₊)) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  · exact (((continuousOn_id.rpow_const fun x hx => Or.inl
      (ne_of_gt (zero_lt_one.trans (show (1:ℝ) < x from hx)))).aestronglyMeasurable
      measurableSet_Ioi).mul (measurable_id.sub ((measurable_from_nat
        (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor)).aestronglyMeasurable)
  · have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    have hp : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (zE_frac_nonneg ht0.le))]
    exact mul_le_of_le_one_right hp (zE_frac_le_one t)

private lemma zE_r_nonneg (σ : ℝ) : 0 ≤ zE_r σ :=
  setIntegral_nonneg measurableSet_Ioi fun _t ht =>
    mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      (zE_frac_nonneg (zero_lt_one.trans ht).le)

private lemma zE_r_le {σ : ℝ} (hσ : 0 < σ) : zE_r σ ≤ 1 / σ := by
  have h := norm_zetaFracIntegral_le (s := (σ : ℂ)) (by simpa using hσ)
  rw [zE_r_eq, Complex.norm_real, Real.norm_eq_abs, ofReal_re] at h
  exact (le_abs_self _).trans h

private lemma zE_r_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : zE_r b ≤ zE_r a := by
  refine setIntegral_mono_on (zE_integrable (ha.trans_le hab)) (zE_integrable ha)
    measurableSet_Ioi fun t ht => ?_
  have ht1 : (1:ℝ) ≤ t := le_of_lt ht
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    (zE_frac_nonneg (zero_le_one.trans ht1))

/-- The derivative of `R` at a real point `σ > 0` is real and `≤ 0`. -/
private lemma zE_deriv {σ : ℝ} (hσ : 0 < σ) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt zetaFracIntegral (d : ℂ) (σ : ℂ) := by
  have hD : HasDerivAt zetaFracIntegral (deriv zetaFracIntegral σ) (σ : ℂ) :=
    (differentiableAt_zetaFracIntegral (by simpa using hσ)).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => ((zE_r y : ℝ) : ℂ)) (deriv zetaFracIntegral σ) σ := by
    have := hD.comp_ofReal
    simpa only [zE_r_eq] using this
  have hre : HasDerivAt zE_r (deriv zetaFracIntegral σ).re σ := by
    have := (reCLM.hasFDerivAt.comp_hasDerivAt σ h1)
    convert this using 1
    · funext y; simp
    · simp
  have him : HasDerivAt (fun _ : ℝ => (0:ℝ)) (deriv zetaFracIntegral σ).im σ := by
    have := (imCLM.hasFDerivAt.comp_hasDerivAt σ h1)
    convert this using 1
    · funext y; simp
    · simp
  have him0 : (deriv zetaFracIntegral σ).im = 0 := him.unique (hasDerivAt_const _ _)
  refine ⟨(deriv zetaFracIntegral σ).re, ?_, ?_⟩
  · have htend := (hasDerivAt_iff_tendsto_slope.mp hre).mono_left
      (nhdsWithin_mono σ (show Ioi σ ⊆ {σ}ᶜ from fun y hy => ne_of_gt hy))
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y (hy : σ < y) => ?_)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [zE_r_anti hσ hy.le]) (by linarith)
  · convert hD using 1
    exact Complex.ext (by simp) (by simp [him0])


/-- On `[1, 3]`, `ζ₁(σ) = A ≥ 1` and `ζ₁'(σ) = B ≥ -2/3` are real. -/
theorem riemannZeta₁_real_deriv_explicit {σ : ℝ} (hσ : 1 ≤ σ) (hσ3 : σ ≤ 3) :
    ∃ A B : ℝ, 1 ≤ A ∧ -(2 / 3) ≤ B ∧ riemannZeta₁ σ = A ∧
      HasDerivAt riemannZeta₁ (B : ℂ) σ := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨d, hd, hD⟩ := zE_deriv hσ0
  have hz1 := zE_r_le hσ0
  have hσσ : 0 ≤ σ * (σ - 1) := mul_nonneg hσ0.le (by linarith)
  refine ⟨σ - σ * (σ - 1) * zE_r σ, 1 - (2 * σ - 1) * zE_r σ - σ * (σ - 1) * d, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hz1 hσσ
    have e : σ * (σ - 1) * (1 / σ) = σ - 1 := by field_simp
    linarith
  · have h1 : (2 * σ - 1) * zE_r σ ≤ (2 * σ - 1) * (1 / σ) :=
      mul_le_mul_of_nonneg_left hz1 (by linarith)
    have h2 : (2 * σ - 1) * (1 / σ) ≤ 5 / 3 := by
      rw [mul_one_div, div_le_iff₀ hσ0]; linarith
    have h3 : σ * (σ - 1) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσσ hd
    linarith
  · rw [riemannZeta₁_eq_zetaFracIntegral (by simpa using hσ0), zE_r_eq]; push_cast; ring
  · have hev : riemannZeta₁ =ᶠ[𝓝 (σ : ℂ)] fun s => s - s * (s - 1) * zetaFracIntegral s := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (σ : ℂ) ∈ {b : ℂ | (0:ℝ) < b.re} by simpa using hσ0)] with s hs
      exact riemannZeta₁_eq_zetaFracIntegral hs
    have hFd := (hasDerivAt_id (σ : ℂ)).sub
      (((hasDerivAt_id (σ : ℂ)).mul ((hasDerivAt_id (σ : ℂ)).sub_const 1)).mul hD)
    have := hFd.congr_of_eventuallyEq hev
    convert this using 1
    rw [zE_r_eq]; simp only [id, Pi.mul_apply]; push_cast; ring

theorem vonMangoldt_sum_le_explicit : ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) + 1 := by
  intro σ hσ hσ3
  have hσ0 : 0 < σ := by linarith
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : (σ : ℂ) ≠ 1 := fun h => by rw [h, one_re] at hre; exact lt_irrefl _ hre
  have hsub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs1
  obtain ⟨d, hd, hD⟩ := zE_deriv hσ0
  have hz0 := zE_r_nonneg σ
  have hz1 := zE_r_le hσ0
  set z := zE_r σ with hz
  set A : ℝ := σ - σ * (σ - 1) * z with hA
  set B : ℝ := 1 - (2 * σ - 1) * z - σ * (σ - 1) * d with hB
  have hσσ : 0 ≤ σ * (σ - 1) := mul_nonneg hσ0.le (by linarith)
  have hA1 : 1 ≤ A := by
    have h := mul_le_mul_of_nonneg_left hz1 hσσ
    have e : σ * (σ - 1) * (1 / σ) = σ - 1 := by field_simp
    linarith
  have hB1 : -(2 / 3) ≤ B := by
    have h1 : (2 * σ - 1) * z ≤ (2 * σ - 1) * (1 / σ) :=
      mul_le_mul_of_nonneg_left hz1 (by linarith)
    have h2 : (2 * σ - 1) * (1 / σ) ≤ 5 / 3 := by
      rw [mul_one_div, div_le_iff₀ hσ0]; linarith
    have h3 : σ * (σ - 1) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσσ hd
    linarith
  -- `ζ₁` near `σ`
  have hev : riemannZeta₁ =ᶠ[𝓝 (σ : ℂ)] fun s => s - s * (s - 1) * zetaFracIntegral s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (σ : ℂ) ∈ {b : ℂ | (0:ℝ) < b.re} by simpa using hσ0)] with s hs
    exact riemannZeta₁_eq_zetaFracIntegral hs
  have hFd := (hasDerivAt_id (σ : ℂ)).sub
    (((hasDerivAt_id (σ : ℂ)).mul ((hasDerivAt_id (σ : ℂ)).sub_const 1)).mul hD)
  have hZ1 : HasDerivAt riemannZeta₁ (B : ℂ) σ := by
    have := hFd.congr_of_eventuallyEq hev
    convert this using 1
    rw [zE_r_eq, hB]; simp only [id, Pi.mul_apply]; push_cast; ring
  have hZ1v : riemannZeta₁ σ = (A : ℂ) := by
    rw [riemannZeta₁_eq_zetaFracIntegral (by simpa using hσ0), zE_r_eq, hA]; push_cast; ring
  have hev2 : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun s => (s - 1)⁻¹ * riemannZeta₁ s := by
    filter_upwards [compl_singleton_mem_nhds hs1] with s hs
    exact riemannZeta_eq_inv_sub_mul hs
  have hζ := ((((hasDerivAt_id (σ : ℂ)).sub_const 1).inv hsub).mul hZ1).congr_of_eventuallyEq hev2
  have hζv : riemannZeta σ = ((σ : ℂ) - 1)⁻¹ * A := by
    rw [riemannZeta_eq_inv_sub_mul hs1, hZ1v]
  have hsum : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      L ↗ArithmeticFunction.vonMangoldt σ := by
    rw [ofReal_tsum, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, ofReal_mul, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast,
        ofReal_neg, cpow_neg, div_eq_mul_inv]
  have hA0 : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have key : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      ((1 / (σ - 1) - B / A : ℝ) : ℂ) := by
    rw [hsum, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, hζ.deriv, hζv]
    simp only [id, Pi.inv_apply, hZ1v]
    push_cast
    field_simp
    ring
  rw [ofReal_inj.mp key]
  have : -B / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have e : 1 / (σ - 1) - B / A = 1 / (σ - 1) + (-B / A) := by ring
  linarith

theorem norm_riemannZeta_strip_le_explicit : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ 11 * (|s.im| + 3) := by
  intro s h1 h4 ht
  have hre0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
  have hb := norm_riemannZeta_le_of_re_pos hre0 hs1
  have hns : ‖s‖ ≤ 4 + |s.im| :=
    (Complex.norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_pos hre0]; linarith)
  have hn1 : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
  have q1 : ‖s‖ / ‖s - 1‖ ≤ 4 * (4 + |s.im|) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s, abs_nonneg s.im]
  have q2 : ‖s‖ / s.re ≤ 4 * (4 + |s.im|) := by
    rw [div_le_iff₀ hre0]; nlinarith [norm_nonneg s, abs_nonneg s.im]
  nlinarith [abs_nonneg s.im]

theorem landau_logDeriv_48 : ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    AnalyticOnNhd ℂ f (closedBall z₀ R) → f z₀ ≠ 0 →
    (∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    ∃ S : Finset ℂ, ∃ m : ℂ → ℕ,
      (∀ u ∈ S, f u = 0 ∧ ‖u - z₀‖ ≤ R / 2 ∧ 1 ≤ m u) ∧
      (∀ u ∈ closedBall z₀ (R / 2), f u = 0 → u ∈ S) ∧
      ∀ z ∈ closedBall z₀ (R / 4), f z ≠ 0 →
        ‖deriv f z / f z - ∑ u ∈ S, (m u : ℂ) / (z - u)‖ ≤ 48 * (M + 1) / R :=
  landau_logDeriv_const48

theorem riemannZeta₁_ne_zero_low : ∀ w : ℂ, 9 / 10 ≤ w.re → |w.im| ≤ 1 / 2 →
    riemannZeta₁ w ≠ 0 := by
  intro w hw him
  have hre0 : 0 < w.re := by linarith
  rw [riemannZeta₁_eq_zetaFracIntegral hre0]
  have hR := norm_zetaFracIntegral_le hre0
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hlt : ‖w - 1‖ < w.re := by
    refine lt_of_pow_lt_pow_left₀ 2 hre0.le ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him2 : w.im * w.im ≤ 1 / 4 := by
      have := abs_le.mp him
      nlinarith
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    nlinarith
  have hq : ‖(w - 1) * zetaFracIntegral w‖ < 1 := by
    rw [norm_mul]
    calc ‖w - 1‖ * ‖zetaFracIntegral w‖ ≤ ‖w - 1‖ * (1 / w.re) :=
          mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ < 1 := by rw [mul_one_div, div_lt_one hre0]; exact hlt
  have hne : 1 - (w - 1) * zetaFracIntegral w ≠ 0 := by
    intro h
    have : (w - 1) * zetaFracIntegral w = 1 := by linear_combination -h
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  rw [show w - w * (w - 1) * zetaFracIntegral w = w * (1 - (w - 1) * zetaFracIntegral w) by ring]
  exact mul_ne_zero hw0 hne

end RiemannLab
