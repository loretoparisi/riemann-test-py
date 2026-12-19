import RiemannLab.ZetaInvExplicit
import RiemannLab.UncondExpansion

/-!
# More explicit inputs for `ζ`

* `norm_Gamma_upper_strip_explicit`: the bound of `exists_Gamma_upper_strip` with `A = 100`.
* `logDeriv_riemannZeta₁_ge_explicit`: `Re ζ₁'/ζ₁(σ) ≥ -2/3` on `[1, 3]`.
* `norm_riemannZeta₁_ge_box`: `‖ζ₁(w)‖ ≥ 1/10` on `9/10 ≤ Re w ≤ 3`, `|Im w| ≤ 1`
  (`ζ₁(w) = (w+1)/2 - w(w-1)E(w)`, `|E(w)| ≤ |w+1| / (8 (Re w + 1))`).
* `riemannZeta_ne_zero_strip_explicit`: no zeros with `|Im w| ≤ 1`, `Re w ≥ 1 - cZetaZFR/2`.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

open MeasureTheory

/-- `Γ ≤ 2` on `[1/2, 3/2]` (convexity, `Γ(1/2) = √π`, `Γ(3/2) = √π/2`). -/
private lemma zxa_Gamma_le_two {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 2) : Real.Gamma σ ≤ 2 := by
  have hc := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1 / 2) (y := 3 / 2) (z := σ)
    (by norm_num) (by norm_num) ⟨h1, h2⟩
  have hs : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
  have h32 : Real.Gamma (3 / 2) = Real.Gamma (1 / 2) / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  rw [h32, Real.Gamma_one_half_eq] at hc
  refine hc.trans (max_le hs (by linarith [Real.sqrt_nonneg Real.pi]))

theorem norm_Gamma_upper_strip_explicit : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 7 / 4 → 1 / 4 ≤ ‖z‖ →
    ‖Gamma z‖ ≤ 100 * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) := by
  set G1 : ℝ := 2 with hG1
  have hG1' : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 → Real.Gamma σ ≤ G1 := fun σ h1 h2 =>
    zxa_Gamma_le_two h1 h2
  have hG10 : 0 ≤ G1 := by norm_num
  have hbase : ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ‖Gamma ((σ : ℂ) + T * I)‖ ≤ G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := by
    intro σ T h1 h2
    refine (norm_Gamma_le_poly T (by linarith) h2).trans ?_
    gcongr
    exact hG1' σ h1 h2
  suffices H : ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 7 / 4 → 1 / 4 ≤ ‖z‖ →
      ‖Gamma z‖ ≤ 12 * G1 * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) by
    intro z h1 h2 hz
    refine (H z h1 h2 hz).trans ?_
    gcongr
    norm_num [hG1]
  intro z h1 h2 hz
  set T := z.im with hT
  have hE := Real.exp_pos (-(Real.pi * |T|) / 2)
  have hT0 := abs_nonneg T
  have h1T : 1 + |T| ≤ (1 + |T|) ^ 2 := by nlinarith
  rcases le_or_gt (3 / 2) z.re with hc | hc
  · have hz1 : z - 1 ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have hrec : Gamma z = (z - 1) * Gamma (z - 1) := by
      rw [← Gamma_add_one _ hz1, sub_add_cancel]
    have e : z - 1 = ((z.re - 1 : ℝ) : ℂ) + T * I :=
      Gamma_eq_re_im _ _ _ (by simp) (by simp [hT])
    have hn : ‖z - 1‖ ≤ 1 + |T| := by
      calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := norm_le_abs_re_add_abs_im _
        _ ≤ 1 + |T| := by
          simp only [sub_re, one_re, sub_im, one_im, sub_zero, ← hT]
          gcongr
          rw [abs_le]; constructor <;> linarith
    rw [hrec, norm_mul]
    have hb := hbase (z.re - 1) T (by linarith) (by linarith)
    rw [← e] at hb
    calc ‖z - 1‖ * ‖Gamma (z - 1)‖
        ≤ (1 + |T|) * (G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2)) :=
          mul_le_mul hn hb (norm_nonneg _) (by positivity)
      _ = 3 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by ring
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by gcongr; norm_num
  rcases le_or_gt (1 / 2) z.re with hb' | hb'
  · rw [Gamma_eq_re_im z z.re T rfl hT.symm]
    refine (hbase z.re T hb' hc.le).trans ?_
    calc G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2)
        ≤ G1 * (3 * (1 + |T|) ^ 2) * Real.exp (-(Real.pi * |T|) / 2) := by gcongr
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by
          rw [show G1 * (3 * (1 + |T|) ^ 2) = 3 * G1 * (1 + |T|) ^ 2 by ring]
          gcongr; norm_num
  · have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    have hrec : Gamma z = Gamma (z + 1) / z := by
      rw [Gamma_add_one _ hz0]; field_simp
    have e : z + 1 = ((z.re + 1 : ℝ) : ℂ) + T * I :=
      Gamma_eq_re_im _ _ _ (by simp) (by simp [hT])
    rw [hrec, norm_div, e]
    have hb := hbase (z.re + 1) T (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    calc ‖Gamma (((z.re + 1 : ℝ) : ℂ) + T * I)‖
        ≤ G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := hb
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * (1 / 4) := by
          rw [show 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * (1 / 4) =
            G1 * (3 * (1 + |T|) ^ 2) * Real.exp (-(Real.pi * |T|) / 2) by ring]
          gcongr
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * ‖z‖ := by gcongr

theorem logDeriv_riemannZeta₁_ge_explicit : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 →
    -2 / 3 ≤ (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re := by
  intro σ h1 h3
  obtain ⟨A, B, hA, hB, hv, hd⟩ := riemannZeta₁_real_deriv_explicit h1 h3
  rw [hd.deriv, hv, ← ofReal_div, ofReal_re, le_div_iff₀ (by linarith)]
  nlinarith

/-! ### `ζ₁` on the box `9/10 ≤ Re w ≤ 3`, `|Im w| ≤ 1` -/

/-- `P(x) = ({x}² - {x})/2`, a continuous antiderivative of `{x} - 1/2` (from the right). -/
private def zxaP (x : ℝ) : ℝ := (Int.fract x ^ 2 - Int.fract x) / 2

private lemma zxaP_continuous : Continuous zxaP := by
  have h : Continuous ((fun u : ℝ => (u ^ 2 - u) / 2) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (Continuous.continuousOn (by fun_prop)) (by norm_num)
  exact h

private lemma zxaP_abs_le (x : ℝ) : |zxaP x| ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold zxaP
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

private lemma zxaP_natCast (n : ℕ) : zxaP n = 0 := by simp [zxaP]

private lemma zxaP_hasDerivWithinAt (x : ℝ) :
    HasDerivWithinAt zxaP (Int.fract x - 1 / 2) (Ioi x) x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ⌊x⌋ = n := ⟨_, rfl⟩
  have hq : HasDerivAt (fun y : ℝ => ((y - n) * (y - n) - (y - n)) / 2)
      (Int.fract x - 1 / 2) x := by
    have h0 := (hasDerivAt_id' x).sub_const (n : ℝ)
    have := ((h0.mul h0).sub h0).div_const 2
    convert this using 1
    simp only [Int.fract, hn]; ring
  refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · have : Ico x ((n : ℝ) + 1) ∈ 𝓝[>] x := Ico_mem_nhdsGT (by rw [← hn]; exact Int.lt_floor_add_one x)
    filter_upwards [this] with y hy
    have hf : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨(hn ▸ Int.floor_le x).trans hy.1, hy.2⟩
    simp only [zxaP, Int.fract, hf]; ring
  · simp only [zxaP, Int.fract, hn]; ring

private lemma zxa_integrableOn {c : ℂ} (hc : c.re < -1) {g : ℝ → ℂ} (hg : Measurable g)
    (hb : ∀ t, ‖g t‖ ≤ 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ c * g t) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ c.re) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hc zero_lt_one
  refine hint.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).mul hg.aestronglyMeasurable
    intro t ht
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.2 (zero_lt_one.trans (show (1:ℝ) < t from ht)))).continuousWithinAt
  · have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (hb t)

private lemma zxa_continuousAt_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (y : ℂ) ^ c) x :=
  continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.2 hx)

/-- `R(w) = 1/(2w) + (w+1) ∫₁^∞ P(t) t^{-w-2} dt`. -/
private lemma zxa_R_eq {w : ℂ} (hw : 0 < w.re) :
    zetaFracIntegral w = 1 / (2 * w) +
      (w + 1) * ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-w - 2) * (zxaP t : ℂ) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  set f1 : ℝ → ℂ := fun t => (t : ℂ) ^ (-w - 1) * ((Int.fract t : ℝ) : ℂ) with hf1
  set f2 : ℝ → ℂ := fun t => (t : ℂ) ^ (-w - 2) * (zxaP t : ℂ) with hf2
  have hR : zetaFracIntegral w = ∫ t in Ioi (1:ℝ), f1 t := by
    rw [zetaFracIntegral_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) ≤ t := (zero_lt_one.trans ht).le
    simp only [hf1, smul_eq_mul, Int.fract, natCast_floor_eq_intCast_floor ht0]
  have hi1 : IntegrableOn f1 (Ioi 1) := by
    refine zxa_integrableOn (by simp; linarith) (measurable_ofReal.comp measurable_fract)
      fun t => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  have hi2 : IntegrableOn f2 (Ioi 1) := by
    refine zxa_integrableOn (by simp; linarith)
      (measurable_ofReal.comp zxaP_continuous.measurable) fun t => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [zxaP_abs_le t]
  set g : ℝ → ℂ := fun t => f1 t - (w + 1) * f2 t with hg
  have hig : IntegrableOn g (Ioi 1) := hi1.sub (hi2.const_mul _)
  set F : ℝ → ℂ := fun x => (zxaP x : ℂ) * (x : ℂ) ^ (-w - 1) - (x : ℂ) ^ (-w) / (2 * w) with hF
  have hder : ∀ x : ℝ, 0 < x → HasDerivWithinAt F (g x) (Ioi x) x := by
    intro x hx
    have hsl : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
    have hc1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-w - 1))
        ((-w - 1) * (x : ℂ) ^ (-w - 1 - 1)) x :=
      (hasStrictDerivAt_cpow_const hsl).hasDerivAt.comp_ofReal
    have hc0 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-w)) ((-w) * (x : ℂ) ^ (-w - 1)) x :=
      (hasStrictDerivAt_cpow_const hsl).hasDerivAt.comp_ofReal
    have hP := (zxaP_hasDerivWithinAt x).ofReal_comp
    have := (hP.mul hc1.hasDerivWithinAt).sub (hc0.hasDerivWithinAt.div_const (2 * w))
    convert this using 1
    simp only [hg, hf1, hf2]
    rw [show -w - 1 - 1 = -w - 2 by ring]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn F (Ioi 0) := by
    intro x hx
    exact (((continuous_ofReal.comp zxaP_continuous).continuousAt.mul
      (zxa_continuousAt_cpow hx _)).sub
      ((zxa_continuousAt_cpow hx _).div_const _)).continuousWithinAt
  have hftc : ∀ N : ℕ, 1 ≤ N → ∫ x in (1:ℝ)..N, g x = 1 / (2 * w) - ((N : ℝ) : ℂ) ^ (-w) / (2 * w) := by
    intro N hN
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hN'
      (hcont.mono fun x hx => zero_lt_one.trans_le hx.1)
      (fun x hx => hder x (zero_lt_one.trans hx.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN').2 (hig.mono_set Ioc_subset_Ioi_self))]
    simp only [hF, zxaP_natCast]
    have h1 : zxaP 1 = 0 := by simpa using zxaP_natCast 1
    simp [h1]
    ring
  have hlim1 := intervalIntegral_tendsto_integral_Ioi 1 hig tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => ((N : ℝ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
    refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp, norm_cpow_eq_rpow_re_of_pos hN0, neg_re]
  have hlim2 : Tendsto (fun N : ℕ => ∫ x in (1:ℝ)..N, g x) atTop (𝓝 (1 / (2 * w))) := by
    have h := (tendsto_const_nhds (x := 1 / (2 * w))).sub (hpow.div_const (2 * w))
    rw [zero_div, sub_zero] at h
    exact h.congr' ((eventually_ge_atTop 1).mono fun N hN => (hftc N hN).symm)
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [hg, integral_sub hi1 (hi2.const_mul _), integral_const_mul] at hval
  rw [hR]
  linear_combination hval

private lemma zxa_J_le {w : ℂ} (hw : 0 < w.re) :
    ‖∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-w - 2) * (zxaP t : ℂ)‖ ≤ 1 / (8 * (w.re + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => (1 / 8 : ℝ) * t ^ (-w.re - 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hv : ∫ t in Ioi (1:ℝ), (1 / 8 : ℝ) * t ^ (-w.re - 2) = 1 / (8 * (w.re + 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
      show -w.re - 2 + 1 = -(w.re + 1) by ring]
    have : w.re + 1 ≠ 0 := by linarith
    field_simp
  rw [← hv]
  refine norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht => ?_)
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-w - 2).re = -w.re - 2 := by simp
  rw [hre]
  have := zxaP_abs_le t
  have := Real.rpow_nonneg ht0.le (-w.re - 2)
  nlinarith

theorem norm_riemannZeta₁_ge_box : ∀ w : ℂ, 9 / 10 ≤ w.re → w.re ≤ 3 → |w.im| ≤ 1 →
    1 / 10 ≤ ‖riemannZeta₁ w‖ := by
  intro w h1 h3 him
  have hw : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hJb := zxa_J_le hw
  set J := ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-w - 2) * (zxaP t : ℂ) with hJ
  have hz : riemannZeta₁ w = (w + 1) / 2 - w * (w - 1) * (w + 1) * J := by
    rw [riemannZeta₁_eq_zetaFracIntegral hw, zxa_R_eq hw]; field_simp; ring
  have hn1 : ‖w‖ ≤ w.re + 1 :=
    (norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_pos hw]; linarith)
  have hn2 : ‖w - 1‖ ≤ 3 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    have : |w.re - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hn3 : w.re + 1 ≤ ‖w + 1‖ := by
    have := Complex.re_le_norm (w + 1)
    simpa using this
  have hr1 : 0 < w.re + 1 := by linarith
  have key : ‖w * (w - 1) * (w + 1) * J‖ ≤ 3 / 8 * ‖w + 1‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖w‖ * ‖w - 1‖ * ‖w + 1‖ * ‖J‖
        ≤ (w.re + 1) * 3 * ‖w + 1‖ * (1 / (8 * (w.re + 1))) := by gcongr
      _ = 3 / 8 * ‖w + 1‖ := by field_simp
  have := norm_sub_norm_le ((w + 1) / 2) (w * (w - 1) * (w + 1) * J)
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by simp] at this
  rw [hz]
  linarith

theorem riemannZeta_ne_zero_strip_explicit : ∀ w : ℂ, |w.im| ≤ 1 → 1 - cZetaZFR / 2 ≤ w.re →
    w ≠ 1 → riemannZeta w ≠ 0 := by
  intro w him hre hw1 hz
  have hc : cZetaZFR = 1 / 10 ^ 10 := rfl
  rcases le_or_gt (1 / 2) |w.im| with h | h
  · have hb := riemannZeta_zeroFree_explicit w hz h
    have hl0 : 0 < Real.log (|w.im| + 3) := Real.log_pos (by linarith)
    have hl2 : Real.log (|w.im| + 3) < 2 := by
      have : Real.log (|w.im| + 3) ≤ Real.log 4 :=
        Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 4 < 2 := by
        have := Real.log_two_lt_d9
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      linarith
    have hcp : 0 < cZetaZFR := by rw [hc]; norm_num
    have : cZetaZFR / 2 < cZetaZFR / Real.log (|w.im| + 3) :=
      div_lt_div_of_pos_left hcp hl0 hl2
    linarith
  · exact riemannZeta_ne_zero_low_explicit w (by rw [hc] at hre; linarith) h.le hw1 hz

end RiemannLab
