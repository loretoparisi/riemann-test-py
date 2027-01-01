import RiemannLab.Hardy.Defs

/-!
# Hardy's theorem: the theta part of `hardyG` at the cusp `z = π/4`

* `differentiableOn_hardyGTheta`, `differentiableOn_hardyG`: holomorphy on `|Re z| < π/4`.
* `tendsto_iteratedDeriv_hardyGTheta_cusp`: every derivative of `hardyGTheta` tends to `0` as
  `z = φ ↑ π/4` along the real axis.

Proof of the cusp limit: with `τ = I e^{2iz}` and `u = τ + 1`, the shift `τ ↦ τ + 1` turns
`θ₂(0, τ)` into `θ₂(1/2, u)`, and the functional equation gives
`θ(τ) = (-I u)^{-1/2} e^{-πi/(4u)} θ₂(1/(2u), -1/u)`, whose size is
`≲ (1 + 1/|u|) e^{-π Im(-1/u)/4}`. Near `φ = π/4 - ε` we have `u ≈ -2i(w - ε)`, hence
`Im(-1/u) ≥ 1/(9ε)`; Cauchy's estimate on a circle of radius `ε/4` finishes.
-/

open Complex Filter Topology Metric Set
open scoped Real

noncomputable section

namespace RiemannLab

/-- Shifting `τ` by `1` turns the theta constant into the half-characteristic theta value. -/
theorem hardy_jacobiTheta₂_zero_sub_one (u : ℂ) :
    jacobiTheta₂ 0 (u - 1) = jacobiTheta₂ (1 / 2) u := by
  unfold jacobiTheta₂
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self n
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-r, ?_⟩
  have hr' : ((n : ℂ) * (n + 1)) = (r : ℂ) + r := by exact_mod_cast hr
  push_cast
  linear_combination (-(π : ℂ) * I) * hr'

/-- The constant bounding the tail theta series. -/
def hardyThetaTailConst : ℝ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖

theorem hardy_summable_tail :
    Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-I / 2) I‖) :=
  summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp))

theorem hardyThetaTailConst_nonneg : 0 ≤ hardyThetaTailConst :=
  tsum_nonneg fun _ => norm_nonneg _

/-- Tail bound: for `Y = Im(-1/u) ≥ 1`,
`‖e^{-πi/(4u)} θ₂(1/(2u), -1/u)‖ ≤ K e^{-π Y / 4}`. -/
theorem hardy_norm_tail_le (u : ℂ) (hY : 1 ≤ (-1 / u).im) :
    ‖cexp (-π * I * (1 / 2 : ℂ) ^ 2 / u) * jacobiTheta₂ ((1 / 2 : ℂ) / u) (-1 / u)‖ ≤
      hardyThetaTailConst * Real.exp (-π * (-1 / u).im / 4) := by
  set σ : ℂ := -1 / u with hσ
  have h1 : (1 / 2 : ℂ) / u = -σ / 2 := by rw [hσ]; ring
  have h2 : -π * I * (1 / 2 : ℂ) ^ 2 / u = (π / 4 : ℂ) * I * σ := by rw [hσ]; ring
  rw [h1, h2, norm_mul, mul_comm]
  have hσpos : 0 < σ.im := by linarith
  have hexp : ‖cexp ((π / 4 : ℂ) * I * σ)‖ = Real.exp (-π * σ.im / 4) := by
    rw [Complex.norm_exp]
    congr 1
    have : ((π / 4 : ℂ) * I * σ) = ((π / 4 : ℝ) : ℂ) * (I * σ) := by push_cast; ring
    rw [this, re_ofReal_mul]
    simp
    ring
  rw [hexp]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-σ / 2) σ‖) :=
    summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff _ _).mpr hσpos)
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) hardy_summable_tail)
  rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, Real.exp_le_exp]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
    have : (0 : ℤ) ≤ n ^ 2 - n := by
      rcases le_or_gt n 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast this
  have e1 : (-σ / 2).im = -σ.im / 2 := by simp [neg_div]
  have e2 : (-I / 2).im = -1 / 2 := by simp [neg_div]
  rw [e1, e2, I_im]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hn) (sub_nonneg.2 hY)]

/-- `1 / √t ≤ 1 + 1 / t` for `t > 0`. -/
theorem hardy_one_div_rpow_half_le {t : ℝ} (ht : 0 < t) :
    1 / t ^ (1 / 2 : ℝ) ≤ 1 + 1 / t := by
  rw [← Real.sqrt_eq_rpow]
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht
  have hst : s ^ 2 = t := Real.sq_sqrt ht.le
  rw [← hst]
  rcases le_total 1 s with h | h
  · have : 1 / s ≤ 1 := (div_le_one hs0).mpr h
    have : 0 ≤ 1 / s ^ 2 := by positivity
    linarith
  · have h2 : s ^ 2 ≤ s := by nlinarith
    have : 1 / s ≤ 1 / s ^ 2 := one_div_le_one_div_of_le (by positivity) h2
    linarith

/-- Bound on `θ(τ)` near the cusp `τ = -1`, in terms of `u = τ + 1`. -/
theorem hardy_norm_jacobiTheta_le (τ : ℂ) (hY : 1 ≤ (-1 / (τ + 1)).im) :
    ‖jacobiTheta τ‖ ≤ (1 + 1 / ‖τ + 1‖) * (hardyThetaTailConst *
      Real.exp (-π * (-1 / (τ + 1)).im / 4)) := by
  set u := τ + 1 with hu
  have hu0 : u ≠ 0 := by
    rintro h
    rw [h] at hY
    simp at hY
    linarith
  have hτ : τ = u - 1 := by rw [hu]; ring
  rw [jacobiTheta_eq_jacobiTheta₂, hτ, hardy_jacobiTheta₂_zero_sub_one,
    jacobiTheta₂_functional_equation, mul_assoc, norm_mul]
  refine mul_le_mul ?_ (hardy_norm_tail_le u hY) (norm_nonneg _) (by positivity)
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_div, norm_one, norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul]
  exact hardy_one_div_rpow_half_le (norm_pos_iff.mpr hu0)

/-- Geometry at the cusp: for `z = π/4 - ε + w`, `‖w‖ ≤ ε/4`, `u = I e^{2iz} + 1` satisfies
`ε ≤ ‖u‖` and `1/(9ε) ≤ Im(-1/u)`. -/
theorem hardy_cusp_geometry {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) {w : ℂ}
    (hw : ‖w‖ ≤ ε / 4) :
    ε ≤ ‖I * cexp (2 * I * ((π / 4 - ε : ℝ) + w)) + 1‖ ∧
      1 / (9 * ε) ≤ (-1 / (I * cexp (2 * I * ((π / 4 - ε : ℝ) + w)) + 1)).im := by
  set x : ℂ := 2 * I * (w - ε) with hx
  have hsplit : I * cexp (2 * I * ((π / 4 - ε : ℝ) + w)) + 1 = 1 - cexp x := by
    have : 2 * I * ((π / 4 - ε : ℝ) + w) = (π / 2 : ℂ) * I + x := by
      rw [hx]; push_cast; ring
    rw [this, Complex.exp_add]
    have hI : cexp ((π / 2 : ℂ) * I) = I := by
      exact_mod_cast Complex.exp_pi_div_two_mul_I
    rw [hI]
    ring_nf
    rw [I_sq]
    ring
  rw [hsplit]
  set u : ℂ := 1 - cexp x with hu
  have hxn : ‖x‖ ≤ 5 * ε / 2 := by
    rw [hx, norm_mul, norm_mul, norm_I, Complex.norm_two]
    have : ‖w - (ε : ℂ)‖ ≤ ‖w‖ + ε := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg w]
  have hx1 : ‖x‖ ≤ 1 := by linarith
  set E : ℂ := cexp x - 1 - x with hE
  have hEn : ‖E‖ ≤ ‖x‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hx1
  have hEn' : ‖E‖ ≤ ε / 2 := by
    have : ‖x‖ ^ 2 ≤ (5 * ε / 2) ^ 2 := by gcongr
    nlinarith
  have huE : u = -x - E := by rw [hu, hE]; ring
  have hxim : x.im = 2 * (w.re - ε) := by rw [hx]; simp
  have hwre : w.re ≤ ε / 4 := (Complex.re_le_norm w).trans hw
  have hEim : E.im ≤ ‖E‖ := (le_abs_self _).trans (Complex.abs_im_le_norm E)
  have huim : ε ≤ u.im := by
    rw [huE, sub_im, neg_im, hxim]
    linarith
  have hun : ‖u‖ ≤ 3 * ε := by
    rw [huE]
    calc ‖-x - E‖ ≤ ‖-x‖ + ‖E‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖E‖ := by rw [norm_neg]
      _ ≤ 3 * ε := by linarith
  have hunorm : ε ≤ ‖u‖ := huim.trans (Complex.im_le_norm u)
  refine ⟨hunorm, ?_⟩
  have hY : (-1 / u).im = u.im / ‖u‖ ^ 2 := by
    rw [neg_div, neg_im, one_div, inv_im, Complex.sq_norm]
    ring
  rw [hY]
  have hupos : 0 < ‖u‖ := hε.trans_le hunorm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖u‖ ^ 2 ≤ 9 * ε ^ 2 := by nlinarith
  nlinarith


/-- On the strip, `I e^{2iz}` lies in the upper half-plane. -/
theorem hardy_im_pos_of_mem_strip {z : ℂ} (hz : z ∈ hardyStrip) :
    0 < (I * cexp (2 * I * z)).im := by
  have hz' : |z.re| < π / 4 := hz
  rw [I_mul_im, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have : (2 * I * z).im = 2 * z.re := by simp
    rw [this]; linarith [neg_abs_le z.re]
  · have : (2 * I * z).im = 2 * z.re := by simp
    rw [this]; linarith [le_abs_self z.re]

theorem differentiableAt_hardyGTheta {z : ℂ} (hz : z ∈ hardyStrip) :
    DifferentiableAt ℂ hardyGTheta z := by
  have h : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta (I * cexp (2 * I * z))) z :=
    DifferentiableAt.comp (g := jacobiTheta) z
      (differentiableAt_jacobiTheta (hardy_im_pos_of_mem_strip hz)) (by fun_prop)
  unfold hardyGTheta hardyTheta
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cexp (I * z / 2)) z).mul h

theorem differentiableOn_hardyGTheta : DifferentiableOn ℂ hardyGTheta hardyStrip :=
  fun _ hz => (differentiableAt_hardyGTheta hz).differentiableWithinAt

theorem differentiableOn_hardyG : DifferentiableOn ℂ hardyG hardyStrip := by
  intro z hz
  have h1 := differentiableAt_hardyGTheta hz
  have h2 : hardyG = fun z => hardyGTheta z - 2 * Complex.cos (z / 2) := by
    funext z; rfl
  rw [h2]
  exact (h1.sub (by fun_prop)).differentiableWithinAt

/-- Supremum bound for `hardyGTheta` on the disc of radius `ε/4` around `π/4 - ε`. -/
theorem hardy_norm_hardyGTheta_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) {w : ℂ}
    (hw : ‖w‖ ≤ ε / 4) :
    ‖hardyGTheta ((π / 4 - ε : ℝ) + w)‖ ≤
      Real.exp 1 * ((1 + 1 / ε) * (hardyThetaTailConst * Real.exp (-(π / 36) * (1 / ε)))) := by
  obtain ⟨h1, h2⟩ := hardy_cusp_geometry hε hε' hw
  set z : ℂ := (π / 4 - ε : ℝ) + w
  have hY : 1 ≤ (-1 / (I * cexp (2 * I * z) + 1)).im := by
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity)]; linarith
  unfold hardyGTheta hardyTheta
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
  · rw [Complex.norm_exp, Real.exp_le_exp]
    have : (I * z / 2).re = -(z.im / 2) := by simp; ring
    rw [this]
    have : z.im = w.im := by simp [z]
    rw [this]
    have := (Complex.abs_im_le_norm w)
    have := neg_abs_le w.im
    linarith
  refine (hardy_norm_jacobiTheta_le _ hY).trans ?_
  have hu : 0 < ‖I * cexp (2 * I * z) + 1‖ := hε.trans_le h1
  refine mul_le_mul ?_ ?_ (by
    exact mul_nonneg hardyThetaTailConst_nonneg (Real.exp_pos _).le) (by positivity)
  · have : 1 / ‖I * cexp (2 * I * z) + 1‖ ≤ 1 / ε := one_div_le_one_div_of_le hε h1
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hardyThetaTailConst_nonneg
    rw [Real.exp_le_exp]
    have : 1 / (9 * ε) = (1 / 9) * (1 / ε) := by field_simp
    rw [this] at h2
    nlinarith [Real.pi_pos]

/-- Cauchy's estimate at `φ = π/4 - ε`. -/
theorem hardy_norm_iteratedDeriv_hardyGTheta_le (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 20) :
    ‖iteratedDeriv m hardyGTheta ((π / 4 - ε : ℝ) : ℂ)‖ ≤
      m.factorial * (Real.exp 1 * ((1 + 1 / ε) * (hardyThetaTailConst *
        Real.exp (-(π / 36) * (1 / ε))))) / (ε / 4) ^ m := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by positivity) ?_ ?_
  · refine differentiableOn_hardyGTheta.diffContOnCl_ball ?_
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre := (Complex.abs_re_le_norm (z - ((π / 4 - ε : ℝ) : ℂ))).trans hz
    rw [sub_re, ofReal_re, abs_le] at hre
    show |z.re| < π / 4
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_gt_three]
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    have := hardy_norm_hardyGTheta_le hε hε' (w := z - ((π / 4 - ε : ℝ) : ℂ)) hz.le
    simpa using this

/-- The majorant, as a function of `y = 1/ε`. -/
theorem hardy_tendsto_majorant (m : ℕ) :
    Tendsto (fun y : ℝ => m.factorial * 4 ^ m * Real.exp 1 * hardyThetaTailConst *
      (y ^ m * Real.exp (-(π / 36) * y) + y ^ (m + 1) * Real.exp (-(π / 36) * y)))
      atTop (𝓝 0) := by
  have hb : 0 < π / 36 := by positivity
  have t1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (π / 36) hb
  have t2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + 1 : ℕ) : ℝ) (π / 36) hb
  have t := (t1.add t2).const_mul (m.factorial * 4 ^ m * Real.exp 1 * hardyThetaTailConst)
  rw [add_zero, mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [Real.rpow_natCast, Real.rpow_natCast]

theorem tendsto_iteratedDeriv_hardyGTheta_cusp (m : ℕ) :
    Filter.Tendsto (fun φ : ℝ => iteratedDeriv m hardyGTheta (φ : ℂ))
      (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds 0) := by
  have hε : Tendsto (fun φ : ℝ => π / 4 - φ) (𝓝[<] (π / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun φ : ℝ => π / 4 - φ) (𝓝 (π / 4)) (𝓝 (π / 4 - π / 4)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      simpa [sub_pos] using hφ
  have hy := (hardy_tendsto_majorant m).comp (tendsto_inv_nhdsGT_zero.comp hε)
  refine squeeze_zero_norm' ?_ hy
  have hlt : π / 4 - 1 / 20 < π / 4 := by linarith
  filter_upwards [Ioo_mem_nhdsLT hlt] with φ hφ
  have he0 : 0 < π / 4 - φ := by linarith [hφ.2]
  have he1 : π / 4 - φ ≤ 1 / 20 := by linarith [hφ.1]
  have key := hardy_norm_iteratedDeriv_hardyGTheta_le m he0 he1
  have hφ' : ((π / 4 - (π / 4 - φ) : ℝ) : ℂ) = (φ : ℂ) := by push_cast; ring
  rw [hφ'] at key
  refine key.trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  set ε := π / 4 - φ
  rw [div_eq_mul_inv _ ((ε / 4) ^ m), div_pow, inv_div, div_eq_mul_inv ((4 : ℝ) ^ m), ← inv_pow,
    one_div]
  ring

end RiemannLab

end
