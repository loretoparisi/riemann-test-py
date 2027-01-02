import RiemannLab.HardyChi4.Defs
import RiemannLab.Hardy.ThetaCusp

/-!
# Hardy's theorem for `L(s, χ₋₄)`: holomorphy of `hardyChi4G` and its cusp at `z = π/4`

* `differentiableOn_hardyChi4G`: `hardyChi4G` is holomorphic on the strip `|Re z| < π/4`.
* `tendsto_iteratedDeriv_hardyChi4G_cusp`: every derivative of `hardyChi4G` tends to `0` as
  `z = φ ↑ π/4` along the real axis.

Proof of the cusp limit. With `w = e^{2iz}` and `u = I w + 1`, the termwise identity
`(4n+1)² ≡ 1 mod 8` gives `ψ(w) = e^{-iπ/4} θ₂''(1/4, 4u)` (Mathlib's `jacobiTheta₂''`), and the
functional equation `jacobiTheta₂'_functional_equation'` gives
`‖θ₂''(1/4, σ)‖ ≤ ‖σ‖^{-3/2} ‖θ₂'(1/4, -1/σ)‖`. The sum `θ₂'(1/4, τ')` has no `n = 0` term, so it
is `≤ K e^{-π (Im τ' - 1)}` for `Im τ' ≥ 1`. The cusp geometry `hardy_cusp_geometry` (from the ζ
version) gives `Im(-1/(4u)) ≥ 1/(36ε)` on the disc of radius `ε/4` around `π/4 - ε`; Cauchy's
estimate finishes.
-/

open Complex Filter Topology Metric Set
open scoped Real

noncomputable section

namespace RiemannLab

/-! ### Holomorphy -/

/-- Pointwise bound for the terms of `chi4Psi` on `T ≤ Re w`. -/
theorem hchi4C_term_le (n : ℤ) {T : ℝ} (hT : 0 < T) {w : ℂ} (hw : T ≤ w.re) :
    ‖((n : ℂ) + 1 / 4) * cexp (-4 * π * ((n : ℂ) + 1 / 4) ^ 2 * w)‖ ≤
      (|(n : ℝ)| ^ 1 + |(n : ℝ)| ^ 0) *
        Real.exp (-π * ((4 * T) * (n : ℝ) ^ 2 - 2 * T * |(n : ℝ)|)) := by
  have h1 : ((n : ℂ) + 1 / 4) = (((n : ℝ) + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (-4 * π * ((n : ℂ) + 1 / 4) ^ 2 * w) =
      ((-4 * π * ((n : ℝ) + 1 / 4) ^ 2 : ℝ) : ℂ) * w := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_exp, re_ofReal_mul, h1, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · rw [pow_one, pow_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  · rw [Real.exp_le_exp]
    have hsq : (0 : ℝ) ≤ ((n : ℝ) + 1 / 4) ^ 2 := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hw hsq
    have h3 := neg_abs_le (n : ℝ)
    have h4 : -(T * |(n : ℝ)|) ≤ T * n := by nlinarith
    have key : 4 * T * (n : ℝ) ^ 2 - 2 * T * |(n : ℝ)| ≤ 4 * (((n : ℝ) + 1 / 4) ^ 2 * w.re) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key Real.pi_pos.le]

theorem hchi4C_differentiableOn_chi4Psi : DifferentiableOn ℂ chi4Psi {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  have hT : 0 < w₀.re / 2 := by have : 0 < w₀.re := hw₀; linarith
  set T := w₀.re / 2 with hTdef
  have hU : IsOpen {w : ℂ | T < w.re} := isOpen_lt continuous_const continuous_re
  have hs1 := summable_pow_mul_jacobiTheta₂_term_bound T (by positivity : 0 < 4 * T) 1
  have hs0 := summable_pow_mul_jacobiTheta₂_term_bound T (by positivity : 0 < 4 * T) 0
  have hd : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℤ, ((n : ℂ) + 1 / 4) * cexp (-4 * π * ((n : ℂ) + 1 / 4) ^ 2 * w))
      {w : ℂ | T < w.re} := by
    refine differentiableOn_tsum_of_summable_norm (hs1.add hs0) (fun n => ?_) hU
      (fun n w hw => ?_)
    · exact (by fun_prop : Differentiable ℂ
        (fun w : ℂ => ((n : ℂ) + 1 / 4) * cexp (-4 * π * ((n : ℂ) + 1 / 4) ^ 2 * w))).differentiableOn
    · refine (hchi4C_term_le n hT (le_of_lt hw)).trans (le_of_eq ?_)
      simp only [Int.cast_abs]
      ring
  have hmem : w₀ ∈ {w : ℂ | T < w.re} := by
    show T < w₀.re
    have : 0 < w₀.re := hw₀
    linarith
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

theorem hchi4C_differentiableAt {z : ℂ} (hz : z ∈ hardyStrip) :
    DifferentiableAt ℂ hardyChi4G z := by
  have hre : 0 < (cexp (2 * I * z)).re := by
    have := hardy_im_pos_of_mem_strip hz
    rwa [I_mul_im] at this
  have hψ : DifferentiableAt ℂ chi4Psi (cexp (2 * I * z)) :=
    (hchi4C_differentiableOn_chi4Psi _ hre).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hre)
  have h : DifferentiableAt ℂ (fun z : ℂ => chi4Psi (cexp (2 * I * z))) z :=
    DifferentiableAt.comp (g := chi4Psi) z hψ (by fun_prop)
  unfold hardyChi4G
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 4 * cexp (3 * I * z / 2)) z).mul h

theorem differentiableOn_hardyChi4G : DifferentiableOn ℂ hardyChi4G hardyStrip :=
  fun _ hz => (hchi4C_differentiableAt hz).differentiableWithinAt

/-! ### `ψ` as a theta value and its functional equation -/

/-- Series for `θ₂''(1/4, τ)`. -/
theorem hchi4C_hasSum_theta'' {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => ((n : ℂ) + 1 / 4) * cexp (π * I * τ * ((n : ℂ) + 1 / 4) ^ 2))
      (HurwitzZeta.jacobiTheta₂'' (1 / 4) τ) := by
  have h1 := hasSum_jacobiTheta₂'_term (1 / 4 * τ) hτ
  have h2 := hasSum_jacobiTheta₂_term (1 / 4 * τ) hτ
  have h := ((h1.div_const (2 * π * I)).add (h2.mul_left (1 / 4))).mul_left
    (cexp (π * I * (1 / 4) ^ 2 * τ))
  unfold HurwitzZeta.jacobiTheta₂''
  convert h using 1
  funext n
  have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have he : cexp (π * I * τ * ((n : ℂ) + 1 / 4) ^ 2) =
      cexp (π * I * (1 / 4) ^ 2 * τ) *
        cexp (2 * π * I * n * (1 / 4 * τ) + π * I * n ^ 2 * τ) := by
    rw [← Complex.exp_add]; ring_nf
  rw [he]
  simp only [jacobiTheta₂'_term, jacobiTheta₂_term]
  field_simp

/-- `ψ(w) = e^{-iπ/4} θ₂''(1/4, 4(Iw + 1))` for `Re w > 0`. -/
theorem hchi4C_chi4Psi_eq {w : ℂ} (hw : 0 < w.re) :
    chi4Psi w = cexp (-(π / 4) * I) *
      HurwitzZeta.jacobiTheta₂'' (1 / 4) (4 * (I * w + 1)) := by
  have hτ : 0 < (4 * (I * w + 1)).im := by simp; linarith
  have h := (hchi4C_hasSum_theta'' hτ).mul_left (cexp (-(π / 4) * I))
  rw [← h.tsum_eq]
  unfold chi4Psi
  refine tsum_congr fun n => ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(2 * n ^ 2 + n), ?_⟩
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Functional equation bound: `‖θ₂''(1/4, σ)‖ ≤ ‖θ₂'(1/4, -1/σ)‖ ‖σ‖^{-3/2}`. -/
theorem hchi4C_norm_theta''_le {σ : ℂ} (hσ : σ ≠ 0) :
    ‖HurwitzZeta.jacobiTheta₂'' (1 / 4) σ‖ ≤
      ‖jacobiTheta₂' (1 / 4) (-1 / σ)‖ * (‖σ‖⁻¹) ^ (3 / 2 : ℝ) := by
  have h := HurwitzZeta.jacobiTheta₂'_functional_equation' (1 / 4) (-1 / σ)
  have hs : -1 / (-1 / σ) = σ := by field_simp
  rw [hs] at h
  have hX : ‖(-I * (-1 / σ)) ^ (3 / 2 : ℂ)‖ = (‖σ‖⁻¹) ^ (3 / 2 : ℝ) := by
    have : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_real]
    congr 1
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_div, norm_neg, norm_one, one_div]
  have hXpos : 0 < (‖σ‖⁻¹) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hσ)) _
  set X := (‖σ‖⁻¹) ^ (3 / 2 : ℝ)
  have hn : ‖jacobiTheta₂' (1 / 4) (-1 / σ)‖ =
      2 * π / X * ‖HurwitzZeta.jacobiTheta₂'' (1 / 4) σ‖ := by
    rw [h, norm_mul, norm_div, hX]
    congr 2
    rw [norm_mul, norm_neg, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hn]
  have hpi : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  set A := ‖HurwitzZeta.jacobiTheta₂'' (1 / 4) σ‖
  have hA : 0 ≤ A := norm_nonneg _
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hXpos.ne']
  nlinarith

/-! ### Tail bound for `θ₂'(1/4, τ')` -/

/-- The constant bounding the dual series. -/
def hchi4C_K : ℝ := ∑' n : ℤ, ‖jacobiTheta₂'_term n (1 / 4) I‖

theorem hchi4C_summable_K : Summable (fun n : ℤ => ‖jacobiTheta₂'_term n (1 / 4) I‖) :=
  summable_norm_iff.mpr ((summable_jacobiTheta₂'_term_iff _ _).mpr (by simp))

theorem hchi4C_K_nonneg : 0 ≤ hchi4C_K := tsum_nonneg fun _ => norm_nonneg _

theorem hchi4C_norm_theta'_le {τ : ℂ} (hY : 1 ≤ τ.im) :
    ‖jacobiTheta₂' (1 / 4) τ‖ ≤ hchi4C_K * Real.exp (-π * (τ.im - 1)) := by
  have hpos : 0 < τ.im := by linarith
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂'_term n (1 / 4) τ‖) :=
    summable_norm_iff.mpr ((summable_jacobiTheta₂'_term_iff _ _).mpr hpos)
  unfold jacobiTheta₂' hchi4C_K
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => ?_) (hchi4C_summable_K.mul_right _))
  have hA : ∀ σ : ℂ, ‖jacobiTheta₂'_term n (1 / 4) σ‖ = ‖(2 * π * I * n : ℂ)‖ *
      Real.exp (-π * n ^ 2 * σ.im - 2 * π * n * (1 / 4 : ℂ).im) := fun σ => by
    rw [jacobiTheta₂'_term, norm_mul, norm_jacobiTheta₂_term]
  rw [hA, hA]
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : ‖(2 * π * I * ((0 : ℤ) : ℂ) : ℂ)‖ = 0 := by simp
    rw [h0, zero_mul, zero_mul, zero_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (2 * π * I * n : ℂ))).trans_eq
    (mul_assoc _ _ _).symm
  rw [← Real.exp_add, Real.exp_le_exp]
  have e1 : (1 / 4 : ℂ).im = 0 := by norm_num
  rw [e1, I_im, mul_zero, sub_zero, sub_zero]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ n ^ 2 := by
      rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
    exact_mod_cast h1
  set N : ℝ := (n : ℝ) ^ 2
  have hprod := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn1)) (sub_nonneg.2 hY)
  nlinarith

/-! ### Bound near the cusp and Cauchy's estimate -/

/-- The constant in the sup bound. -/
def hchi4C_M : ℝ := 4 * Real.exp 1 * (hchi4C_K * Real.exp π)

theorem hchi4C_M_nonneg : 0 ≤ hchi4C_M := by
  unfold hchi4C_M
  have := hchi4C_K_nonneg
  positivity

theorem hchi4C_mem_strip {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 20) {z : ℂ}
    (hz : ‖z - ((π / 4 - ε : ℝ) : ℂ)‖ ≤ ε / 4) : z ∈ hardyStrip := by
  have hre := (Complex.abs_re_le_norm (z - ((π / 4 - ε : ℝ) : ℂ))).trans hz
  rw [sub_re, ofReal_re, abs_le] at hre
  show |z.re| < π / 4
  rw [abs_lt]
  constructor <;> nlinarith [Real.pi_gt_three]

/-- Supremum bound for `hardyChi4G` on the disc of radius `ε/4` around `π/4 - ε`. -/
theorem hchi4C_norm_G_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 40) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ ε / 4) :
    ‖hardyChi4G ((π / 4 - ε : ℝ) + ξ)‖ ≤
      hchi4C_M * ((ε⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(π / 36) * ε⁻¹)) := by
  obtain ⟨h1, h2⟩ := hardy_cusp_geometry hε (by linarith) hξ
  set z : ℂ := (π / 4 - ε : ℝ) + ξ with hzdef
  have hzs : z ∈ hardyStrip :=
    hchi4C_mem_strip hε (by linarith) (z := z) (by simpa [hzdef] using hξ)
  have hre : 0 < (cexp (2 * I * z)).re := by
    have := hardy_im_pos_of_mem_strip hzs
    rwa [I_mul_im] at this
  set u : ℂ := I * cexp (2 * I * z) + 1 with hu
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have h4u : (4 * u) ≠ 0 := mul_ne_zero (by norm_num) hu0
  have hY : (-1 / (4 * u)).im = (-1 / u).im / 4 := by
    have : -1 / (4 * u) = (-1 / u) * ((1 / 4 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [this, mul_im, ofReal_re, ofReal_im]; ring
  have hY1 : (1 / (36 * ε)) ≤ (-1 / (4 * u)).im := by
    rw [hY]
    have : 1 / (36 * ε) = 1 / (9 * ε) / 4 := by field_simp; ring
    rw [this]; linarith
  have hY1' : 1 ≤ (-1 / (4 * u)).im := by
    refine le_trans ?_ hY1
    rw [le_div_iff₀ (by positivity)]; linarith
  -- the theta factor
  have hψ : ‖chi4Psi (cexp (2 * I * z))‖ ≤
      hchi4C_K * Real.exp π * ((ε⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(π / 36) * ε⁻¹)) := by
    rw [hchi4C_chi4Psi_eq hre, norm_mul]
    have hc : ‖cexp (-(π / 4) * I)‖ = 1 := by
      have : (-(π / 4) * I : ℂ) = ((-(π / 4) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hc, one_mul]
    refine (hchi4C_norm_theta''_le h4u).trans ?_
    have ht := hchi4C_norm_theta'_le hY1'
    have hr : (‖4 * u‖⁻¹) ^ (3 / 2 : ℝ) ≤ (ε⁻¹) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      refine inv_anti₀ hε ?_
      rw [norm_mul]; norm_num; linarith
    have hexp : Real.exp (-π * ((-1 / (4 * u)).im - 1)) ≤
        Real.exp π * Real.exp (-(π / 36) * ε⁻¹) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : 1 / (36 * ε) = (1 / 36) * ε⁻¹ := by field_simp
      rw [this] at hY1
      nlinarith [Real.pi_pos]
    have hK := hchi4C_K_nonneg
    calc ‖jacobiTheta₂' (1 / 4) (-1 / (4 * u))‖ * (‖4 * u‖⁻¹) ^ (3 / 2 : ℝ)
        ≤ (hchi4C_K * (Real.exp π * Real.exp (-(π / 36) * ε⁻¹))) * (ε⁻¹) ^ (3 / 2 : ℝ) := by
          refine mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hexp hK)) hr
            (by positivity) (by positivity)
      _ = hchi4C_K * Real.exp π * ((ε⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(π / 36) * ε⁻¹)) := by
          ring
  -- the elementary factor
  have hpre : ‖4 * cexp (3 * I * z / 2)‖ ≤ 4 * Real.exp 1 := by
    rw [norm_mul, Complex.norm_exp]
    norm_num
    have hzi : z.im = ξ.im := by simp [hzdef]
    rw [hzi]
    have := Complex.abs_im_le_norm ξ
    have := neg_abs_le ξ.im
    linarith
  unfold hardyChi4G
  rw [norm_mul]
  calc ‖4 * cexp (3 * I * z / 2)‖ * ‖chi4Psi (cexp (2 * I * z))‖
      ≤ (4 * Real.exp 1) *
        (hchi4C_K * Real.exp π * ((ε⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(π / 36) * ε⁻¹))) :=
        mul_le_mul hpre hψ (norm_nonneg _) (by positivity)
    _ = _ := by unfold hchi4C_M; ring

/-- Cauchy's estimate at `φ = π/4 - ε`. -/
theorem hchi4C_norm_iteratedDeriv_le (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 40) :
    ‖iteratedDeriv m hardyChi4G ((π / 4 - ε : ℝ) : ℂ)‖ ≤
      m.factorial * (hchi4C_M * ((ε⁻¹) ^ (3 / 2 : ℝ) * Real.exp (-(π / 36) * ε⁻¹))) /
        (ε / 4) ^ m := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by positivity) ?_ ?_
  · refine differentiableOn_hardyChi4G.diffContOnCl_ball ?_
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hchi4C_mem_strip hε (by linarith) hz
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    have := hchi4C_norm_G_le hε hε' (ξ := z - ((π / 4 - ε : ℝ) : ℂ)) hz.le
    simpa using this

/-- The majorant, as a function of `y = 1/ε`. -/
theorem hchi4C_tendsto_majorant (m : ℕ) :
    Tendsto (fun y : ℝ => m.factorial * 4 ^ m * hchi4C_M *
      (y ^ ((m : ℝ) + 3 / 2) * Real.exp (-(π / 36) * y))) atTop (𝓝 0) := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) + 3 / 2) (π / 36)
    (by positivity)).const_mul (m.factorial * 4 ^ m * hchi4C_M)
  rw [mul_zero] at t
  exact t

theorem tendsto_iteratedDeriv_hardyChi4G_cusp (m : ℕ) :
    Filter.Tendsto (fun φ : ℝ => iteratedDeriv m hardyChi4G (φ : ℂ))
      (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds 0) := by
  have hε : Tendsto (fun φ : ℝ => π / 4 - φ) (𝓝[<] (π / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun φ : ℝ => π / 4 - φ) (𝓝 (π / 4)) (𝓝 (π / 4 - π / 4)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      simpa [sub_pos] using hφ
  have hy := (hchi4C_tendsto_majorant m).comp (tendsto_inv_nhdsGT_zero.comp hε)
  refine squeeze_zero_norm' ?_ hy
  have hlt : π / 4 - 1 / 40 < π / 4 := by linarith
  filter_upwards [Ioo_mem_nhdsLT hlt] with φ hφ
  have he0 : 0 < π / 4 - φ := by linarith [hφ.2]
  have he1 : π / 4 - φ ≤ 1 / 40 := by linarith [hφ.1]
  have key := hchi4C_norm_iteratedDeriv_le m he0 he1
  have hφ' : ((π / 4 - (π / 4 - φ) : ℝ) : ℂ) = (φ : ℂ) := by push_cast; ring
  rw [hφ'] at key
  refine key.trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  set ε := π / 4 - φ
  have hy0 : 0 < ε⁻¹ := inv_pos.mpr he0
  rw [Real.rpow_add hy0, Real.rpow_natCast]
  rw [div_pow, inv_pow]
  field_simp

end RiemannLab

end
