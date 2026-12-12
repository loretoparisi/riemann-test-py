import RiemannLab.InvLBound
import RiemannLab.GRHToNorm

/-!
# A polynomial bound for `1/L(w, χ)` on a zero-free half-plane `Re w > θ`

Generalises `norm_inv_LFunction_le` (InvLBound.lean) from GRH (zero-free on `Re w > 1/2`) to an
arbitrary zero-free half-plane `Re w > θ` with `0 ≤ θ < 1`. The proof is the same
Borel–Carathéodory argument, on the disc centred at `4 + it` of radius `R = 4 - θ - d/2`
(points of that disc have `Re z > θ + d/2 > 0`).

Also: `H χ` is holomorphic on the strip `-1 < Re s < (1 - θ)/2` (`differentiableOn_H_of_zeroFree`).
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped LSeries.notation ArithmeticFunction.Moebius

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `L(·, χ)` has no zeros on the half-plane `Re w > θ`. -/
def ZeroFreeRe (χ : DirichletCharacter ℂ N) (θ : ℝ) : Prop :=
  ∀ w : ℂ, θ < w.re → LFunction χ w ≠ 0

lemma zeroFreeRe_of_GRH (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) :
    ZeroFreeRe χ (1 / 2) := fun _ hw => LFunction_ne_zero_of_GRH χ hχ hGRH hw

lemma ZeroFreeRe.mono {χ : DirichletCharacter ℂ N} {θ θ' : ℝ} (h : ZeroFreeRe χ θ)
    (hθ : θ ≤ θ') : ZeroFreeRe χ θ' := fun w hw => h w (lt_of_le_of_lt hθ hw)

/-- **Polynomial bound for `1/L` on a zero-free half-plane.** If `L(·, χ)` has no zeros on
`Re w > θ` with `0 ≤ θ < 1`, then for `0 < d ≤ 1` there are `C, K ≥ 0` with
`|1/L(w, χ)| ≤ C (|Im w| + 8)^K` whenever `θ + d ≤ Re w ≤ 3`. -/
theorem norm_inv_LFunction_le_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ, θ + d ≤ w.re → w.re ≤ 3 →
      ‖(LFunction χ w)⁻¹‖ ≤ C * (|w.im| + 8) ^ K := by
  set Z4 := Z (3 / 2) with hZ4
  set c1 : ℝ := 1 + |Real.log Z4| + Real.pi with hc1
  set K : ℝ := 32 / d with hK
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  refine ⟨Real.exp (16 / d * c1) * (2 * N / d) ^ K, K, by positivity, by positivity, ?_⟩
  intro w hw1 hw3
  set t := w.im with ht
  set w0 : ℂ := 4 + t * I with hw0
  set R : ℝ := 4 - θ - d / 2 with hR
  have hRpos : 0 < R := by linarith
  have hw0re : w0.re = 4 := by simp [hw0]
  have hw0im : w0.im = t := by simp [hw0]
  have hw0norm : ‖w0‖ ≤ 4 + |t| := by
    calc ‖w0‖ ≤ ‖(4:ℂ)‖ + ‖(t:ℂ) * I‖ := norm_add_le _ _
      _ = 4 + |t| := by simp
  set B : ℝ := 2 * N / d * (|t| + 8) with hB
  have hNd : 2 ≤ 2 * N / d := by
    rw [le_div_iff₀ hd]; nlinarith
  have hB1 : 1 < B := by
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hBpos : 0 < B := by linarith
  -- the disc lies in `Re z > θ + d/2`, where `L ≠ 0` and `|L| ≤ B`
  have hball_re : ∀ z ∈ ball w0 R, θ + d / 2 < z.re := by
    intro z hz
    have h1 := abs_re_le_norm (z - w0)
    rw [mem_ball, dist_eq_norm] at hz
    rw [sub_re, hw0re] at h1
    linarith [neg_abs_le (z.re - 4)]
  have hball_norm : ∀ z ∈ ball w0 R, ‖z‖ ≤ |t| + 8 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z w0
    linarith
  have hL0 : ∀ z ∈ ball w0 R, LFunction χ z ≠ 0 := fun z hzb =>
    hz z (by linarith [hball_re z hzb])
  have hLB : ∀ z ∈ ball w0 R, ‖LFunction χ z‖ ≤ B := by
    intro z hz
    have hre := hball_re z hz
    have hre0 : 0 < z.re := by linarith
    refine (norm_LFunction_le χ hχ hre0).trans ?_
    rw [div_le_iff₀ hre0, hB]
    have := hball_norm z hz
    have hN0 : (0:ℝ) ≤ N := by linarith
    have hq : (N:ℝ) ≤ 2 * N / d * z.re := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith
    have ht8 : (0:ℝ) ≤ |t| + 8 := by positivity
    calc (N:ℝ) * ‖z‖ ≤ N * (|t| + 8) := by gcongr
      _ ≤ 2 * N / d * z.re * (|t| + 8) := by gcongr
      _ = 2 * N / d * (|t| + 8) * z.re := by ring
  obtain ⟨F, hFd, hFc, hFexp⟩ := exists_log_on_ball hRpos
    (differentiable_LFunction hχ).differentiableOn hL0
  have hw0mem : w0 ∈ ball w0 R := mem_ball_self hRpos
  have hReF : ∀ z ∈ ball w0 R, (F z).re = Real.log ‖LFunction χ z‖ := by
    intro z hz
    rw [← hFexp z hz, Complex.norm_exp, Real.log_exp]
  have hReF_le : ∀ z ∈ ball w0 R, (F z).re ≤ Real.log B := by
    intro z hz
    rw [hReF z hz]
    exact Real.log_le_log (norm_pos_iff.mpr (hL0 z hz)) (hLB z hz)
  -- `|F(w0)|`
  have hlow := one_le_norm_LFunction_mul_Z χ hw0re
  have hZpos : 0 < Z4 := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (LFunction χ w0)]
  have hLw0pos : 0 < ‖LFunction χ w0‖ := norm_pos_iff.mpr (hL0 w0 hw0mem)
  have hlog_w0 : |Real.log ‖LFunction χ w0‖| ≤ Real.log B + |Real.log Z4| := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / Z4) ≤ Real.log ‖LFunction χ w0‖ := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hZpos]
        exact hlow
      rw [one_div, Real.log_inv] at h1
      have := Real.log_pos hB1
      linarith [le_abs_self (Real.log Z4)]
    · have := Real.log_le_log hLw0pos (hLB w0 hw0mem)
      linarith [abs_nonneg (Real.log Z4)]
  have hFw0 : ‖F w0‖ ≤ Real.log B + |Real.log Z4| + Real.pi := by
    rw [hFc]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    linarith [abs_arg_le_pi (LFunction χ w0)]
  -- Borel–Carathéodory
  set M : ℝ := Real.log B with hM
  have hM0 : 0 < M := Real.log_pos hB1
  set f' : ℂ → ℂ := fun z => F (w0 + z) with hf'
  have hmaps : MapsTo (fun z : ℂ => w0 + z) (ball 0 R) (ball w0 R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    simpa using hz
  have hf'd : DifferentiableOn ℂ f' (ball 0 R) :=
    hFd.comp ((differentiableOn_const _).add differentiableOn_id) hmaps
  have hf'maps : MapsTo f' (ball 0 R) {z | z.re ≤ M} := fun z hz => hReF_le _ (hmaps hz)
  set z0 : ℂ := w - w0 with hz0
  have hz0eq : z0 = ((w.re - 4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz0, hw0, ht]
  have hz0norm : ‖z0‖ = 4 - w.re := by
    rw [hz0eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hz0mem : z0 ∈ ball (0:ℂ) R := by
    rw [mem_ball, dist_zero_right, hz0norm]
    linarith
  have hbc := Complex.borelCaratheodory hM0 hf'd hf'maps hRpos hz0mem
  have hf'z0 : f' z0 = F w := by simp [hf', hz0]
  have hf'0 : f' 0 = F w0 := by simp [hf']
  rw [hf'z0, hf'0] at hbc
  have harith := bc_arith (M := M) (a := ‖F w0‖) (z := ‖z0‖) (R := R) (d := d) hM0.le
    (norm_nonneg _) (norm_nonneg _) (by rw [hz0norm]; linarith) (by linarith) hd
    (by rw [hz0norm]; linarith)
  have hFw : ‖F w‖ ≤ 16 / d * (2 * M + c1) := by
    have : M + ‖F w0‖ ≤ 2 * M + c1 := by rw [hc1]; linarith
    calc ‖F w‖ ≤ 16 / d * (M + ‖F w0‖) := hbc.trans harith
      _ ≤ 16 / d * (2 * M + c1) := by gcongr
  -- back to `1/L`
  have hwmem : w ∈ ball w0 R := by
    have := hmaps hz0mem
    simpa [hz0] using this
  have hinv : ‖(LFunction χ w)⁻¹‖ = Real.exp (-(F w).re) := by
    rw [← hFexp w hwmem, ← Complex.exp_neg, Complex.norm_exp, neg_re]
  rw [hinv]
  have hexp : Real.exp (-(F w).re) ≤ Real.exp (16 / d * c1) * B ^ K := by
    have h1 : -(F w).re ≤ ‖F w‖ := by
      have := abs_re_le_norm (F w)
      linarith [neg_abs_le (F w).re]
    have h2 : Real.exp (16 / d * c1) * B ^ K = Real.exp (16 / d * (2 * M + c1)) := by
      rw [Real.rpow_def_of_pos hBpos, ← Real.exp_add, hK, hM]
      congr 1
      ring
    rw [h2]
    exact Real.exp_le_exp.mpr (h1.trans hFw)
  refine hexp.trans (le_of_eq ?_)
  rw [hB, Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-- Sanity check: `norm_inv_LFunction_le` (GRH) recovered at `θ = 1/2`. -/
theorem norm_inv_LFunction_le_of_GRH' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ, 1 / 2 + d ≤ w.re → w.re ≤ 3 →
      ‖(LFunction χ w)⁻¹‖ ≤ C * (|w.im| + 8) ^ K :=
  norm_inv_LFunction_le_of_zeroFree χ hχ (by norm_num) (by norm_num)
    (zeroFreeRe_of_GRH χ hχ hGRH) hd hd1

/-! ### Holomorphy of `H` on the strip `-1 < Re s < (1 - θ)/2` -/

/-- The strip `-1 < Re s < (1 - θ)/2`. -/
def stripθ (θ : ℝ) : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < (1 - θ) / 2}

lemma isOpen_stripθ (θ : ℝ) : IsOpen (stripθ θ) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

lemma differentiableAt_phi_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (hz : ZeroFreeRe χ θ) {s : ℂ} (hs : s.re < (1 - θ) / 2) :
    DifferentiableAt ℂ (phi χ) s := by
  have hre : θ < (1 - 2 * s).re := by simp; linarith
  refine DifferentiableAt.inv ?_ (hz _ hre)
  exact (differentiable_LFunction hχ).differentiableAt.comp s
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))

lemma differentiableOn_H_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ}
    (_hθ0 : 0 ≤ θ) (hz : ZeroFreeRe χ θ) : DifferentiableOn ℂ (H χ) (stripθ θ) := by
  have hphi : DifferentiableOn ℂ (phi χ) (stripθ θ) := fun s hs =>
    (differentiableAt_phi_of_zeroFree χ hχ hz hs.2).differentiableWithinAt
  have hd : DifferentiableOn ℂ (dslope (phi χ) 0) (stripθ θ) := by
    by_cases h0 : (0:ℂ) ∈ stripθ θ
    · exact (differentiableOn_dslope ((isOpen_stripθ θ).mem_nhds h0)).mpr hphi
    · exact (differentiableOn_dslope_of_notMem h0).mpr hphi
  refine DifferentiableOn.mul (fun s hs => ?_) hd
  refine ((differentiableAt_Gamma (s + 1) fun m h => ?_).comp s
    (differentiableAt_id.add_const 1)).differentiableWithinAt
  have h1 : -1 < s.re := hs.1
  have := congrArg re h
  simp only [add_re, one_re, neg_re, natCast_re] at this
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end RiemannLab
