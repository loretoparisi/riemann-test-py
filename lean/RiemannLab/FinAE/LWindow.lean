import RiemannLab.FinAE.Interface
import RiemannLab.LGrowth
import RiemannLab.InvLBound

/-!
# Lemma B: `LocalInvBound` applied to `L(·, χ)` on unit windows

For a height `t₀` take `c = 4 + it₀` and `M = 5N(|t₀|+8)`. On `closedBall c (19/5)` we have
`Re z ≥ 1/5` and `‖z‖ ≤ |t₀| + 8`, so `‖L z‖ ≤ M` (`norm_LFunction_le`); `‖L c‖ ≥ 1/Z(3/2) ≥ 1/2`
(`one_le_norm_LFunction_mul_Z`, `Z(3/2) = ζ(4) = π⁴/90 ≤ 2`). The window
`1/2 ≤ Re w ≤ 1`, `|Im w − t₀| ≤ 1/4` lies in `closedBall c (18/5)`. Finally
`log(10N(|t₀|+8)) ≤ K log(|t₀|+2)` with `K = log(40N)/log 2 + 1`.
-/

open Complex Metric Set Filter DirichletCharacter

noncomputable section

namespace RiemannLab.FinAEI

variable {N : ℕ} [NeZero N]

/-- `Z(3/2) = Σ n^{-4} = π⁴/90 ≤ 2`. -/
lemma Z_three_halves_le_two : RiemannLab.Z (3 / 2) ≤ 2 := by
  have hfun : (fun n : ℕ => (n : ℝ) ^ (-1 - 2 * (3 / 2 : ℝ))) =
      fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4 := by
    funext n
    rw [show (-1 - 2 * (3 / 2 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
      Real.rpow_natCast, one_div]
  have hZ : RiemannLab.Z (3 / 2) = Real.pi ^ 4 / 90 := by
    rw [RiemannLab.Z, hfun]; exact hasSum_zeta_four.tsum_eq
  rw [hZ]
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  have : Real.pi ^ 4 ≤ (3.15 : ℝ) ^ 4 := by gcongr
  nlinarith

/-- `log(10N(|t₀|+8)) ≤ K log(|t₀|+2)`, `K = log(40N)/log 2 + 1`. -/
lemma log_le_K_mul (t₀ : ℝ) :
    Real.log (10 * N * (|t₀| + 8)) ≤
      (Real.log (40 * N) / Real.log 2 + 1) * Real.log (|t₀| + 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht := abs_nonneg t₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 ≤ Real.log (|t₀| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h40 : 0 ≤ Real.log (40 * N) := Real.log_nonneg (by nlinarith)
  have hA : Real.log (10 * N * (|t₀| + 8)) ≤ Real.log (40 * N) + Real.log (|t₀| + 2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hB : Real.log (40 * N) ≤ Real.log (40 * N) / Real.log 2 * Real.log (|t₀| + 2) := by
    calc Real.log (40 * N) = Real.log (40 * N) / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := by gcongr
  nlinarith

theorem lBoundAt_of (h : LocalInvBound) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    LBoundAt χ := by
  obtain ⟨A, B, hA, hB, hh⟩ := h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set K := Real.log (40 * N) / Real.log 2 + 1 with hKdef
  have hK : 0 ≤ K := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h40 : 0 ≤ Real.log (40 * N) := Real.log_nonneg (by nlinarith)
    positivity
  refine ⟨A * K, B * K, mul_nonneg hA hK, mul_nonneg hB hK, fun t₀ => ?_⟩
  set c : ℂ := (4 : ℂ) + (t₀ : ℂ) * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have hcim : c.im = t₀ := by simp [hc]
  set M : ℝ := 5 * N * (|t₀| + 8) with hMdef
  have ht := abs_nonneg t₀
  have hdiff : Differentiable ℂ (LFunction χ) := DirichletCharacter.differentiable_LFunction hχ
  have hLc : 1 / 2 ≤ ‖LFunction χ c‖ := by
    have h1 := RiemannLab.one_le_norm_LFunction_mul_Z χ hcre
    have h2 := Z_three_halves_le_two
    have h3 := norm_nonneg (LFunction χ c)
    nlinarith
  have hMb : ∀ z ∈ closedBall c (19 / 5), ‖LFunction χ z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : |(z - c).re| ≤ ‖z - c‖ := abs_re_le_norm _
    rw [sub_re, hcre] at hre
    have hzre : 1 / 5 ≤ z.re := by linarith [neg_abs_le (z.re - 4)]
    have hcn : ‖c‖ ≤ 4 + |t₀| := by
      calc ‖c‖ ≤ ‖(4 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
        _ = 4 + |t₀| := by simp
    have hzn : ‖z‖ ≤ |t₀| + 8 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ |t₀| + 8 := by linarith
    have hpos : 0 < z.re := by linarith
    calc ‖LFunction χ z‖ ≤ N * ‖z‖ / z.re := RiemannLab.norm_LFunction_le χ hχ hpos
      _ ≤ M := by
        rw [div_le_iff₀ hpos, hMdef]
        have : (N : ℝ) * ‖z‖ ≤ N * (|t₀| + 8) := by gcongr
        have h0 : (0 : ℝ) ≤ N * (|t₀| + 8) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * z.re by linarith) h0]
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; nlinarith
  obtain ⟨Z, m, -, hcard, hm, hbd⟩ := hh (LFunction χ) c M hdiff hLc hM1 hMb
  have h2M : 2 * M = 10 * N * (|t₀| + 8) := by rw [hMdef]; ring
  have hlog := log_le_K_mul (N := N) t₀
  rw [← h2M] at hlog
  have h2Mpos : 0 < 2 * M := by rw [h2M]; positivity
  refine ⟨Z, m, hcard, ?_, ?_⟩
  · calc (m : ℝ) ≤ B * Real.log (2 * M) := hm
      _ ≤ B * (K * Real.log (|t₀| + 2)) := by gcongr
      _ = B * K * Real.log (|t₀| + 2) := by ring
  · intro w hw1 hw2 hw3 δ hδ hδ1 hδZ
    have hwin : w ∈ closedBall c (18 / 5) := by
      rw [mem_closedBall, Complex.dist_eq_re_im, Real.sqrt_le_iff, hcre, hcim]
      refine ⟨by norm_num, ?_⟩
      have h3 : (w.im - t₀) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]; gcongr
      nlinarith
    have hpow : (2 * M) ^ A ≤ (|t₀| + 2) ^ (A * K) := by
      rw [Real.rpow_def_of_pos h2Mpos, Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      calc Real.log (2 * M) * A ≤ (K * Real.log (|t₀| + 2)) * A := by gcongr
        _ = _ := by ring
    calc ‖LFunction χ w‖⁻¹ ≤ (2 * M) ^ A * (δ ^ m)⁻¹ := hbd w hwin δ hδ hδ1 hδZ
      _ ≤ (|t₀| + 2) ^ (A * K) * (δ ^ m)⁻¹ := by gcongr

end RiemannLab.FinAEI
