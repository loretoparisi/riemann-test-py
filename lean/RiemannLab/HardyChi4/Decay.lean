import RiemannLab.HardyChi4.Defs
import RiemannLab.GammaBounds
import RiemannLab.Chi4RealPos

/-!
# Decay of `Ξ(s) = 2^s Λ(s, χ₋₄)` on the critical line

`hardyChi4Decay`: `|Ξ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`.

Proof: `Λ(s, χ₋₄) = Γℝ(s+1) L(s, χ₋₄)` (`χ₋₄` is odd). On `s = 1/2 + it`:
* `|2^s| = √2`;
* `|π^{-(s+1)/2}| = π^{-3/4} ≤ 1`;
* `|Γ(3/4 + (t/2) i)| ≤ 3 Γ(3/4) (1 + |t|) e^{-π|t|/4}` (`RiemannLab.norm_Gamma_le_poly`);
* `L(s) = 4^{-s} F(s)` with `|4^{-s}| = 1/2` and `|F(s)| ≤ |s|/2 · Σ (n+1/4)^{-3/2}`
  (`Chi4RealPos.LFunction_chi4_eq_four_cpow_mul`, `Chi4RealPos.norm_term_le`).
-/

open Complex

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_three)

private lemma hchi4D_norm_s_le (t : ℝ) : ‖(1 / 2 + t * I : ℂ)‖ ≤ 1 + |t| := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖(t : ℂ) * I‖ = |t| := by simp
  rw [h1, h2]; linarith

private lemma hchi4D_odd : chi4.Odd := by
  show chi4 (-1) = -1
  rw [show (-1 : ZMod 4) = 3 by decide]
  exact chi4_three

/-- `S = Σ (n + 1/4)^{-3/2}`. -/
private def hchi4D_S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1 / 4) ^ (-(1 / 2 : ℝ) - 1)

private lemma hchi4D_S_nonneg : 0 ≤ hchi4D_S :=
  tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _

private lemma hchi4D_L_le (t : ℝ) :
    ‖DirichletCharacter.LFunction chi4 (1 / 2 + t * I)‖ ≤ hchi4D_S / 4 * (1 + |t|) := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have hre0 : 0 < s.re := by rw [hre]; norm_num
  rw [Chi4RealPos.LFunction_chi4_eq_four_cpow_mul hre0, norm_mul]
  have h4 : ‖(4 : ℂ) ^ (-s)‖ = 1 / 2 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    rw [show (-s).re = -(1 / 2 : ℝ) by simp [hre]]
    rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hF : ‖Chi4RealPos.F s‖ ≤ ‖s‖ / 2 * hchi4D_S := by
    have hsum := (Chi4RealPos.summable_rpow (q := 1 / 2) (by norm_num)).hasSum.mul_left (‖s‖ / 2)
    refine tsum_of_norm_bounded hsum fun n => ?_
    have := Chi4RealPos.norm_term_le n hre0
    rw [hre] at this
    exact this
  have hn := hchi4D_norm_s_le t
  rw [← hs] at hn
  rw [h4]
  have hS := hchi4D_S_nonneg
  calc 1 / 2 * ‖Chi4RealPos.F s‖ ≤ 1 / 2 * (‖s‖ / 2 * hchi4D_S) := by linarith
    _ ≤ 1 / 2 * ((1 + |t|) / 2 * hchi4D_S) := by gcongr
    _ = hchi4D_S / 4 * (1 + |t|) := by ring

private lemma hchi4D_gammaR_le (t : ℝ) :
    ‖Gammaℝ (1 / 2 + t * I + 1)‖ ≤
      Real.Gamma (3 / 4) * (3 * (1 + |t|)) * Real.exp (-(Real.pi / 4) * |t|) := by
  rw [Gammaℝ_def, norm_mul]
  have hpi : ‖(Real.pi : ℂ) ^ (-(1 / 2 + t * I + 1) / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have : (-(1 / 2 + t * I + 1 : ℂ) / 2).re = -(3 / 4) := by simp; norm_num
    rw [this]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have harg : (1 / 2 + t * I + 1 : ℂ) / 2 = ((3 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hG := RiemannLab.norm_Gamma_le_poly (σ := 3 / 4) (t / 2) (by norm_num) (by norm_num)
  rw [← harg] at hG
  have hexp : -(Real.pi * |t / 2|) / 2 = -(Real.pi / 4) * |t| := by
    rw [abs_div, abs_two]; ring
  rw [hexp] at hG
  have hΓ : 0 ≤ Real.Gamma (3 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have ht : 3 * (1 + |t / 2|) ≤ 3 * (1 + |t|) := by
    rw [abs_div, abs_two]; linarith [abs_nonneg t]
  have hG' : ‖Complex.Gamma ((1 / 2 + t * I + 1) / 2)‖ ≤
      Real.Gamma (3 / 4) * (3 * (1 + |t|)) * Real.exp (-(Real.pi / 4) * |t|) :=
    hG.trans (by gcongr)
  have hGnn : 0 ≤ ‖Complex.Gamma ((1 / 2 + t * I + 1) / 2)‖ := norm_nonneg _
  calc ‖(Real.pi : ℂ) ^ (-(1 / 2 + t * I + 1) / 2)‖ * ‖Complex.Gamma ((1 / 2 + t * I + 1) / 2)‖
      ≤ 1 * ‖Complex.Gamma ((1 / 2 + t * I + 1) / 2)‖ :=
        mul_le_mul_of_nonneg_right hpi hGnn
    _ ≤ _ := by rw [one_mul]; exact hG'

private lemma hchi4D_two_cpow (t : ℝ) : ‖(2 : ℂ) ^ (1 / 2 + t * I : ℂ)‖ = Real.sqrt 2 := by
  have h := norm_cpow_eq_rpow_re_of_pos (x := 2) (by norm_num) (1 / 2 + t * I)
  have hre : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp
  rw [hre] at h
  push_cast at h
  rw [h, Real.sqrt_eq_rpow]

theorem hardyChi4Decay : HardyChi4Decay := by
  refine ⟨Real.sqrt 2 * (hchi4D_S / 4) * (Real.Gamma (3 / 4) * 3), fun t => ?_⟩
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : 0 < (s + 1).re := by simp [hs]; norm_num
  have hΓ : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hΛ : DirichletCharacter.completedLFunction chi4 s =
      DirichletCharacter.LFunction chi4 s * Gammaℝ (s + 1) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi4 s (Or.inr (by norm_num)),
      hchi4D_odd.gammaFactor_def, div_mul_cancel₀ _ hΓ]
  rw [chi4Xi, hΛ, norm_mul, norm_mul, hchi4D_two_cpow]
  have hL := hchi4D_L_le t
  have hg := hchi4D_gammaR_le t
  rw [← hs] at hL hg
  have hS := hchi4D_S_nonneg
  have hΓ34 : 0 ≤ Real.Gamma (3 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hE : 0 < Real.exp (-(Real.pi / 4) * |t|) := Real.exp_pos _
  calc Real.sqrt 2 * (‖DirichletCharacter.LFunction chi4 s‖ * ‖Gammaℝ (s + 1)‖)
      ≤ Real.sqrt 2 * ((hchi4D_S / 4 * (1 + |t|)) *
          (Real.Gamma (3 / 4) * (3 * (1 + |t|)) * Real.exp (-(Real.pi / 4) * |t|))) := by
        gcongr
    _ = Real.sqrt 2 * (hchi4D_S / 4) * (Real.Gamma (3 / 4) * 3) * (1 + |t|) ^ 2 *
          Real.exp (-(Real.pi / 4) * |t|) := by ring

end RiemannLab

end
