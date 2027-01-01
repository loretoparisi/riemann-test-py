import RiemannLab.Hardy.Defs
import RiemannLab.GammaBounds
import RiemannLab.ZetaBasics

/-!
# Decay of `Λ` on the critical line

`hardyDecay`: `|Λ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`.

Proof: `Λ(s) = ζ(s) Γℝ(s)` with `Γℝ(s) = π^{-s/2} Γ(s/2)`. On `s = 1/2 + it`:
* `|π^{-s/2}| = π^{-1/4} ≤ 1`;
* `|Γ(1/4 + (t/2) i)| ≤ Γ(1/4) √2 e^{-π|t|/4}` (`RiemannLab.norm_Gamma_le_exp`);
* `|ζ(s)| ≤ |s|/|s-1| + |s|/Re s ≤ 4(1+|t|)` (`RiemannLab.norm_riemannZeta_le_of_re_pos`).
-/

open Complex

noncomputable section

namespace RiemannLab

private lemma hardyDecay_norm_s_le (t : ℝ) : ‖(1 / 2 + t * I : ℂ)‖ ≤ 1 + |t| := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖(t : ℂ) * I‖ = |t| := by simp
  rw [h1, h2]; linarith

private lemma hardyDecay_norm_sub_one_ge (t : ℝ) : 1 / 2 ≤ ‖(1 / 2 + t * I : ℂ) - 1‖ := by
  have h := Complex.abs_re_le_norm ((1 / 2 + t * I : ℂ) - 1)
  have hre : ((1 / 2 + t * I : ℂ) - 1).re = -(1 / 2) := by simp; norm_num
  rw [hre] at h
  norm_num at h ⊢
  linarith

private lemma hardyDecay_zeta_le (t : ℝ) : ‖riemannZeta (1 / 2 + t * I)‖ ≤ 4 * (1 + |t|) := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  have hb := RiemannLab.norm_riemannZeta_le_of_re_pos (s := s) (by rw [hre]; norm_num) hs1
  rw [hre] at hb
  have hn := hardyDecay_norm_s_le t
  have hd := hardyDecay_norm_sub_one_ge t
  rw [← hs] at hn hd
  have hpos : 0 < ‖s - 1‖ := by linarith
  have e1 : ‖s‖ / ‖s - 1‖ ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg s]
  have e2 : ‖s‖ / (1 / 2) = 2 * ‖s‖ := by ring
  linarith

private lemma hardyDecay_gammaR_le (t : ℝ) :
    ‖Gammaℝ (1 / 2 + t * I)‖ ≤
      Real.Gamma (1 / 4) * Real.sqrt 2 * Real.exp (-(Real.pi / 4) * |t|) := by
  rw [Gammaℝ_def, norm_mul]
  have hpi : ‖(Real.pi : ℂ) ^ (-(1 / 2 + t * I) / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have : (-(1 / 2 + t * I : ℂ) / 2).re = -(1 / 4) := by simp; norm_num
    rw [this]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have harg : (1 / 2 + t * I : ℂ) / 2 = ((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hG := RiemannLab.norm_Gamma_le_exp (σ := 1 / 4) (t / 2) (by norm_num) (by norm_num)
  rw [← harg] at hG
  have hexp : -(Real.pi * |t / 2|) / 2 = -(Real.pi / 4) * |t| := by
    rw [abs_div, abs_two]; ring
  rw [hexp] at hG
  have hGnn : 0 ≤ ‖Complex.Gamma ((1 / 2 + t * I) / 2)‖ := norm_nonneg _
  calc ‖(Real.pi : ℂ) ^ (-(1 / 2 + t * I) / 2)‖ * ‖Complex.Gamma ((1 / 2 + t * I) / 2)‖
      ≤ 1 * ‖Complex.Gamma ((1 / 2 + t * I) / 2)‖ :=
        mul_le_mul_of_nonneg_right hpi hGnn
    _ ≤ _ := by rw [one_mul]; exact hG

theorem hardyDecay : HardyDecay := by
  refine ⟨4 * (Real.Gamma (1 / 4) * Real.sqrt 2), fun t => ?_⟩
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : 0 < s.re := by simp [hs]
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hΛ : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hΓ]
  rw [hΛ, norm_mul]
  have hz := hardyDecay_zeta_le t
  have hg := hardyDecay_gammaR_le t
  rw [← hs] at hz hg
  have hK : 0 ≤ Real.Gamma (1 / 4) * Real.sqrt 2 :=
    mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (Real.sqrt_nonneg _)
  have hE : 0 < Real.exp (-(Real.pi / 4) * |t|) := Real.exp_pos _
  have ht : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  calc ‖riemannZeta s‖ * ‖Gammaℝ s‖
      ≤ (4 * (1 + |t|)) * (Real.Gamma (1 / 4) * Real.sqrt 2 * Real.exp (-(Real.pi / 4) * |t|)) :=
        mul_le_mul hz hg (norm_nonneg _) (by positivity)
    _ ≤ (4 * (1 + |t|) ^ 2) * (Real.Gamma (1 / 4) * Real.sqrt 2 * Real.exp (-(Real.pi / 4) * |t|)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ = 4 * (Real.Gamma (1 / 4) * Real.sqrt 2) * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) := by
        ring

end RiemannLab

end
