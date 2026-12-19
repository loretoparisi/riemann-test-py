import RiemannLab.ZetaExplicitAux

/-!
# An explicit bound for `H_ζ` in the thin region

`H_ζ(s) = -2 Γ(s+1)/ζ₁(1 - 2s)` is holomorphic and `‖H_ζ(s)‖ ≤ KHzeta e^{-|Im s|}` on
`0 ≤ Re s ≤ (cZetaZFR/16) / log(|Im s| + 3)`, with an explicit `KHzeta`.
-/

open Complex Set Filter Topology

noncomputable section

namespace RiemannLab

/-- Explicit constant for `H_ζ` in the thin region. -/
def KHzeta : ℝ := Real.exp (2000 / cZetaZFR)

private lemma hzx_poly {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 3 * Real.exp (-(Real.pi * t) / 2) ≤ 144 * Real.exp (-t) := by
  have h := poly_exp_le_exp_neg 3 ht
  have he : Real.exp (1 / 2) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hE : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have : (2 : ℝ) ^ 3 * (Nat.factorial 3 : ℕ) * Real.exp (1 / 2) * Real.exp (-t) ≤
      144 * Real.exp (-t) := by
    norm_num [Nat.factorial]
    nlinarith
  linarith

private lemma hzx_K : 288000 * CZetaInv ≤ KHzeta := by
  have hc : 0 < cZetaZFR := by norm_num [cZetaZFR]
  have h1 : (288000 : ℝ) ≤ 300 / cZetaZFR := by norm_num [cZetaZFR]
  have h2 : 288000 ≤ Real.exp (300 / cZetaZFR) := by
    have := Real.add_one_le_exp (300 / cZetaZFR); linarith
  have h3 : KHzeta = Real.exp (300 / cZetaZFR) * CZetaInv := by
    rw [KHzeta, CZetaInv, ← Real.exp_add]; congr 1; field_simp; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma hzx_CZ : 1 ≤ CZetaInv := by
  have hc : 0 < cZetaZFR := by norm_num [cZetaZFR]
  rw [CZetaInv]; exact Real.one_le_exp (by positivity)

theorem Hzeta_bound_explicit : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ (cZetaZFR / 16) / Real.log (|s.im| + 3) →
    DifferentiableAt ℂ Hzeta s ∧ ‖Hzeta s‖ ≤ KHzeta * Real.exp (-|s.im|) := by
  intro s hs0 hs1
  have hc : 0 < cZetaZFR := by norm_num [cZetaZFR]
  have hc8 : cZetaZFR ≤ 1 / 8 := by norm_num [cZetaZFR]
  set t := s.im with ht
  have hta : 0 ≤ |t| := abs_nonneg t
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hL : 1 ≤ Real.log (|t| + 3) :=
    le_trans hlog3 (Real.log_le_log (by norm_num) (by linarith))
  have hσ : s.re ≤ cZetaZFR / 16 := le_trans hs1 (div_le_self (by positivity) hL)
  have hK := hzx_K
  have hCZ := hzx_CZ
  have hpoly := hzx_poly hta
  have hE : 0 < Real.exp (-(Real.pi * |t|) / 2) := Real.exp_pos _
  have hwre : (1 - 2 * s).re = 1 - 2 * s.re := by simp
  have hwim : (1 - 2 * s).im = -2 * t := by simp [ht]
  have hwabs : |(1 - 2 * s).im| = 2 * |t| := by rw [hwim, abs_mul]; norm_num
  have h1t : 1 ≤ 1 + |t| := by linarith
  by_cases hsmall : |t| ≤ 1 / 2
  · -- box case
    have hbox := norm_riemannZeta₁_ge_box (1 - 2 * s) (by rw [hwre]; linarith)
      (by rw [hwre]; linarith) (by rw [hwabs]; linarith)
    have hz1 : riemannZeta₁ (1 - 2 * s) ≠ 0 := by
      intro h; rw [h, norm_zero] at hbox; norm_num at hbox
    refine ⟨?_, ?_⟩
    · refine differentiableAt_Hzeta (by linarith) ?_
      by_cases h0 : s = 0
      · exact Or.inl h0
      · right; intro h; apply hz1; rw [riemannZeta₁_one_sub_two_mul h0, h, mul_zero]
    · have hG := norm_Gamma_upper_strip_explicit (s + 1) (by simp; linarith) (by simp; linarith)
        (by
          have := Complex.abs_re_le_norm (s + 1)
          have hr : (s + 1).re = s.re + 1 := by simp
          rw [hr, abs_of_nonneg (by linarith)] at this; linarith)
      have him : (s + 1).im = t := by simp [ht]
      rw [him] at hG
      have hH : ‖Hzeta s‖ = 2 * ‖Gamma (s + 1)‖ / ‖riemannZeta₁ (1 - 2 * s)‖ := by
        rw [Hzeta, norm_div, norm_mul]; norm_num
      have hz0 : 0 < ‖riemannZeta₁ (1 - 2 * s)‖ := by linarith
      have hstep : ‖Hzeta s‖ ≤ 20 * ‖Gamma (s + 1)‖ := by
        rw [hH, div_le_iff₀ hz0]
        nlinarith [norm_nonneg (Gamma (s + 1))]
      have hp2 : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 :=
        pow_le_pow_right₀ h1t (by norm_num)
      have hEt : 0 ≤ Real.exp (-|t|) := (Real.exp_pos _).le
      calc ‖Hzeta s‖ ≤ 20 * (100 * (1 + |t|) ^ 2 * Real.exp (-(Real.pi * |t|) / 2)) := by
            linarith
        _ ≤ 2000 * ((1 + |t|) ^ 3 * Real.exp (-(Real.pi * |t|) / 2)) := by nlinarith
        _ ≤ 2000 * (144 * Real.exp (-|t|)) := by linarith
        _ = 288000 * 1 * Real.exp (-|t|) := by ring
        _ ≤ 288000 * CZetaInv * Real.exp (-|t|) := by gcongr
        _ ≤ KHzeta * Real.exp (-|t|) := by gcongr
  · -- inverse bound case
    rw [not_le] at hsmall
    have hs0' : s ≠ 0 := by
      intro h; rw [ht, h] at hsmall; simp at hsmall; linarith
    have hw1 : 1 ≤ |(1 - 2 * s).im| := by rw [hwabs]; linarith
    have hlog2 : Real.log (2 * |t| + 3) ≤ 2 * Real.log (|t| + 3) := by
      have h2 : Real.log (2 * |t| + 3) ≤ Real.log (2 * (|t| + 3)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have : Real.log 2 ≤ Real.log (|t| + 3) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hL2pos : 0 < Real.log (2 * |t| + 3) :=
      lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) (by linarith) :
        Real.log 3 ≤ Real.log (2 * |t| + 3))
    have hreg : 1 - (cZetaZFR / 4) / Real.log (|(1 - 2 * s).im| + 3) ≤ (1 - 2 * s).re := by
      rw [hwabs, hwre]
      have hLpos : 0 < Real.log (|t| + 3) := by linarith
      have : 2 * s.re ≤ (cZetaZFR / 4) / Real.log (2 * |t| + 3) := by
        rw [le_div_iff₀ hL2pos]
        have h1 : s.re * Real.log (|t| + 3) ≤ cZetaZFR / 16 := by
          rwa [le_div_iff₀ hLpos] at hs1
        nlinarith
      linarith
    obtain ⟨hzne, hinv⟩ := norm_inv_riemannZeta_le_explicit (1 - 2 * s) hw1 hreg
      (by rw [hwre]; linarith)
    rw [hwabs] at hinv
    refine ⟨differentiableAt_Hzeta (by linarith) (Or.inr hzne), ?_⟩
    have hG := norm_Gamma_upper_strip_explicit s (by linarith) (by linarith)
      (by have := Complex.abs_im_le_norm s; rw [← ht] at this; linarith)
    rw [← ht] at hG
    have hlog : Real.log (2 * |t| + 3) ≤ 2 * (1 + |t|) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 * |t| + 3 by positivity); linarith
    have hEt : 0 ≤ Real.exp (-|t|) := (Real.exp_pos _).le
    have hCZ0 : 0 ≤ CZetaInv := by linarith
    have hGn := norm_nonneg (Gamma s)
    have hin := norm_nonneg (riemannZeta (1 - 2 * s))⁻¹
    rw [Hzeta_eq_of_ne hs0', div_eq_mul_inv, norm_mul]
    calc ‖Gamma s‖ * ‖(riemannZeta (1 - 2 * s))⁻¹‖
        ≤ (100 * (1 + |t|) ^ 2 * Real.exp (-(Real.pi * |t|) / 2)) *
            (CZetaInv * (2 * (1 + |t|))) := by
          apply mul_le_mul hG _ hin (by positivity)
          exact le_trans hinv (mul_le_mul_of_nonneg_left hlog hCZ0)
      _ = 200 * CZetaInv * ((1 + |t|) ^ 3 * Real.exp (-(Real.pi * |t|) / 2)) := by ring
      _ ≤ 200 * CZetaInv * (144 * Real.exp (-|t|)) := by gcongr
      _ = 28800 * CZetaInv * Real.exp (-|t|) := by ring
      _ ≤ 288000 * CZetaInv * Real.exp (-|t|) := by gcongr; norm_num
      _ ≤ KHzeta * Real.exp (-|t|) := by gcongr

end RiemannLab
