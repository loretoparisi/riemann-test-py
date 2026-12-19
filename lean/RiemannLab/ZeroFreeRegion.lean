import RiemannLab.Endpoint
import RiemannLab.Unconditional
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `H` inside a classical zero-free region

We name the classical (de la Vallée Poussin / Landau) zero-free region for `L(s, χ)`, together
with the polynomial-in-`log` bound for `1/L` inside it, as a hypothesis `ZeroFreeRegion χ c A`.

Under it, `H(s) = Γ(s+1) (φ(s) - φ(0))/s` with `φ(s) = 1/L(1 - 2s, χ)` is holomorphic on the
thin region `0 ≤ Re s ≤ min(σ₀, c₁ / log(|Im s| + 3))` and decays like `e^{-|Im s|}` there
(`exists_H_bound_of_zeroFreeRegion`): the Gamma factor decays like `e^{-π|Im s|/2}`, which beats
the polylogarithmic growth of `1/L` and leaves `e^{-|Im s|}` since `π/2 > 1`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- de la Vallée Poussin / Landau zero-free region for `L(s, χ)`, with the `1/L` bound inside it,
away from the real axis (`|Im w| ≥ 1`). Proved for every `χ ≠ 1` with `A = 1` in
`ZFRProof.lean` (`zeroFreeRegion_holds`). -/
def ZeroFreeRegion (χ : DirichletCharacter ℂ N) (c A : ℝ) : Prop :=
  0 < c ∧ ∃ C : ℝ, ∀ w : ℂ, 1 ≤ |w.im| → 1 - c / Real.log (|w.im| + 3) ≤ w.re → w.re ≤ 3 →
    LFunction χ w ≠ 0 ∧ ‖(LFunction χ w)⁻¹‖ ≤ C * Real.log (|w.im| + 3) ^ A

/-- `(1 + t)^m e^{-π t/2} ≤ 2^m m! e^{1/2} e^{-t}` for `t ≥ 0`. -/
lemma poly_exp_le_exp_neg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ m * Real.exp (-(Real.pi * t) / 2) ≤
      2 ^ m * m ! * Real.exp (1 / 2) * Real.exp (-t) := by
  have h := Real.pow_div_factorial_le_exp ((1 + t) / 2) (by linarith) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, div_pow] at h
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hpow : (1 + t) ^ m ≤ 2 ^ m * m ! * Real.exp ((1 + t) / 2) := by
    rw [div_le_iff₀ h2m] at h
    linarith [h, show Real.exp ((1 + t) / 2) * m ! * 2 ^ m =
      2 ^ m * m ! * Real.exp ((1 + t) / 2) by ring]
  have hexp : Real.exp ((1 + t) / 2) * Real.exp (-(Real.pi * t) / 2) ≤
      Real.exp (1 / 2) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
  calc (1 + t) ^ m * Real.exp (-(Real.pi * t) / 2)
      ≤ (2 ^ m * m ! * Real.exp ((1 + t) / 2)) * Real.exp (-(Real.pi * t) / 2) := by gcongr
    _ = 2 ^ m * m ! * (Real.exp ((1 + t) / 2) * Real.exp (-(Real.pi * t) / 2)) := by ring
    _ ≤ 2 ^ m * m ! * (Real.exp (1 / 2) * Real.exp (-t)) := by gcongr
    _ = 2 ^ m * m ! * Real.exp (1 / 2) * Real.exp (-t) := by ring

/-- Inside the zero-free region, `H` is holomorphic and decays exponentially in `|Im s|`. -/
theorem exists_H_bound_of_zeroFreeRegion (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {c A : ℝ}
    (hZ : ZeroFreeRegion χ c A) :
    ∃ σ₀ c₁ K : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 4 ∧ 0 < c₁ ∧ 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ →
      s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ (H χ) s ∧ ‖H χ s‖ ≤ K * Real.exp (-|s.im|) := by
  obtain ⟨hc, C, hC⟩ := hZ
  obtain ⟨θ, hθ1, hθ⟩ := exists_Theta_lowHeight_lt_one χ hχ 1
  set θ' : ℝ := max θ 0 with hθ'
  have hθ'1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have hθθ' : θ ≤ θ' := le_max_left _ _
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  set c₁ : ℝ := c / 4 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set σ₀ : ℝ := min (min (1 / 4) ((1 - θ') / 4)) (c₁ / Real.log 4) with hσ₀
  have hσ₀pos : 0 < σ₀ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hσ₀14 : σ₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₀θ : σ₀ ≤ (1 - θ') / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ₀c : σ₀ ≤ c₁ / Real.log 4 := min_le_right _ _
  -- non-vanishing of `L(1 - 2s)` in the region
  have hlogpos : ∀ y : ℝ, 0 < Real.log (|y| + 3) := fun y =>
    Real.log_pos (by linarith [abs_nonneg y])
  have hwim : ∀ s : ℂ, (1 - 2 * s).im = -(2 * s.im) := fun s => by simp
  have hwre : ∀ s : ℂ, (1 - 2 * s).re = 1 - 2 * s.re := fun s => by simp
  have hcond : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      1 - c / Real.log (|(1 - 2 * s).im| + 3) ≤ (1 - 2 * s).re := by
    intro s _ hre
    rw [hwim, hwre, abs_neg, abs_mul, abs_two]
    have hy := abs_nonneg s.im
    have hl := hlogpos s.im
    have hl2 : 0 < Real.log (2 * |s.im| + 3) := Real.log_pos (by linarith)
    have hle : Real.log (2 * |s.im| + 3) ≤ 2 * Real.log (|s.im| + 3) := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h1 : 2 * s.re ≤ c / (2 * Real.log (|s.im| + 3)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hl] at hre
      nlinarith [hc₁]
    have h2 : c / (2 * Real.log (|s.im| + 3)) ≤ c / Real.log (2 * |s.im| + 3) :=
      div_le_div_of_nonneg_left hc.le hl2 hle
    linarith
  have hne : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      LFunction χ (1 - 2 * s) ≠ 0 := by
    intro s hs0 hs1 hs2
    rcases le_or_gt 1 |(1 - 2 * s).im| with hbig | hsmall
    · exact (hC _ hbig (hcond s hs0 hs2) (by rw [hwre]; linarith)).1
    · intro hL
      rcases le_or_gt 1 (1 - 2 * s).re with hre1 | hre1
      · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre1 hL
      · have hmem : (1 - 2 * s) ∈ zeros χ :=
          ⟨by rw [hwre]; linarith, hre1, hL⟩
        have := hθ _ hmem hsmall.le
        rw [hwre] at this
        linarith
  have hdiff : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ σ₀ → s.re ≤ c₁ / Real.log (|s.im| + 3) →
      DifferentiableAt ℂ (H χ) s := fun s hs0 hs1 hs2 =>
    differentiableAt_H_of_L_ne χ hχ (hne s hs0 hs1 hs2) (by linarith)
  -- compact part `|Im s| ≤ 1`
  have hRect : ∀ s ∈ Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1,
      0 ≤ s.re ∧ s.re ≤ σ₀ ∧ s.re ≤ c₁ / Real.log (|s.im| + 3) := by
    intro s hs
    rw [mem_reProdIm] at hs
    refine ⟨hs.1.1, hs.1.2, hs.1.2.trans (hσ₀c.trans ?_)⟩
    have h1 : |s.im| ≤ 1 := abs_le.mpr hs.2
    exact div_le_div_of_nonneg_left hc₁0.le (hlogpos _)
      (Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith))
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    (f := H χ) (fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hRect s hs
      exact (hdiff s h1 h2 h3).continuousAt.continuousWithinAt)
  -- the Gamma bound and the `1/L` bound
  obtain ⟨A', hA', hΓ⟩ := exists_Gamma_upper_strip
  set n : ℕ := ⌈A⌉₊ with hn
  have hAn : A ≤ n := Nat.le_ceil A
  set C' : ℝ := max C 0 with hC'
  set P : ℝ := ‖phi χ 0‖ with hP
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 2 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = A' * (C' * 3 ^ n + P) * (2 ^ m * m ! * Real.exp (1 / 2)) :=
    ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨σ₀, c₁, max B0 0 * Real.exp 1 + K₁, hσ₀pos, hσ₀14, hc₁0, by positivity,
    fun s hs0 hs1 hs2 => ⟨hdiff s hs0 hs1 hs2, ?_⟩⟩
  set y := s.im with hy
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hE : 0 < Real.exp (-|y|) := Real.exp_pos _
  rcases le_or_gt |y| 1 with hsmall | hbig
  · have hmem : s ∈ Icc (0 : ℝ) σ₀ ×ℂ Icc (-1 : ℝ) 1 := by
      rw [mem_reProdIm]; exact ⟨⟨hs0, hs1⟩, abs_le.mp hsmall⟩
    have h1 : ‖H χ s‖ ≤ max B0 0 := (hB0 s hmem).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-|y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hB : 0 ≤ max B0 0 := le_max_right _ _
    calc ‖H χ s‖ ≤ max B0 0 * 1 := by linarith
      _ ≤ max B0 0 * (Real.exp 1 * Real.exp (-|y|)) := by gcongr
      _ ≤ (max B0 0 * Real.exp 1 + K₁) * Real.exp (-|y|) := by nlinarith
  · -- `|Im s| > 1`
    have hsn : 1 ≤ ‖s‖ := hbig.le.trans (Complex.abs_im_le_norm s)
    have hs00 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
    have hw1 : 1 ≤ |(1 - 2 * s).im| := by
      rw [hwim, abs_neg, abs_mul, abs_two]; linarith
    have hLb := (hC _ hw1 (hcond s hs0 hs2) (by rw [hwre]; linarith)).2
    rw [hwim, abs_neg, abs_mul, abs_two] at hLb
    set u : ℝ := 2 * |y| + 3 with hu
    have hu5 : 5 ≤ u := by linarith
    have hlogu1 : 1 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_three]
    have hlogpow : Real.log u ^ A ≤ 3 ^ n * (1 + |y|) ^ n := by
      calc Real.log u ^ A ≤ Real.log u ^ (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogu1 hAn
        _ = Real.log u ^ n := Real.rpow_natCast _ _
        _ ≤ u ^ n := pow_le_pow_left₀ (by linarith) (Real.log_le_self (by linarith)) n
        _ ≤ (3 * (1 + |y|)) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 3 ^ n * (1 + |y|) ^ n := mul_pow _ _ _
    have hphi : ‖phi χ s‖ ≤ C' * (3 ^ n * (1 + |y|) ^ n) := by
      have hlA : 0 ≤ Real.log u ^ A := Real.rpow_nonneg (by linarith) _
      calc ‖phi χ s‖ = ‖(LFunction χ (1 - 2 * s))⁻¹‖ := rfl
        _ ≤ C * Real.log u ^ A := hLb
        _ ≤ C' * Real.log u ^ A := by gcongr; exact le_max_left _ _
        _ ≤ C' * (3 ^ n * (1 + |y|) ^ n) := by gcongr
    have hpow1 : 1 ≤ (1 + |y|) ^ n := one_le_pow₀ (by linarith)
    have hP0 : 0 ≤ P := norm_nonneg _
    have hnum : ‖phi χ s‖ + P ≤ (C' * 3 ^ n + P) * (1 + |y|) ^ n := by
      nlinarith
    have hnum0 : 0 ≤ ‖phi χ s‖ + P := by positivity
    have hdiv : (‖phi χ s‖ + P) / ‖s‖ ≤ (C' * 3 ^ n + P) * (1 + |y|) ^ n :=
      (div_le_self hnum0 hsn).trans hnum
    have hG : ‖Gamma (s + 1)‖ ≤ A' * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by
      have h := hΓ (s + 1) (by simp; linarith) (by simp; linarith) (by
        have := Complex.re_le_norm (s + 1)
        simp at this; linarith)
      simpa using h
    have hdecay := poly_exp_le_exp_neg m hy0
    calc ‖H χ s‖ ≤ ‖Gamma (s + 1)‖ * ((‖phi χ s‖ + P) / ‖s‖) := norm_H_le_of_ne χ hs00
      _ ≤ (A' * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) *
          ((C' * 3 ^ n + P) * (1 + |y|) ^ n) := by gcongr
      _ = A' * (C' * 3 ^ n + P) * ((1 + |y|) ^ m * Real.exp (-(Real.pi * |y|) / 2)) := by
          rw [hm, pow_add]; ring
      _ ≤ A' * (C' * 3 ^ n + P) * (2 ^ m * m ! * Real.exp (1 / 2) * Real.exp (-|y|)) := by
          gcongr
      _ = K₁ * Real.exp (-|y|) := by rw [hK₁]; ring
      _ ≤ (max B0 0 * Real.exp 1 + K₁) * Real.exp (-|y|) := by
          have : 0 ≤ max B0 0 * Real.exp 1 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hE.le

end RiemannLab
