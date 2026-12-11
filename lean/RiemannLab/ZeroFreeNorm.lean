import RiemannLab.ZeroFreeInvL

/-!
# A zero-free half-plane implies finite weighted norms of `M_χ`

Generalises the GRH ⇒ finite norms chain of `GRHToNorm.lean` (`norm_H_le`, `fM_eq_mellinInv`,
`finiteNorms_of_GRH`) from `θ = 1/2` to an arbitrary zero-free half-plane `Re w > θ`,
`0 ≤ θ < 1`. Now `H` is holomorphic on `-1 < Re s < (1 - θ)/2` (`differentiableOn_H_of_zeroFree`),
the decay bound uses `norm_inv_LFunction_le_of_zeroFree` with `d = 1 - θ - 2c'`, and the
Mellin inversion on `Re s = -1/2` is shifted to `Re s = c'` for any `0 < c' < (1 - θ)/2`.
Taking `c' = 1 - α` gives `∫₀^∞ |M_χ(x)|² x^{1-2α} dx < ∞` for every `α ∈ ((1+θ)/2, 1)`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `H` decays like `(1 + Im² s)⁻¹` on the strip `-1/2 ≤ Re s ≤ c'`, `0 < c' < (1 - θ)/2`. -/
theorem norm_H_le_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) {c' : ℝ} (hc'0 : 0 < c') (hc' : c' < (1 - θ) / 2) :
    ∃ E : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ c' → ‖H χ s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, K, hC, hK, hbd⟩ := norm_inv_LFunction_le_of_zeroFree χ hχ hθ0 hθ1 hz (d := 1 - θ - 2 * c')
    (by linarith) (by linarith)
  set m : ℕ := ⌈K⌉₊ with hm
  have hKm : K ≤ m := Nat.le_ceil K
  -- a bound for `Γ` on the compact interval of real parts
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := 1 / 2 + ((m + 1 : ℕ) : ℝ))
    (b := c' + 1 + ((m + 1 : ℕ) : ℝ))).exists_bound_of_continuousOn (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma fun k h => by
      have := hx.1
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [h] at this
      have : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith).continuousAt.continuousWithinAt)
  -- a bound for `H` on the compact part `|Im s| ≤ 1`
  have hKc : IsCompact (Icc (-1 / 2 : ℝ) c' ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : Icc (-1 / 2 : ℝ) c' ×ℂ Icc (-1 : ℝ) 1 ⊆ stripθ θ := fun s hs => by
    rw [mem_reProdIm] at hs
    exact ⟨show -1 < s.re by linarith [hs.1.1], show s.re < (1 - θ) / 2 by linarith [hs.1.2]⟩
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn
    ((differentiableOn_H_of_zeroFree χ hχ hθ0 hz).continuousOn.mono hKsub)
  set P : ℝ := ‖phi χ 0‖ with hP
  refine ⟨2 * max B0 0 + 2 * G0 * (C * 10 ^ K + P), fun s hs1 hs2 => ?_⟩
  have hden : 0 < 1 + s.im ^ 2 := by positivity
  have hG0nn : 0 ≤ G0 := (norm_nonneg _).trans (hG0 (1 / 2 + ((m + 1 : ℕ) : ℝ))
    ⟨le_rfl, by linarith⟩)
  have hQ : 0 ≤ 2 * G0 * (C * 10 ^ K + P) := by positivity
  rcases le_or_gt |s.im| 1 with hsmall | hbig
  · have hmem : s ∈ Icc (-1 / 2 : ℝ) c' ×ℂ Icc (-1 : ℝ) 1 := by
      rw [mem_reProdIm]
      exact ⟨⟨hs1, hs2⟩, abs_le.mp hsmall⟩
    have h1 : ‖H χ s‖ ≤ max B0 0 := (hB0 s hmem).trans (le_max_left _ _)
    have h2 : s.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg s.im, sq_abs s.im]
    have h3 : max B0 0 ≤ 2 * max B0 0 * (1 + s.im ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hden]
      nlinarith [le_max_right B0 0]
    calc ‖H χ s‖ ≤ 2 * max B0 0 * (1 + s.im ^ 2)⁻¹ := h1.trans h3
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg hQ (inv_nonneg.mpr hden.le))
  · have hs0 : s ≠ 0 := fun h => by rw [h, zero_im, abs_zero] at hbig; linarith
    have hΓ : ‖Gamma (s + 1)‖ * |s.im| ^ (m + 1) ≤ G0 := by
      have h := norm_Gamma_mul_pow_le (m + 1) (s + 1) (by rw [add_re, one_re]; linarith)
      rw [add_im, one_im, add_zero, add_re, one_re] at h
      refine h.trans ((le_abs_self _).trans ?_)
      exact hG0 _ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hre1 : θ + (1 - θ - 2 * c') ≤ (1 - 2 * s).re := by simp; linarith
    have hre2 : (1 - 2 * s).re ≤ 3 := by simp; linarith
    have hφ : ‖phi χ s‖ ≤ C * (2 * |s.im| + 8) ^ K := by
      have h := hbd (1 - 2 * s) hre1 hre2
      have him : |(1 - 2 * s).im| = 2 * |s.im| := by simp [abs_mul]
      rw [him] at h
      exact h
    have hds : ‖dslope (phi χ) 0 s‖ ≤ (‖phi χ s‖ + P) / |s.im| := by
      rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, norm_div]
      exact div_le_div₀ (by positivity) (norm_sub_le _ _) (by linarith) (abs_im_le_norm s)
    have hmain := decay_arith (a := |s.im|) (P := P) (g1 := ‖Gamma (s + 1)‖) hbig.le hK hKm hC
      (norm_nonneg (phi χ 0)) (norm_nonneg (Gamma (s + 1))) hΓ hφ
    rw [sq_abs] at hmain
    calc ‖H χ s‖ = ‖Gamma (s + 1)‖ * ‖dslope (phi χ) 0 s‖ := norm_mul _ _
      _ ≤ ‖Gamma (s + 1)‖ * ((‖phi χ s‖ + P) / |s.im|) :=
          mul_le_mul_of_nonneg_left hds (norm_nonneg _)
      _ ≤ 2 * G0 * (C * 10 ^ K + P) * (1 + s.im ^ 2)⁻¹ := hmain
      _ ≤ _ := by
        rw [add_mul]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) (inv_nonneg.mpr hden.le))

/-- **Shifted Mellin inversion** on a zero-free half-plane: for `0 < c' < (1 - θ)/2` and `x > 0`,
`f(x) = (1/2π) ∫ x^{-(c'+iy)} H(c'+iy) dy`. -/
theorem fM_eq_mellinInv_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) {c' : ℝ} (hc'0 : 0 < c') (hc' : c' < (1 - θ) / 2)
    {x : ℝ} (hx : 0 < x) :
    fM χ x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-((c' : ℂ) + y * I)) • H χ (c' + y * I) := by
  obtain ⟨E, hE⟩ := norm_H_le_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -1 / 2 := ⟨_, rfl⟩
  have hE' : ∀ s : ℂ, c ≤ s.re → s.re ≤ c' → ‖H χ s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
    rw [hc]; exact hE
  clear hE
  have hS : {s : ℂ | c ≤ s.re ∧ s.re ≤ c'} ⊆ stripθ θ := fun s hs =>
    ⟨show -1 < s.re by linarith [hs.1, hc], show s.re < (1 - θ) / 2 by linarith [hs.2]⟩
  have hHd : DifferentiableOn ℂ (H χ) {s : ℂ | c ≤ s.re ∧ s.re ≤ c'} :=
    (differentiableOn_H_of_zeroFree χ hχ hθ0 hz).mono hS
  have hHb : ∀ s : ℂ, c ≤ s.re → s.re ≤ c' → ‖H χ s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := hE'
  have hcc : c ≤ c' := by rw [hc]; linarith
  -- Mellin inversion on `Re s = c`
  have hmel : ∀ y : ℝ, mellin (fM χ) (c + y * I) = H χ (c + y * I) := fun y =>
    mellin_fM χ (by simp [hc]; norm_num) (by simp [hc]; norm_num)
  have hvert : VerticalIntegrable (mellin (fM χ)) c := by
    have := integrable_vertical hHd hHb ⟨le_rfl, hcc⟩
    refine this.congr (Eventually.of_forall fun y => ?_)
    exact (hmel y).symm
  have hcont : ContinuousAt (fM χ) x := by
    have h1 : ContinuousAt (Mt χ) x := (continuousOn_Mt χ).continuousAt (Ioi_mem_nhds hx)
    exact h1.sub (continuous_const.mul continuous_g).continuousAt
  have hinv := mellinInv_mellin_eq c (fM χ) hx
    (mellinConvergent_fM χ (by simp [hc]; norm_num) (by simp [hc]; norm_num)) hvert hcont
  rw [← hinv, mellinInv]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  have hcongr : (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) • mellin (fM χ) (c + y * I))
      = fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) • H χ (c + y * I) := by
    funext y; rw [hmel y]
  rw [hcongr]
  -- the contour shift from `Re s = c` to `Re s = c'`
  set X : ℝ := x ^ (-c) + x ^ (-c') with hX
  have hX0 : 0 ≤ X := by positivity
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  refine integral_vertical_eq (Φ := fun s => (x : ℂ) ^ (-s) • H χ s) (E := X * E) hcc ?_ ?_
  · intro s hs
    exact ((differentiableAt_id.neg.const_cpow (Or.inl hx')).differentiableWithinAt).mul
      (hHd s hs)
  · intro s h1 h2
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, mul_assoc]
    exact mul_le_mul (rpow_le_of_mem hx h1 h2) (hHb s h1 h2) (norm_nonneg _) hX0

/-- **Zero-free half-plane ⇒ finite norm.** If `L(·, χ)` has no zeros on `Re w > θ`, then
`∫₀^∞ |M_χ(x)|² x^{1-2α} dx < ∞` for every `α ∈ ((1+θ)/2, 1)`. -/
theorem integrableOn_M_of_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {θ α : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hz : ZeroFreeRe χ θ) (hα : (1 + θ) / 2 < α) (hα1 : α < 1) :
    IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  set c' : ℝ := 1 - α with hc'
  have hc'0 : 0 < c' := by linarith
  have hc'1 : c' < (1 - θ) / 2 := by linarith
  obtain ⟨E, hE⟩ := norm_H_le_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1
  have hS : {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} ⊆ stripθ θ := fun s hs =>
    ⟨show -1 < s.re by linarith [hs.1], show s.re < (1 - θ) / 2 by linarith [hs.2]⟩
  have hHd : DifferentiableOn ℂ (H χ) {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} :=
    (differentiableOn_H_of_zeroFree χ hχ hθ0 hz).mono hS
  have hmem : c' ∈ Icc (-1 / 2 : ℝ) c' := ⟨by linarith, le_rfl⟩
  set h : ℝ → ℂ := fun y => H χ (c' + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (c' + y * I) (by simp; linarith) (by simp)
    simpa [hh] using this
  have h2 : MemLp h 2 := by
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    refine (integrable_inv_one_add_sq.const_mul (E ^ 2)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hu0 : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
    have hu1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖h y‖ ^ 2 ≤ (E * (1 + y ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
      _ = E ^ 2 * ((1 + y ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) := by ring
      _ ≤ E ^ 2 * (1 * (1 + y ^ 2)⁻¹) := by gcongr
      _ = E ^ 2 * (1 + y ^ 2)⁻¹ := by ring
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := c') (f := fM χ)
    (fun x hx => fM_eq_mellinInv_of_zeroFree χ hχ hθ0 hθ1 hz hc'0 hc'1 hx)
  -- `M_χ = f + C_χ e^{-x}`
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hsum : IntegrableOn (fun x : ℝ => 2 * (‖fM χ x‖ ^ 2 * x ^ (2 * c' - 1))
      + 2 * ‖Cχ χ‖ ^ 2 * (Real.exp (-x) * x ^ ((2 - 2 * α) - 1))) (Ioi 0) :=
    (hw.const_mul 2).add (hexp.const_mul _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_M χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show (0:ℝ) < x from hx)))
  refine hsum.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx
  have hMx : M χ x = fM χ x + Cχ χ * (Real.exp (-x) : ℂ) := by
    simp only [M, fM, Cχ, g]
    push_cast
    ring
  have hpow : x ^ (2 * c' - 1) = x ^ (1 - 2 * α) := by rw [hc']; congr 1; ring
  have hpow' : x ^ ((2 - 2 * α) - 1) = x ^ (1 - 2 * α) := by congr 1; ring
  have hp0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
  have he : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-x)]
  have hsq : ‖M χ x‖ ^ 2 ≤ 2 * ‖fM χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
    rw [hMx]
    have h1 := norm_add_le (fM χ x) (Cχ χ * (Real.exp (-x) : ℂ))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h0 := norm_nonneg (fM χ x + Cχ χ * (Real.exp (-x) : ℂ))
    nlinarith [sq_nonneg (‖fM χ x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (fM χ x),
      norm_nonneg (Cχ χ), Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow, hpow']
  have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
  calc ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ (2 * ‖fM χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hp0
    _ ≤ (2 * ‖fM χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x)) * x ^ (1 - 2 * α) := by
        gcongr
    _ = _ := by ring

/-- Sanity check: recovers `finiteNorms_of_GRH`. -/
theorem finiteNorms_of_GRH' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) :
    FiniteNorms χ := fun α hα =>
  integrableOn_M_of_zeroFree χ hχ (by norm_num) (by norm_num) (zeroFreeRe_of_GRH χ hχ hGRH)
    (by linarith [hα.1]) hα.2

end RiemannLab
