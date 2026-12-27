import RiemannLab.UncondExpansion
import RiemannLab.MajoranaComplete
import RiemannLab.InvLLine

/-!
# The endpoint `α = 1`

At `α = 1` the counterterm line is `Re s = 0`, where `w = 1 - 2s` has `Re w = 1`. Mathlib's
nonvanishing of `L(w, χ)` on `Re w ≥ 1` makes `H` holomorphic on `-1/2 ≤ Re s ≤ 0`, and a
polynomial bound for `1/L` on `1 ≤ Re w ≤ 3` (`InvLLineBound`, proved in `InvLLine.lean`) replaces the GRH input of
`GRHToNorm.lean`. This gives, unconditionally for nontrivial `χ`:

* Mellin inversion on `Re s = 0` (`fM_eq_mellinInv_zero`),
* `∫₀^∞ |f_χ(x)|² x^{-1} dx = 𝓒(1)` (`normF_eq_counterterm_one'`),
* Parseval in Majorana's level basis at `α = 1` (`tower_hasSum_counterterm_one'`).
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]


/-- **`H` is holomorphic on `-1/2 ≤ Re s ≤ 0`.** There `Re(1 - 2s) ≥ 1`, where `L(·, χ)` has no
zeros, so `φ(s) = 1/L(1 - 2s, χ)` is holomorphic, and so is `H(s) = Γ(s+1) (φ(s) - φ(0))/s`. -/
theorem differentiableOn_H_endpoint (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (H χ) {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 0} := by
  intro s hs
  have hre : 1 ≤ (1 - 2 * s).re := by simp; linarith [hs.2]
  exact (differentiableAt_H_of_L_ne χ hχ (LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre)
    (by linarith [hs.1])).differentiableWithinAt

/-- **Decay of `H` on `-1/2 ≤ Re s ≤ 0`.** Given a polynomial bound for `1/L(w, χ)` on
`1 ≤ Re w ≤ 3`, `|H(s)| ≤ E (1 + Im² s)⁻¹` on the closed strip `-1/2 ≤ Re s ≤ 0`. -/
theorem norm_H_le_endpoint (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hB : InvLLineBound χ) :
    ∃ E : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → ‖H χ s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
  obtain ⟨C, K, hC, hK, hbd⟩ := hB
  set m : ℕ := ⌈K⌉₊ with hm
  have hKm : K ≤ m := Nat.le_ceil K
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := 1 / 2 + ((m + 1 : ℕ) : ℝ))
    (b := 1 + ((m + 1 : ℕ) : ℝ))).exists_bound_of_continuousOn (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma fun k h => by
      have := hx.1
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [h] at this
      have : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith).continuousAt.continuousWithinAt)
  have hKc : IsCompact (Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1 ⊆ {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 0} :=
    fun s hs => by
      rw [mem_reProdIm] at hs
      exact ⟨hs.1.1, hs.1.2⟩
  obtain ⟨B0, hB0⟩ := hKc.exists_bound_of_continuousOn
    ((differentiableOn_H_endpoint χ hχ).continuousOn.mono hKsub)
  set P : ℝ := ‖phi χ 0‖ with hP
  refine ⟨2 * max B0 0 + 2 * G0 * (C * 10 ^ K + P), fun s hs1 hs2 => ?_⟩
  have hden : 0 < 1 + s.im ^ 2 := by positivity
  have hG0nn : 0 ≤ G0 := (norm_nonneg _).trans (hG0 (1 / 2 + ((m + 1 : ℕ) : ℝ))
    ⟨le_rfl, by linarith⟩)
  have hQ : 0 ≤ 2 * G0 * (C * 10 ^ K + P) := by positivity
  rcases le_or_gt |s.im| 1 with hsmall | hbig
  · have hmem : s ∈ Icc (-1 / 2 : ℝ) 0 ×ℂ Icc (-1 : ℝ) 1 := by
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
    have hre1 : 1 ≤ (1 - 2 * s).re := by simp; linarith
    have hre2 : (1 - 2 * s).re ≤ 3 := by simp; linarith
    have hφ : ‖phi χ s‖ ≤ C * (2 * |s.im| + 8) ^ K := by
      have h := hbd (1 - 2 * s) hre1 hre2
      have him : |(1 - 2 * s).im| = 2 * |s.im| := by simp [abs_mul]
      rw [him] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Real.rpow_le_rpow (by positivity) (by linarith) hK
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

/-- **Mellin inversion on `Re s = 0`.** Given the bound `InvLLineBound χ`, for `x > 0`,
`f(x) = (1/2π) ∫ x^{-iy} H(iy) dy`: Mellin inversion on `Re s = -1/2` followed by a contour shift
across the strip `-1/2 ≤ Re s ≤ 0`, where `H` is holomorphic and `O((1 + Im² s)⁻¹)`. -/
theorem fM_eq_mellinInv_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hB : InvLLineBound χ)
    {x : ℝ} (hx : 0 < x) :
    fM χ x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(((0 : ℝ) : ℂ) + y * I)) •
      H χ (((0 : ℝ) : ℂ) + y * I) := by
  obtain ⟨E, hE⟩ := norm_H_le_endpoint χ hχ hB
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -1 / 2 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = 0 := ⟨_, rfl⟩
  have hHb : ∀ s : ℂ, c ≤ s.re → s.re ≤ c' → ‖H χ s‖ ≤ E * (1 + s.im ^ 2)⁻¹ := by
    rw [hc, hc']; exact hE
  clear hE
  have hHd : DifferentiableOn ℂ (H χ) {s : ℂ | c ≤ s.re ∧ s.re ≤ c'} := by
    rw [hc, hc']; exact differentiableOn_H_endpoint χ hχ
  have hcc : c ≤ c' := by rw [hc, hc']; norm_num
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
  rw [← hc', ← hinv, mellinInv]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  have hcongr : (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) • mellin (fM χ) (c + y * I))
      = fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) • H χ (c + y * I) := by
    funext y; rw [hmel y]
  rw [hcongr]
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

/-- Given `InvLLineBound χ`, `H` on the line `Re s = 0` is in `L¹ ∩ L²`. -/
lemma H_line_mem_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hB : InvLLineBound χ) :
    Integrable (fun y : ℝ => H χ (((0 : ℝ) : ℂ) + y * I)) ∧
      MemLp (fun y : ℝ => H χ (((0 : ℝ) : ℂ) + y * I)) 2 := by
  obtain ⟨E, hE⟩ := norm_H_le_endpoint χ hχ hB
  have hHd := differentiableOn_H_endpoint χ hχ
  have hmem : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  set h : ℝ → ℂ := fun y => H χ (((0 : ℝ) : ℂ) + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (((0 : ℝ) : ℂ) + y * I) (by simp; norm_num) (by simp)
    simpa [hh] using this
  refine ⟨hi, ?_⟩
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

/-- **The endpoint norm is finite.** Given `InvLLineBound χ`,
`∫₀^∞ |f_χ(x)|² x^{-1} dx < ∞`. -/
theorem integrableOn_fM_endpoint (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : InvLLineBound χ) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (-1 : ℝ)) (Ioi 0) := by
  obtain ⟨hi, h2⟩ := H_line_mem_zero χ hχ hB
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := 0) (f := fM χ)
    (fun x hx => fM_eq_mellinInv_zero χ hχ hB hx)
  rwa [show 2 * (0 : ℝ) - 1 = -1 by norm_num] at hw

/-- **Plancherel at the endpoint `α = 1`.** Given `InvLLineBound χ`,
`∫₀^∞ |f_χ(x)|² x^{-1} dx = 𝓒(1) = (1/2π) ∫ |H(iy)|² dy`. -/
theorem normF_eq_counterterm_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : InvLLineBound χ) :
    ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (-1 : ℝ) = counterterm χ 1 := by
  obtain ⟨hi, h2⟩ := H_line_mem_zero χ hχ hB
  have hw := weighted_norm_eq_of_mellinInv hi h2 (c := 0) (f := fM χ)
    (fun x hx => fM_eq_mellinInv_zero χ hχ hB hx)
  rw [show 2 * (0 : ℝ) - 1 = -1 by norm_num] at hw
  rw [hw, counterterm, show (1 : ℝ) - 1 = 0 by norm_num]

lemma memLp_fVecFun_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hB : InvLLineBound χ) :
    MemLp (fVecFun χ 1) 2 νpos := by
  have hc : ContinuousOn (fVecFun χ 1) (Ioi 0) := by
    have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * (1 : ℝ)) / 2)) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    exact (Complex.continuous_ofReal.comp_continuousOn h2).mul (continuousOn_fM χ)
  have hm : AEStronglyMeasurable (fVecFun χ 1) νpos := hc.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine IntegrableOn.congr_fun (integrableOn_fM_endpoint χ hχ hB)
    (fun x hx => ?_) measurableSet_Ioi
  rw [norm_fVecFun_sq χ 1 hx]
  norm_num

/-- **Parseval for the tower at `α = 1`.** Given `InvLLineBound χ`, the coefficients
`c_m(1) = ∫₀^∞ ψ_m(x) f_χ(x) x^{-1} dx` of `f_χ` in Majorana's level basis satisfy
`Σ_m |c_m(1)|² = 𝓒(1)`. -/
theorem tower_hasSum_counterterm_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : InvLLineBound χ) :
    HasSum (fun m => ‖towerCoeff χ 1 m‖ ^ 2) (counterterm χ 1) := by
  have hα0 : (0 : ℝ) < 1 := one_pos
  have hF := memLp_fVecFun_one χ hχ hB
  obtain ⟨v, hv⟩ : ∃ v : Lp ℂ 2 νpos, v = hF.toLp (fVecFun χ 1) := ⟨_, rfl⟩
  have hcoe : (v : ℝ → ℂ) =ᵐ[νpos] fVecFun χ 1 := by
    rw [hv]
    exact hF.coeFn_toLp
  have hc : ∀ m, (levelBasis hα0).repr v m = towerCoeff χ 1 m := by
    intro m
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe, inner_levelVec, towerCoeff_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  have hn : ‖v‖ ^ 2 = counterterm χ 1 := by
    rw [L2_norm_sq_eq', ← normF_eq_counterterm_one χ hχ hB]
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [h1, norm_fVecFun_sq χ 1 hx]
    norm_num
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((levelBasis hα0).repr v)
  rw [LinearIsometryEquiv.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hc] at h
  rwa [hn] at h

/-! ### Unconditional forms -/

/-- **The endpoint norm is finite**, unconditionally for nontrivial `χ`:
`∫₀^∞ |f_χ(x)|² x^{-1} dx < ∞`. -/
theorem integrableOn_fM_endpoint' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (-1 : ℝ)) (Ioi 0) :=
  integrableOn_fM_endpoint χ hχ (invLLineBound χ hχ)

/-- **Plancherel at `α = 1`**, unconditionally for nontrivial `χ`:
`∫₀^∞ |f_χ(x)|² x^{-1} dx = 𝓒(1)`. -/
theorem normF_eq_counterterm_one' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (-1 : ℝ) = counterterm χ 1 :=
  normF_eq_counterterm_one χ hχ (invLLineBound χ hχ)

/-- **Parseval for the tower at `α = 1`**, unconditionally for nontrivial `χ`:
`Σ_m |c_m(1)|² = 𝓒(1)`. -/
theorem tower_hasSum_counterterm_one' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    HasSum (fun m => ‖towerCoeff χ 1 m‖ ^ 2) (counterterm χ 1) :=
  tower_hasSum_counterterm_one χ hχ (invLLineBound χ hχ)

end RiemannLab
