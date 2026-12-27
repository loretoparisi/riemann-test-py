import RiemannLab.GRHIff
import RiemannLab.MajoranaTower

/-!
# A Mellin-side counterterm for the fixed-cutoff norm

Write `f_χ = M_χ − C_χ e^{-x}` (`fM`, `C_χ = 1/L(1, χ)`; the subtraction removes the constant
`M_χ(0) = 1/L(1, χ)` and changes no norm's finiteness) and

* `N_T(α) = ∫₀^T |f_χ(x)|² x^{1-2α} dx`, the norm at a fixed, finite cutoff `T`
  (finite for every `χ`, `truncF_integrable`), and
* `𝓒(α) = (1/2π) ∫ |H(1-α+iy)|² dy`, `H(s) = Γ(s) (1/L(1-2s, χ) − 1/L(1, χ))` (`H_eq`), the
  boost-side expectation in `D⁺_{1-α}`, computed from `L` on the line `Re w = 2α − 1` alone.

The regularised quantity is `Δ_T(α) = N_T(α) − 𝓒(α)`: the cutoff stays fixed and the term
subtracted does not depend on `T`, so every `T`-dependence (and the off-line divergence) is left
as it is.

**Proved here (no `sorry`).**

* `normF_eq_counterterm`: under GRH, `∫₀^∞ |f_χ|² x^{1-2α} dx = 𝓒(α)` for `α ∈ (3/4, 1)`
  (Plancherel through the shifted Mellin inversion of `GRHToNorm.lean`).
* `grh_iff_counterterm`: GRH ⇔ `N_T(α) ≤ 𝓒(α)` for every `α ∈ (3/4, 1)` and every `T ≥ 0`.
  Each inequality involves two finite numbers at a fixed cutoff.
* `not_grh_of_cutoff_excess`: one `(α, T)` with `N_T(α) > 𝓒(α)` disproves GRH for `χ`.
* `truncF_mono`: `T ↦ N_T(α)` is nondecreasing, so once `Δ_T > 0` it stays positive.
* `tower_bessel_le_counterterm`: under GRH, the partial sums `Σ_{m<n} |⟨e_m, v⟩|²` of any
  orthonormal family (Majorana's tower) are `≤ 𝓒(α)`, given the named identification
  `‖v‖² = ∫₀^∞ |f_χ|² x^{1-2α}` of `v` with the `D⁺_α` vector of `f_χ` (removed in `MajoranaBasis.lean`, `tower_sum_le_counterterm`).

**Not proved.** That an off-line zero forces `Δ_T > 0` at some explicit `T` (that needs the zero
expansion, `ZeroExpansion` in `Blowup.lean`), and any statement for a fixed `T` alone: a finite
`Δ_T ≤ 0` never proves GRH, it only fails to refute it.
-/

open Complex MeasureTheory Set Filter DirichletCharacter
open scoped FourierTransform InnerProductSpace

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### Plancherel along the shifted line -/

/-- The equality form of `integrableOn_weighted_of_mellinInv`: if `f(x) = (1/2π) ∫ x^{-(c+iy)} h(y) dy`
on `x > 0` with `h ∈ L¹ ∩ L²`, then `∫₀^∞ |f(x)|² x^{2c-1} dx = (1/2π) ∫ |h|²`. -/
theorem weighted_norm_eq_of_mellinInv {h : ℝ → ℂ} (hi : Integrable h) (h2 : MemLp h 2)
    {c : ℝ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, 0 < x → f x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + y * I)) • h y) :
    ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2 * x ^ (2 * c - 1) = (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖h y‖ ^ 2 := by
  set k : ℝ := (1 / (2 * Real.pi)) ^ 2 with hk
  have hfx : ∀ x : ℝ, 0 < x → ‖f x‖ ^ 2 * x ^ (2 * c - 1)
      = k * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2 * x⁻¹ := by
    intro x hx
    rw [hf x hx, Real.fourier_real_eq_integral_exp_smul]
    have hint : ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + y * I)) • h y
        = ((x ^ (-c) : ℝ) : ℂ) * ∫ v : ℝ, Complex.exp
          (↑(-2 * Real.pi * v * (Real.log x / (2 * Real.pi))) * I) • h v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [smul_eq_mul]
      rw [cpow_eq_fourier_kernel hx c y]
      ring
    rw [hint, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.pi)), hk]
    have hxc : (x ^ (-c)) ^ 2 * x ^ (2 * c - 1) = x⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_neg_one]
      congr 1
      push_cast
      ring
    calc (1 / (2 * Real.pi) * (x ^ (-c) * ‖∫ v : ℝ, Complex.exp
          (↑(-2 * Real.pi * v * (Real.log x / (2 * Real.pi))) * I) • h v‖)) ^ 2 * x ^ (2 * c - 1)
        = (1 / (2 * Real.pi)) ^ 2 * ‖∫ v : ℝ, Complex.exp
          (↑(-2 * Real.pi * v * (Real.log x / (2 * Real.pi))) * I) • h v‖ ^ 2
          * ((x ^ (-c)) ^ 2 * x ^ (2 * c - 1)) := by ring
      _ = _ := by rw [hxc]
  have himage : Real.exp '' univ = Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  calc ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2 * x ^ (2 * c - 1)
      = ∫ x in Ioi (0:ℝ), k * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2 * x⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => hfx x hx)
    _ = ∫ u : ℝ, k * ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2 := by
        rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
          Measure.restrict_univ]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [smul_eq_mul, Real.log_exp, abs_of_pos (Real.exp_pos u)]
        field_simp
    _ = k * ((2 * Real.pi) * ∫ v : ℝ, ‖𝓕 h v‖ ^ 2) := by
        have hcd := Measure.integral_comp_div (fun v => ‖𝓕 h v‖ ^ 2) (2 * Real.pi)
        rw [integral_const_mul, hcd, smul_eq_mul, abs_of_pos hpi]
    _ = (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖h y‖ ^ 2 := by
        rw [plancherel hi h2, hk]
        field_simp

/-! ### The counterterm -/

/-- `H(s) = Γ(s) (1/L(1-2s, χ) − 1/L(1, χ))` away from `s = 0`. -/
lemma H_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 0) :
    H χ s = Gamma s * (phi χ s - Cχ χ) := by
  rw [H, dslope_of_ne _ hs, slope_def_field, Complex.Gamma_add_one s hs, phi_zero, sub_zero]
  have hs' := mul_inv_cancel₀ hs
  rw [div_eq_mul_inv]
  linear_combination (Gamma s * (phi χ s - Cχ χ)) * hs'

/-- **The counterterm** `𝓒(α) = (1/2π) ∫ |H(1-α+iy)|² dy`: a number computed from `L(·, χ)` on the
line `Re w = 2α − 1`, with no cutoff.

This is the true `C(α)` only when `L(·, χ)` has no zero on that line, which GRH guarantees for
`α ∈ (3/4, 1)`. Otherwise Lean's `1/0 = 0` and the junk value of a non-integrable integral can
make it a different finite number. The theorems that use it are unaffected: the GRH direction
assumes GRH, and the converse only needs some finite bound. -/
def counterterm (χ : DirichletCharacter ℂ N) (α : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2

/-- Under GRH, `H` on the line `Re s = c' ∈ (0, 1/4)` is in `L¹ ∩ L²`. -/
lemma H_line_mem (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {c' : ℝ}
    (hc'0 : 0 < c') (hc'1 : c' < 1 / 4) :
    Integrable (fun y : ℝ => H χ (c' + y * I)) ∧ MemLp (fun y : ℝ => H χ (c' + y * I)) 2 := by
  obtain ⟨E, hE⟩ := norm_H_le χ hχ hGRH hc'0 hc'1
  have hS : {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} ⊆ stripU := fun s hs =>
    ⟨show -1 < s.re by linarith [hs.1], show s.re < 1 / 4 by linarith [hs.2]⟩
  have hHd : DifferentiableOn ℂ (H χ) {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ c'} :=
    (differentiableOn_H χ hχ hGRH).mono hS
  have hmem : c' ∈ Icc (-1 / 2 : ℝ) c' := ⟨by linarith, le_rfl⟩
  set h : ℝ → ℂ := fun y => H χ (c' + y * I) with hh
  have hi : Integrable h := integrable_vertical hHd (fun s h1 h2 => hE s h1 h2) hmem
  have hcont : Continuous h := continuous_vertical hHd hmem
  have hbd : ∀ y : ℝ, ‖h y‖ ≤ E * (1 + y ^ 2)⁻¹ := fun y => by
    have := hE (c' + y * I) (by simp; linarith) (by simp)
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

/-- Under GRH the full norm of `f_χ` is finite. -/
lemma integrableOn_fM_of_GRH (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  have hc'0 : 0 < 1 - α := by linarith [hα.2]
  have hc'1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hi, h2⟩ := H_line_mem χ hχ hGRH hc'0 hc'1
  have hw := integrableOn_weighted_of_mellinInv hi h2 (c := 1 - α) (f := fM χ)
    (fun x hx => fM_eq_mellinInv χ hχ hGRH hc'0 hc'1 hx)
  rwa [show 2 * (1 - α) - 1 = 1 - 2 * α by ring] at hw

/-- **Plancherel for the counterterm.** Under GRH, for `α ∈ (3/4, 1)`,
`∫₀^∞ |f_χ(x)|² x^{1-2α} dx = 𝓒(α)`. -/
theorem normF_eq_counterterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) = counterterm χ α := by
  have hc'0 : 0 < 1 - α := by linarith [hα.2]
  have hc'1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hi, h2⟩ := H_line_mem χ hχ hGRH hc'0 hc'1
  have hw := weighted_norm_eq_of_mellinInv hi h2 (c := 1 - α) (f := fM χ)
    (fun x hx => fM_eq_mellinInv χ hχ hGRH hc'0 hc'1 hx)
  rw [show 2 * (1 - α) - 1 = 1 - 2 * α by ring] at hw
  rw [hw, counterterm]

/-! ### The fixed-cutoff norm of `f_χ` -/

lemma M_eq_fM_add (χ : DirichletCharacter ℂ N) (x : ℝ) :
    M χ x = fM χ x + Cχ χ * (Real.exp (-x) : ℂ) := by
  simp only [M, fM, Cχ, g]
  push_cast
  ring

lemma fM_eq_M_sub (χ : DirichletCharacter ℂ N) (x : ℝ) :
    fM χ x = M χ x - Cχ χ * (Real.exp (-x) : ℂ) := by
  rw [M_eq_fM_add]; ring

lemma continuousOn_fM (χ : DirichletCharacter ℂ N) : ContinuousOn (fM χ) (Ioi 0) := by
  have h : fM χ = fun x => M χ x - Cχ χ * (Real.exp (-x) : ℂ) := funext (fM_eq_M_sub χ)
  rw [h]
  have he : Continuous fun x : ℝ => (Real.exp (-x) : ℂ) := by fun_prop
  exact (continuousOn_M χ).sub (continuousOn_const.mul he.continuousOn)

lemma norm_fM_le_on_Ioc (χ : DirichletCharacter ℂ N) {T x : ℝ} (hx : x ∈ Ioc 0 T) :
    ‖fM χ x‖ ≤ Z 1 * T + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖ := by
  have h1 := norm_M_le_on_Ioc χ hx
  have he : ‖Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖Cχ χ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
  rw [fM_eq_M_sub]
  calc ‖M χ x - Cχ χ * (Real.exp (-x) : ℂ)‖
      ≤ ‖M χ x‖ + ‖Cχ χ * (Real.exp (-x) : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- **The fixed cutoff is finite for every character, unconditionally.** -/
theorem truncF_integrable (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1) (T : ℝ) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioc 0 T) := by
  set B := Z 1 * T + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖ with hB
  have hint : IntegrableOn (fun x : ℝ => B ^ 2 * x ^ (1 - 2 * α)) (Ioc 0 T) := by
    rcases le_or_gt T 0 with hT | hT
    · rw [Ioc_eq_empty (not_lt.mpr hT)]
      exact integrableOn_empty
    · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := 1 - 2 * α)
        (by linarith)).1
      exact this.const_mul _
  have hc : ContinuousOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) :=
    ((continuousOn_fM χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  refine Integrable.mono' hint
    ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
  have hx0 : 0 < x := hx.1
  have hp : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  have hM := norm_fM_le_on_Ioc χ hx
  have hM0 := norm_nonneg (fM χ x)
  have hsq : ‖fM χ x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hM0 hM 2
  exact mul_le_mul_of_nonneg_right hsq hp

lemma integrandF_nonneg (χ : DirichletCharacter ℂ N) (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx _)

/-- **`T ↦ N_T(α)` is nondecreasing**: `Δ_T = N_T − 𝓒` can only grow with the cutoff. -/
theorem truncF_mono (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1) {S T : ℝ} (hS : 0 ≤ S)
    (hST : S ≤ T) :
    ∫ x in (0:ℝ)..S, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ∫ x in (0:ℝ)..T, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
  refine intervalIntegral.integral_mono_interval le_rfl hS hST ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hS.trans hST)).2 (truncF_integrable χ hα T))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact integrandF_nonneg χ α hx.1.le

/-- Finite norm of `f_χ` gives finite norm of `M_χ` (they differ by `C_χ e^{-x}`). -/
lemma integrableOn_M_of_fM (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1)
    (hw : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hsum : IntegrableOn (fun x : ℝ => 2 * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      + 2 * ‖Cχ χ‖ ^ 2 * (Real.exp (-x) * x ^ ((2 - 2 * α) - 1))) (Ioi 0) :=
    (hw.const_mul 2).add (hexp.const_mul _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_M χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show (0:ℝ) < x from hx)))
  refine hsum.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx
  have hMx := M_eq_fM_add χ x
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
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow']
  have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
  calc ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ (2 * ‖fM χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hp0
    _ ≤ (2 * ‖fM χ x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x)) * x ^ (1 - 2 * α) := by
        gcongr
    _ = _ := by ring

/-! ### The criterion at a fixed, finite cutoff -/

/-- Under GRH every fixed cutoff stays below the counterterm: `Δ_T(α) ≤ 0`. -/
theorem truncF_le_counterterm_of_GRH (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0:ℝ)..T, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤ counterterm χ α := by
  rw [← normF_eq_counterterm χ hχ hGRH hα, intervalIntegral.integral_of_le hT]
  refine setIntegral_mono_set (integrableOn_fM_of_GRH χ hχ hGRH hα) ?_
    (ae_of_all _ fun x (hx : x ∈ Ioc (0 : ℝ) T) => (Ioc_subset_Ioi_self hx : x ∈ Ioi (0 : ℝ)))
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun x hx => integrandF_nonneg χ α (le_of_lt hx))

/-- **GRH ⇔ every fixed cutoff stays below the counterterm.** For a primitive nontrivial `χ`:
GRH holds iff `∫₀^T |f_χ|² x^{1-2α} dx ≤ 𝓒(α)` for every `α ∈ (3/4, 1)` and every `T ≥ 0`.
Both sides of each inequality are finite numbers at a fixed cutoff. -/
theorem grh_iff_counterterm (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1, ∀ T : ℝ, 0 ≤ T →
      ∫ x in (0:ℝ)..T, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤ counterterm χ α := by
  constructor
  · intro hG α hα T hT
    exact truncF_le_counterterm_of_GRH χ hχ hG hα hT
  · intro h
    refine grh_of_finiteNorms' χ hprim hχ (fun α hα => ?_)
    refine integrableOn_M_of_fM χ hα.2 ?_
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (counterterm χ α) 0
      (fun T : ℝ => truncF_integrable χ hα.2 T) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine le_trans (le_of_eq ?_) (h α hα T hT)
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' : x ∈ Icc (0 : ℝ) T := by rw [← uIcc_of_le hT]; exact hx
    simp only [Real.norm_eq_abs]
    exact abs_of_nonneg (integrandF_nonneg χ α hx'.1)

/-- **A single finite cutoff can refute GRH.** If `N_T(α) > 𝓒(α)` for one `α ∈ (3/4, 1)` and one
`T ≥ 0`, then GRH fails for `χ`. -/
theorem not_grh_of_cutoff_excess (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α T : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) (hT : 0 ≤ T)
    (hex : counterterm χ α < ∫ x in (0:ℝ)..T, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) : ¬ GRH χ :=
  fun hG => absurd (truncF_le_counterterm_of_GRH χ hχ hG hα hT) (not_le.mpr hex)

/-! ### Majorana's tower: Bessel against the counterterm -/

/-- **Tower partial sums stay below the counterterm under GRH**, for any orthonormal family
(Majorana's level basis of `D⁺_α`), given the named identification `hv` of `v` with the `D⁺_α`
vector of `f_χ`. This is Bessel's inequality plus `normF_eq_counterterm`; the concrete
Laguerre basis is treated in `MajoranaBasis.lean` (`levelVec_orthonormal`, `tower_sum_le_counterterm`). -/
theorem tower_bessel_le_counterterm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1)
    {e : ℕ → E} (he : Orthonormal ℂ e) (v : E)
    (hv : ‖v‖ ^ 2 = ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (n : ℕ) :
    ∑ m ∈ Finset.range n, ‖⟪e m, v⟫_ℂ‖ ^ 2 ≤ counterterm χ α := by
  rw [← normF_eq_counterterm χ hχ hGRH hα, ← hv]
  exact Orthonormal.sum_inner_products_le v he

end RiemannLab
