import RiemannLab.ZeroMult

/-!
# The zero expansion with zeros of any multiplicity

For a primitive `χ ≠ 1` with GRH, multiplicities bounded by `K` and
`Σ_ρ Σ_{j < mult ρ} |zeroCoef χ ρ j| < ∞`, `M_χ(x) = Σ_ρ zeroTerm χ ρ x + r(x)` on `x > 1` with
`∫₁^∞ |r|² x^{-1/2} < ∞` (`zeroExpansionMult_of_GRH`). The proof is the contour shift of
`ContourShift.lean`; only the residue step changes: at a zero of multiplicity `k`, `x^{-s} H(s)` has a
pole of order `k` with residue `-zeroTerm χ ρ x` (`principalPart_Fx`, `ppCoef_zero`), and the
rectangle residue theorem for poles of finite order is used
(`RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_principalPart`).
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped Nat Interval

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `|(log x)^j x^{-1/4}| ≤ (4(K+1))^K` for `x ≥ 1`, `j ≤ K`. -/
lemma log_pow_mul_rpow_le {K j : ℕ} (hjK : j ≤ K) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ j * x ^ (-1 / 4 : ℝ) ≤ (4 * ((K : ℝ) + 1)) ^ K := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set A : ℝ := 4 * ((K : ℝ) + 1) with hA
  have hA1 : 1 ≤ A := by have := (Nat.cast_nonneg K : (0:ℝ) ≤ K); linarith
  have hA0 : 0 < A := by linarith
  have hε0 : 0 < A⁻¹ := inv_pos.mpr hA0
  have hlog : Real.log x ≤ x ^ A⁻¹ / A⁻¹ := Real.log_le_rpow_div hx0.le hε0
  have h1 : Real.log x ^ j ≤ (x ^ A⁻¹ / A⁻¹) ^ j := pow_le_pow_left₀ hL0 hlog j
  have h2 : (x ^ A⁻¹ / A⁻¹) ^ j = x ^ (A⁻¹ * j) * A ^ j := by
    rw [div_inv_eq_mul, mul_pow, ← Real.rpow_mul_natCast hx0.le]
  have h3 : x ^ (A⁻¹ * j) ≤ x ^ (1 / 4 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    rw [inv_mul_eq_div, div_le_iff₀ hA0]
    have : (j : ℝ) ≤ K := by exact_mod_cast hjK
    rw [hA]; linarith
  have h4 : A ^ j ≤ A ^ K := pow_le_pow_right₀ hA1 hjK
  have h5 : x ^ (1 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hxp : 0 ≤ x ^ (-1 / 4 : ℝ) := by positivity
  calc Real.log x ^ j * x ^ (-1 / 4 : ℝ) ≤ (x ^ (A⁻¹ * j) * A ^ j) * x ^ (-1 / 4 : ℝ) := by
        rw [← h2]; gcongr
    _ ≤ (x ^ (1 / 4 : ℝ) * A ^ K) * x ^ (-1 / 4 : ℝ) := by gcongr
    _ = A ^ K := by rw [mul_comm (x ^ (1 / 4 : ℝ)), mul_assoc, h5, mul_one]

/-- `|zeroTerm χ ρ x| ≤ (4(K+1))^K Σ_j |zeroCoef χ ρ j|` for `x ≥ 1`, `ρ` on the critical line. -/
lemma norm_zeroTerm_le (χ : DirichletCharacter ℂ N) {K : ℕ} {ρ : ℂ} (hK : mult χ ρ ≤ K)
    (hre : ρ.re = 1 / 2) {x : ℝ} (hx : 1 ≤ x) :
    ‖zeroTerm χ ρ x‖ ≤
      (4 * ((K : ℝ) + 1)) ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [zeroTerm, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
  have hre' : (-((1 - ρ) / 2)).re = -1 / 4 := by simp [hre]; norm_num
  rw [hre']
  have hxp : 0 ≤ x ^ (-1 / 4 : ℝ) := by positivity
  calc ‖∑ j ∈ Finset.range (mult χ ρ), zeroCoef χ ρ j * (Real.log x : ℂ) ^ j‖ * x ^ (-1 / 4 : ℝ)
      ≤ (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ * Real.log x ^ j) *
          x ^ (-1 / 4 : ℝ) := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL0]
    _ = ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ * (Real.log x ^ j * x ^ (-1 / 4 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ * (4 * ((K : ℝ) + 1)) ^ K := by
        gcongr with j hj
        exact log_pow_mul_rpow_le (by have := Finset.mem_range.mp hj; omega) hx
    _ = (4 * ((K : ℝ) + 1)) ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 4000000 in
/-- **The explicit formula for `f = M̃_χ - C_χ g`.** For `x > 1`,
`f(x) = (1/2π) ∫ x^{-(3/8+iy)} H(3/8+iy) dy + Σ_ρ c_ρ x^{-(1-ρ)/2}`. -/
theorem fM_eq_zeroSumMult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ =>
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) {x : ℝ} (hx : 1 < x) :
    fM χ x = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) +
      ∑' ρ : zeros χ, zeroTerm χ ρ x := by
  classical
  have hx0 : 0 < x := by linarith
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hpi := Real.pi_pos
  have hre_half : ∀ ρ ∈ zeros χ, ρ.re = 1 / 2 := fun ρ hρ => hGRH ρ hρ.1 hρ.2.1 hρ.2.2
  -- the good heights
  choose τb hτbm hτb using fun k : ℕ => exists_good_height χ hχ (2 * ((k : ℝ) + 1))
  choose τt hτtm hτt using fun k : ℕ => exists_good_height χ hχ (-(2 * ((k : ℝ) + 1)))
  set T₁ : ℕ → ℝ := fun k => -τb k / 2 with hT₁def
  set T₂ : ℕ → ℝ := fun k => -τt k / 2 with hT₂def
  have hτ1 : ∀ k, τb k = -2 * T₁ k := fun k => by simp only [hT₁def]; ring
  have hτ2 : ∀ k, τt k = -2 * T₂ k := fun k => by simp only [hT₂def]; ring
  have hT₁ : ∀ k : ℕ, -((k : ℝ) + 1) - 1 / 4 ≤ T₁ k ∧ T₁ k ≤ -((k : ℝ) + 1) + 1 / 4 := fun k => by
    have := hτbm k; simp only [hT₁def]; constructor <;> linarith [this.1, this.2]
  have hT₂ : ∀ k : ℕ, ((k : ℝ) + 1) - 1 / 4 ≤ T₂ k ∧ T₂ k ≤ ((k : ℝ) + 1) + 1 / 4 := fun k => by
    have := hτtm k; simp only [hT₂def]; constructor <;> linarith [this.1, this.2]
  have hT12 : ∀ k : ℕ, T₁ k ≤ T₂ k := fun k => by linarith [(hT₁ k).2, (hT₂ k).1]
  -- the zeros inside the `k`-th rectangle
  have hfin : ∀ k, {ρ : zeros χ | -2 * T₂ k < (ρ : ℂ).im ∧ (ρ : ℂ).im < -2 * T₁ k}.Finite :=
    fun k => ((finite_zeros_band χ hχ (-2 * T₂ k) (-2 * T₁ k)).preimage
      Subtype.val_injective.injOn).subset fun ρ hρ => ⟨ρ.2, hρ.1.le, hρ.2.le⟩
  set Fk : ℕ → Finset (zeros χ) := fun k => (hfin k).toFinset with hFk
  have hmemF : ∀ k (ρ : zeros χ), ρ ∈ Fk k ↔ -2 * T₂ k < (ρ : ℂ).im ∧ (ρ : ℂ).im < -2 * T₁ k :=
    fun k ρ => by simp only [hFk, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  set g : zeros χ → ℂ := fun ρ => zeroTerm χ ρ x with hg
  have hgsum : Summable g :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ρ => norm_zeroTerm_le χ (hK _ ρ.2) (hre_half _ ρ.2) hx.le)
      (habsM.mul_left _))
  -- the rectangle identity
  set Lk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I) with hLk
  set Rk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I) with hRk
  set Bk : ℕ → ℂ := fun k => ∫ t in (1 / 8 : ℝ)..(3 / 8), Fx χ x ((t : ℂ) + T₁ k * I) with hBk
  set Tk : ℕ → ℂ := fun k => ∫ t in (1 / 8 : ℝ)..(3 / 8), Fx χ x ((t : ℂ) + T₂ k * I) with hTk
  have hrect : ∀ k, Lk k = Rk k - I * (Bk k - Tk k) + 2 * Real.pi * ∑ ρ ∈ Fk k, g ρ := by
    intro k
    set S : Finset ℂ := (Fk k).image (fun ρ : zeros χ => (1 - (ρ : ℂ)) / 2) with hS
    set ord : ℂ → ℕ := fun p => mult χ (1 - 2 * p) with hord
    set b : ℂ → ℕ → ℂ := fun p j => ppCoef χ (1 - 2 * p) x j with hb
    have hSmem : ∀ p ∈ S, p ∈ Ioo (1 / 8 : ℝ) (3 / 8) ×ℂ Ioo (T₁ k) (T₂ k) := by
      intro p hp
      obtain ⟨ρ, hρF, rfl⟩ := Finset.mem_image.mp hp
      have hρ := (hmemF k ρ).mp hρF
      have hr := hre_half _ ρ.2
      refine mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hr] <;> norm_num <;> linarith
    have hdiff : DifferentiableOn ℂ (Fx χ x)
        ([[(1 / 8 : ℝ), 3 / 8]] ×ℂ [[T₁ k, T₂ k]] \ ↑S) := by
      intro s ⟨hsR, hsS⟩
      rw [uIcc_of_le (by norm_num), uIcc_of_le (hT12 k)] at hsR
      obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := mem_reProdIm.mp hsR
      have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hr1; norm_num at hr1
      have hL : LFunction χ (1 - 2 * s) ≠ 0 := by
        intro hz
        have hσ : (1 - 2 * s.re) ∈ Icc (1 / 4 : ℝ) 3 := ⟨by linarith, by linarith⟩
        have hw : ∀ τ : ℝ, s.im = -τ / 2 → 1 - 2 * s = ((1 - 2 * s.re : ℝ) : ℂ) + τ * I := by
          intro τ hτ
          apply Complex.ext <;> simp [hτ]; ring
        rcases eq_or_lt_of_le hi1 with h1 | h1
        · exact (hτb k _ hσ).1 (by rw [← hw (τb k) (by rw [← h1])]; exact hz)
        rcases eq_or_lt_of_le hi2 with h2 | h2
        · exact (hτt k _ hσ).1 (by rw [← hw (τt k) (by rw [h2])]; exact hz)
        have hz' : 1 - 2 * s ∈ zeros χ :=
          ⟨by simp; linarith, by simp; linarith, hz⟩
        have hin : (⟨1 - 2 * s, hz'⟩ : zeros χ) ∈ Fk k := by
          rw [hmemF]; constructor <;> simp <;> linarith
        exact hsS (Finset.mem_image.mpr ⟨_, hin, by simp only; ring⟩)
      have hre : -1 < s.re := by linarith
      exact (((differentiableAt_id.neg.const_cpow (Or.inl hx')).mul
        (differentiableAt_H_of_ne χ hχ hs0 hL hre))).differentiableWithinAt
    have hordS : ∀ p ∈ S, 1 ≤ ord p := by
      intro p hp
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hp
      simp only [hord]
      rw [show (1 : ℂ) - 2 * ((1 - (ρ : ℂ)) / 2) = ρ by ring]
      exact one_le_mult χ hχ ρ.2.2.2
    have hres : ∀ p ∈ S, Tendsto (fun s => (s - p) • (Fx χ x s -
        ∑ j ∈ Finset.range (ord p), (s - p) ^ (-((j : ℤ) + 1)) • b p j)) (𝓝[≠] p) (𝓝 0) := by
      intro p hp
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hp
      simp only [hord, hb, smul_eq_mul]
      rw [show (1 : ℂ) - 2 * ((1 - (ρ : ℂ)) / 2) = ρ by ring]
      exact principalPart_Fx χ hχ hx0 ρ.2
    have key := RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_principalPart
      (f := Fx χ x) (z := ⟨1 / 8, T₁ k⟩) (w := ⟨3 / 8, T₂ k⟩) (S := S) ord b hordS hSmem hdiff hres
    have hsumS : ∑ p ∈ S, b p 0 = -∑ ρ ∈ Fk k, g ρ := by
      rw [hS, Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [hb, hg]
        rw [show (1 : ℂ) - 2 * ((1 - (ρ : ℂ)) / 2) = ρ by ring]
        exact ppCoef_zero χ hχ hx0 ρ.2
      · intro a _ b _ hab
        apply Subtype.ext
        linear_combination -2 * hab
    dsimp only at key
    rw [hsumS, smul_eq_mul, smul_eq_mul, smul_eq_mul] at key
    simp only [hLk, hRk, hBk, hTk]
    linear_combination I * key +
      ((∫ y in T₁ k..T₂ k, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I)) -
        (∫ y in T₁ k..T₂ k, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) -
          2 * Real.pi * ∑ ρ ∈ Fk k, g ρ) * I_sq
  -- the limits
  have hT₁bot : Tendsto T₁ atTop atBot :=
    tendsto_atBot_mono (fun k => show T₁ k ≤ -(k : ℝ) by linarith [(hT₁ k).2])
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hT₂top : Tendsto T₂ atTop atTop :=
    tendsto_atTop_mono (fun k => show (k : ℝ) ≤ T₂ k by linarith [(hT₂ k).1])
      tendsto_natCast_atTop_atTop
  -- left line
  obtain ⟨E8, hE8⟩ := norm_H_le χ hχ hGRH (c' := 1 / 8) (by norm_num) (by norm_num)
  have hS8 : {s : ℂ | -1 / 2 ≤ s.re ∧ s.re ≤ 1 / 8} ⊆ stripU := fun s hs =>
    ⟨show -1 < s.re by linarith [hs.1], show s.re < 1 / 4 by linarith [hs.2]⟩
  have hH8 : Integrable fun y : ℝ => H χ (((1 / 8 : ℝ) : ℂ) + y * I) :=
    integrable_vertical ((differentiableOn_H χ hχ hGRH).mono hS8) (fun s h1 h2 => hE8 s h1 h2)
      ⟨by norm_num, le_rfl⟩
  have hleft := intervalIntegral_tendsto_integral (integrable_Fx_line χ hx0 hH8) hT₁bot hT₂top
  have hright := intervalIntegral_tendsto_integral
    (integrable_Fx_line χ hx0 (integrable_H_line χ hprim hχ hGRH)) hT₁bot hT₂top
  -- horizontal sides
  obtain ⟨W, hW, hWbd⟩ := norm_Fx_horizontal χ hχ
  obtain ⟨D, hD⟩ := goodExp_le χ
  set P0 := ‖phi χ 0‖ with hP0
  set Cst := W * (12 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0)) * (1 / 4)
    with hCst
  have hhor : ∀ (T : ℕ → ℝ) (τ : ℕ → ℝ) (τ₀ : ℕ → ℝ),
      (∀ k : ℕ, τ k = -2 * T k) → (∀ k : ℕ, |τ₀ k| = 2 * ((k : ℝ) + 1)) →
      (∀ k : ℕ, ((k : ℝ) + 1) - 1 / 4 ≤ |T k| ∧ |T k| ≤ ((k : ℝ) + 1) + 1 / 4) →
      (∀ k : ℕ, ∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ ((σ : ℂ) + τ k * I))⁻¹‖ ≤
        Real.exp (goodExp χ (τ₀ k))) →
      Tendsto (fun k => ∫ t in (1 / 8 : ℝ)..(3 / 8), Fx χ x ((t : ℂ) + T k * I)) atTop (𝓝 0) := by
    intro T τ τ₀ hτT hτ₀ hTk hgood
    have hlim : Tendsto (fun k : ℕ => Cst / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun k => ?_) hlim
    have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hptw : ∀ t ∈ Ι (1 / 8 : ℝ) (3 / 8), ‖Fx χ x ((t : ℂ) + T k * I)‖ ≤
        W * (1 + |T k|) * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0) := by
      intro t ht
      rw [uIoc_of_le (by norm_num)] at ht
      exact hWbd x hx.le (T k) (τ k) _ (hτT k) (hgood k) t ⟨ht.1.le, ht.2⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hptw).trans ?_
    have hdec := decay_aux hm (hTk k).1 (hTk k).2
      (g := goodExp χ (τ₀ k)) (D := D) (by have := hD (τ₀ k); rw [hτ₀ k] at this; linarith)
      (norm_nonneg (phi χ 0))
    have habs : |(3 / 8 : ℝ) - 1 / 8| = 1 / 4 := by norm_num
    rw [habs, hCst]
    calc W * (1 + |T k|) * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0) * (1 / 4)
        = W * ((1 + |T k|) * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0)) * (1 / 4) := by ring
      _ ≤ W * (12 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0) / ((k : ℝ) + 1)) *
          (1 / 4) := by gcongr
      _ = W * (12 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0)) * (1 / 4) /
          ((k : ℝ) + 1) := by ring
  have hB := hhor T₁ τb (fun k => 2 * ((k : ℝ) + 1)) hτ1
    (fun k => abs_of_pos (by positivity))
    (fun k => by
      rw [abs_of_neg (by linarith [(hT₁ k).2])]; constructor <;> linarith [(hT₁ k).1, (hT₁ k).2])
    (fun k σ hσ => (hτb k σ hσ).2)
  have hT := hhor T₂ τt (fun k => -(2 * ((k : ℝ) + 1))) hτ2
    (fun k => by rw [abs_neg]; exact abs_of_pos (by positivity))
    (fun k => by
      rw [abs_of_pos (by linarith [(hT₂ k).1])]; constructor <;> linarith [(hT₂ k).1, (hT₂ k).2])
    (fun k σ hσ => (hτt k σ hσ).2)
  -- the residue sums
  have hmono : Monotone Fk := by
    refine monotone_nat_of_le_succ fun k ρ hρ => ?_
    rw [hmemF] at hρ ⊢
    have h1 := (hT₂ k).2; have h2 := (hT₂ (k + 1)).1
    have h3 := (hT₁ k).1; have h4 := (hT₁ (k + 1)).2
    push_cast at h2 h4
    constructor <;> linarith [hρ.1, hρ.2]
  have hcover : ∀ ρ : zeros χ, ∃ k, ρ ∈ Fk k := by
    intro ρ
    refine ⟨⌈|(ρ : ℂ).im|⌉₊, ?_⟩
    rw [hmemF]
    have hc := Nat.le_ceil |(ρ : ℂ).im|
    have h1 := (hT₂ ⌈|(ρ : ℂ).im|⌉₊).1
    have h2 := (hT₁ ⌈|(ρ : ℂ).im|⌉₊).2
    have h3 := neg_abs_le (ρ : ℂ).im
    have h4 := le_abs_self (ρ : ℂ).im
    have h5 := abs_nonneg (ρ : ℂ).im
    constructor <;> linarith
  have hsums : Tendsto (fun k => ∑ ρ ∈ Fk k, g ρ) atTop (𝓝 (∑' ρ, g ρ)) :=
    hgsum.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hcover)
  -- combine
  have hlimR : Tendsto (fun k => Rk k - I * (Bk k - Tk k) + 2 * Real.pi * ∑ ρ ∈ Fk k, g ρ) atTop
      (𝓝 ((∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) - I * (0 - 0) +
        2 * Real.pi * ∑' ρ, g ρ)) :=
    (hright.sub (tendsto_const_nhds.mul (hB.sub hT))).add (tendsto_const_nhds.mul hsums)
  have hlimL : Tendsto Lk atTop (𝓝 (∫ y : ℝ, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I))) := hleft
  have heq : (∫ y : ℝ, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) - I * (0 - 0) + 2 * Real.pi * ∑' ρ, g ρ := by
    refine tendsto_nhds_unique hlimL ?_
    refine hlimR.congr fun k => (hrect k).symm
  have hfM := fM_eq_mellinInv χ hχ hGRH (c' := 1 / 8) (by norm_num) (by norm_num) hx0
  have hint : (∫ y : ℝ, (x : ℂ) ^ (-(((1 / 8 : ℝ) : ℂ) + y * I)) • H χ (((1 / 8 : ℝ) : ℂ) + y * I)) =
      ∫ y : ℝ, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I) := by
    simp only [Fx, smul_eq_mul]
  rw [hfM, hint, heq, Complex.real_smul]
  have hpi' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  generalize (∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) = A
  generalize (∑' ρ, g ρ) = Sg
  push_cast
  field_simp
  ring


/-! ### The zero expansion -/

/-- **Named statement: the zero expansion with multiplicities.** For `x > 1`,
`M_χ(x) = Σ_ρ zeroTerm χ ρ x + r(x)` with `∫₁^∞ |r(x)|² x^{-1/2} dx < ∞`. -/
def ZeroExpansionMult (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ r : ℝ → ℂ, IntegrableOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) ∧
    ∀ x : ℝ, 1 < x → M χ x = (∑' ρ : zeros χ, zeroTerm χ ρ x) + r x

/-- **The zero expansion of `M_χ`, zeros of any multiplicity.** For a primitive `χ ≠ 1` with GRH,
multiplicities `≤ K` and `Σ_ρ Σ_{j<mult ρ} |zeroCoef χ ρ j| < ∞`, `ZeroExpansionMult χ` holds. -/
theorem zeroExpansionMult_of_GRH (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ =>
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    ZeroExpansionMult χ := by
  have hre_half : ∀ ρ ∈ zeros χ, ρ.re = 1 / 2 := fun ρ hρ => hGRH ρ hρ.1 hρ.2.1 hρ.2.2
  set r : ℝ → ℂ := fun x => M χ x - ∑' ρ : zeros χ, zeroTerm χ ρ x with hr
  refine ⟨r, ?_, fun x _ => by simp only [hr]; ring⟩
  -- `r = C_χ e^{-x} + R(x)` on `x > 1`
  set IH := ∫ y : ℝ, ‖H χ (((3 / 8 : ℝ) : ℂ) + y * I)‖ with hIH
  set B := ‖Cχ χ‖ + 1 / (2 * Real.pi) * IH with hB
  have hIH0 : 0 ≤ IH := integral_nonneg fun y => norm_nonneg _
  have hbound : ∀ x : ℝ, 1 < x → ‖r x‖ ≤ B * x ^ (-(3 / 8 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hfM := fM_eq_zeroSumMult χ hprim hχ hGRH hK habsM hx
    have hMf : M χ x = fM χ x + Cχ χ * Real.exp (-x) := by
      simp only [M, fM, g, Cχ]
      push_cast
      ring
    have hrx : r x = Cχ χ * Real.exp (-x) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I) := by
      simp only [hr]
      rw [hMf, hfM]
      ring
    have hR : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)‖ ≤
        1 / (2 * Real.pi) * IH * x ^ (-(3 / 8 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(3 / 8 : ℝ)) * IH := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        rw [hIH, ← integral_const_mul]
        congr 1
        funext y
        exact norm_Fx_line χ hx0 y
      calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)‖
          ≤ 1 / (2 * Real.pi) * (x ^ (-(3 / 8 : ℝ)) * IH) := by gcongr
        _ = 1 / (2 * Real.pi) * IH * x ^ (-(3 / 8 : ℝ)) := by ring
    have hC : ‖Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖Cχ χ‖ * x ^ (-(3 / 8 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      exact exp_neg_le_rpow hx.le
    rw [hrx]
    calc ‖Cχ χ * (Real.exp (-x) : ℂ) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)‖
        ≤ ‖Cχ χ * (Real.exp (-x) : ℂ)‖ +
          ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)‖ :=
          norm_add_le _ _
      _ ≤ ‖Cχ χ‖ * x ^ (-(3 / 8 : ℝ)) + 1 / (2 * Real.pi) * IH * x ^ (-(3 / 8 : ℝ)) :=
          add_le_add hC hR
      _ = B * x ^ (-(3 / 8 : ℝ)) := by rw [hB]; ring
  -- continuity of `r` on `(1, ∞)`
  have hcontM : ContinuousOn (M χ) (Ioi 1) := by
    exact ((continuousOn_Mt χ).mono fun x (hx : x ∈ Ioi (1 : ℝ)) =>
      mem_Ioi.mpr (lt_trans one_pos (mem_Ioi.mp hx))).add continuousOn_const
  have hcontS : ContinuousOn (fun x : ℝ => ∑' ρ : zeros χ, zeroTerm χ ρ x) (Ioi 1) := by
    refine continuousOn_tsum (u := fun ρ : zeros χ => (4 * ((K : ℝ) + 1)) ^ K *
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) (fun ρ => ?_) (habsM.mul_left _) ?_
    · intro x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      show ContinuousWithinAt (fun x : ℝ => (∑ j ∈ Finset.range (mult χ ρ),
        zeroCoef χ ρ j * (Real.log x : ℂ) ^ j) * (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2))) (Ioi 1) x
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ ?_
      · refine tendsto_finset_sum _ fun j _ => continuousAt_const.mul ?_
        exact ((continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hx0.ne')).pow j)
      · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hx0)).comp
          continuous_ofReal.continuousAt
    · intro ρ x (hx : 1 < x)
      exact norm_zeroTerm_le χ (hK _ ρ.2) (hre_half _ ρ.2) hx.le
  have hcont : ContinuousOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
    refine ((hcontM.sub hcontS).norm.pow 2).mul ?_
    exact continuousOn_id.rpow_const fun x (hx : 1 < x) => Or.inl (by simp; linarith)
  -- integrability
  have hdom : IntegrableOn (fun x : ℝ => B ^ 2 * x ^ (-(5 / 4) : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
  have hx0 : 0 < x := by linarith
  have hb := hbound x hx
  have hB0 : 0 ≤ B * x ^ (-(3 / 8 : ℝ)) := (norm_nonneg _).trans hb
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) ≤ (B * x ^ (-(3 / 8 : ℝ))) ^ 2 * x ^ (-(1 / 2) : ℝ) := by
        gcongr
    _ = B ^ 2 * x ^ (-(5 / 4) : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, mul_assoc, ← Real.rpow_add hx0]
        norm_num

end RiemannLab
