import RiemannLab.GRHToNorm
import RiemannLab.GammaBounds

/-!
# `H` on the line `Re s = 3/8`, through the functional equation

For a primitive `χ ≠ 1` with GRH:

* `GRH_inv`: GRH for `χ⁻¹` (from the functional equation, no Gauss sums needed);
* `norm_inv_LFunction_quarter`: `|1/L(1/4 - it, χ)| ≤ C (|t| + 8)^K` (functional equation, the
  `Γ` bounds of `GammaBounds.lean`, and the bound for `1/L(3/4 + it, χ⁻¹)` of `InvLBound.lean`);
* `integrable_H_line`: `y ↦ H(3/8 + iy)` is integrable.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma gammaFactor_ne_zero (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor ψ s ≠ 0 := by
  unfold gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)

lemma completed_eq_mul (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    completedLFunction ψ s = LFunction ψ s * gammaFactor ψ s := by
  have h0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  rw [LFunction_eq_completed_div_gammaFactor ψ s (Or.inl h0),
    div_mul_cancel₀ _ (gammaFactor_ne_zero ψ hs)]

/-- The functional equation in the strip, written with `L` and the `Γ` factors. -/
lemma LFunction_one_sub_mul (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) {u : ℂ}
    (h0 : 0 < u.re) (h1 : u.re < 1) :
    LFunction χ (1 - u) * gammaFactor χ (1 - u) =
      (N : ℂ) ^ (u - 1 / 2) * rootNumber χ * (LFunction χ⁻¹ u * gammaFactor χ⁻¹ u) := by
  rw [← completed_eq_mul χ (by rw [sub_re, one_re]; linarith), ← completed_eq_mul χ⁻¹ h0]
  exact hprim.completedLFunction_one_sub u

/-- **GRH for `χ⁻¹`.** -/
theorem GRH_inv (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hGRH : GRH χ) :
    GRH χ⁻¹ := by
  intro ρ h0 h1 hL
  have hFE := LFunction_one_sub_mul χ hprim h0 h1
  rw [hL, zero_mul, mul_zero] at hFE
  have hγ := gammaFactor_ne_zero χ (s := 1 - ρ) (by rw [sub_re, one_re]; linarith)
  have hL' : LFunction χ (1 - ρ) = 0 := (mul_eq_zero.mp hFE).resolve_right hγ
  have := hGRH (1 - ρ) (by rw [sub_re, one_re]; linarith) (by rw [sub_re, one_re]; linarith) hL'
  rw [sub_re, one_re] at this
  linarith

lemma rootNumber_ne_zero (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hGRH : GRH χ) :
    rootNumber χ ≠ 0 := by
  intro hε
  have hFE := LFunction_one_sub_mul χ hprim (u := ((3 / 4 : ℝ) : ℂ))
    (by rw [ofReal_re]; norm_num) (by rw [ofReal_re]; norm_num)
  rw [hε, mul_zero, zero_mul] at hFE
  have hγ := gammaFactor_ne_zero χ (s := 1 - ((3 / 4 : ℝ) : ℂ))
    (by rw [sub_re, one_re, ofReal_re]; norm_num)
  have hL : LFunction χ (1 - ((3 / 4 : ℝ) : ℂ)) = 0 := (mul_eq_zero.mp hFE).resolve_right hγ
  have := hGRH _ (by rw [sub_re, one_re, ofReal_re]; norm_num)
    (by rw [sub_re, one_re, ofReal_re]; norm_num) hL
  rw [sub_re, one_re, ofReal_re] at this
  norm_num at this

/-! ### `Γ` and `Γ_ℝ` on vertical lines -/

lemma exists_Gamma_upper {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 3 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ,
      ‖Gamma ((x : ℂ) + T * I)‖ ≤ A * (1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) :=
  ⟨3 * Real.Gamma x, by have := Real.Gamma_pos_of_pos h0; positivity,
    fun T => (norm_Gamma_le_poly T h0 h1).trans_eq (by ring)⟩

lemma exists_Gamma_lower {x : ℝ} (h0 : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ ∀ T : ℝ,
      a * Real.exp (-(Real.pi * |T|) / 2) ≤ (1 + |T|) * ‖Gamma ((x : ℂ) + T * I)‖ := by
  rcases le_or_gt (1 / 2) x with hx | hx
  · refine ⟨Real.Gamma x, Real.Gamma_pos_of_pos h0, fun T => ?_⟩
    have := norm_Gamma_ge T hx
    have hn := norm_nonneg (Gamma ((x : ℂ) + T * I))
    nlinarith [mul_nonneg (abs_nonneg T) hn]
  · refine ⟨Real.Gamma (x + 1), Real.Gamma_pos_of_pos (by linarith), fun T => ?_⟩
    have hge := norm_Gamma_ge T (σ := x + 1) (by linarith)
    have hs0 : (x : ℂ) + T * I ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have hrec : Gamma (((x + 1 : ℝ) : ℂ) + T * I) = ((x : ℂ) + T * I) * Gamma ((x : ℂ) + T * I) := by
      rw [← Gamma_add_one _ hs0]; congr 1; push_cast; ring
    rw [hrec, norm_mul] at hge
    have hn : ‖(x : ℂ) + T * I‖ ≤ 1 + |T| := by
      calc ‖(x : ℂ) + T * I‖ ≤ ‖(x : ℂ)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
        _ = x + |T| := by simp [abs_of_pos h0]
        _ ≤ 1 + |T| := by linarith
    calc Real.Gamma (x + 1) * Real.exp (-(Real.pi * |T|) / 2)
        ≤ ‖(x : ℂ) + T * I‖ * ‖Gamma ((x : ℂ) + T * I)‖ := hge
      _ ≤ (1 + |T|) * ‖Gamma ((x : ℂ) + T * I)‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

lemma Gammaℝ_eq (σ t : ℝ) : Gammaℝ ((σ : ℂ) + t * I) =
    (Real.pi : ℂ) ^ (-((σ : ℂ) + t * I) / 2) * Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
  rw [Gammaℝ_def]; congr 2; push_cast; ring

lemma norm_pi_cpow (σ t : ℝ) : ‖(Real.pi : ℂ) ^ (-((σ : ℂ) + t * I) / 2)‖ = Real.pi ^ (-σ / 2) := by
  rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 1
  simp

lemma abs_half (t : ℝ) : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]

lemma exists_Gammaℝ_upper {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      ‖Gammaℝ ((σ : ℂ) + t * I)‖ ≤ A * (1 + |t|) * Real.exp (-(Real.pi * |t|) / 4) := by
  obtain ⟨A, hA, h⟩ := exists_Gamma_upper (x := σ / 2) (by positivity) (by linarith)
  refine ⟨Real.pi ^ (-σ / 2) * A, by positivity, fun t => ?_⟩
  rw [Gammaℝ_eq, norm_mul, norm_pi_cpow]
  have ht := h (t / 2)
  rw [abs_half, show -(Real.pi * (|t| / 2)) / 2 = -(Real.pi * |t|) / 4 by ring] at ht
  have hp : 0 ≤ Real.pi ^ (-σ / 2) := by positivity
  calc Real.pi ^ (-σ / 2) * ‖Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖
      ≤ Real.pi ^ (-σ / 2) * (A * (1 + |t| / 2) * Real.exp (-(Real.pi * |t|) / 4)) :=
        mul_le_mul_of_nonneg_left ht hp
    _ = Real.pi ^ (-σ / 2) * A * (1 + |t| / 2) * Real.exp (-(Real.pi * |t|) / 4) := by ring
    _ ≤ Real.pi ^ (-σ / 2) * A * (1 + |t|) * Real.exp (-(Real.pi * |t|) / 4) := by
        gcongr; linarith [abs_nonneg t]

lemma exists_Gammaℝ_lower {σ : ℝ} (h0 : 0 < σ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ,
      a * Real.exp (-(Real.pi * |t|) / 4) ≤ (1 + |t|) * ‖Gammaℝ ((σ : ℂ) + t * I)‖ := by
  obtain ⟨a, ha, h⟩ := exists_Gamma_lower (x := σ / 2) (by positivity)
  refine ⟨Real.pi ^ (-σ / 2) * a, by positivity, fun t => ?_⟩
  rw [Gammaℝ_eq, norm_mul, norm_pi_cpow]
  have ht := h (t / 2)
  rw [abs_half, show -(Real.pi * (|t| / 2)) / 2 = -(Real.pi * |t|) / 4 by ring] at ht
  have hp : 0 ≤ Real.pi ^ (-σ / 2) := by positivity
  have hn := norm_nonneg (Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I))
  calc Real.pi ^ (-σ / 2) * a * Real.exp (-(Real.pi * |t|) / 4)
      = Real.pi ^ (-σ / 2) * (a * Real.exp (-(Real.pi * |t|) / 4)) := by ring
    _ ≤ Real.pi ^ (-σ / 2) * ((1 + |t| / 2) * ‖Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖) :=
        mul_le_mul_of_nonneg_left ht hp
    _ ≤ Real.pi ^ (-σ / 2) * ((1 + |t|) * ‖Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖) := by
        gcongr; linarith [abs_nonneg t]
    _ = (1 + |t|) * (Real.pi ^ (-σ / 2) *
          ‖Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖) := by ring

omit [NeZero N] in
lemma gammaFactor_cases (ψ : DirichletCharacter ℂ N) (s : ℂ) :
    gammaFactor ψ s = Gammaℝ s ∨ gammaFactor ψ s = Gammaℝ (s + 1) := by
  unfold gammaFactor; split_ifs <;> simp

lemma shift_one (σ t : ℝ) : (σ : ℂ) + t * I + 1 = ((σ + 1 : ℝ) : ℂ) + t * I := by
  push_cast; ring

omit [NeZero N] in
lemma exists_gammaFactor_upper (ψ : DirichletCharacter ℂ N) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      ‖gammaFactor ψ ((σ : ℂ) + t * I)‖ ≤ A * (1 + |t|) * Real.exp (-(Real.pi * |t|) / 4) := by
  obtain ⟨A₁, hA₁, h₁⟩ := exists_Gammaℝ_upper h0 (by linarith)
  obtain ⟨A₂, hA₂, h₂⟩ := exists_Gammaℝ_upper (σ := σ + 1) (by linarith) (by linarith)
  refine ⟨max A₁ A₂, le_max_of_le_left hA₁, fun t => ?_⟩
  have hE := Real.exp_pos (-(Real.pi * |t|) / 4)
  have hT : 0 ≤ 1 + |t| := by positivity
  rcases gammaFactor_cases ψ ((σ : ℂ) + t * I) with h | h
  · rw [h]
    exact (h₁ t).trans (by gcongr; exact le_max_left _ _)
  · rw [h, shift_one]
    exact (h₂ t).trans (by gcongr; exact le_max_right _ _)

omit [NeZero N] in
lemma exists_gammaFactor_lower (ψ : DirichletCharacter ℂ N) {σ : ℝ} (h0 : 0 < σ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ,
      a * Real.exp (-(Real.pi * |t|) / 4) ≤ (1 + |t|) * ‖gammaFactor ψ ((σ : ℂ) + t * I)‖ := by
  obtain ⟨a₁, ha₁, h₁⟩ := exists_Gammaℝ_lower h0
  obtain ⟨a₂, ha₂, h₂⟩ := exists_Gammaℝ_lower (σ := σ + 1) (by linarith)
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun t => ?_⟩
  have hE := Real.exp_pos (-(Real.pi * |t|) / 4)
  rcases gammaFactor_cases ψ ((σ : ℂ) + t * I) with h | h
  · rw [h]
    exact le_trans (by gcongr; exact min_le_left _ _) (h₁ t)
  · rw [h, shift_one]
    exact le_trans (by gcongr; exact min_le_right _ _) (h₂ t)

/-! ### `1/L` on `Re w = 1/4` -/

/-- **Polynomial bound for `1/L(1/4 - it, χ)` under GRH.** -/
theorem norm_inv_LFunction_quarter (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ t : ℝ,
      ‖(LFunction χ (1 - (((3 / 4 : ℝ) : ℂ) + t * I)))⁻¹‖ ≤ C * (|t| + 8) ^ K := by
  have hχ' : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  obtain ⟨C₀, K₀, hC₀, hK₀, hbd⟩ := norm_inv_LFunction_le χ⁻¹ hχ' (GRH_inv χ hprim hGRH)
    (d := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨A, hA, hup⟩ := exists_gammaFactor_upper χ (σ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨a, ha, hlow⟩ := exists_gammaFactor_lower χ⁻¹ (σ := 3 / 4) (by norm_num)
  have hε := rootNumber_ne_zero χ hprim hGRH
  set E := ‖rootNumber χ‖ with hE
  have hE0 : 0 < E := norm_pos_iff.mpr hε
  refine ⟨A * C₀ / (E * a), K₀ + 2, by positivity, by linarith, fun t => ?_⟩
  set u : ℂ := ((3 / 4 : ℝ) : ℂ) + t * I with hu
  have hure : u.re = 3 / 4 := by simp [hu]
  have huim : u.im = t := by simp [hu]
  have hFE := LFunction_one_sub_mul χ hprim (u := u) (by rw [hure]; norm_num) (by rw [hure]; norm_num)
  have h1u : (1 : ℂ) - u = ((1 / 4 : ℝ) : ℂ) + (-t : ℝ) * I := by
    rw [hu]; push_cast; ring
  -- the pieces
  have hL1 : LFunction χ (1 - u) ≠ 0 := by
    intro h
    have := hGRH (1 - u) (by rw [sub_re, one_re, hure]; norm_num)
      (by rw [sub_re, one_re, hure]; norm_num) h
    rw [sub_re, one_re, hure] at this
    norm_num at this
  have hγ1 : gammaFactor χ (1 - u) ≠ 0 :=
    gammaFactor_ne_zero χ (by rw [sub_re, one_re, hure]; norm_num)
  have hγ2 : gammaFactor χ⁻¹ u ≠ 0 := gammaFactor_ne_zero χ⁻¹ (by rw [hure]; norm_num)
  set X := ‖LFunction χ (1 - u)‖ with hX
  set G := ‖gammaFactor χ (1 - u)‖ with hG
  set P := ‖(N : ℂ) ^ (u - 1 / 2)‖ with hP
  set Y := ‖LFunction χ⁻¹ u‖ with hY
  set Gp := ‖gammaFactor χ⁻¹ u‖ with hGp
  have hX0 : 0 < X := norm_pos_iff.mpr hL1
  have hG0 : 0 < G := norm_pos_iff.mpr hγ1
  have hGp0 : 0 < Gp := norm_pos_iff.mpr hγ2
  have hP1 : 1 ≤ P := by
    rw [hP, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
    refine Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) ?_
    rw [sub_re, hure]; norm_num
  have hn := congrArg norm hFE
  simp only [norm_mul] at hn
  -- `X G = P E Y Gp`
  have hY0 : 0 < Y := by
    rcases (norm_nonneg (LFunction χ⁻¹ u)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ‖LFunction χ (1 - u)‖ * ‖gammaFactor χ (1 - u)‖ = 0 := by
        rw [hn, ← h]; ring
      exact (mul_pos hX0 hG0).ne' h0
  have hYinv : Y⁻¹ ≤ C₀ * (|t| + 8) ^ K₀ := by
    have := hbd u (by rw [hure]; norm_num) (by rw [hure]; norm_num)
    rwa [norm_inv, huim] at this
  have hGup : G ≤ A * (1 + |t|) * Real.exp (-(Real.pi * |t|) / 4) := by
    have := hup (-t)
    rwa [← h1u, abs_neg] at this
  have hGlow : a * Real.exp (-(Real.pi * |t|) / 4) / (1 + |t|) ≤ Gp := by
    have := hlow t
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hXeq : X = P * E * Y * Gp / G := by
    rw [eq_div_iff hG0.ne', hX, hG, hP, hE, hY, hGp, hn]
    ring
  have hexp := Real.exp_pos (-(Real.pi * |t|) / 4)
  have hQ : 0 < |t| + 8 := by positivity
  rw [norm_inv, ← hX, hXeq, inv_div]
  calc G / (P * E * Y * Gp)
      ≤ G / (E * Y * Gp) := by
        apply div_le_div_of_nonneg_left hG0.le (by positivity)
        have : 0 < E * Y * Gp := by positivity
        nlinarith
    _ = G * Y⁻¹ / (E * Gp) := by field_simp
    _ ≤ (A * (1 + |t|) * Real.exp (-(Real.pi * |t|) / 4)) * (C₀ * (|t| + 8) ^ K₀) /
          (E * (a * Real.exp (-(Real.pi * |t|) / 4) / (1 + |t|))) := by
        gcongr
    _ = A * C₀ / (E * a) * ((1 + |t|) ^ 2 * (|t| + 8) ^ K₀) := by
        field_simp
    _ ≤ A * C₀ / (E * a) * (|t| + 8) ^ (K₀ + 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_add hQ, Real.rpow_two]
        have h2 : (1 + |t|) ^ 2 ≤ (|t| + 8) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity); linarith
        calc (1 + |t|) ^ 2 * (|t| + 8) ^ K₀ ≤ (|t| + 8) ^ 2 * (|t| + 8) ^ K₀ := by gcongr
          _ = (|t| + 8) ^ K₀ * (|t| + 8) ^ 2 := by ring

/-! ### `H` on `Re s = 3/8` -/

lemma differentiableAt_H_of_ne (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs0 : s ≠ 0)
    (hL : LFunction χ (1 - 2 * s) ≠ 0) (hre : -1 < s.re) : DifferentiableAt ℂ (H χ) s := by
  have hphi : DifferentiableAt ℂ (phi χ) s := by
    refine DifferentiableAt.inv ?_ hL
    exact (differentiable_LFunction hχ).differentiableAt.comp s
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  refine DifferentiableAt.mul ?_ ((differentiableAt_dslope_of_ne hs0).mpr hphi)
  refine (differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1)
  have := congrArg re h
  simp only [add_re, one_re, neg_re, natCast_re] at this
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma H_eq_of_ne (χ : DirichletCharacter ℂ N) {s : ℂ} (hs0 : s ≠ 0) :
    H χ s = Gamma (s + 1) * ((phi χ s - phi χ 0) / s) := by
  rw [H, dslope_of_ne _ hs0, slope_def_field, sub_zero]

lemma poly_exp_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-(Real.pi * r) / 2) ≤ m ! * Real.exp 1 := by
  have h := Real.pow_div_factorial_le_exp (1 + r) (by linarith) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h
  have h2 : Real.exp (1 + r) * Real.exp (-(Real.pi * r) / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi])
  calc (1 + r) ^ m * Real.exp (-(Real.pi * r) / 2)
      ≤ Real.exp (1 + r) * m ! * Real.exp (-(Real.pi * r) / 2) := by gcongr
    _ = m ! * (Real.exp (1 + r) * Real.exp (-(Real.pi * r) / 2)) := by ring
    _ ≤ m ! * Real.exp 1 := by gcongr

/-- **`H` on `Re s = 3/8`** decays like `(1 + y²)⁻¹` (primitive `χ ≠ 1`, GRH). -/
theorem norm_H_three_eighths_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) :
    ∃ B : ℝ, ∀ y : ℝ, ‖H χ (((3 / 8 : ℝ) : ℂ) + y * I)‖ ≤ B * (1 + y ^ 2)⁻¹ := by
  obtain ⟨C, K, hC, hK, hbd⟩ := norm_inv_LFunction_quarter χ hprim hχ hGRH
  obtain ⟨A, hA, hΓ⟩ := exists_Gamma_upper (x := 11 / 8) (by norm_num) (by norm_num)
  set P0 := ‖phi χ 0‖ with hP0
  set m : ℕ := ⌈K⌉₊ + 3 with hm
  set B : ℝ := 8 / 3 * A * (C * 24 ^ K + P0) * (m ! * Real.exp 1) with hB
  have hs0 : ∀ y : ℝ, ((3 / 8 : ℝ) : ℂ) + y * I ≠ 0 := fun y h => by
    have := congrArg re h; simp at this
  refine ⟨B, fun y => ?_⟩
  set s : ℂ := ((3 / 8 : ℝ) : ℂ) + y * I with hs
  have hT := abs_nonneg y
  -- `phi s = 1/L(1 - (3/4 + 2iy))`
  have hphi : ‖phi χ s‖ ≤ C * (2 * |y| + 8) ^ K := by
    have h := hbd (2 * y)
    have e : (1 : ℂ) - (((3 / 4 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * I) = 1 - 2 * s := by
      rw [hs]; push_cast; ring
    rw [e, abs_mul, abs_two] at h
    simpa [phi] using h
  have hsn : 3 / 8 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    have hre : s.re = 3 / 8 := by rw [hs]; simp
    rw [hre, abs_of_pos (by norm_num)] at h
    exact h
  have hG : ‖Gamma (s + 1)‖ ≤ A * (1 + |y|) * Real.exp (-(Real.pi * |y|) / 2) := by
    have e : s + 1 = ((11 / 8 : ℝ) : ℂ) + y * I := by rw [hs]; push_cast; ring
    rw [e]; exact hΓ y
  have hpow : (2 * |y| + 8) ^ K ≤ 24 ^ K * (1 + |y|) ^ (⌈K⌉₊ : ℝ) := by
    calc (2 * |y| + 8) ^ K ≤ (24 * (1 + |y|)) ^ K := by gcongr; linarith
      _ = 24 ^ K * (1 + |y|) ^ K := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 24 ^ K * (1 + |y|) ^ (⌈K⌉₊ : ℝ) := by
          gcongr
          · linarith
          · exact Nat.le_ceil K
  have hone : 1 ≤ (1 + |y|) ^ (⌈K⌉₊ : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
  rw [Real.rpow_natCast] at hpow hone
  have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y]
  have hfin := poly_exp_le m hT
  have hE := Real.exp_pos (-(Real.pi * |y|) / 2)
  have hP0n : 0 ≤ P0 := norm_nonneg _
  rw [H_eq_of_ne χ (hs0 y), norm_mul, norm_div]
  have hnum : ‖phi χ s - phi χ 0‖ ≤ (C * 24 ^ K + P0) * (1 + |y|) ^ ⌈K⌉₊ := by
    calc ‖phi χ s - phi χ 0‖ ≤ ‖phi χ s‖ + P0 := norm_sub_le _ _
      _ ≤ C * (24 ^ K * (1 + |y|) ^ ⌈K⌉₊) + P0 * (1 + |y|) ^ ⌈K⌉₊ := by
          gcongr
          · exact hphi.trans (by gcongr)
          · nlinarith
      _ = (C * 24 ^ K + P0) * (1 + |y|) ^ ⌈K⌉₊ := by ring
  have hpm : (1 + |y|) ^ m = (1 + |y|) ^ ⌈K⌉₊ * (1 + |y|) ^ 2 * (1 + |y|) := by
    rw [hm]; ring
  rw [hpm] at hfin
  have hy1 : 0 < 1 + y ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hy1]
  calc ‖Gamma (s + 1)‖ * (‖phi χ s - phi χ 0‖ / ‖s‖) * (1 + y ^ 2)
      ≤ (A * (1 + |y|) * Real.exp (-(Real.pi * |y|) / 2)) *
          ((C * 24 ^ K + P0) * (1 + |y|) ^ ⌈K⌉₊ / (3 / 8)) * (1 + |y|) ^ 2 := by
        gcongr
    _ = 8 / 3 * A * (C * 24 ^ K + P0) *
          ((1 + |y|) ^ ⌈K⌉₊ * (1 + |y|) ^ 2 * (1 + |y|) * Real.exp (-(Real.pi * |y|) / 2)) := by
        ring
    _ ≤ B := by rw [hB]; gcongr

/-- **`H` is integrable on `Re s = 3/8`** (primitive `χ ≠ 1`, GRH). -/
theorem integrable_H_line (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) : Integrable fun y : ℝ => H χ (((3 / 8 : ℝ) : ℂ) + y * I) := by
  obtain ⟨B, hB⟩ := norm_H_three_eighths_le χ hprim hχ hGRH
  have hs0 : ∀ y : ℝ, ((3 / 8 : ℝ) : ℂ) + y * I ≠ 0 := fun y h => by
    have := congrArg re h; simp at this
  have hLne : ∀ y : ℝ, LFunction χ (1 - 2 * (((3 / 8 : ℝ) : ℂ) + y * I)) ≠ 0 := fun y h => by
    have := hGRH _ (by simp; norm_num) (by simp) h
    simp at this; norm_num at this
  have hcont : Continuous fun y : ℝ => H χ (((3 / 8 : ℝ) : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    refine ((differentiableAt_H_of_ne χ hχ (hs0 y) (hLne y) (by simp; norm_num)).continuousAt).comp
      (f := fun y : ℝ => ((3 / 8 : ℝ) : ℂ) + y * I) ?_
    fun_prop
  exact (integrable_inv_one_add_sq.const_mul B).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hB)

end RiemannLab
