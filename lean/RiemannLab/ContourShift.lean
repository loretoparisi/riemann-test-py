import RiemannLab.FunctionalBound
import RiemannLab.ZeroCount
import RiemannLab.RectResidue
import RiemannLab.Blowup

/-!
# The zero expansion of `M_χ` (contour shift past the zeros)

For a primitive `χ ≠ 1` with GRH, simple zeros and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ)| < ∞`, we prove the named
hypothesis `ZeroExpansion χ` of `Blowup.lean` (`zeroExpansion_of_GRH`).

Start from `f(x) = (1/2π) ∫ x^{-(1/8+iy)} H(1/8+iy) dy` (`fM_eq_mellinInv`) and move the line to
`Re s = 3/8`. On the rectangle `[1/8, 3/8] × [T₁, T₂]` the function `x^{-s} H(s)` has simple poles at
`s = (1-ρ)/2` with residues `-c_ρ x^{-(1-ρ)/2}`, `c_ρ = Γ((1-ρ)/2)/(2L'(ρ))` (`tendsto_residue`), and
the rectangle residue theorem (`RectResidue.lean`) gives the identity for each rectangle. The heights
`T₁ → -∞`, `T₂ → ∞` are good heights (`exists_good_height`), where `|1/L| ≤ exp(O(log²|T|))`; against
the decay `e^{-π|T|/2}` of `Γ` (`GammaBounds.lean`) the horizontal sides go to `0`. The line `Re s = 3/8`
gives the remainder `O(x^{-3/8})` (`integrable_H_line`), square integrable against `x^{-1/2}` on
`(1, ∞)`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped Nat Interval

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `x^{-s} H(s)`. -/
def Fx (χ : DirichletCharacter ℂ N) (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ (-s) * H χ s

/-! ### The residues -/

set_option maxHeartbeats 2000000 in
/-- **Residue at `(1-ρ)/2`.** -/
theorem tendsto_residue (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hL : LFunction χ ρ = 0) (hd : deriv (LFunction χ) ρ ≠ 0) (hre1 : ρ.re < 1) :
    Tendsto (fun s => (s - (1 - ρ) / 2) * Fx χ x s) (𝓝[≠] ((1 - ρ) / 2))
      (𝓝 (-(resCoef χ ρ) * (x : ℂ) ^ (-((1 - ρ) / 2)))) := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (1 - ρ) / 2 := ⟨_, rfl⟩
  rw [← hp]
  have hpre : p.re = (1 - ρ.re) / 2 := by rw [hp]; simp
  have hp0 : p ≠ 0 := fun h => by
    have := congrArg re h; rw [hpre, zero_re] at this; linarith
  have hpρ : 1 - 2 * p = ρ := by rw [hp]; ring
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hFd : HasDerivAt (fun s => LFunction χ (1 - 2 * s)) (deriv (LFunction χ) ρ * (-2)) p := by
    have h1 : HasDerivAt (fun s : ℂ => 1 - 2 * s) (-2) p :=
      (((hasDerivAt_id' p).const_mul (2 : ℂ)).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (LFunction χ) (deriv (LFunction χ) ρ) (1 - 2 * p) := by
      rw [hpρ]; exact ((differentiable_LFunction hχ) ρ).hasDerivAt
    exact h2.comp p h1
  have hFp : LFunction χ (1 - 2 * p) = 0 := by rw [hpρ, hL]
  have hne : deriv (LFunction χ) ρ * (-2) ≠ 0 := mul_ne_zero hd (by norm_num)
  have hinv := (hasDerivAt_iff_tendsto_slope.mp hFd).inv₀ hne
  have hsl : ∀ s, (slope (fun s => LFunction χ (1 - 2 * s)) p s)⁻¹ = (s - p) * phi χ s := by
    intro s
    rw [slope_def_field, hFp, sub_zero, inv_div, phi, div_eq_mul_inv]
  have hΓ : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1)) p := by
    refine (differentiableAt_Gamma (p + 1) fun m h => ?_).comp p (differentiableAt_id.add_const 1)
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    have hρ0 : 0 ≤ (1 - ρ.re) / 2 := by linarith
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hGc : ContinuousAt (fun s : ℂ => (x : ℂ) ^ (-s) * Gamma (s + 1) * s⁻¹) p :=
    (((differentiableAt_id.neg.const_cpow (Or.inl hx')).continuousAt).mul
      hΓ.continuousAt).mul (continuousAt_inv₀ hp0)
  have hlin : Tendsto (fun s => (s - p) * phi χ 0) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun s => (s - p) * phi χ 0) (𝓝 p) (𝓝 ((p - p) * phi χ 0)) :=
      ((continuous_id.sub continuous_const).mul continuous_const).tendsto p
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := (hGc.tendsto.mono_left nhdsWithin_le_nhds).mul (hinv.sub hlin)
  have hval : (x : ℂ) ^ (-p) * Gamma (p + 1) * p⁻¹ * ((deriv (LFunction χ) ρ * (-2))⁻¹ - 0) =
      -(resCoef χ ρ) * (x : ℂ) ^ (-p) := by
    rw [resCoef, ← hp, Gamma_add_one p hp0]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ s in 𝓝[≠] p, s ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp0)
  filter_upwards [hev] with s hs0
  rw [Pi.inv_apply, hsl s, Fx, H_eq_of_ne χ hs0]
  ring

/-! ### Finitely many zeros in a band -/

lemma finite_zeros_band (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (a b : ℝ) :
    {ρ : ℂ | ρ ∈ zeros χ ∧ a ≤ ρ.im ∧ ρ.im ≤ b}.Finite := by
  set K : Set ℂ := Icc (0:ℝ) 1 ×ℂ Icc a b with hKdef
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hD : (⇑(MeromorphicOn.divisor (LFunction χ) K)).support.Finite :=
    (MeromorphicOn.divisor (LFunction χ) K).finiteSupport hK
  refine hD.subset fun ρ hρ => ?_
  have hρK : ρ ∈ K := mem_reProdIm.mpr ⟨⟨hρ.1.1.le, hρ.1.2.1.le⟩, ⟨hρ.2.1, hρ.2.2⟩⟩
  exact (divisor_LFunction_ne_zero_iff χ hχ hρK).mpr hρ.1.2.2

/-! ### The horizontal sides -/

lemma Z_ge_one : 1 ≤ Z (3 / 2) := by
  have h := (summable_Z (θ := 3 / 2) (by norm_num)).le_tsum 1
    (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg j) _)
  simpa [Z] using h

/-- `goodExp χ τ ≤ D + (π/16)(|τ| + 8)`. -/
lemma goodExp_le (χ : DirichletCharacter ℂ N) :
    ∃ D : ℝ, ∀ τ : ℝ, goodExp χ τ ≤ D + Real.pi / 16 * (|τ| + 8) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hpi := Real.pi_pos
  set Z' := Z (3 / 2) with hZ'
  have hZ1 : 1 ≤ Z' := Z_ge_one
  set lam := Real.log (78 / 77) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by norm_num)
  set a := Real.log (10 * N) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  set lz := Real.log Z' with hlz
  have hlz0 : 0 ≤ lz := Real.log_nonneg hZ1
  set α := (a + lz) / lam + 1 with hα
  set β := 4 / lam with hβ
  set c₁ := 2000 * (4 + 800 * β ^ 2) with hc₁
  set c₀ := 2000 * (a + 4 + lz + 5 + 800 * α ^ 2) with hc₀
  refine ⟨c₀ + 4 * c₁ ^ 2 / Real.pi, fun τ => ?_⟩
  unfold goodExp
  rw [← hZ', ← hlam]
  set y := |τ| + 8 with hy
  have hy8 : 8 ≤ y := by have := abs_nonneg τ; linarith
  have hy0 : 0 < y := by linarith
  set ly := Real.log y with hly
  have hly0 : 0 ≤ ly := Real.log_nonneg (by linarith)
  set r := y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hlyr : ly ≤ 4 * r := by
    have := Real.log_le_rpow_div hy0.le (show (0:ℝ) < 1 / 4 by norm_num)
    rw [← hly, ← hr] at this; linarith
  have hr4 : r ^ 4 = y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hℓ : Real.log (10 * N * y) = a + ly := by
    rw [Real.log_mul (by positivity) hy0.ne']
  have hℓZ : Real.log (10 * N * y * Z') = a + ly + lz := by
    rw [Real.log_mul (by positivity) (by positivity), hℓ]
  rw [hℓ, hℓZ, abs_of_nonneg hlz0]
  set K' := (a + ly + lz) / lam with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hlog : (K' + 1) * Real.log (400 * (K' + 1)) ≤ 400 * (K' + 1) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 400 * (K' + 1) by positivity)
    nlinarith
  have hK'r : K' + 1 ≤ α + β * r := by
    have h1 : ly / lam ≤ 4 * r / lam := div_le_div_of_nonneg_right hlyr hlam0.le
    calc K' + 1 = (a + lz) / lam + 1 + ly / lam := by rw [hK']; ring
      _ ≤ (a + lz) / lam + 1 + 4 * r / lam := by linarith
      _ = α + β * r := by rw [hα, hβ]; ring
  have hsq : (K' + 1) ^ 2 ≤ 2 * α ^ 2 + 2 * β ^ 2 * r ^ 2 := by
    have h1 : (K' + 1) ^ 2 ≤ (α + β * r) ^ 2 := pow_le_pow_left₀ (by positivity) hK'r 2
    nlinarith [sq_nonneg (α - β * r)]
  have hr1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hamgm : c₁ * r ^ 2 ≤ Real.pi / 16 * r ^ 4 + 4 * c₁ ^ 2 / Real.pi := by
    have h0 : 0 ≤ Real.pi / 16 * (r ^ 2 - 8 * c₁ / Real.pi) ^ 2 := by positivity
    have e : Real.pi / 16 * (r ^ 2 - 8 * c₁ / Real.pi) ^ 2 =
        Real.pi / 16 * r ^ 4 - c₁ * r ^ 2 + 4 * c₁ ^ 2 / Real.pi := by
      field_simp; ring
    linarith
  have h1 : 2000 * (a + ly + lz + 5 + (K' + 1) * Real.log (400 * (K' + 1))) ≤ c₀ + c₁ * r ^ 2 := by
    rw [hc₀, hc₁]
    nlinarith [hlog, hsq, hlyr, hr1]
  rw [← hr4]
  linarith

/-- The decay of the horizontal sides along good heights: `O(1/m)` at height `m ± 1/4`. -/
lemma decay_aux {m T g D P0 : ℝ} (hm : 1 ≤ m) (hT1 : m - 1 / 4 ≤ |T|) (hT2 : |T| ≤ m + 1 / 4)
    (hg : g ≤ D + Real.pi / 16 * (2 * m + 8)) (hP : 0 ≤ P0) :
    (1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) * (Real.exp g + P0) ≤
      12 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0) / m := by
  have hpi := Real.pi_pos
  have hm0 : 0 < m := by linarith
  set E := Real.exp (D + Real.pi / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : Real.exp g ≤ E * Real.exp (Real.pi * m / 8) := by
    rw [hE, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have hm8 : 1 ≤ Real.exp (Real.pi * m / 8) := Real.one_le_exp (by positivity)
  have h2 : Real.exp g + P0 ≤ (E + P0) * Real.exp (Real.pi * m / 8) := by
    nlinarith [mul_le_mul_of_nonneg_left hm8 hP]
  have h3 : Real.exp (-(Real.pi * |T|) / 2) ≤
      Real.exp (Real.pi / 8) * Real.exp (-(Real.pi * m) / 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hT1 hpi.le
    linarith
  have h4 : 1 + |T| ≤ 3 * m := by linarith
  have h5 : m * Real.exp (-(3 * Real.pi * m) / 8) ≤ 4 / m := by
    have hq := Real.pow_div_factorial_le_exp (3 * m / 4) (by positivity) 2
    rw [Nat.factorial_two] at hq
    norm_num at hq
    have hE3 := Real.exp_pos (3 * m / 4)
    calc m * Real.exp (-(3 * Real.pi * m) / 8) ≤ m * Real.exp (-(3 * m / 4)) := by
          gcongr; nlinarith [Real.two_le_pi]
      _ = m / Real.exp (3 * m / 4) := by rw [Real.exp_neg]; ring
      _ ≤ 4 / m := by
          rw [div_le_div_iff₀ hE3 hm0]; nlinarith
  have hex : Real.exp (-(Real.pi * m) / 2) * Real.exp (Real.pi * m / 8) =
      Real.exp (-(3 * Real.pi * m) / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) * (Real.exp g + P0)
      ≤ (3 * m) * (Real.exp (Real.pi / 8) * Real.exp (-(Real.pi * m) / 2)) *
          ((E + P0) * Real.exp (Real.pi * m / 8)) := by gcongr
    _ = 3 * Real.exp (Real.pi / 8) * (E + P0) *
          (m * (Real.exp (-(Real.pi * m) / 2) * Real.exp (Real.pi * m / 8))) := by ring
    _ = 3 * Real.exp (Real.pi / 8) * (E + P0) * (m * Real.exp (-(3 * Real.pi * m) / 8)) := by
        rw [hex]
    _ ≤ 3 * Real.exp (Real.pi / 8) * (E + P0) * (4 / m) := by gcongr
    _ = 12 * Real.exp (Real.pi / 8) * (E + P0) / m := by ring

/-- `|x^{-s} H(s)|` on a horizontal segment at a height where `|1/L| ≤ E`. -/
lemma norm_Fx_horizontal (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ x : ℝ, 1 ≤ x → ∀ T τ E : ℝ, τ = -2 * T →
      (∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ ((σ : ℂ) + τ * I))⁻¹‖ ≤ E) →
      ∀ t ∈ Icc (1 / 8 : ℝ) (3 / 8), ‖Fx χ x ((t : ℂ) + T * I)‖ ≤
        W * (1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) * (E + ‖phi χ 0‖) := by
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := (9 / 8 : ℝ)) (b := 11 / 8)).exists_bound_of_continuousOn
    (f := Real.Gamma) (fun σ hσ => (Real.differentiableAt_Gamma fun m h => by
      have := hσ.1
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [h] at this
      linarith).continuousAt.continuousWithinAt)
  refine ⟨24 * max G0 0, by positivity, fun x hx T τ E hτ hE t ht => ?_⟩
  set s : ℂ := (t : ℂ) + T * I with hs
  have ht0 : 0 < t := by linarith [ht.1]
  have hsre : s.re = t := by simp [hs]
  have hs0 : s ≠ 0 := fun h => by
    have := congrArg re h; rw [hsre, zero_re] at this; linarith
  rw [Fx, H_eq_of_ne χ hs0, norm_mul, norm_mul, norm_div]
  have hxs : ‖(x : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, hsre]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hΓ : ‖Gamma (s + 1)‖ ≤ max G0 0 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := by
    have e : s + 1 = ((1 + t : ℝ) : ℂ) + T * I := by rw [hs]; push_cast; ring
    rw [e]
    refine (norm_Gamma_le_poly T (by linarith) (by linarith [ht.2])).trans ?_
    gcongr
    have := hG0 (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hphi : ‖phi χ s‖ ≤ E := by
    have e : 1 - 2 * s = ((1 - 2 * t : ℝ) : ℂ) + τ * I := by rw [hs, hτ]; push_cast; ring
    simp only [phi]
    rw [e]
    exact hE _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsn : 1 / 8 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hsre, abs_of_pos ht0] at h
    linarith [ht.1]
  have hP := norm_nonneg (phi χ 0)
  have hEP : 0 ≤ E + ‖phi χ 0‖ := by linarith [(norm_nonneg _).trans hphi]
  have hnum : ‖phi χ s - phi χ 0‖ ≤ E + ‖phi χ 0‖ := (norm_sub_le _ _).trans (by linarith)
  have hfrac : ‖phi χ s - phi χ 0‖ / ‖s‖ ≤ (E + ‖phi χ 0‖) / (1 / 8) :=
    (div_le_div_of_nonneg_right hnum (norm_nonneg s)).trans
      (div_le_div_of_nonneg_left hEP (by norm_num) hsn)
  have hΓ0 : 0 ≤ max G0 0 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := by positivity
  calc ‖(x : ℂ) ^ (-s)‖ * (‖Gamma (s + 1)‖ * (‖phi χ s - phi χ 0‖ / ‖s‖))
      ≤ 1 * ((max G0 0 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2)) *
          ((E + ‖phi χ 0‖) / (1 / 8))) :=
        mul_le_mul hxs (mul_le_mul hΓ hfrac (by positivity) hΓ0) (by positivity) (by norm_num)
    _ = 24 * max G0 0 * (1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) * (E + ‖phi χ 0‖) := by
        ring

/-! ### Integrability on vertical lines -/

lemma integrable_Fx_line (χ : DirichletCharacter ℂ N) {x c : ℝ} (hx : 0 < x)
    (hH : Integrable fun y : ℝ => H χ ((c : ℂ) + y * I)) :
    Integrable fun y : ℝ => Fx χ x ((c : ℂ) + y * I) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hcont : Continuous fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) :=
    (by fun_prop : Continuous fun y : ℝ => -((c : ℂ) + y * I)).const_cpow (Or.inl hx')
  refine (hH.norm.const_mul (x ^ (-c))).mono'
    (hcont.aestronglyMeasurable.mul hH.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Fx, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_Fx_line (χ : DirichletCharacter ℂ N) {x c : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖Fx χ x ((c : ℂ) + y * I)‖ = x ^ (-c) * ‖H χ ((c : ℂ) + y * I)‖ := by
  rw [Fx, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-! ### The contour shift -/

set_option maxHeartbeats 4000000 in
/-- **The explicit formula for `f = M̃_χ - C_χ g`.** For `x > 1`,
`f(x) = (1/2π) ∫ x^{-(3/8+iy)} H(3/8+iy) dy + Σ_ρ c_ρ x^{-(1-ρ)/2}`. -/
theorem fM_eq_zeroSum (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) (hsimple : ∀ ρ ∈ zeros χ, deriv (LFunction χ) ρ ≠ 0)
    (hsum : Summable fun ρ : zeros χ => ‖resCoef χ ρ‖) {x : ℝ} (hx : 1 < x) :
    fM χ x = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I)) +
      ∑' ρ : zeros χ, resCoef χ ρ * (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)) := by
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
    fun k ρ => by simp only [hFk, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set g : zeros χ → ℂ := fun ρ => resCoef χ ρ * (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)) with hg
  have hgsum : Summable g := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_) hsum)
    rw [hg]
    simp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-((1 - (ρ : ℂ)) / 2)).re = -1 / 4 := by
      simp [hre_half _ ρ.2]; norm_num
    rw [hre]
    have : x ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
    nlinarith [norm_nonneg (resCoef χ ρ)]
  -- the rectangle identity
  set Lk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((1 / 8 : ℝ) : ℂ) + y * I) with hLk
  set Rk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I) with hRk
  set Bk : ℕ → ℂ := fun k => ∫ t in (1 / 8 : ℝ)..(3 / 8), Fx χ x ((t : ℂ) + T₁ k * I) with hBk
  set Tk : ℕ → ℂ := fun k => ∫ t in (1 / 8 : ℝ)..(3 / 8), Fx χ x ((t : ℂ) + T₂ k * I) with hTk
  have hrect : ∀ k, Lk k = Rk k - I * (Bk k - Tk k) + 2 * Real.pi * ∑ ρ ∈ Fk k, g ρ := by
    intro k
    set S : Finset ℂ := (Fk k).image (fun ρ : zeros χ => (1 - (ρ : ℂ)) / 2) with hS
    set c : ℂ → ℂ := fun p => -(resCoef χ (1 - 2 * p)) * (x : ℂ) ^ (-p) with hc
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
          apply Complex.ext <;> simp [hτ] <;> ring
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
    have hres : ∀ p ∈ S, Tendsto (fun s => (s - p) • Fx χ x s) (𝓝[≠] p) (𝓝 (c p)) := by
      intro p hp
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hp
      have hρz := ρ.2
      have hcv : c ((1 - (ρ : ℂ)) / 2) = -(resCoef χ ρ) * (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)) := by
        simp only [hc]
        rw [show (1 : ℂ) - 2 * ((1 - (ρ : ℂ)) / 2) = ρ by ring]
      rw [hcv]
      simpa only [smul_eq_mul] using
        tendsto_residue χ hχ hx0 hρz.2.2 (hsimple _ hρz) hρz.2.1
    have key := RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto
      (f := Fx χ x) (z := ⟨1 / 8, T₁ k⟩) (w := ⟨3 / 8, T₂ k⟩) (S := S) (c := c) hSmem hdiff hres
    have hsumS : ∑ p ∈ S, c p = -∑ ρ ∈ Fk k, g ρ := by
      rw [hS, Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [hc, hg]
        rw [show (1 : ℂ) - 2 * ((1 - (ρ : ℂ)) / 2) = ρ by ring]
        ring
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
    push_cast at hρ ⊢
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

lemma exp_neg_le_rpow {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ x ^ (-(3 / 8 : ℝ)) := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x ^ (-1 : ℝ) ≤ x ^ (-(3 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [Real.rpow_neg_one] at h2
  rw [Real.exp_neg]
  exact (inv_anti₀ (by linarith) h1).trans h2

/-- **The zero expansion of `M_χ`.** For a primitive `χ ≠ 1` with GRH, simple zeros and
`Σ_ρ |Γ((1-ρ)/2)/L'(ρ)| < ∞`, the named hypothesis `ZeroExpansion χ` holds. -/
theorem zeroExpansion_of_GRH (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) (hsimple : ∀ ρ ∈ zeros χ, deriv (LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (LFunction χ) ρ‖) :
    ZeroExpansion χ := by
  have hre_half : ∀ ρ ∈ zeros χ, ρ.re = 1 / 2 := fun ρ hρ => hGRH ρ hρ.1 hρ.2.1 hρ.2.2
  have hsum : Summable fun ρ : zeros χ => ‖resCoef χ ρ‖ := by
    refine (habs.div_const 2).congr fun ρ => ?_
    simp only [resCoef, norm_div, norm_mul, Complex.norm_ofNat]
    ring
  set r : ℝ → ℂ := fun x => M χ x -
    ∑' ρ : zeros χ, resCoef χ ρ * (x : ℂ) ^ (-(1 - (ρ : ℂ)) / 2) with hr
  refine ⟨r, ?_, fun x _ => by simp only [hr]; ring⟩
  -- `r = C_χ e^{-x} + R(x)` on `x > 1`
  set IH := ∫ y : ℝ, ‖H χ (((3 / 8 : ℝ) : ℂ) + y * I)‖ with hIH
  set B := ‖Cχ χ‖ + 1 / (2 * Real.pi) * IH with hB
  have hIH0 : 0 ≤ IH := integral_nonneg fun y => norm_nonneg _
  have hbound : ∀ x : ℝ, 1 < x → ‖r x‖ ≤ B * x ^ (-(3 / 8 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hfM := fM_eq_zeroSum χ hprim hχ hGRH hsimple hsum hx
    have hMf : M χ x = fM χ x + Cχ χ * Real.exp (-x) := by
      simp only [M, fM, g, Cχ]
      push_cast
      ring
    have hts : (∑' ρ : zeros χ, resCoef χ ρ * (x : ℂ) ^ (-(1 - (ρ : ℂ)) / 2)) =
        ∑' ρ : zeros χ, resCoef χ ρ * (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)) := by
      simp only [neg_div]
    have hrx : r x = Cχ χ * Real.exp (-x) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, Fx χ x (((3 / 8 : ℝ) : ℂ) + y * I) := by
      simp only [hr]
      rw [hts, hMf, hfM]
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
  have hcontS : ContinuousOn (fun x : ℝ =>
      ∑' ρ : zeros χ, resCoef χ ρ * (x : ℂ) ^ (-(1 - (ρ : ℂ)) / 2)) (Ioi 1) := by
    refine continuousOn_tsum (u := fun ρ : zeros χ => ‖resCoef χ ρ‖) (fun ρ => ?_) hsum ?_
    · refine continuousOn_const.mul fun x (hx : 1 < x) => ?_
      exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (by linarith))).comp
        continuous_ofReal.continuousAt).continuousWithinAt
    · intro ρ x (hx : 1 < x)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre : (-(1 - (ρ : ℂ)) / 2).re = -1 / 4 := by
        simp [hre_half _ ρ.2]; norm_num
      rw [hre]
      have : x ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
      nlinarith [norm_nonneg (resCoef χ ρ)]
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
