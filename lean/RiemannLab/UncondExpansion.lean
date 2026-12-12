import RiemannLab.ContourShiftMult

/-!
# The unconditional explicit formula for `M̃_χ`, as a bracketed sum over zeros

For a primitive `χ ≠ 1`, **without GRH**, without any bound on the multiplicities and without any
summability of the zero terms, we prove (`fM_eq_bracketed_zeroSum`): there are heights
`τ₁ k → -∞`, `τ₂ k → +∞` (independent of `x`) such that for every `x > 1`

  `Σ_{ρ ∈ zeros χ, τ₁ k < Im ρ < τ₂ k} zeroTerm χ ρ x  →  f(x) - R(x)`   (`k → ∞`),

where `f = M̃_χ - C_χ g` (`fM`), each zero is counted once with its full multiplicity carried by
`zeroTerm` (`ZeroMult.lean`), and the remainder `R = uncondRem χ` is explicit:

  `R(x) = (1/2π) ∫ x^{-(3/4+iy)} H(3/4+iy) dy + zeroTerm χ 0 x`.

The integral converges absolutely (`integrable_H_right_line`); `zeroTerm χ 0 x` is the residue at the
pole `s = 1/2` coming from the trivial zero `w = 0` of `L(w, χ)` (only for even `χ`; it vanishes for
odd `χ`, `zeroTerm_zero_eq_zero_of_odd`). No absolute or `L²` convergence of the zero sum is
claimed.

## How GRH is removed

The GRH proof (`ContourShift.lean`, `ContourShiftMult.lean`) uses GRH in three places: the Mellin
inversion line `Re s = 1/8` (`fM_eq_mellinInv`, which needs `H` holomorphic on `Re s < 1/4`), the
right line `Re s = 3/8` (`integrable_H_line`, via `GRH_inv`), and the summation
(`Σ |zeroCoef| < ∞`, multiplicities `≤ K`). Here:

* **Left line `Re s = -1/4`.** Mellin inversion directly on `Re s = -1/4` (inside `-1 < Re s < 0`,
  where `𝓜f = H`, `mellin_fM`): `1 - 2s` has real part `3/2`, where `|1/L| ≤ Z(1/4)` by the Euler
  product (`inv_LFunction_three_halves`). So `fM_eq_mellinInv_left` is unconditional.
* **Right line `Re s = 3/4`.** Here `w = 1 - 2s` has `Re w = -1/2`. The functional equation and the
  conjugation symmetry `L(s, χ⁻¹) = conj L(conj s, χ)` give, for `-1/2 ≤ Re w ≤ 1/4`, `|w| ≥ 1/2`,
  `|1/L(w, χ)| ≤ C (1 + |Im w|)³ |1/L(1 - conj w, χ)|` with `Re(1 - conj w) ∈ [3/4, 3/2]` and the
  *same* height (`inv_LFunction_left`); this uses Mathlib's functional equation, `|ε(χ)| = 1`, and
  uniform `Γ` bounds on strips (`exists_Gamma_upper_strip`, `exists_Gamma_lower_strip`). On
  `Re w = -1/2` this gives polynomial growth of `φ`, beaten by `Γ(s + 1)` (`norm_H_right_line_le`).
* **Poles crossed.** In the rectangle `[-1/4, 3/4] × [T₁, T₂]`, `x^{-s} H(s)` is holomorphic except at
  `(1 - ρ)/2`, `ρ` a nontrivial zero, and at `s = 1/2` if `L(0, χ) = 0` (Mathlib's
  `LFunction_eq_zero_iff_of_re_nonpos`: in `-1/2 ≤ Re w ≤ 0` the only possible zero is `w = 0`); `s = 0`
  is regular (`differentiableAt_H_of_L_ne`). The principal parts at all of them are
  `principalPart_Fx_of_re_lt`, `ppCoef_zero_of_re_lt` (the `ZeroMult.lean` proofs, which only use
  `Re ρ < 1`). Each zero has finite multiplicity, so no bound `K` is needed.
* **Horizontal sides.** `exists_good_height` (unconditional) controls `|1/L(σ + iτ)|` for
  `σ ∈ [1/4, 3]`; the functional-equation bound transports this to `σ ∈ [-1/2, 1/4]` at the same
  height (`good_height_extend`), at the cost of `(1 + |τ|)³`, which `Γ` absorbs (`decay_aux5`).
* **Summation.** The statement is a limit of finite sums over the zeros in the `k`-th box, so no
  summability is needed.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped Nat Interval LSeries.notation ArithmeticFunction.Moebius

noncomputable section

namespace RiemannLab

lemma Gamma_eq_re_im (z : ℂ) (σ T : ℝ) (hσ : z.re = σ) (hT : z.im = T) :
    z = (σ : ℂ) + T * I := by
  apply Complex.ext <;> simp [hσ, hT]

/-- A uniform bound for `Γ` on the strip `-1/4 ≤ Re z ≤ 7/4` away from `0`. -/
lemma exists_Gamma_upper_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 4 ≤ z.re → z.re ≤ 7 / 4 → 1 / 4 ≤ ‖z‖ →
      ‖Gamma z‖ ≤ A * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi * |z.im|) / 2) := by
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) (fun σ hσ => (Real.differentiableAt_Gamma fun m h => by
      have := hσ.1
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [h] at this
      linarith).continuousAt.continuousWithinAt)
  set G1 := max G0 0 with hG1
  have hG1' : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 → Real.Gamma σ ≤ G1 := fun σ h1 h2 => by
    have := hG0 σ ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hG10 : 0 ≤ G1 := le_max_right _ _
  -- the basic bound on `1/2 ≤ Re ≤ 3/2`
  have hbase : ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ‖Gamma ((σ : ℂ) + T * I)‖ ≤ G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := by
    intro σ T h1 h2
    refine (norm_Gamma_le_poly T (by linarith) h2).trans ?_
    gcongr
    exact hG1' σ h1 h2
  refine ⟨12 * G1, by positivity, fun z h1 h2 hz => ?_⟩
  set T := z.im with hT
  have hE := Real.exp_pos (-(Real.pi * |T|) / 2)
  have hT0 := abs_nonneg T
  have h1T : 1 + |T| ≤ (1 + |T|) ^ 2 := by nlinarith
  rcases le_or_gt (3 / 2) z.re with hc | hc
  · -- `Γ(z) = (z - 1) Γ(z - 1)`
    have hz1 : z - 1 ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have hrec : Gamma z = (z - 1) * Gamma (z - 1) := by
      rw [← Gamma_add_one _ hz1, sub_add_cancel]
    have e : z - 1 = ((z.re - 1 : ℝ) : ℂ) + T * I :=
      Gamma_eq_re_im _ _ _ (by simp) (by simp [hT])
    have hn : ‖z - 1‖ ≤ 1 + |T| := by
      calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := norm_le_abs_re_add_abs_im _
        _ ≤ 1 + |T| := by
          simp only [sub_re, one_re, sub_im, one_im, sub_zero, ← hT]
          gcongr
          rw [abs_le]; constructor <;> linarith
    rw [hrec, norm_mul]
    have hb := hbase (z.re - 1) T (by linarith) (by linarith)
    rw [← e] at hb
    calc ‖z - 1‖ * ‖Gamma (z - 1)‖
        ≤ (1 + |T|) * (G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2)) :=
          mul_le_mul hn hb (norm_nonneg _) (by positivity)
      _ = 3 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by ring
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by gcongr; norm_num
  rcases le_or_gt (1 / 2) z.re with hb' | hb'
  · rw [Gamma_eq_re_im z z.re T rfl hT.symm]
    refine (hbase z.re T hb' hc.le).trans ?_
    calc G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2)
        ≤ G1 * (3 * (1 + |T|) ^ 2) * Real.exp (-(Real.pi * |T|) / 2) := by gcongr
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by
          rw [show G1 * (3 * (1 + |T|) ^ 2) = 3 * G1 * (1 + |T|) ^ 2 by ring]
          gcongr; norm_num
  · -- `Γ(z) = Γ(z + 1) / z`
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
    have hrec : Gamma z = Gamma (z + 1) / z := by
      rw [Gamma_add_one _ hz0]; field_simp
    have e : z + 1 = ((z.re + 1 : ℝ) : ℂ) + T * I :=
      Gamma_eq_re_im _ _ _ (by simp) (by simp [hT])
    rw [hrec, norm_div, e]
    have hb := hbase (z.re + 1) T (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    calc ‖Gamma (((z.re + 1 : ℝ) : ℂ) + T * I)‖
        ≤ G1 * (3 * (1 + |T|)) * Real.exp (-(Real.pi * |T|) / 2) := hb
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * (1 / 4) := by
          rw [show 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * (1 / 4) =
            G1 * (3 * (1 + |T|) ^ 2) * Real.exp (-(Real.pi * |T|) / 2) by ring]
          gcongr
      _ ≤ 12 * G1 * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) * ‖z‖ := by gcongr

/-- A uniform lower bound for `Γ` on the strip `3/8 ≤ Re z ≤ 5/4`. -/
lemma exists_Gamma_lower_strip :
    ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, 3 / 8 ≤ z.re → z.re ≤ 5 / 4 →
      a * Real.exp (-(Real.pi * |z.im|) / 2) ≤ (1 + |z.im|) * ‖Gamma z‖ := by
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := (11 / 8 : ℝ)) (b := 9 / 4)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) (f := Real.Gamma)
    (fun σ hσ => (Real.differentiableAt_Gamma fun m h => by
      have := hσ.1
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [h] at this
      linarith).continuousAt.continuousWithinAt)
  have hm0 : 0 < Real.Gamma x0 := Real.Gamma_pos_of_pos (by linarith [hx0.1])
  refine ⟨Real.Gamma x0 / 2, by positivity, fun z h1 h2 => ?_⟩
  set T := z.im with hT
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at h1; norm_num at h1
  have e : z + 1 = ((z.re + 1 : ℝ) : ℂ) + T * I :=
    Gamma_eq_re_im _ _ _ (by simp) (by simp [hT])
  have hge := norm_Gamma_ge T (σ := z.re + 1) (by linarith)
  rw [← e, Gamma_add_one _ hz0, norm_mul] at hge
  have hmin' : Real.Gamma x0 ≤ Real.Gamma (z.re + 1) :=
    hmin (show z.re + 1 ∈ Icc (11 / 8 : ℝ) (9 / 4) from ⟨by linarith, by linarith⟩)
  have hn : ‖z‖ ≤ 2 * (1 + |T|) := by
    calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im _
      _ ≤ 2 * (1 + |T|) := by
        rw [abs_of_pos (by linarith), ← hT]; linarith [abs_nonneg T]
  have hE := Real.exp_pos (-(Real.pi * |T|) / 2)
  have hG := norm_nonneg (Gamma z)
  have : Real.Gamma x0 * Real.exp (-(Real.pi * |T|) / 2) ≤ 2 * (1 + |T|) * ‖Gamma z‖ := by
    calc Real.Gamma x0 * Real.exp (-(Real.pi * |T|) / 2)
        ≤ Real.Gamma (z.re + 1) * Real.exp (-(Real.pi * |T|) / 2) := by gcongr
      _ ≤ ‖z‖ * ‖Gamma z‖ := hge
      _ ≤ 2 * (1 + |T|) * ‖Gamma z‖ := by gcongr
  linarith

lemma norm_pi_cpow_neg_half (v : ℂ) :
    ‖(Real.pi : ℂ) ^ (-v / 2)‖ = Real.pi ^ (-v.re / 2) := by
  rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 1
  simp [neg_div]

lemma half_im_abs (v : ℂ) : |(v / 2).im| = |v.im| / 2 := by
  simp [abs_div]

/-- Upper bound for `Γ_ℝ(v)` when `-1/2 ≤ Re v ≤ 5/4`, `‖v‖ ≥ 1/2`. -/
lemma exists_Gammaℝ_upper_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : ℂ, -1 / 2 ≤ v.re → v.re ≤ 5 / 4 → 1 / 2 ≤ ‖v‖ →
      ‖Gammaℝ v‖ ≤ A * (1 + |v.im|) ^ 2 * Real.exp (-(Real.pi * |v.im|) / 4) := by
  obtain ⟨A, hA, hb⟩ := exists_Gamma_upper_strip
  refine ⟨Real.pi ^ (1 / 4 : ℝ) * A, by positivity, fun v h1 h2 hv => ?_⟩
  rw [Gammaℝ_def, norm_mul, norm_pi_cpow_neg_half]
  have hp : Real.pi ^ (-v.re / 2) ≤ Real.pi ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have hv2 : 1 / 4 ≤ ‖v / 2‖ := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]; linarith
  have hg := hb (v / 2) (by simp; linarith) (by simp; linarith) hv2
  rw [half_im_abs] at hg
  have h3 : (1 + |v.im| / 2) ^ 2 ≤ (1 + |v.im|) ^ 2 := by
    have := abs_nonneg v.im
    gcongr; linarith
  have he : -(Real.pi * (|v.im| / 2)) / 2 = -(Real.pi * |v.im|) / 4 := by ring
  rw [he] at hg
  have hE := Real.exp_pos (-(Real.pi * |v.im|) / 4)
  calc Real.pi ^ (-v.re / 2) * ‖Gamma (v / 2)‖
      ≤ Real.pi ^ (1 / 4 : ℝ) * (A * (1 + |v.im| / 2) ^ 2 * Real.exp (-(Real.pi * |v.im|) / 4)) :=
        mul_le_mul hp hg (norm_nonneg _) (by positivity)
    _ ≤ Real.pi ^ (1 / 4 : ℝ) * (A * (1 + |v.im|) ^ 2 * Real.exp (-(Real.pi * |v.im|) / 4)) := by
        gcongr
    _ = _ := by ring

/-- Lower bound for `Γ_ℝ(v)` when `3/4 ≤ Re v ≤ 5/2`. -/
lemma exists_Gammaℝ_lower_strip :
    ∃ a : ℝ, 0 < a ∧ ∀ v : ℂ, 3 / 4 ≤ v.re → v.re ≤ 5 / 2 →
      a * Real.exp (-(Real.pi * |v.im|) / 4) ≤ (1 + |v.im|) * ‖Gammaℝ v‖ := by
  obtain ⟨a, ha, hb⟩ := exists_Gamma_lower_strip
  refine ⟨Real.pi ^ (-(5 / 4) : ℝ) * a, by positivity, fun v h1 h2 => ?_⟩
  rw [Gammaℝ_def, norm_mul, norm_pi_cpow_neg_half]
  have hp : Real.pi ^ (-(5 / 4) : ℝ) ≤ Real.pi ^ (-v.re / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have hg := hb (v / 2) (by simp; linarith) (by simp; linarith)
  rw [half_im_abs] at hg
  have he : -(Real.pi * (|v.im| / 2)) / 2 = -(Real.pi * |v.im|) / 4 := by ring
  rw [he] at hg
  have hn := norm_nonneg (Gamma (v / 2))
  have h3 : (1 + |v.im| / 2) * ‖Gamma (v / 2)‖ ≤ (1 + |v.im|) * ‖Gamma (v / 2)‖ := by
    have := abs_nonneg v.im
    gcongr; linarith
  have hpp : 0 < Real.pi ^ (-(5 / 4) : ℝ) := by positivity
  calc Real.pi ^ (-(5 / 4) : ℝ) * a * Real.exp (-(Real.pi * |v.im|) / 4)
      = Real.pi ^ (-(5 / 4) : ℝ) * (a * Real.exp (-(Real.pi * |v.im|) / 4)) := by ring
    _ ≤ Real.pi ^ (-(5 / 4) : ℝ) * ((1 + |v.im|) * ‖Gamma (v / 2)‖) :=
        mul_le_mul_of_nonneg_left (hg.trans h3) hpp.le
    _ ≤ Real.pi ^ (-v.re / 2) * ((1 + |v.im|) * ‖Gamma (v / 2)‖) := by gcongr
    _ = _ := by ring

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Upper bound for the gamma factor on `-1/2 ≤ Re w ≤ 1/4`, `‖w‖ ≥ 1/2`. -/
lemma exists_gammaFactor_upper_left (ψ : DirichletCharacter ℂ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 1 / 4 → 1 / 2 ≤ ‖w‖ →
      ‖gammaFactor ψ w‖ ≤ A * (1 + |w.im|) ^ 2 * Real.exp (-(Real.pi * |w.im|) / 4) := by
  obtain ⟨A, hA, hb⟩ := exists_Gammaℝ_upper_strip
  refine ⟨A, hA, fun w h1 h2 hw => ?_⟩
  rcases gammaFactor_cases ψ w with h | h
  · rw [h]; exact hb w h1 (by linarith) hw
  · rw [h]
    have hn : 1 / 2 ≤ ‖w + 1‖ := by
      have := Complex.abs_re_le_norm (w + 1)
      simp only [add_re, one_re] at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    have := hb (w + 1) (by simp; linarith) (by simp; linarith) hn
    simpa using this

omit [NeZero N] in
/-- Lower bound for the gamma factor on `3/4 ≤ Re u ≤ 3/2`. -/
lemma exists_gammaFactor_lower_strip (ψ : DirichletCharacter ℂ N) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : ℂ, 3 / 4 ≤ u.re → u.re ≤ 3 / 2 →
      a * Real.exp (-(Real.pi * |u.im|) / 4) ≤ (1 + |u.im|) * ‖gammaFactor ψ u‖ := by
  obtain ⟨a, ha, hb⟩ := exists_Gammaℝ_lower_strip
  refine ⟨a, ha, fun u h1 h2 => ?_⟩
  rcases gammaFactor_cases ψ u with h | h
  · rw [h]; exact hb u h1 (by linarith)
  · rw [h]
    have := hb (u + 1) (by simp; linarith) (by simp; linarith)
    simpa using this

omit [NeZero N] in
lemma gammaFactor_ne_zero_left (ψ : DirichletCharacter ℂ N) {w : ℂ} (h1 : -1 / 2 ≤ w.re)
    (hw : w ≠ 0) : gammaFactor ψ w ≠ 0 := by
  rcases gammaFactor_cases ψ w with h | h <;> rw [h] <;> intro h0 <;>
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h0
  · have hre := congrArg re hn
    simp at hre
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn; exact hw hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  · have hre := congrArg re hn
    simp at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- **`1/L` to the left of the critical strip, unconditionally.** For a primitive `χ ≠ 1`, by the
functional equation and the conjugation symmetry `L(s, χ⁻¹) = conj L(conj s, χ)`: if
`-1/2 ≤ Re w ≤ 1/4`, `‖w‖ ≥ 1/2` and `L(1 - conj w, χ) ≠ 0` (note `1 - conj w = (1 - Re w) + i Im w`),
then `L(w, χ) ≠ 0` and `|1/L(w, χ)| ≤ C (1 + |Im w|)³ |1/L(1 - conj w, χ)|`. -/
theorem inv_LFunction_left (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 1 / 4 → 1 / 2 ≤ ‖w‖ →
      LFunction χ (1 - (starRingEnd ℂ) w) ≠ 0 →
      LFunction χ w ≠ 0 ∧ ‖(LFunction χ w)⁻¹‖ ≤
        C * (1 + |w.im|) ^ 3 * ‖(LFunction χ (1 - (starRingEnd ℂ) w))⁻¹‖ := by
  obtain ⟨A, hA, hup⟩ := exists_gammaFactor_upper_left χ
  obtain ⟨a, ha, hlow⟩ := exists_gammaFactor_lower_strip χ⁻¹
  refine ⟨A / a, by positivity, fun w h1 h2 hw hL => ?_⟩
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  set u : ℂ := 1 - w with hu
  have hure : u.re = 1 - w.re := by simp [hu]
  have huim : |u.im| = |w.im| := by simp [hu, abs_neg]
  have hconj : (starRingEnd ℂ) u = 1 - (starRingEnd ℂ) w := by simp [hu]
  have hFE := hprim.completedLFunction_one_sub u
  rw [show (1 : ℂ) - u = w by rw [hu]; ring, completed_eq_mul χ⁻¹ (by rw [hure]; linarith)] at hFE
  have hLw := LFunction_eq_completed_div_gammaFactor χ w (Or.inl hw0)
  rw [hFE] at hLw
  -- the pieces
  have hLinv : LFunction χ⁻¹ u = (starRingEnd ℂ) (LFunction χ (1 - (starRingEnd ℂ) w)) := by
    rw [LFunction_inv_conj χ hχ u, hconj]
  have hY : ‖LFunction χ⁻¹ u‖ = ‖LFunction χ (1 - (starRingEnd ℂ) w)‖ := by
    rw [hLinv, RCLike.norm_conj]
  have hY0 : 0 < ‖LFunction χ (1 - (starRingEnd ℂ) w)‖ := norm_pos_iff.mpr hL
  have hγw : gammaFactor χ w ≠ 0 := gammaFactor_ne_zero_left χ h1 hw0
  have hγu : gammaFactor χ⁻¹ u ≠ 0 := gammaFactor_ne_zero χ⁻¹ (by rw [hure]; linarith)
  have hε : rootNumber χ ≠ 0 := DirichletCharacter.rootNumber_ne_zero hprim
  have hNu : (N : ℂ) ^ (u - 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; left
    exact_mod_cast NeZero.ne N
  have hLu : LFunction χ⁻¹ u ≠ 0 := by
    rw [hLinv]; exact (map_ne_zero _).mpr hL
  refine ⟨?_, ?_⟩
  · rw [hLw]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hNu hε) (mul_ne_zero hLu hγu)) hγw
  have hP1 : 1 ≤ ‖(N : ℂ) ^ (u - 1 / 2)‖ := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
    refine Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) ?_
    simp [hu]; linarith
  have hGup := hup w h1 h2 hw
  have hGlow := hlow u (by rw [hure]; linarith) (by rw [hure]; linarith)
  rw [huim] at hGlow
  set G := ‖gammaFactor χ w‖ with hG
  set Gp := ‖gammaFactor χ⁻¹ u‖ with hGp
  set Y := ‖LFunction χ (1 - (starRingEnd ℂ) w)‖ with hYdef
  set P := ‖(N : ℂ) ^ (u - 1 / 2)‖ with hP
  set t := |w.im| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hE := Real.exp_pos (-(Real.pi * t) / 4)
  have hGp0 : 0 < Gp := norm_pos_iff.mpr hγu
  have hnorm : ‖(LFunction χ w)⁻¹‖ = G / (P * Y * Gp) := by
    rw [hLw, inv_div, norm_div, norm_mul, norm_mul, norm_mul, norm_rootNumber hprim, hY, ← hG,
      ← hP, ← hGp]
    ring
  rw [hnorm, norm_inv, ← hYdef]
  have hden : Y * Gp ≤ P * Y * Gp := by
    have : 0 ≤ Y * Gp := by positivity
    nlinarith
  calc G / (P * Y * Gp) ≤ G / (Y * Gp) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    _ = G / Gp * Y⁻¹ := by field_simp
    _ ≤ (A * (1 + t) ^ 2 * Real.exp (-(Real.pi * t) / 4)) /
          (a * Real.exp (-(Real.pi * t) / 4) / (1 + t)) * Y⁻¹ := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = A / a * (1 + t) ^ 3 * Y⁻¹ := by
        field_simp

/-! ### `1/L` on `Re w = 3/2` -/

/-- On `Re w = 3/2`: `1 ≤ |L(w, χ)| · Z(1/4)`, with `Z(1/4) = Σ n^{-3/2}`. -/
lemma one_le_norm_LFunction_mul_Z_three_halves (χ : DirichletCharacter ℂ N) {w : ℂ}
    (hw : w.re = 3 / 2) : 1 ≤ ‖LFunction χ w‖ * Z (1 / 4) := by
  have hre : 1 < w.re := by rw [hw]; norm_num
  have h1 := LSeries.mul_mu_eq_one χ hre
  have hterm : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗μ) w n‖ ≤ (n : ℝ) ^ (-1 - 2 * (1 / 4 : ℝ)) := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [hw, show (-1 - 2 * (1 / 4 : ℝ)) = -(3 / 2) by norm_num, Real.rpow_neg hn0.le]
      exact (div_le_div_of_nonneg_right (norm_mulMu_le χ n) (by positivity)).trans
        (le_of_eq (one_div _))
  have hsum : Summable fun n => ‖LSeries.term (↗χ * ↗μ) w n‖ :=
    (summable_Z (by norm_num : (0:ℝ) < 1 / 4)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hle : ‖LSeries (↗χ * ↗μ) w‖ ≤ Z (1 / 4) :=
    (norm_tsum_le_tsum_norm hsum).trans
      (hsum.tsum_le_tsum hterm (summable_Z (by norm_num : (0:ℝ) < 1 / 4)))
  rw [LFunction_eq_LSeries χ hre]
  calc (1:ℝ) = ‖LSeries ↗χ w * LSeries (↗χ * ↗μ) w‖ := by rw [h1, norm_one]
    _ = ‖LSeries ↗χ w‖ * ‖LSeries (↗χ * ↗μ) w‖ := norm_mul _ _
    _ ≤ ‖LSeries ↗χ w‖ * Z (1 / 4) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)

lemma inv_LFunction_three_halves (χ : DirichletCharacter ℂ N) {w : ℂ} (hw : w.re = 3 / 2) :
    LFunction χ w ≠ 0 ∧ ‖(LFunction χ w)⁻¹‖ ≤ Z (1 / 4) := by
  have h := one_le_norm_LFunction_mul_Z_three_halves χ hw
  have hL : LFunction χ w ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_mul] at h; norm_num at h
  refine ⟨hL, ?_⟩
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hL), mul_comm]
  exact h

/-! ### `H` on the lines `Re s = -1/4` and `Re s = 3/4` -/

/-- `H` is differentiable wherever `L(1 - 2s) ≠ 0` and `Re s > -1` (including `s = 0`). -/
lemma differentiableAt_H_of_L_ne (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hL : LFunction χ (1 - 2 * s) ≠ 0) (hre : -1 < s.re) : DifferentiableAt ℂ (H χ) s := by
  have hG : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1)) s := by
    refine (differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1)
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rcases ne_or_eq s 0 with hs0 | hs0
  · exact differentiableAt_H_of_ne χ hχ hs0 hL hre
  have hlin : Continuous fun t : ℂ => 1 - 2 * t := by fun_prop
  have hcont : Continuous fun t : ℂ => LFunction χ (1 - 2 * t) :=
    (differentiable_LFunction hχ).continuous.comp hlin
  have hUo : IsOpen {t : ℂ | LFunction χ (1 - 2 * t) ≠ 0} := isOpen_ne_fun hcont continuous_const
  have hU0 : {t : ℂ | LFunction χ (1 - 2 * t) ≠ 0} ∈ 𝓝 s := hUo.mem_nhds hL
  have hphi : DifferentiableOn ℂ (phi χ) {t : ℂ | LFunction χ (1 - 2 * t) ≠ 0} := fun t ht => by
    have ht' : LFunction χ (1 - 2 * t) ≠ 0 := ht
    have hd : DifferentiableAt ℂ (phi χ) t := by
      refine DifferentiableAt.inv ?_ ht'
      exact (differentiable_LFunction hχ).differentiableAt.comp t
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
    exact hd.differentiableWithinAt
  subst hs0
  have hd := ((differentiableOn_dslope hU0).mpr hphi).differentiableAt hU0
  have e : H χ = fun t => Gamma (t + 1) * dslope (phi χ) 0 t := rfl
  rw [e]
  exact DifferentiableAt.mul hG hd

/-- From `K (1 + |y|)^n e^{-π|y|/2}` to `(1 + y²)⁻¹` decay. -/
lemma le_inv_one_add_sq_of_poly_exp {h : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (n : ℕ)
    (hb : ∀ y : ℝ, h y ≤ K * (1 + |y|) ^ n * Real.exp (-(Real.pi * |y|) / 2)) :
    ∀ y : ℝ, h y ≤ K * ((n + 2) ! * Real.exp 1) * (1 + y ^ 2)⁻¹ := by
  intro y
  have hy := abs_nonneg y
  have hfin := poly_exp_le (n + 2) hy
  have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [sq_abs y]
  have hy1 : 0 < 1 + y ^ 2 := by positivity
  rw [mul_assoc K, ← mul_assoc, le_mul_inv_iff₀ hy1]
  have hE := Real.exp_pos (-(Real.pi * |y|) / 2)
  calc h y * (1 + y ^ 2) ≤ (K * (1 + |y|) ^ n * Real.exp (-(Real.pi * |y|) / 2)) * (1 + |y|) ^ 2 := by
        have := hb y
        have h0 : 0 ≤ K * (1 + |y|) ^ n * Real.exp (-(Real.pi * |y|) / 2) := by positivity
        rcases le_or_gt 0 (h y) with hh | hh
        · exact mul_le_mul this hsq hy1.le h0
        · nlinarith
    _ = K * ((1 + |y|) ^ (n + 2) * Real.exp (-(Real.pi * |y|) / 2)) := by ring
    _ ≤ K * ((n + 2) ! * Real.exp 1) := by gcongr

/-- `|H(s)| ≤ |Γ(s+1)| (|φ(s)| + |φ(0)|) / |s|`. -/
lemma norm_H_le_of_ne (χ : DirichletCharacter ℂ N) {s : ℂ} (hs0 : s ≠ 0) :
    ‖H χ s‖ ≤ ‖Gamma (s + 1)‖ * ((‖phi χ s‖ + ‖phi χ 0‖) / ‖s‖) := by
  rw [H_eq_of_ne χ hs0, norm_mul, norm_div]
  gcongr
  exact norm_sub_le _ _

/-- **`H` on `Re s = -1/4`** decays like `(1 + y²)⁻¹` (unconditional). -/
theorem norm_H_left_line_le (χ : DirichletCharacter ℂ N) :
    ∃ B : ℝ, ∀ y : ℝ, ‖H χ (((-1 / 4 : ℝ) : ℂ) + y * I)‖ ≤ B * (1 + y ^ 2)⁻¹ := by
  obtain ⟨A, hA, hΓ⟩ := exists_Gamma_upper_strip
  set P0 := ‖phi χ 0‖ with hP0
  have hZ : 0 ≤ Z (1 / 4) := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  set K := A * (4 * (Z (1 / 4) + P0)) with hK
  refine ⟨K * ((2 + 2) ! * Real.exp 1), le_inv_one_add_sq_of_poly_exp (h := fun y =>
    ‖H χ (((-1 / 4 : ℝ) : ℂ) + y * I)‖) (by positivity) 2 fun y => ?_⟩
  set s : ℂ := ((-1 / 4 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = -1 / 4 := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have hsn : 1 / 4 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hsre, show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num] at h; exact h
  have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
  have hphi : ‖phi χ s‖ ≤ Z (1 / 4) :=
    (inv_LFunction_three_halves χ (w := 1 - 2 * s) (by simp [hs]; norm_num)).2
  have hG : ‖Gamma (s + 1)‖ ≤ A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by
    have h := hΓ (s + 1) (by rw [add_re, one_re, hsre]; norm_num)
      (by rw [add_re, one_re, hsre]; norm_num) (by
      have h' := Complex.abs_re_le_norm (s + 1)
      have e : |(s + 1).re| = 1 + s.re := by
        rw [add_re, one_re, hsre]; norm_num
      rw [e, hsre] at h'; linarith)
    simpa [hsim] using h
  have hE := Real.exp_pos (-(Real.pi * |y|) / 2)
  refine (norm_H_le_of_ne χ hs0).trans ?_
  calc ‖Gamma (s + 1)‖ * ((‖phi χ s‖ + P0) / ‖s‖)
      ≤ (A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) * ((Z (1 / 4) + P0) / (1 / 4)) := by
        gcongr
    _ = K * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by rw [hK]; ring

/-- `L(1 - 2s, χ) ≠ 0` and `|φ(s)| ≤ C' (1 + |Im s|)³` on `Re s = 3/4` (unconditional). -/
lemma phi_right_line (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ y : ℝ,
      LFunction χ (1 - 2 * (((3 / 4 : ℝ) : ℂ) + y * I)) ≠ 0 ∧
      ‖phi χ (((3 / 4 : ℝ) : ℂ) + y * I)‖ ≤ C' * (1 + |y|) ^ 3 := by
  obtain ⟨C, hC, hFE⟩ := inv_LFunction_left χ hprim hχ
  have hZ : 0 ≤ Z (1 / 4) := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨C * 8 * Z (1 / 4), by positivity, fun y => ?_⟩
  set w : ℂ := 1 - 2 * (((3 / 4 : ℝ) : ℂ) + y * I) with hw
  have hwre : w.re = -1 / 2 := by simp [hw]; norm_num
  have hwim : w.im = -2 * y := by simp [hw]
  have hwn : 1 / 2 ≤ ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    rw [hwre] at h; norm_num at h; linarith
  have h32 := inv_LFunction_three_halves χ (w := 1 - (starRingEnd ℂ) w)
    (by rw [sub_re, one_re, conj_re, hwre]; norm_num)
  obtain ⟨hne, hb⟩ := hFE w (by rw [hwre]) (by rw [hwre]; norm_num) hwn h32.1
  refine ⟨hne, ?_⟩
  simp only [phi]
  rw [← hw]
  refine hb.trans ?_
  rw [hwim, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have hy := abs_nonneg y
  have h3 : (1 + 2 * |y|) ^ 3 ≤ 8 * (1 + |y|) ^ 3 := by
    have : (1 + 2 * |y|) ≤ 2 * (1 + |y|) := by linarith
    calc (1 + 2 * |y|) ^ 3 ≤ (2 * (1 + |y|)) ^ 3 := by gcongr
      _ = 8 * (1 + |y|) ^ 3 := by ring
  calc C * (1 + 2 * |y|) ^ 3 * ‖(LFunction χ (1 - (starRingEnd ℂ) w))⁻¹‖
      ≤ C * (8 * (1 + |y|) ^ 3) * Z (1 / 4) := by gcongr; exact h32.2
    _ = C * 8 * Z (1 / 4) * (1 + |y|) ^ 3 := by ring

/-- **`H` on `Re s = 3/4`** decays like `(1 + y²)⁻¹` (primitive `χ ≠ 1`, unconditional). -/
theorem norm_H_right_line_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ y : ℝ, ‖H χ (((3 / 4 : ℝ) : ℂ) + y * I)‖ ≤ B * (1 + y ^ 2)⁻¹ := by
  obtain ⟨A, hA, hΓ⟩ := exists_Gamma_upper_strip
  obtain ⟨C', hC', hphi⟩ := phi_right_line χ hprim hχ
  set P0 := ‖phi χ 0‖ with hP0
  set K := A * (4 / 3 * (C' + P0)) with hK
  refine ⟨K * ((5 + 2) ! * Real.exp 1), le_inv_one_add_sq_of_poly_exp (h := fun y =>
    ‖H χ (((3 / 4 : ℝ) : ℂ) + y * I)‖) (by positivity) 5 fun y => ?_⟩
  set s : ℂ := ((3 / 4 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = 3 / 4 := by simp [hs]
  have hsim : s.im = y := by simp [hs]
  have hsn : 3 / 4 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hsre] at h; norm_num at h; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
  have hG : ‖Gamma (s + 1)‖ ≤ A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by
    have h := hΓ (s + 1) (by rw [add_re, one_re, hsre]; norm_num)
      (by rw [add_re, one_re, hsre]; norm_num) (by
      have h' := Complex.abs_re_le_norm (s + 1)
      have e : |(s + 1).re| = 1 + s.re := by
        rw [add_re, one_re, hsre]; norm_num
      rw [e, hsre] at h'; linarith)
    simpa [hsim] using h
  have hE := Real.exp_pos (-(Real.pi * |y|) / 2)
  have hy := abs_nonneg y
  have h1 : 1 ≤ (1 + |y|) ^ 3 := one_le_pow₀ (by linarith)
  have hnum : ‖phi χ s‖ + P0 ≤ (C' + P0) * (1 + |y|) ^ 3 := by
    have := (hphi y).2
    have hP := norm_nonneg (phi χ 0)
    nlinarith
  refine (norm_H_le_of_ne χ hs0).trans ?_
  calc ‖Gamma (s + 1)‖ * ((‖phi χ s‖ + P0) / ‖s‖)
      ≤ (A * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) *
          ((C' + P0) * (1 + |y|) ^ 3 / (3 / 4)) := by
        gcongr
    _ = K * (1 + |y|) ^ 5 * Real.exp (-(Real.pi * |y|) / 2) := by rw [hK]; ring

lemma integrable_H_of_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {c B : ℝ} (hc : -1 < c)
    (hL : ∀ y : ℝ, LFunction χ (1 - 2 * ((c : ℂ) + y * I)) ≠ 0)
    (hB : ∀ y : ℝ, ‖H χ ((c : ℂ) + y * I)‖ ≤ B * (1 + y ^ 2)⁻¹) :
    Integrable fun y : ℝ => H χ ((c : ℂ) + y * I) := by
  have hcont : Continuous fun y : ℝ => H χ ((c : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    refine ((differentiableAt_H_of_L_ne χ hχ (hL y) (by simp; linarith)).continuousAt).comp
      (f := fun y : ℝ => (c : ℂ) + y * I) ?_
    fun_prop
  exact (integrable_inv_one_add_sq.const_mul B).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hB)

theorem integrable_H_left_line (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Integrable fun y : ℝ => H χ (((-1 / 4 : ℝ) : ℂ) + y * I) := by
  obtain ⟨B, hB⟩ := norm_H_left_line_le χ
  exact integrable_H_of_bound χ hχ (by norm_num)
    (fun y => (inv_LFunction_three_halves χ (by simp; norm_num)).1) hB

theorem integrable_H_right_line (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : Integrable fun y : ℝ => H χ (((3 / 4 : ℝ) : ℂ) + y * I) := by
  obtain ⟨B, hB⟩ := norm_H_right_line_le χ hprim hχ
  obtain ⟨C', -, hphi⟩ := phi_right_line χ hprim hχ
  exact integrable_H_of_bound χ hχ (by norm_num) (fun y => (hphi y).1) hB

/-- **Mellin inversion on `Re s = -1/4`, unconditionally.** For `x > 0`,
`f(x) = (1/2π) ∫ x^{-(-1/4+iy)} H(-1/4+iy) dy`. -/
theorem fM_eq_mellinInv_left (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) :
    fM χ x = (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(((-1 / 4 : ℝ) : ℂ) + y * I)) •
      H χ (((-1 / 4 : ℝ) : ℂ) + y * I) := by
  have hmel : ∀ y : ℝ, mellin (fM χ) (((-1 / 4 : ℝ) : ℂ) + y * I) =
      H χ (((-1 / 4 : ℝ) : ℂ) + y * I) := fun y =>
    mellin_fM χ (by simp; norm_num) (by simp; norm_num)
  have hvert : VerticalIntegrable (mellin (fM χ)) (-1 / 4 : ℝ) := by
    refine (integrable_H_left_line χ hχ).congr (Eventually.of_forall fun y => ?_)
    exact (hmel y).symm
  have hcont : ContinuousAt (fM χ) x := by
    have h1 : ContinuousAt (Mt χ) x := (continuousOn_Mt χ).continuousAt (Ioi_mem_nhds hx)
    exact h1.sub (continuous_const.mul continuous_g).continuousAt
  have hinv := mellinInv_mellin_eq (-1 / 4 : ℝ) (fM χ) hx
    (mellinConvergent_fM χ (by simp; norm_num) (by simp; norm_num)) hvert hcont
  rw [← hinv, mellinInv]
  refine congrArg (fun z : ℂ => (1 / (2 * Real.pi)) • z) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hmel y]

/-! ### The principal part at any zero `ρ` with `Re ρ < 1`

`principalPart_Fx` and `ppCoef_zero` of `ZeroMult.lean` are stated for `ρ ∈ zeros χ`; their proofs
use only `L(ρ, χ) = 0` and `Re ρ < 1`. We restate them in that generality, to cover the trivial zero
`ρ = 0` of an even `χ` (the pole `s = 1/2` of `x^{-s} H(s)`). -/

private lemma pp_alg' {X G D y0 A P F s : ℂ} (hs : s ≠ 0) (hP : P ≠ 0) (hD : D ≠ 0)
    (h : X * (G / D) = A + P * F) :
    X * (s * G * (((P * D)⁻¹ - y0) / s)) - P⁻¹ * A = F - X * G * y0 := by
  obtain rfl : A = X * (G / D) - P * F := by rw [h]; ring
  field_simp
  ring

/-- `principalPart_Fx` for any `ρ` with `Re ρ < 1` (for `L(ρ, χ) ≠ 0` it is trivial). -/
theorem principalPart_Fx_of_re_lt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hre : ρ.re < 1) :
    Tendsto (fun s => (s - (1 - ρ) / 2) * (Fx χ x s - ∑ j ∈ Finset.range (mult χ ρ),
      (s - (1 - ρ) / 2) ^ (-((j : ℤ) + 1)) * ppCoef χ ρ x j)) (𝓝[≠] ((1 - ρ) / 2)) (𝓝 0) := by
  have hpre : 0 < ((1 - ρ) / 2).re := re_half_pos hre
  have hp0 : (1 - ρ) / 2 ≠ 0 := fun h => by rw [h, zero_re] at hpre; exact lt_irrefl _ hpre
  obtain ⟨F, hFc, hFeq⟩ := exists_taylor (analyticAt_phiZ χ hχ hre hx) (mult χ ρ)
  have hEc : ContinuousAt (fun s => F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0) ((1 - ρ) / 2) :=
    hFc.sub (((analyticAt_cpow_neg hx _).continuousAt.mul
      (analyticAt_Gamma_of_re_pos hpre).continuousAt).mul continuousAt_const)
  have hlim : Tendsto (fun s => (s - (1 - ρ) / 2) *
      (F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0)) (𝓝[≠] ((1 - ρ) / 2)) (𝓝 0) := by
    have : Tendsto (fun s => (s - (1 - ρ) / 2) * (F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0))
        (𝓝 ((1 - ρ) / 2)) (𝓝 (((1 - ρ) / 2 - (1 - ρ) / 2) *
          (F ((1 - ρ) / 2) - (x : ℂ) ^ (-((1 - ρ) / 2)) * Gamma ((1 - ρ) / 2) * phi χ 0))) :=
      ((continuousAt_id.sub continuousAt_const).mul hEc).tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hD : ∀ᶠ s in 𝓝 ((1 - ρ) / 2), Lfac χ ρ (1 - 2 * s) ≠ 0 :=
    (analyticAt_Lfac_comp χ hχ ρ).continuousAt.eventually_ne (Lfac_comp_ne_zero χ hχ ρ)
  have hne0 : ∀ᶠ s in 𝓝 ((1 - ρ) / 2), s ≠ 0 := isOpen_ne.mem_nhds hp0
  filter_upwards [nhdsWithin_le_nhds (eventually_L_eq χ hχ ρ), nhdsWithin_le_nhds hD,
    nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with s hLs hDs hs0 hsp
  have hsp' : s - (1 - ρ) / 2 ≠ 0 := sub_ne_zero.2 hsp
  congr 1
  have hpp : ∑ j ∈ Finset.range (mult χ ρ), (s - (1 - ρ) / 2) ^ (-((j : ℤ) + 1)) * ppCoef χ ρ x j =
      ((s - (1 - ρ) / 2) ^ mult χ ρ)⁻¹ * ∑ i ∈ Finset.range (mult χ ρ),
        (s - (1 - ρ) / 2) ^ i / (i ! : ℂ) * iteratedDeriv i (phiZ χ ρ x) ((1 - ρ) / 2) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.mem_range.mp hi
    rw [ppCoef, show mult χ ρ - 1 - (mult χ ρ - 1 - i) = i by omega]
    have hexp : (-(((mult χ ρ - 1 - i : ℕ) : ℤ) + 1)) = (i : ℤ) + (-(mult χ ρ : ℤ)) := by omega
    rw [hexp, zpow_add₀ hsp', zpow_neg, zpow_natCast, zpow_natCast]
    ring
  rw [hpp, Fx, H_eq_of_ne χ hs0, Gamma_add_one s hs0,
    show phi χ s = ((s - (1 - ρ) / 2) ^ mult χ ρ * ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s)))⁻¹
      by rw [phi, hLs] ]
  have h := hFeq s
  rw [show phiZ χ ρ x s = (x : ℂ) ^ (-s) *
    (Gamma s / ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s))) from rfl] at h
  exact (pp_alg' hs0 (pow_ne_zero _ hsp') (mul_ne_zero (pow_ne_zero _ (by norm_num)) hDs) h).symm

/-- `ppCoef_zero` for any zero `ρ` of `L(·, χ)` with `Re ρ < 1`: the residue of `x^{-s} H(s)` at
`(1-ρ)/2` is `-zeroTerm χ ρ x`. -/
theorem ppCoef_zero_of_re_lt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hL : LFunction χ ρ = 0) (hre : ρ.re < 1) : ppCoef χ ρ x 0 = -zeroTerm χ ρ x := by
  have hk1 : 1 ≤ mult χ ρ := one_le_mult χ hχ hL
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  obtain ⟨n, hn⟩ : ∃ n, mult χ ρ = n + 1 := ⟨mult χ ρ - 1, by omega⟩
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (ofReal_log hx.le).symm
  have hmul : iteratedDeriv n (phiZ χ ρ x) ((1 - ρ) / 2) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        ((-(Real.log x : ℂ)) ^ i * (x : ℂ) ^ (-((1 - ρ) / 2))) *
          iteratedDeriv (n - i) (psiZ χ ρ) ((1 - ρ) / 2) := by
    have h := iteratedDeriv_fun_mul (n := n) (x := (1 - ρ) / 2)
      (f := fun s : ℂ => (x : ℂ) ^ (-s)) (g := psiZ χ ρ)
      ((analyticAt_cpow_neg hx _).contDiffAt) ((analyticAt_psiZ χ hχ hre).contDiffAt)
    simp only [iteratedDeriv_cpow_neg hx', hlog] at h
    exact h
  rw [ppCoef, zeroTerm, hn, show n + 1 - 1 - 0 = n by omega, hmul, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [zeroCoef, hn, show n + 1 - 1 - i = n - i by omega]
  have hfac : (n.choose i : ℂ) * (i ! : ℂ) * ((n - i) ! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hi0 : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hni0 : ((n - i) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  have hc0 : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  rw [← hfac, neg_pow (Real.log x : ℂ)]
  field_simp

/-- If `L(ρ, χ) ≠ 0` then `mult χ ρ = 0` and `zeroTerm χ ρ x = 0`. -/
lemma zeroTerm_eq_zero_of_ne (χ : DirichletCharacter ℂ N) {ρ : ℂ} (hL : LFunction χ ρ ≠ 0)
    (x : ℝ) : zeroTerm χ ρ x = 0 := by
  have h0 : mult χ ρ = 0 := by
    simp only [mult, analyticOrderNatAt]
    rw [analyticOrderAt_eq_zero.mpr (.inr hL)]
    rfl
  simp [zeroTerm, h0]

omit [NeZero N] in
lemma Gammaℝ_one_ne_zero : Gammaℝ (0 + 1) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp)

/-- For odd primitive `χ`, `L(0, χ) ≠ 0`, so the trivial-zero term `zeroTerm χ 0 x` vanishes. -/
lemma zeroTerm_zero_eq_zero_of_odd (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hodd : χ.Odd) (x : ℝ) : zeroTerm χ 0 x = 0 := by
  refine zeroTerm_eq_zero_of_ne χ (fun h => ?_) x
  have := ((LFunction_eq_zero_iff_of_re_nonpos hprim (by simp)).mp h).1
  rw [hodd.gammaFactor_def] at this
  exact Gammaℝ_one_ne_zero this

/-! ### The horizontal sides -/

/-- On a good height `τ` (`|1/L(σ + iτ)| ≤ E` for `σ ∈ [1/4, 3]`), with `|τ| ≥ 1`, the functional
equation extends the control to `σ ∈ [-1/2, 3]`: `L(σ + iτ) ≠ 0` and
`|1/L(σ + iτ)| ≤ (1 + C) (1 + |τ|)³ E`. -/
lemma good_height_extend (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ E : ℝ, 1 ≤ |τ| →
      (∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ ((σ : ℂ) + τ * I) ≠ 0 ∧
        ‖(LFunction χ ((σ : ℂ) + τ * I))⁻¹‖ ≤ E) →
      ∀ σ ∈ Icc (-1 / 2 : ℝ) 3, LFunction χ ((σ : ℂ) + τ * I) ≠ 0 ∧
        ‖(LFunction χ ((σ : ℂ) + τ * I))⁻¹‖ ≤ (1 + C) * (1 + |τ|) ^ 3 * E := by
  obtain ⟨C, hC, hFE⟩ := inv_LFunction_left χ hprim hχ
  refine ⟨C, hC, fun τ E hτ hgood σ hσ => ?_⟩
  have hE : 0 ≤ E := (norm_nonneg _).trans (hgood 1 ⟨by norm_num, by norm_num⟩).2
  have h1 : 1 ≤ (1 + |τ|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg τ])
  rcases le_or_gt (1 / 4) σ with h | h
  · refine ⟨(hgood σ ⟨h, hσ.2⟩).1, (hgood σ ⟨h, hσ.2⟩).2.trans ?_⟩
    have : 1 ≤ (1 + C) * (1 + |τ|) ^ 3 := by nlinarith
    nlinarith
  set w : ℂ := (σ : ℂ) + τ * I with hw
  have hwre : w.re = σ := by simp [hw]
  have hwim : w.im = τ := by simp [hw]
  have hwn : 1 / 2 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hwim] at this; linarith
  have e : 1 - (starRingEnd ℂ) w = ((1 - σ : ℝ) : ℂ) + τ * I := by
    apply Complex.ext <;> simp [hw]
  have hg := hgood (1 - σ) ⟨by linarith, by linarith [hσ.1]⟩
  rw [← e] at hg
  obtain ⟨hne, hb⟩ := hFE w (by rw [hwre]; exact hσ.1) (by rw [hwre]; exact h.le) hwn hg.1
  refine ⟨hne, hb.trans ?_⟩
  rw [hwim]
  have h3 : 0 ≤ (1 + |τ|) ^ 3 := by positivity
  calc C * (1 + |τ|) ^ 3 * ‖(LFunction χ (1 - (starRingEnd ℂ) w))⁻¹‖
      ≤ C * (1 + |τ|) ^ 3 * E := by gcongr; exact hg.2
    _ ≤ (1 + C) * (1 + |τ|) ^ 3 * E := by gcongr; linarith

/-- `|x^{-s} H(s)|` on the horizontal segment `Re s ∈ [-1/4, 3/4]`, `Im s = T`, at a good height
`τ = -2T`. -/
lemma norm_Fx_horizontal_wide (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ x : ℝ, 1 ≤ x → ∀ T τ E : ℝ, τ = -2 * T → 1 / 2 ≤ |T| →
      (∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ ((σ : ℂ) + τ * I) ≠ 0 ∧
        ‖(LFunction χ ((σ : ℂ) + τ * I))⁻¹‖ ≤ E) →
      ∀ t ∈ Icc (-1 / 4 : ℝ) (3 / 4), ‖Fx χ x ((t : ℂ) + T * I)‖ ≤
        W * x ^ (1 / 4 : ℝ) * (1 + |T|) ^ 5 * Real.exp (-(Real.pi * |T|) / 2) *
          (E + ‖phi χ 0‖) := by
  obtain ⟨A, hA, hΓ⟩ := exists_Gamma_upper_strip
  obtain ⟨C, hC, hext⟩ := good_height_extend χ hprim hχ
  refine ⟨2 * A * (8 * (1 + C)), by positivity, fun x hx T τ E hτ hT hgood t ht => ?_⟩
  have hτ1 : 1 ≤ |τ| := by rw [hτ, abs_mul]; norm_num; linarith
  have hE : 0 ≤ E := (norm_nonneg _).trans (hgood 1 ⟨by norm_num, by norm_num⟩).2
  set s : ℂ := (t : ℂ) + T * I with hs
  have hsre : s.re = t := by simp [hs]
  have hsim : s.im = T := by simp [hs]
  have hsn : 1 / 2 ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rw [hsim] at this; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hsn; norm_num at hsn
  have hxs : ‖(x : ℂ) ^ (-s)‖ ≤ x ^ (1 / 4 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, hsre]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [ht.1])
  have hG : ‖Gamma (s + 1)‖ ≤ A * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2) := by
    have h := hΓ (s + 1) (by rw [add_re, one_re, hsre]; linarith [ht.1])
      (by rw [add_re, one_re, hsre]; linarith [ht.2]) (by
        have h' := Complex.abs_re_le_norm (s + 1)
        rw [add_re, one_re, hsre, abs_of_pos (by linarith [ht.1])] at h'
        linarith [ht.1])
    simpa [hsim] using h
  have hphi : ‖phi χ s‖ ≤ (1 + C) * (1 + |τ|) ^ 3 * E := by
    have e : 1 - 2 * s = ((1 - 2 * t : ℝ) : ℂ) + τ * I := by rw [hs, hτ]; push_cast; ring
    simp only [phi]
    rw [e]
    exact (hext τ E hτ1 hgood (1 - 2 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
  have hτT : (1 + |τ|) ^ 3 ≤ 8 * (1 + |T|) ^ 3 := by
    rw [hτ, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have : 1 + 2 * |T| ≤ 2 * (1 + |T|) := by linarith
    calc (1 + 2 * |T|) ^ 3 ≤ (2 * (1 + |T|)) ^ 3 := by gcongr
      _ = 8 * (1 + |T|) ^ 3 := by ring
  have hT0 := abs_nonneg T
  have hP := norm_nonneg (phi χ 0)
  have hone : 1 ≤ (1 + |T|) ^ 3 := one_le_pow₀ (by linarith)
  have hnum : ‖phi χ s‖ + ‖phi χ 0‖ ≤ 8 * (1 + C) * (1 + |T|) ^ 3 * (E + ‖phi χ 0‖) := by
    have h1 : ‖phi χ s‖ ≤ 8 * (1 + C) * (1 + |T|) ^ 3 * E := by
      calc ‖phi χ s‖ ≤ (1 + C) * (1 + |τ|) ^ 3 * E := hphi
        _ ≤ (1 + C) * (8 * (1 + |T|) ^ 3) * E := by gcongr
        _ = 8 * (1 + C) * (1 + |T|) ^ 3 * E := by ring
    have h2 : ‖phi χ 0‖ ≤ 8 * (1 + C) * (1 + |T|) ^ 3 * ‖phi χ 0‖ := by
      have : 1 ≤ 8 * (1 + C) * (1 + |T|) ^ 3 := by nlinarith
      nlinarith
    linarith
  have hEx := Real.exp_pos (-(Real.pi * |T|) / 2)
  rw [Fx, norm_mul]
  calc ‖(x : ℂ) ^ (-s)‖ * ‖H χ s‖
      ≤ x ^ (1 / 4 : ℝ) * (‖Gamma (s + 1)‖ * ((‖phi χ s‖ + ‖phi χ 0‖) / ‖s‖)) :=
        mul_le_mul hxs (norm_H_le_of_ne χ hs0) (norm_nonneg _) (by positivity)
    _ ≤ x ^ (1 / 4 : ℝ) * ((A * (1 + |T|) ^ 2 * Real.exp (-(Real.pi * |T|) / 2)) *
          ((8 * (1 + C) * (1 + |T|) ^ 3 * (E + ‖phi χ 0‖)) / (1 / 2))) := by
        gcongr
    _ = 2 * A * (8 * (1 + C)) * x ^ (1 / 4 : ℝ) * (1 + |T|) ^ 5 *
          Real.exp (-(Real.pi * |T|) / 2) * (E + ‖phi χ 0‖) := by ring

/-- The decay of the horizontal sides along good heights: `O(1/m)` at height `m ± 1/4`, now with
the factor `(1 + |T|)^5`. -/
lemma decay_aux5 {m T g D P0 : ℝ} (hm : 1 ≤ m) (hT1 : m - 1 / 4 ≤ |T|) (hT2 : |T| ≤ m + 1 / 4)
    (hg : g ≤ D + Real.pi / 16 * (2 * m + 8)) (hP : 0 ≤ P0) :
    (1 + |T|) ^ 5 * Real.exp (-(Real.pi * |T|) / 2) * (Real.exp g + P0) ≤
      243 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0) *
        (720 * (4 / 3) ^ 6) / m := by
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
  have h4 : (1 + |T|) ^ 5 ≤ (3 * m) ^ 5 := by
    gcongr
    linarith
  have h5 : m ^ 6 * Real.exp (-(3 * Real.pi * m) / 8) ≤ 720 * (4 / 3) ^ 6 := by
    have hq := Real.pow_div_factorial_le_exp (3 * m / 4) (by positivity) 6
    have h6 : (6 ! : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6] at hq
    have hE3 := Real.exp_pos (3 * m / 4)
    have hexp : Real.exp (-(3 * Real.pi * m) / 8) ≤ Real.exp (-(3 * m / 4)) := by
      apply Real.exp_le_exp.mpr; nlinarith [Real.two_le_pi]
    have hm6 : 0 ≤ m ^ 6 := by positivity
    calc m ^ 6 * Real.exp (-(3 * Real.pi * m) / 8) ≤ m ^ 6 * Real.exp (-(3 * m / 4)) := by gcongr
      _ = (4 / 3) ^ 6 * ((3 * m / 4) ^ 6 / Real.exp (3 * m / 4)) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ (4 / 3) ^ 6 * 720 := by
          gcongr
          rw [div_le_iff₀ hE3]; linarith
      _ = 720 * (4 / 3) ^ 6 := by ring
  have hex : Real.exp (-(Real.pi * m) / 2) * Real.exp (Real.pi * m / 8) =
      Real.exp (-(3 * Real.pi * m) / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [le_div_iff₀ hm0]
  calc (1 + |T|) ^ 5 * Real.exp (-(Real.pi * |T|) / 2) * (Real.exp g + P0) * m
      ≤ (3 * m) ^ 5 * (Real.exp (Real.pi / 8) * Real.exp (-(Real.pi * m) / 2)) *
          ((E + P0) * Real.exp (Real.pi * m / 8)) * m := by gcongr
    _ = 243 * Real.exp (Real.pi / 8) * (E + P0) *
          (m ^ 6 * (Real.exp (-(Real.pi * m) / 2) * Real.exp (Real.pi * m / 8))) := by ring
    _ = 243 * Real.exp (Real.pi / 8) * (E + P0) * (m ^ 6 * Real.exp (-(3 * Real.pi * m) / 8)) := by
        rw [hex]
    _ ≤ 243 * Real.exp (Real.pi / 8) * (E + P0) * (720 * (4 / 3) ^ 6) := by gcongr

/-! ### The bracketed zero sum -/

lemma finite_zeros_box (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (a b : ℝ) :
    {ρ : ℂ | ρ ∈ zeros χ ∧ a < ρ.im ∧ ρ.im < b}.Finite :=
  (finite_zeros_band χ hχ a b).subset fun _ hρ => ⟨hρ.1, hρ.2.1.le, hρ.2.2.le⟩

/-- The (finitely many) nontrivial zeros `ρ` of `L(s, χ)` with `a < Im ρ < b`, each counted once
(its multiplicity is carried by `zeroTerm χ ρ`). -/
def zeroBox (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (a b : ℝ) : Finset ℂ :=
  (finite_zeros_box χ hχ a b).toFinset

lemma mem_zeroBox (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {a b : ℝ} {ρ : ℂ} :
    ρ ∈ zeroBox χ hχ a b ↔ ρ ∈ zeros χ ∧ a < ρ.im ∧ ρ.im < b := by
  simp only [zeroBox, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **The explicit remainder** of the unconditional explicit formula:
`R(x) = (1/2π) ∫ x^{-(3/4+iy)} H(3/4+iy) dy + zeroTerm χ 0 x`. The vertical integral converges
absolutely (`integrable_H_right_line`); the second term is the residue at the pole `s = 1/2` coming
from the trivial zero `w = 0` of `L(w, χ)` (present iff `χ` is even), and it is `0` when
`L(0, χ) ≠ 0` (`zeroTerm_eq_zero_of_ne`). -/
def uncondRem (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I)) + zeroTerm χ 0 x

set_option maxHeartbeats 4000000 in
/-- **The unconditional explicit formula for `f = M̃_χ − C_χ g`, as a bracketed sum over zeros.**
For a primitive `χ ≠ 1` there are heights `τ₁ k → -∞`, `τ₂ k → +∞` (good heights, independent of
`x`) such that for every `x > 1`
`Σ_{ρ ∈ zeros χ, τ₁ k < Im ρ < τ₂ k} zeroTerm χ ρ x → f(x) - R(x)` as `k → ∞`,
with `R = uncondRem χ` (an absolutely convergent integral on `Re s = 3/4` plus the trivial-zero
term). No GRH, no bound on multiplicities, no summability of the zero terms. -/
theorem fM_eq_bracketed_zeroSum (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ τ₁ τ₂ : ℕ → ℝ, Tendsto τ₁ atTop atBot ∧ Tendsto τ₂ atTop atTop ∧
      ∀ x : ℝ, 1 < x → Tendsto (fun k => ∑ ρ ∈ zeroBox χ hχ (τ₁ k) (τ₂ k), zeroTerm χ ρ x) atTop
        (𝓝 (fM χ x - uncondRem χ x)) := by
  classical
  have hpi := Real.pi_pos
  -- the good heights
  choose τb hτbm hτb using fun k : ℕ => exists_good_height χ hχ (2 * ((k : ℝ) + 1))
  choose τt hτtm hτt using fun k : ℕ => exists_good_height χ hχ (-(2 * ((k : ℝ) + 1)))
  have hτb' : ∀ k : ℕ, 2 * ((k : ℝ) + 1) - 1 / 2 ≤ τb k ∧ τb k ≤ 2 * ((k : ℝ) + 1) + 1 / 2 :=
    fun k => hτbm k
  have hτt' : ∀ k : ℕ, -(2 * ((k : ℝ) + 1)) - 1 / 2 ≤ τt k ∧ τt k ≤ -(2 * ((k : ℝ) + 1)) + 1 / 2 :=
    fun k => hτtm k
  refine ⟨τt, τb, ?_, ?_, fun x hx => ?_⟩
  · exact tendsto_atBot_mono (fun k => show τt k ≤ -(k : ℝ) by
      linarith [(hτt' k).2, (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  · exact tendsto_atTop_mono (fun k => show (k : ℝ) ≤ τb k by
      linarith [(hτb' k).1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]) tendsto_natCast_atTop_atTop
  have hx0 : 0 < x := by linarith
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  set T₁ : ℕ → ℝ := fun k => -τb k / 2 with hT₁def
  set T₂ : ℕ → ℝ := fun k => -τt k / 2 with hT₂def
  have hτ1 : ∀ k, τb k = -2 * T₁ k := fun k => by simp only [hT₁def]; ring
  have hτ2 : ∀ k, τt k = -2 * T₂ k := fun k => by simp only [hT₂def]; ring
  have hT₁ : ∀ k : ℕ, -((k : ℝ) + 1) - 1 / 4 ≤ T₁ k ∧ T₁ k ≤ -((k : ℝ) + 1) + 1 / 4 := fun k => by
    have := hτb' k; simp only [hT₁def]; constructor <;> linarith [this.1, this.2]
  have hT₂ : ∀ k : ℕ, ((k : ℝ) + 1) - 1 / 4 ≤ T₂ k ∧ T₂ k ≤ ((k : ℝ) + 1) + 1 / 4 := fun k => by
    have := hτt' k; simp only [hT₂def]; constructor <;> linarith [this.1, this.2]
  have hT12 : ∀ k : ℕ, T₁ k ≤ T₂ k := fun k => by linarith [(hT₁ k).2, (hT₂ k).1]
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  -- the good heights, extended to `σ ∈ [-1/2, 3]`
  obtain ⟨Cg, hCg, hext⟩ := good_height_extend χ hprim hχ
  have hgb : ∀ k : ℕ, ∀ σ ∈ Icc (-1 / 2 : ℝ) 3, LFunction χ ((σ : ℂ) + τb k * I) ≠ 0 := fun k σ hσ =>
    (hext (τb k) _ (by rw [abs_of_pos (by linarith [(hτb' k).1, hk0 k])]; linarith [(hτb' k).1, hk0 k])
      (hτb k) σ hσ).1
  have hgt : ∀ k : ℕ, ∀ σ ∈ Icc (-1 / 2 : ℝ) 3, LFunction χ ((σ : ℂ) + τt k * I) ≠ 0 := fun k σ hσ =>
    (hext (τt k) _ (by rw [abs_of_neg (by linarith [(hτt' k).2, hk0 k])]; linarith [(hτt' k).2, hk0 k])
      (hτt k) σ hσ).1
  -- the poles: nontrivial zeros in the box, and the trivial zero `0` if `L(0, χ) = 0`
  set Z0 : Finset ℂ := ({0} : Finset ℂ).filter (fun ρ => LFunction χ ρ = 0) with hZ0
  set Fk : ℕ → Finset ℂ := fun k => zeroBox χ hχ (τt k) (τb k) ∪ Z0 with hFk
  have hmemF : ∀ k ρ, ρ ∈ Fk k → LFunction χ ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re < 1 ∧
      τt k < ρ.im ∧ ρ.im < τb k := by
    intro k ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · obtain ⟨hz, h1, h2⟩ := (mem_zeroBox χ hχ).mp h
      exact ⟨hz.2.2, hz.1.le, hz.2.1, h1, h2⟩
    · obtain ⟨h0, hL⟩ := Finset.mem_filter.mp h
      rw [Finset.mem_singleton.mp h0] at hL ⊢
      refine ⟨hL, by simp, by simp, ?_, ?_⟩ <;> simp <;>
        linarith [(hτt' k).2, (hτb' k).1, hk0 k]
  have hdisj : ∀ k, Disjoint (zeroBox χ hχ (τt k) (τb k)) Z0 := by
    intro k
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have := ((mem_zeroBox χ hχ).mp h1).1.1
    rw [Finset.mem_singleton.mp (Finset.mem_filter.mp h2).1, zero_re] at this
    exact lt_irrefl _ this
  have hZ0sum : ∑ ρ ∈ Z0, zeroTerm χ ρ x = zeroTerm χ 0 x := by
    by_cases h0 : LFunction χ 0 = 0
    · simp [hZ0, Finset.filter_singleton, h0]
    · simp [hZ0, Finset.filter_singleton, h0, zeroTerm_eq_zero_of_ne χ h0]
  set g : ℂ → ℂ := fun ρ => zeroTerm χ ρ x with hg
  -- the rectangle identity
  set Lk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I) with hLk
  set Rk : ℕ → ℂ := fun k => ∫ y in T₁ k..T₂ k, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I) with hRk
  set Bk : ℕ → ℂ := fun k => ∫ t in (-1 / 4 : ℝ)..(3 / 4), Fx χ x ((t : ℂ) + T₁ k * I) with hBk
  set Tk : ℕ → ℂ := fun k => ∫ t in (-1 / 4 : ℝ)..(3 / 4), Fx χ x ((t : ℂ) + T₂ k * I) with hTk
  have hrect : ∀ k, Lk k = Rk k - I * (Bk k - Tk k) + 2 * Real.pi * ∑ ρ ∈ Fk k, g ρ := by
    intro k
    set S : Finset ℂ := (Fk k).image (fun ρ : ℂ => (1 - ρ) / 2) with hS
    set ord : ℂ → ℕ := fun p => mult χ (1 - 2 * p) with hord
    set b : ℂ → ℕ → ℂ := fun p j => ppCoef χ (1 - 2 * p) x j with hb
    have hSmem : ∀ p ∈ S, p ∈ Ioo (-1 / 4 : ℝ) (3 / 4) ×ℂ Ioo (T₁ k) (T₂ k) := by
      intro p hp
      obtain ⟨ρ, hρF, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨-, h0, h1, h2, h3⟩ := hmemF k ρ hρF
      rw [hτ1, hτ2] at *
      refine mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
    have hdiff : DifferentiableOn ℂ (Fx χ x)
        ([[(-1 / 4 : ℝ), 3 / 4]] ×ℂ [[T₁ k, T₂ k]] \ ↑S) := by
      intro s ⟨hsR, hsS⟩
      rw [uIcc_of_le (by norm_num), uIcc_of_le (hT12 k)] at hsR
      obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := mem_reProdIm.mp hsR
      have hL : LFunction χ (1 - 2 * s) ≠ 0 := by
        intro hz
        have hσ : (1 - 2 * s.re) ∈ Icc (-1 / 2 : ℝ) 3 := ⟨by linarith, by linarith⟩
        have hw : ∀ τ : ℝ, s.im = -τ / 2 → 1 - 2 * s = ((1 - 2 * s.re : ℝ) : ℂ) + τ * I := by
          intro τ hτ
          apply Complex.ext <;> simp [hτ]; ring
        rcases eq_or_lt_of_le hi1 with h1 | h1
        · exact hgb k _ hσ (by rw [← hw (τb k) (by rw [← h1, hT₁def])]; exact hz)
        rcases eq_or_lt_of_le hi2 with h2 | h2
        · exact hgt k _ hσ (by rw [← hw (τt k) (by rw [h2, hT₂def])]; exact hz)
        have him1 : τt k < (1 - 2 * s).im := by
          rw [hτ2]; simp; linarith
        have him2 : (1 - 2 * s).im < τb k := by
          rw [hτ1]; simp; linarith
        have hmemS : ∀ ρ ∈ Fk k, s = (1 - ρ) / 2 → False := fun ρ hρ hsρ =>
          hsS (Finset.mem_image.mpr ⟨ρ, hρ, hsρ.symm⟩)
        by_cases hw0 : 1 - 2 * s = 0
        · refine hmemS 0 (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_singleton_self _, by rw [hw0] at hz; exact hz⟩)) ?_
          linear_combination -hw0 / 2
        rcases le_or_gt (1 - 2 * s).re 0 with hre0 | hre0
        · have := ((LFunction_eq_zero_iff_of_re_nonpos hprim hre0).mp hz).1
          exact gammaFactor_ne_zero_left χ (by simp; linarith) hw0 this
        rcases lt_or_ge (1 - 2 * s).re 1 with hre1 | hre1
        · refine hmemS (1 - 2 * s) (Finset.mem_union_left _ ((mem_zeroBox χ hχ).mpr
            ⟨⟨hre0, hre1, hz⟩, him1, him2⟩)) ?_
          ring
        · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hre1 hz
      have hre : -1 < s.re := by linarith
      exact (((differentiableAt_id.neg.const_cpow (Or.inl hx')).mul
        (differentiableAt_H_of_L_ne χ hχ hL hre))).differentiableWithinAt
    have hordS : ∀ p ∈ S, 1 ≤ ord p := by
      intro p hp
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp
      simp only [hord]
      rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
      exact one_le_mult χ hχ (hmemF k ρ hρ).1
    have hres : ∀ p ∈ S, Tendsto (fun s => (s - p) • (Fx χ x s -
        ∑ j ∈ Finset.range (ord p), (s - p) ^ (-((j : ℤ) + 1)) • b p j)) (𝓝[≠] p) (𝓝 0) := by
      intro p hp
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp
      simp only [hord, hb, smul_eq_mul]
      rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
      exact principalPart_Fx_of_re_lt χ hχ hx0 (hmemF k ρ hρ).2.2.1
    have key := RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_principalPart
      (f := Fx χ x) (z := ⟨-1 / 4, T₁ k⟩) (w := ⟨3 / 4, T₂ k⟩) (S := S) ord b hordS hSmem hdiff hres
    have hsumS : ∑ p ∈ S, b p 0 = -∑ ρ ∈ Fk k, g ρ := by
      rw [hS, Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        simp only [hb, hg]
        rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
        exact ppCoef_zero_of_re_lt χ hχ hx0 (hmemF k ρ hρ).1 (hmemF k ρ hρ).2.2.1
      · intro a _ b _ hab
        linear_combination -2 * hab
    dsimp only at key
    rw [hsumS, smul_eq_mul, smul_eq_mul, smul_eq_mul] at key
    simp only [hLk, hRk, hBk, hTk]
    linear_combination I * key +
      ((∫ y in T₁ k..T₂ k, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I)) -
        (∫ y in T₁ k..T₂ k, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I)) -
          2 * Real.pi * ∑ ρ ∈ Fk k, g ρ) * I_sq
  -- the vertical sides
  have hT₁bot : Tendsto T₁ atTop atBot :=
    tendsto_atBot_mono (fun k => show T₁ k ≤ -(k : ℝ) by linarith [(hT₁ k).2])
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hT₂top : Tendsto T₂ atTop atTop :=
    tendsto_atTop_mono (fun k => show (k : ℝ) ≤ T₂ k by linarith [(hT₂ k).1])
      tendsto_natCast_atTop_atTop
  have hleft : Tendsto Lk atTop (𝓝 (∫ y : ℝ, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral (integrable_Fx_line χ hx0 (integrable_H_left_line χ hχ))
      hT₁bot hT₂top
  have hright : Tendsto Rk atTop (𝓝 (∫ y : ℝ, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_Fx_line χ hx0 (integrable_H_right_line χ hprim hχ)) hT₁bot hT₂top
  -- the horizontal sides
  obtain ⟨W, hW, hWbd⟩ := norm_Fx_horizontal_wide χ hprim hχ
  obtain ⟨D, hD⟩ := goodExp_le χ
  set P0 := ‖phi χ 0‖ with hP0
  set Kd := 243 * Real.exp (Real.pi / 8) * (Real.exp (D + Real.pi / 2) + P0) * (720 * (4 / 3) ^ 6)
    with hKd
  set Cst := W * x ^ (1 / 4 : ℝ) * Kd with hCst
  have hhor : ∀ (T : ℕ → ℝ) (τ : ℕ → ℝ) (τ₀ : ℕ → ℝ),
      (∀ k : ℕ, τ k = -2 * T k) → (∀ k : ℕ, |τ₀ k| = 2 * ((k : ℝ) + 1)) →
      (∀ k : ℕ, ((k : ℝ) + 1) - 1 / 4 ≤ |T k| ∧ |T k| ≤ ((k : ℝ) + 1) + 1 / 4) →
      (∀ k : ℕ, ∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ ((σ : ℂ) + τ k * I) ≠ 0 ∧
        ‖(LFunction χ ((σ : ℂ) + τ k * I))⁻¹‖ ≤ Real.exp (goodExp χ (τ₀ k))) →
      Tendsto (fun k => ∫ t in (-1 / 4 : ℝ)..(3 / 4), Fx χ x ((t : ℂ) + T k * I)) atTop (𝓝 0) := by
    intro T τ τ₀ hτT hτ₀ hTk hgood
    have hlim : Tendsto (fun k : ℕ => Cst / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun k => ?_) hlim
    have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [hk0 k]
    have hTh : 1 / 2 ≤ |T k| := by linarith [(hTk k).1, hk0 k]
    have hptw : ∀ t ∈ Ι (-1 / 4 : ℝ) (3 / 4), ‖Fx χ x ((t : ℂ) + T k * I)‖ ≤
        W * x ^ (1 / 4 : ℝ) * (1 + |T k|) ^ 5 * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0) := by
      intro t ht
      rw [uIoc_of_le (by norm_num)] at ht
      exact hWbd x hx.le (T k) (τ k) _ (hτT k) hTh (hgood k) t ⟨ht.1.le, ht.2⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hptw).trans ?_
    have hdec := decay_aux5 hm (hTk k).1 (hTk k).2
      (g := goodExp χ (τ₀ k)) (D := D) (by have := hD (τ₀ k); rw [hτ₀ k] at this; linarith)
      (norm_nonneg (phi χ 0))
    rw [← hKd] at hdec
    have habs : |(3 / 4 : ℝ) - -1 / 4| = 1 := by norm_num
    rw [habs, mul_one, hCst]
    have hx4 : 0 ≤ W * x ^ (1 / 4 : ℝ) := by positivity
    calc W * x ^ (1 / 4 : ℝ) * (1 + |T k|) ^ 5 * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0)
        = W * x ^ (1 / 4 : ℝ) * ((1 + |T k|) ^ 5 * Real.exp (-(Real.pi * |T k|) / 2) *
          (Real.exp (goodExp χ (τ₀ k)) + P0)) := by ring
      _ ≤ W * x ^ (1 / 4 : ℝ) * (Kd / ((k : ℝ) + 1)) := by gcongr
      _ = W * x ^ (1 / 4 : ℝ) * Kd / ((k : ℝ) + 1) := by ring
  have hB := hhor T₁ τb (fun k => 2 * ((k : ℝ) + 1)) hτ1
    (fun k => abs_of_pos (by positivity))
    (fun k => by
      rw [abs_of_neg (by linarith [(hT₁ k).2])]; constructor <;> linarith [(hT₁ k).1, (hT₁ k).2])
    hτb
  have hT := hhor T₂ τt (fun k => -(2 * ((k : ℝ) + 1))) hτ2
    (fun k => by rw [abs_neg]; exact abs_of_pos (by positivity))
    (fun k => by
      rw [abs_of_pos (by linarith [(hT₂ k).1])]; constructor <;> linarith [(hT₂ k).1, (hT₂ k).2])
    hτt
  -- the bracketed sums
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) with hc
  have hinv : c * (2 * Real.pi) = 1 := by
    rw [hc]; push_cast; field_simp
  have hformula : ∀ k, ∑ ρ ∈ zeroBox χ hχ (τt k) (τb k), zeroTerm χ ρ x =
      c * (Lk k - Rk k + I * (Bk k - Tk k)) - zeroTerm χ 0 x := by
    intro k
    have h := hrect k
    have hsplit : ∑ ρ ∈ Fk k, g ρ = ∑ ρ ∈ zeroBox χ hχ (τt k) (τb k), zeroTerm χ ρ x +
        zeroTerm χ 0 x := by
      rw [hFk, Finset.sum_union (hdisj k), ← hZ0sum]
    rw [hsplit] at h
    linear_combination (-c) * h -
      (∑ ρ ∈ zeroBox χ hχ (τt k) (τb k), zeroTerm χ ρ x + zeroTerm χ 0 x) * hinv
  have hlim : Tendsto (fun k => c * (Lk k - Rk k + I * (Bk k - Tk k)) - zeroTerm χ 0 x) atTop
      (𝓝 (c * ((∫ y : ℝ, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I)) -
        (∫ y : ℝ, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I)) + I * (0 - 0)) - zeroTerm χ 0 x)) :=
    (tendsto_const_nhds.mul ((hleft.sub hright).add (tendsto_const_nhds.mul (hB.sub hT)))).sub
      tendsto_const_nhds
  have hfM := fM_eq_mellinInv_left χ hχ hx0
  have hint : (∫ y : ℝ, (x : ℂ) ^ (-(((-1 / 4 : ℝ) : ℂ) + y * I)) •
      H χ (((-1 / 4 : ℝ) : ℂ) + y * I)) = ∫ y : ℝ, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I) := by
    simp only [Fx, smul_eq_mul]
  rw [hint, Complex.real_smul] at hfM
  have htarget : fM χ x - uncondRem χ x = c * ((∫ y : ℝ, Fx χ x (((-1 / 4 : ℝ) : ℂ) + y * I)) -
        (∫ y : ℝ, Fx χ x (((3 / 4 : ℝ) : ℂ) + y * I)) + I * (0 - 0)) - zeroTerm χ 0 x := by
    rw [hfM, uncondRem, ← hc]
    ring
  rw [htarget]
  exact hlim.congr fun k => (hformula k).symm

end RiemannLab
