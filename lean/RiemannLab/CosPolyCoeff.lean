import Mathlib

/-!
# Coefficient bounds for nonnegative cosine polynomials (classical)

CLASSICAL (an elementary Fourier-coefficient inequality for nonnegative trigonometric
polynomials, the easy half of the Fejér–Egerváry–Szász circle of results; a formalisation of a
known result, Step 5 batch, 1 Jan 2027).

For `P(θ) = ∑_{k=0}^{n} a_k cos(kθ)` (`cosPoly a n`):

* `cosPoly_integral_cos_int`: `∫₀^{2π} cos(m x) dx = 2π` if `m = 0` and `0` otherwise (`m ∈ ℤ`).
* `cosPoly_integral_cos_mul_cos`: `∫₀^{2π} cos(kx) cos(jx) dx = π [k = j]` for `j ≥ 1`.
* `cosPoly_integral`, `cosPoly_integral_mul_cos`: `∫₀^{2π} P = 2π a₀` and
  `∫₀^{2π} P(x) cos(jx) dx = π a_j` for `1 ≤ j ≤ n`.
* `cosPoly_coeff_zero_nonneg`, `cosPoly_abs_coeff_le`: if `P(θ) ≥ 0` for all real `θ`, then
  `a₀ ≥ 0` and `|a_j| ≤ 2 a₀` for every `1 ≤ j ≤ n` (integrate `P(θ)(1 ± cos jθ) ≥ 0`).
* `cosPoly_width_num_le`: consequently, in the setting `0 ≤ a₀ ≤ a₁` of the de la Vallée
  Poussin width lemma `posWidth_width` (`PositivityWidth.lean`, `A = a₀`, `B = a₁`), the width
  numerator obeys `(√a₁ − √a₀)² ≤ (√2 − 1)² a₀`: no nonnegative cosine polynomial, of any degree,
  can push the width constant beyond `(√2 − 1)² a₀ / C = (3 − 2√2) a₀ / C`.

The sharp bound `a₁ ≤ 2 a₀ cos(π/(n+2))` (Fejér–Egerváry–Szász) is NOT formalised here.
Real analysis only; nothing about zeros of `ζ` or `L(s, χ)` (not RH/GRH, not `PickHypF`).
-/

namespace RiemannLab

open Real

/-- The cosine polynomial `P(θ) = ∑_{k=0}^{n} a_k cos(kθ)`. -/
noncomputable def cosPoly (a : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * cos (k * θ)

lemma cosPoly_continuous (a : ℕ → ℝ) (n : ℕ) : Continuous (cosPoly a n) := by
  unfold cosPoly
  fun_prop

/-- `∫₀^{2π} cos(m x) dx = 2π [m = 0]` for `m ∈ ℤ`. -/
lemma cosPoly_integral_cos_int (m : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, cos (m * x) = if m = 0 then 2 * π else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hm', integral_cos]
    have h : (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π := by push_cast; ring
    rw [h, sin_int_mul_pi]
    simp

/-- Orthogonality: `∫₀^{2π} cos(kx) cos(jx) dx = π [k = j]` for `j ≥ 1`. -/
lemma cosPoly_integral_cos_mul_cos (k j : ℕ) (hj : 1 ≤ j) :
    ∫ x in (0 : ℝ)..2 * π, cos (k * x) * cos (j * x) = if k = j then π else 0 := by
  have e : ∀ x : ℝ, cos (k * x) * cos (j * x) =
      (cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * x) + cos ((((k : ℤ) + (j : ℤ) : ℤ) : ℝ) * x)) / 2 := by
    intro x
    have := two_mul_cos_mul_cos (k * x) (j * x)
    push_cast
    rw [show ((k : ℝ) - j) * x = k * x - j * x by ring,
      show ((k : ℝ) + j) * x = k * x + j * x by ring]
    linarith
  simp_rw [e]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    cosPoly_integral_cos_int, cosPoly_integral_cos_int]
  have h2 : ((k : ℤ) + j) ≠ 0 := by omega
  rw [ite_eq_right h2]
  by_cases hkj : k = j
  · subst hkj
    simp
  · have h3 : ((k : ℤ) - j) ≠ 0 := by omega
    rw [ite_eq_right h3, ite_eq_right hkj]
    simp

/-- `∫₀^{2π} P = 2π a₀`. -/
theorem cosPoly_integral (a : ℕ → ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, cosPoly a n x = 2 * π * a 0 := by
  unfold cosPoly
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
  have h : ∀ k : ℕ, ∫ x in (0 : ℝ)..2 * π, a k * cos (k * x) =
      if k = 0 then 2 * π * a 0 else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    have := cosPoly_integral_cos_int (k : ℤ)
    push_cast at this
    rw [this]
    by_cases hk : k = 0
    · subst hk
      simp
      ring
    · simp [hk]
  simp_rw [h]
  simp

/-- `∫₀^{2π} P(x) cos(jx) dx = π a_j` for `1 ≤ j ≤ n`. -/
theorem cosPoly_integral_mul_cos (a : ℕ → ℝ) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∫ x in (0 : ℝ)..2 * π, cosPoly a n x * cos (j * x) = π * a j := by
  unfold cosPoly
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, cosPoly_integral_cos_mul_cos _ _ hj, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j (fun k => a k * π),
    ite_eq_left (Finset.mem_range.mpr (by omega))]
  ring

/-- If `P ≥ 0` on `ℝ` then `a₀ ≥ 0`. -/
theorem cosPoly_coeff_zero_nonneg (a : ℕ → ℝ) (n : ℕ) (hP : ∀ θ, 0 ≤ cosPoly a n θ) :
    0 ≤ a 0 := by
  have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := cosPoly a n) (a := 0) (b := 2 * π) (by positivity) (fun x _ => hP x)
  rw [cosPoly_integral] at h
  nlinarith [pi_pos]

/-- **Coefficient bound for nonnegative cosine polynomials.** If
`P(θ) = ∑_{k=0}^{n} a_k cos(kθ) ≥ 0` for all real `θ`, then `|a_j| ≤ 2 a₀` for `1 ≤ j ≤ n`. -/
theorem cosPoly_abs_coeff_le (a : ℕ → ℝ) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) : |a j| ≤ 2 * a 0 := by
  have hc := cosPoly_continuous a n
  have hi1 : IntervalIntegrable (cosPoly a n) MeasureTheory.volume 0 (2 * π) :=
    hc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => cosPoly a n x * cos (j * x)) MeasureTheory.volume 0
      (2 * π) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hplus : 0 ≤ ∫ x in (0 : ℝ)..2 * π, cosPoly a n x * (1 + cos (j * x)) :=
    intervalIntegral.integral_nonneg (by positivity)
      (fun x _ => mul_nonneg (hP x) (by linarith [neg_one_le_cos (j * x)]))
  have hminus : 0 ≤ ∫ x in (0 : ℝ)..2 * π, cosPoly a n x * (1 - cos (j * x)) :=
    intervalIntegral.integral_nonneg (by positivity)
      (fun x _ => mul_nonneg (hP x) (by linarith [cos_le_one (j * x)]))
  simp_rw [mul_add, mul_sub, mul_one] at hplus hminus
  rw [intervalIntegral.integral_add hi1 hi2, cosPoly_integral,
    cosPoly_integral_mul_cos a n j hj hjn] at hplus
  rw [intervalIntegral.integral_sub hi1 hi2, cosPoly_integral,
    cosPoly_integral_mul_cos a n j hj hjn] at hminus
  rw [abs_le]
  constructor <;> nlinarith [pi_pos]

/-- **Width numerator bound.** If `P ≥ 0` on `ℝ`, `n ≥ 1` and `a₀ ≤ a₁`, then
`(√a₁ − √a₀)² ≤ (√2 − 1)² a₀` (the numerator of the width constant of `posWidth_width` with
`A = a₀`, `B = a₁`). -/
theorem cosPoly_width_num_le (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hP : ∀ θ, 0 ≤ cosPoly a n θ)
    (h01 : a 0 ≤ a 1) : (√(a 1) - √(a 0)) ^ 2 ≤ (√2 - 1) ^ 2 * a 0 := by
  have h0 := cosPoly_coeff_zero_nonneg a n hP
  have h1 : a 1 ≤ 2 * a 0 := le_trans (le_abs_self _) (cosPoly_abs_coeff_le a n 1 le_rfl hn hP)
  have hs1 : √(a 1) ≤ √2 * √(a 0) := by
    rw [← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt h1
  have hs0 : √(a 0) ≤ √(a 1) := sqrt_le_sqrt h01
  have hsq : (√2 - 1) ^ 2 * a 0 = ((√2 - 1) * √(a 0)) ^ 2 := by
    rw [mul_pow, sq_sqrt h0]
  rw [hsq]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end RiemannLab
