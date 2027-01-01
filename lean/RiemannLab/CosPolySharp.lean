import Mathlib
import RiemannLab.CosPolyCoeff

/-!
# Sharp first-coefficient bound for nonnegative cosine polynomials of degree ≤ 4 (classical)

CLASSICAL batch; unconditional; not progress on PickHypF or GRH. (A formalisation of the
small-degree cases of the Fejér–Egerváry–Szász inequality, Step 5 batch, 1 Jan 2027; real
trigonometry only, nothing about zeros of `ζ` or `L(s, χ)`.)

For `P(θ) = ∑_{k=0}^{n} a_k cos(kθ)` (`cosPoly a n`, `CosPolyCoeff.lean`) with `P ≥ 0` on `ℝ`,
`CosPolyCoeff.lean` proves `|a_j| ≤ 2 a₀`. Here we prove the sharp Fejér–Egerváry–Szász bound
`|a₁| ≤ 2 cos(π/(n+2)) a₀` for `1 ≤ n ≤ 4`:

* `cosPolySharp_deg1`: `|a₁| ≤ a₀` (evaluate at `θ = 0, π`).
* `cosPolySharp_deg2`: `|a₁| ≤ √2 a₀` (nodes `π/4`, `3π/4`, where `cos 2θ = 0`).
* `cosPolySharp_deg3`: `|a₁| ≤ φ a₀ = (1 + √5)/2 a₀ = 2 cos(π/5) a₀`: the positive quadrature
  combinations `P(3π/5) + (φ/2) P(π) = (√5/2)(φ a₀ - a₁)` and
  `P(2π/5) + (φ/2) P(0) = (√5/2)(φ a₀ + a₁)` (the `a₂`, `a₃` terms cancel).
* `cosPolySharp_deg4`: `|a₁| ≤ √3 a₀`: `P(π/2) + 2 P(5π/6) = 3 a₀ - √3 a₁` and
  `P(π/2) + 2 P(π/6) = 3 a₀ + √3 a₁`.
* `cosPolySharp_abs_coeff_one_le`: the unified form `|a₁| ≤ 2 cos(π/(n+2)) a₀`, `1 ≤ n ≤ 4`;
  `cosPolySharp_abs_coeff_one_le_sqrt3`: `|a₁| ≤ √3 a₀` in every degree `1 ≤ n ≤ 4`.
* Sharpness (`cosPolySharp_sharp`): the extremal polynomials, in `c = cos θ`,
  `1 + cos θ`, `1 + √2 cos θ + ½ cos 2θ = (c + √2/2)²`,
  `(5+√5) + (5+3√5) cos θ + (2+2√5) cos 2θ + 2 cos 3θ = (c+1)(4c - 1 + √5)²/2`,
  `6 + 6√3 cos θ + 7 cos 2θ + 2√3 cos 3θ + cos 4θ = 2c²(2c + √3)²`,
  are `≥ 0` with `a₁ = 2 cos(π/(n+2)) a₀ > 0`.
* Width consequence (`cosPolySharp_width_num_le`, `cosPolySharp_width_const_le`): in the
  setting `0 ≤ a₀ ≤ a₁` of the de la Vallée Poussin width lemma `posWidth_width`
  (`PositivityWidth.lean`, `A = a₀`, `B = a₁`), in degree `1 ≤ n ≤ 4` the width numerator obeys
  `(√a₁ - √a₀)² ≤ (√(2 cos(π/(n+2))) - 1)² a₀`, sharpening the all-degree bound
  `(√2 - 1)² a₀` of `cosPoly_width_num_le`; in degree `1 ≤ n ≤ 4` it is at most `(√√3 - 1)² a₀`.
-/

namespace RiemannLab

open Real

lemma cosPolySharp_cos_four_mul (θ : ℝ) : cos (4 * θ) = 8 * cos θ ^ 4 - 8 * cos θ ^ 2 + 1 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, cos_two_mul, cos_two_mul]
  ring

lemma cosPolySharp_expand1 (a : ℕ → ℝ) (θ : ℝ) : cosPoly a 1 θ = a 0 + a 1 * cos θ := by
  simp [cosPoly, Finset.sum_range_succ]

lemma cosPolySharp_expand2 (a : ℕ → ℝ) (θ : ℝ) :
    cosPoly a 2 θ = a 0 + a 1 * cos θ + a 2 * (2 * cos θ ^ 2 - 1) := by
  simp [cosPoly, Finset.sum_range_succ, cos_two_mul]

lemma cosPolySharp_expand3 (a : ℕ → ℝ) (θ : ℝ) :
    cosPoly a 3 θ = a 0 + a 1 * cos θ + a 2 * (2 * cos θ ^ 2 - 1)
      + a 3 * (4 * cos θ ^ 3 - 3 * cos θ) := by
  simp [cosPoly, Finset.sum_range_succ, cos_two_mul, cos_three_mul]

lemma cosPolySharp_expand4 (a : ℕ → ℝ) (θ : ℝ) :
    cosPoly a 4 θ = a 0 + a 1 * cos θ + a 2 * (2 * cos θ ^ 2 - 1)
      + a 3 * (4 * cos θ ^ 3 - 3 * cos θ) + a 4 * (8 * cos θ ^ 4 - 8 * cos θ ^ 2 + 1) := by
  simp [cosPoly, Finset.sum_range_succ, cos_two_mul, cos_three_mul, cosPolySharp_cos_four_mul]

lemma cosPolySharp_cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

lemma cosPolySharp_cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have hs : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * hs

lemma cosPolySharp_cos_three_pi_div_five : cos (3 * π / 5) = (1 - √5) / 4 := by
  rw [show 3 * π / 5 = π - 2 * π / 5 by ring, cos_pi_sub, cosPolySharp_cos_two_pi_div_five]
  ring

lemma cosPolySharp_cos_five_pi_div_six : cos (5 * π / 6) = -(√3 / 2) := by
  rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]

/-- **Degree 1.** If `a₀ + a₁ cos θ ≥ 0` for all `θ` then `|a₁| ≤ a₀`. -/
theorem cosPolySharp_deg1 (a : ℕ → ℝ) (hP : ∀ θ, 0 ≤ cosPoly a 1 θ) : |a 1| ≤ a 0 := by
  have h0 := hP 0
  have hπ := hP π
  rw [cosPolySharp_expand1, cos_zero] at h0
  rw [cosPolySharp_expand1, cos_pi] at hπ
  rw [abs_le]
  constructor <;> linarith

/-- **Degree 2.** If `P = a₀ + a₁ cos θ + a₂ cos 2θ ≥ 0` then `|a₁| ≤ √2 a₀`. -/
theorem cosPolySharp_deg2 (a : ℕ → ℝ) (hP : ∀ θ, 0 ≤ cosPoly a 2 θ) : |a 1| ≤ √2 * a 0 := by
  have ht : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have ht0 : 0 ≤ √2 := sqrt_nonneg 2
  have hu := hP (3 * π / 4)
  have hl := hP (π / 4)
  rw [cosPolySharp_expand2, cosPolySharp_cos_three_pi_div_four] at hu
  rw [cosPolySharp_expand2, cos_pi_div_four] at hl
  have eu : √2 * a 0 - a 1 = √2 * (a 0 + a 1 * -(√2 / 2) + a 2 * (2 * (-(√2 / 2)) ^ 2 - 1)) := by
    linear_combination (-(-a 1 + a 2 * √2) / 2) * ht
  have el : √2 * a 0 + a 1 = √2 * (a 0 + a 1 * (√2 / 2) + a 2 * (2 * (√2 / 2) ^ 2 - 1)) := by
    linear_combination (-(a 1 + a 2 * √2) / 2) * ht
  have pu := mul_nonneg ht0 hu
  have pl := mul_nonneg ht0 hl
  rw [abs_le]
  constructor <;> linarith

/-- **Degree 3.** If `P = ∑_{k ≤ 3} a_k cos kθ ≥ 0` then `|a₁| ≤ (1 + √5)/2 · a₀` (golden ratio
`= 2 cos(π/5)`). -/
theorem cosPolySharp_deg3 (a : ℕ → ℝ) (hP : ∀ θ, 0 ≤ cosPoly a 3 θ) :
    |a 1| ≤ (1 + √5) / 2 * a 0 := by
  have hs : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := sqrt_nonneg 5
  have h1 := hP (3 * π / 5)
  have h2 := hP π
  have h3 := hP (2 * π / 5)
  have h4 := hP 0
  rw [cosPolySharp_expand3, cosPolySharp_cos_three_pi_div_five] at h1
  rw [cosPolySharp_expand3, cos_pi] at h2
  rw [cosPolySharp_expand3, cosPolySharp_cos_two_pi_div_five] at h3
  rw [cosPolySharp_expand3, cos_zero] at h4
  set s := √5
  set c1 : ℝ := (1 - s) / 4
  set c2 : ℝ := (s - 1) / 4
  have eu : (1 + s) / 2 * a 0 - a 1 =
      2 * s / 5 * (a 0 + a 1 * c1 + a 2 * (2 * c1 ^ 2 - 1) + a 3 * (4 * c1 ^ 3 - 3 * c1))
      + 2 * s * (1 + s) / 20 * (a 0 + a 1 * (-1) + a 2 * (2 * (-1) ^ 2 - 1)
        + a 3 * (4 * (-1) ^ 3 - 3 * (-1))) := by
    simp only [c1]
    linear_combination ((-4 * a 0 + 8 * a 1 - 2 * a 2 * s + a 3 * s ^ 2 - 3 * a 3 * s) / 40) * hs
  have el : (1 + s) / 2 * a 0 + a 1 =
      2 * s / 5 * (a 0 + a 1 * c2 + a 2 * (2 * c2 ^ 2 - 1) + a 3 * (4 * c2 ^ 3 - 3 * c2))
      + 2 * s * (1 + s) / 20 * (a 0 + a 1 * 1 + a 2 * (2 * 1 ^ 2 - 1)
        + a 3 * (4 * 1 ^ 3 - 3 * 1)) := by
    simp only [c2]
    linear_combination (-(4 * a 0 + 8 * a 1 + 2 * a 2 * s + a 3 * s ^ 2 - 3 * a 3 * s) / 40) * hs
  have w1 : 0 ≤ 2 * s / 5 := by positivity
  have w2 : 0 ≤ 2 * s * (1 + s) / 20 := by positivity
  have p1 := mul_nonneg w1 h1
  have p2 := mul_nonneg w2 h2
  have p3 := mul_nonneg w1 h3
  have p4 := mul_nonneg w2 h4
  rw [abs_le]
  constructor <;> linarith

/-- **Degree 4.** If `P = ∑_{k ≤ 4} a_k cos kθ ≥ 0` then `|a₁| ≤ √3 a₀`. -/
theorem cosPolySharp_deg4 (a : ℕ → ℝ) (hP : ∀ θ, 0 ≤ cosPoly a 4 θ) : |a 1| ≤ √3 * a 0 := by
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := sqrt_nonneg 3
  have h1 := hP (π / 2)
  have h2 := hP (5 * π / 6)
  have h3 := hP (π / 6)
  rw [cosPolySharp_expand4, cos_pi_div_two] at h1
  rw [cosPolySharp_expand4, cosPolySharp_cos_five_pi_div_six] at h2
  rw [cosPolySharp_expand4, cos_pi_div_six] at h3
  set s := √3
  have eu : s * a 0 - a 1 =
      s / 3 * (a 0 + a 1 * 0 + a 2 * (2 * 0 ^ 2 - 1) + a 3 * (4 * 0 ^ 3 - 3 * 0)
        + a 4 * (8 * 0 ^ 4 - 8 * 0 ^ 2 + 1))
      + 2 * s / 3 * (a 0 + a 1 * -(s / 2) + a 2 * (2 * (-(s / 2)) ^ 2 - 1)
        + a 3 * (4 * (-(s / 2)) ^ 3 - 3 * -(s / 2))
        + a 4 * (8 * (-(s / 2)) ^ 4 - 8 * (-(s / 2)) ^ 2 + 1)) := by
    linear_combination (-(-a 1 + a 2 * s - a 3 * s ^ 2 + a 4 * s ^ 3 - a 4 * s) / 3) * hs
  have el : s * a 0 + a 1 =
      s / 3 * (a 0 + a 1 * 0 + a 2 * (2 * 0 ^ 2 - 1) + a 3 * (4 * 0 ^ 3 - 3 * 0)
        + a 4 * (8 * 0 ^ 4 - 8 * 0 ^ 2 + 1))
      + 2 * s / 3 * (a 0 + a 1 * (s / 2) + a 2 * (2 * (s / 2) ^ 2 - 1)
        + a 3 * (4 * (s / 2) ^ 3 - 3 * (s / 2))
        + a 4 * (8 * (s / 2) ^ 4 - 8 * (s / 2) ^ 2 + 1)) := by
    linear_combination (-(a 1 + a 2 * s + a 3 * s ^ 2 + a 4 * s ^ 3 - a 4 * s) / 3) * hs
  have w1 : 0 ≤ s / 3 := by positivity
  have w2 : 0 ≤ 2 * s / 3 := by positivity
  have p1 := mul_nonneg w1 h1
  have p2 := mul_nonneg w2 h2
  have p3 := mul_nonneg w2 h3
  rw [abs_le]
  constructor <;> linarith

/-- The constants `2 cos(π/(n+2))` for `n = 1, 2, 3, 4`. -/
lemma cosPolySharp_const (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    2 * cos (π / ((n : ℝ) + 2)) =
      if n = 1 then 1 else if n = 2 then √2 else if n = 3 then (1 + √5) / 2 else √3 := by
  interval_cases n
  · norm_num [cos_pi_div_three]
  · norm_num [cos_pi_div_four]
    ring
  · norm_num [cos_pi_div_five]
    ring
  · norm_num [cos_pi_div_six]
    ring

/-- **Sharp Fejér–Egerváry–Szász bound in degree `1 ≤ n ≤ 4`.** If
`P(θ) = ∑_{k ≤ n} a_k cos kθ ≥ 0` for all real `θ`, then `|a₁| ≤ 2 cos(π/(n+2)) a₀`. -/
theorem cosPolySharp_abs_coeff_one_le (a : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) : |a 1| ≤ 2 * cos (π / ((n : ℝ) + 2)) * a 0 := by
  rw [cosPolySharp_const n hn1 hn4]
  interval_cases n
  · simpa using cosPolySharp_deg1 a hP
  · simpa using cosPolySharp_deg2 a hP
  · simpa using cosPolySharp_deg3 a hP
  · simpa using cosPolySharp_deg4 a hP

/-- In every degree `1 ≤ n ≤ 4`: `|a₁| ≤ √3 a₀`. -/
theorem cosPolySharp_abs_coeff_one_le_sqrt3 (a : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) : |a 1| ≤ √3 * a 0 := by
  have h0 := cosPoly_coeff_zero_nonneg a n hP
  have h3 : (1 : ℝ) ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
  have h23 : √2 ≤ √3 := sqrt_le_sqrt (by norm_num)
  have h53 : (1 + √5) / 2 ≤ √3 := by
    have hs5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    nlinarith [sqrt_nonneg 5, sqrt_nonneg 3]
  interval_cases n
  · have := cosPolySharp_deg1 a hP; nlinarith
  · have := cosPolySharp_deg2 a hP; nlinarith
  · have := cosPolySharp_deg3 a hP; nlinarith
  · exact cosPolySharp_deg4 a hP

/-! ### Sharpness: the extremal polynomials -/

/-- Extremal coefficients in degree 1: `1 + cos θ`. -/
noncomputable def cosPolySharp_wit1 : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | _ => 0

/-- Extremal coefficients in degree 2: `1 + √2 cos θ + ½ cos 2θ`. -/
noncomputable def cosPolySharp_wit2 : ℕ → ℝ
  | 0 => 1
  | 1 => √2
  | 2 => 1 / 2
  | _ => 0

/-- Extremal coefficients in degree 3: `(5+√5) + (5+3√5) cos θ + (2+2√5) cos 2θ + 2 cos 3θ`. -/
noncomputable def cosPolySharp_wit3 : ℕ → ℝ
  | 0 => 5 + √5
  | 1 => 5 + 3 * √5
  | 2 => 2 + 2 * √5
  | 3 => 2
  | _ => 0

/-- Extremal coefficients in degree 4: `6 + 6√3 cos θ + 7 cos 2θ + 2√3 cos 3θ + cos 4θ`. -/
noncomputable def cosPolySharp_wit4 : ℕ → ℝ
  | 0 => 6
  | 1 => 6 * √3
  | 2 => 7
  | 3 => 2 * √3
  | 4 => 1
  | _ => 0

theorem cosPolySharp_wit1_eq (θ : ℝ) : cosPoly cosPolySharp_wit1 1 θ = 1 + cos θ := by
  rw [cosPolySharp_expand1]
  simp [cosPolySharp_wit1]

theorem cosPolySharp_wit2_eq (θ : ℝ) :
    cosPoly cosPolySharp_wit2 2 θ = (cos θ + √2 / 2) ^ 2 := by
  have ht : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [cosPolySharp_expand2]
  simp only [cosPolySharp_wit2]
  linear_combination (-1 / 4 : ℝ) * ht

theorem cosPolySharp_wit3_eq (θ : ℝ) :
    cosPoly cosPolySharp_wit3 3 θ = (cos θ + 1) * (4 * cos θ - 1 + √5) ^ 2 / 2 := by
  have hs : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [cosPolySharp_expand3]
  simp only [cosPolySharp_wit3]
  linear_combination (-(cos θ + 1) / 2) * hs

theorem cosPolySharp_wit4_eq (θ : ℝ) :
    cosPoly cosPolySharp_wit4 4 θ = 2 * cos θ ^ 2 * (2 * cos θ + √3) ^ 2 := by
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [cosPolySharp_expand4]
  simp only [cosPolySharp_wit4]
  linear_combination (-2 * cos θ ^ 2) * hs

theorem cosPolySharp_wit1_nonneg (θ : ℝ) : 0 ≤ cosPoly cosPolySharp_wit1 1 θ := by
  rw [cosPolySharp_wit1_eq]; linarith [neg_one_le_cos θ]

theorem cosPolySharp_wit2_nonneg (θ : ℝ) : 0 ≤ cosPoly cosPolySharp_wit2 2 θ := by
  rw [cosPolySharp_wit2_eq]; positivity

theorem cosPolySharp_wit3_nonneg (θ : ℝ) : 0 ≤ cosPoly cosPolySharp_wit3 3 θ := by
  rw [cosPolySharp_wit3_eq]
  have : 0 ≤ cos θ + 1 := by linarith [neg_one_le_cos θ]
  positivity

theorem cosPolySharp_wit4_nonneg (θ : ℝ) : 0 ≤ cosPoly cosPolySharp_wit4 4 θ := by
  rw [cosPolySharp_wit4_eq]; positivity

/-- **Sharpness.** For `1 ≤ n ≤ 4` there is a nonnegative cosine polynomial of degree `n` with
`a₀ > 0` and `a₁ = 2 cos(π/(n+2)) a₀`, so the constant of `cosPolySharp_abs_coeff_one_le` is
optimal. -/
theorem cosPolySharp_sharp (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ∃ a : ℕ → ℝ, (∀ θ, 0 ≤ cosPoly a n θ) ∧ 0 < a 0 ∧
      a 1 = 2 * cos (π / ((n : ℝ) + 2)) * a 0 := by
  rw [cosPolySharp_const n hn1 hn4]
  interval_cases n
  · exact ⟨cosPolySharp_wit1, cosPolySharp_wit1_nonneg, by simp [cosPolySharp_wit1],
      by simp [cosPolySharp_wit1]⟩
  · exact ⟨cosPolySharp_wit2, cosPolySharp_wit2_nonneg, by simp [cosPolySharp_wit2],
      by simp [cosPolySharp_wit2]⟩
  · refine ⟨cosPolySharp_wit3, cosPolySharp_wit3_nonneg, by simp [cosPolySharp_wit3]; positivity,
      ?_⟩
    have hs : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    simp only [cosPolySharp_wit3]
    norm_num
    linear_combination (-1 / 2 : ℝ) * hs
  · exact ⟨cosPolySharp_wit4, cosPolySharp_wit4_nonneg, by simp [cosPolySharp_wit4],
      by simp [cosPolySharp_wit4]; ring⟩

/-! ### Consequence for the de la Vallée Poussin width -/

/-- Width numerator from a ratio bound: if `0 ≤ A ≤ B ≤ ρ A` with `ρ ≥ 0`, then
`(√B - √A)² ≤ (√ρ - 1)² A`. -/
theorem cosPolySharp_width_of_ratio {A B ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hAB : A ≤ B)
    (hBρ : B ≤ ρ * A) : (√B - √A) ^ 2 ≤ (√ρ - 1) ^ 2 * A := by
  have hs1 : √B ≤ √ρ * √A := by
    rw [← sqrt_mul hρ]
    exact sqrt_le_sqrt hBρ
  have hs0 : √A ≤ √B := sqrt_le_sqrt hAB
  have hsq : (√ρ - 1) ^ 2 * A = ((√ρ - 1) * √A) ^ 2 := by
    rw [mul_pow, sq_sqrt hA]
  rw [hsq]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **Sharp width numerator in degree `1 ≤ n ≤ 4`.** If `P ≥ 0` and `a₀ ≤ a₁`, then
`(√a₁ - √a₀)² ≤ (√(2 cos(π/(n+2))) - 1)² a₀` (with `A = a₀`, `B = a₁` in `posWidth_width`). -/
theorem cosPolySharp_width_num_le (a : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) (h01 : a 0 ≤ a 1) :
    (√(a 1) - √(a 0)) ^ 2 ≤ (√(2 * cos (π / ((n : ℝ) + 2))) - 1) ^ 2 * a 0 := by
  have h0 := cosPoly_coeff_zero_nonneg a n hP
  have h1 := le_trans (le_abs_self _) (cosPolySharp_abs_coeff_one_le a n hn1 hn4 hP)
  have hρ : 0 ≤ 2 * cos (π / ((n : ℝ) + 2)) := by
    rw [cosPolySharp_const n hn1 hn4]
    split_ifs <;> positivity
  exact cosPolySharp_width_of_ratio h0 hρ h01 h1

/-- In every degree `1 ≤ n ≤ 4`: `(√a₁ - √a₀)² ≤ (√√3 - 1)² a₀`. -/
theorem cosPolySharp_width_num_le_sqrt3 (a : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) (h01 : a 0 ≤ a 1) :
    (√(a 1) - √(a 0)) ^ 2 ≤ (√(√3) - 1) ^ 2 * a 0 :=
  cosPolySharp_width_of_ratio (cosPoly_coeff_zero_nonneg a n hP) (sqrt_nonneg 3) h01
    (le_trans (le_abs_self _) (cosPolySharp_abs_coeff_one_le_sqrt3 a n hn1 hn4 hP))

/-- The width constant `(√a₁ - √a₀)² / C` of `posWidth_width` (`A = a₀`, `B = a₁`) is at most
`(√(2 cos(π/(n+2))) - 1)² a₀ / C` in degree `1 ≤ n ≤ 4`. -/
theorem cosPolySharp_width_const_le (a : ℕ → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) (h01 : a 0 ≤ a 1) {C : ℝ} (hC : 0 < C) :
    (√(a 1) - √(a 0)) ^ 2 / C ≤ (√(2 * cos (π / ((n : ℝ) + 2))) - 1) ^ 2 * a 0 / C :=
  div_le_div_of_nonneg_right (cosPolySharp_width_num_le a n hn1 hn4 hP h01) hC.le

end RiemannLab
