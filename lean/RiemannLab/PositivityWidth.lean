import Mathlib

/-!
# Positivity polynomials and the de la Vallée Poussin width constant (classical)

Honest label: this file is CLASSICAL and elementary (real analysis and trigonometry only). It does
not advance RH or GRH; it isolates the real-variable step behind de la Vallée Poussin's
zero-free-region method.

* `posWidth_width`: if `B / (δ + η) ≤ A / δ + C` for every `δ > 0` (with `0 < A < B`, `C > 0`,
  `η > 0`), then `(√B - √A)^2 / C ≤ η`.
* `posWidth_max_le`, `posWidth_max_eq`: `max_{t > 0} (B / (t + 1) - A / t) = (√B - √A)^2`,
  attained at `t = √A / (√B - √A)`.
* `posWidth_341_eq`, `posWidth_341_nonneg`: `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)^2 ≥ 0`.
  (The complex/term-level 3-4-1 inequality used for `L'/L` is `RiemannLab.logDeriv_341` in
  `RiemannLab/ZFRDirichlet.lean`; the real trigonometric form was not in the repo.)
* `posWidth_P2_expand`, `posWidth_P2_nonneg`: `P₂(θ) = (1 + cos θ)(1/2 + cos θ)^2
  = 5/4 + 2 cos θ + cos 2θ + 1/4 cos 3θ ≥ 0`; coefficients `a₀ = 5/4 < a₁ = 2`, `a₂ = 1`,
  `a₃ = 1/4`, all nonnegative. (As a polynomial in `cos θ` it has degree 3.)
* `posWidth_kappa_341`, `posWidth_kappa_P2`: the specialisations `A = a₀`, `B = a₁`, giving the
  explicit width constants `κ = (2 - √3)^2 / C` and `κ = (√2 - √5 / 2)^2 / C`.
-/

namespace RiemannLab

open Real

/-- Upper bound: for every `t > 0`, `B / (t + 1) - A / t ≤ (√B - √A)^2` (needs only `A, B ≥ 0`). -/
theorem posWidth_max_le {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) :
    B / (t + 1) - A / t ≤ (√B - √A) ^ 2 := by
  set a := √A with ha_def
  set b := √B with hb_def
  have hA' : A = a ^ 2 := by rw [ha_def, sq_sqrt hA]
  have hB' : B = b ^ 2 := by rw [hb_def, sq_sqrt hB]
  have ht1 : 0 < t + 1 := by linarith
  rw [div_sub_div _ _ ht1.ne' ht.ne', div_le_iff₀ (mul_pos ht1 ht), hA', hB']
  nlinarith [sq_nonneg ((b - a) * t - a)]

/-- Equality at `t = √A / (√B - √A)`. -/
theorem posWidth_max_eq {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    0 < √A / (√B - √A) ∧
      B / (√A / (√B - √A) + 1) - A / (√A / (√B - √A)) = (√B - √A) ^ 2 := by
  have ha : 0 < √A := sqrt_pos.mpr hA
  have hab : √A < √B := sqrt_lt_sqrt hA.le hAB
  have hd : 0 < √B - √A := by linarith
  have hb : 0 < √B := by linarith
  refine ⟨div_pos ha hd, ?_⟩
  have hA' : A = √A ^ 2 := (sq_sqrt hA.le).symm
  have hB' : B = √B ^ 2 := (sq_sqrt (by linarith)).symm
  have e1 : √A / (√B - √A) + 1 = √B / (√B - √A) := by field_simp; ring
  rw [e1]
  generalize √A = a at *
  generalize √B = b at *
  subst hA' hB'
  field_simp

/-- The sharp width lemma behind de la Vallée Poussin's method. -/
theorem posWidth_width {A B C η : ℝ} (hA : 0 < A) (hAB : A < B) (hC : 0 < C) (hη : 0 < η)
    (h : ∀ δ > 0, B / (δ + η) ≤ A / δ + C) :
    (√B - √A) ^ 2 / C ≤ η := by
  obtain ⟨ht, heq⟩ := posWidth_max_eq hA hAB
  set t := √A / (√B - √A) with ht_def
  have hδ := h (t * η) (mul_pos ht hη)
  have e : B / (t * η + η) - A / (t * η) = (B / (t + 1) - A / t) / η := by
    have ht1 : 0 < t + 1 := by linarith
    field_simp
  rw [heq] at e
  have key : (√B - √A) ^ 2 / η ≤ C := by rw [← e]; linarith
  rw [div_le_iff₀ hC]
  rw [div_le_iff₀ hη] at key
  linarith

/-- `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)^2`. -/
theorem posWidth_341_eq (θ : ℝ) : 3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ) ^ 2 := by
  rw [cos_two_mul]; ring

theorem posWidth_341_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * cos θ + cos (2 * θ) := by
  rw [posWidth_341_eq]; positivity

/-- Expansion of `P₂(θ) = (1 + cos θ)(1/2 + cos θ)^2` as a cosine polynomial. -/
theorem posWidth_P2_expand (θ : ℝ) :
    (1 + cos θ) * (1 / 2 + cos θ) ^ 2 =
      5 / 4 + 2 * cos θ + cos (2 * θ) + 1 / 4 * cos (3 * θ) := by
  rw [cos_two_mul, cos_three_mul]; ring

theorem posWidth_P2_nonneg (θ : ℝ) :
    0 ≤ 5 / 4 + 2 * cos θ + cos (2 * θ) + 1 / 4 * cos (3 * θ) := by
  rw [← posWidth_P2_expand]
  have := neg_one_le_cos θ
  have h1 : 0 ≤ 1 + cos θ := by linarith
  positivity

/-- Coefficients of `P₂`: all nonnegative, and `a₁ > a₀`. -/
theorem posWidth_P2_coeffs :
    (0 : ℝ) ≤ 5 / 4 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧ (5 / 4 : ℝ) < 2 := by
  norm_num

/-- Width constant for 3-4-1 (`a₀ = 3`, `a₁ = 4`): `κ = (2 - √3)^2 / C`. -/
theorem posWidth_kappa_341 {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (h : ∀ δ > 0, 4 / (δ + η) ≤ 3 / δ + C) :
    (2 - √3) ^ 2 / C ≤ η := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have := posWidth_width (A := 3) (B := 4) (by norm_num) (by norm_num) hC hη h
  rwa [h4] at this

/-- Width constant for `P₂` (`a₀ = 5/4`, `a₁ = 2`): `κ = (√2 - √5 / 2)^2 / C`. -/
theorem posWidth_kappa_P2 {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (h : ∀ δ > 0, 2 / (δ + η) ≤ (5 / 4) / δ + C) :
    (√2 - √5 / 2) ^ 2 / C ≤ η := by
  have h54 : √(5 / 4 : ℝ) = √5 / 2 := by
    rw [sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have := posWidth_width (A := 5 / 4) (B := 2) (by norm_num) (by norm_num) hC hη h
  rwa [h54] at this

end RiemannLab
