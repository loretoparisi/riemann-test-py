import RiemannLab.CosPolyCoeff
import RiemannLab.CosPolySharp

/-!
# The sharp Fejér–Egerváry–Szász bound in every degree (classical)

CLASSICAL batch; unconditional; not progress on PickHypF or GRH.
(A formalisation of a known result, Step 5 batch, 1 Jan 2027.)

For `P(θ) = ∑_{k=0}^{n} a_k cos(kθ)` (`cosPoly a n`) with `n ≥ 1` and `P(θ) ≥ 0` for all real
`θ`, we prove `|a₁| ≤ 2 cos(π/(n+2)) a₀` (`cosPolySharpAll_abs_coeff_one_le`), extending
`cosPolySharp_abs_coeff_one_le` (`CosPolySharp.lean`, `n ≤ 4`) to every degree.

The proof is elementary (no Fejér–Riesz factorisation): with `N = n + 2`, `h = π/N` and the nodes
`t_j = (2j+1)π/N` (`j < N`, `cosPolySharpAll_node`),

* `cosPolySharpAll_sum_cos_node`: `∑_{j<N} cos(m t_j) = 0` for `0 < m < N`, by telescoping
  `2 sin(mπ/N) cos(m t_j) = sin(2m(j+1)π/N) − sin(2mjπ/N)`;
* `cosPolySharpAll_weight_nonneg`: the weights `w_j = cos h − cos t_j` are `≥ 0`, since
  `t_j ∈ [h, 2π − h]`;
* `cosPolySharpAll_quadrature`: `∑_j w_j P(t_j) = N (a₀ cos h − a₁/2)`.

Hence `a₁ ≤ 2 cos(h) a₀`; applying this to `(−1)^k a_k` (that is `P(θ + π)`) gives `−a₁ ≤ 2 cos(h) a₀`.
`cosPolySharpAll_width_num_le` is the corresponding bound on the de la Vallée Poussin width
numerator. Sharpness in every degree is NOT formalised here (only `n ≤ 4`, `cosPolySharp_sharp`).
Real analysis only; nothing about zeros of `ζ` or `L(s, χ)`.
-/

namespace RiemannLab

open Real Finset

/-- The quadrature nodes `t_j = (2j+1)π/(n+2)`. -/
noncomputable def cosPolySharpAll_node (n j : ℕ) : ℝ := (2 * j + 1) * π / ((n : ℝ) + 2)

/-- `S(m) = ∑_{j<n+2} cos(m t_j)`. -/
noncomputable def cosPolySharpAll_S (n m : ℕ) : ℝ :=
  ∑ j ∈ range (n + 2), cos ((m : ℝ) * cosPolySharpAll_node n j)

/-- `T(k) = ∑_{j<n+2} cos(t_j) cos(k t_j)`. -/
noncomputable def cosPolySharpAll_T (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n + 2), cos (cosPolySharpAll_node n j) * cos ((k : ℝ) * cosPolySharpAll_node n j)

lemma cosPolySharpAll_two_sin_mul_cos (n m j : ℕ) :
    2 * sin (m * π / ((n : ℝ) + 2)) * cos (m * cosPolySharpAll_node n j) =
      sin (2 * m * ((j + 1 : ℕ) : ℝ) * π / ((n : ℝ) + 2)) -
        sin (2 * m * (j : ℝ) * π / ((n : ℝ) + 2)) := by
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [two_mul_sin_mul_cos]
  unfold cosPolySharpAll_node
  have e1 : m * π / ((n : ℝ) + 2) - m * ((2 * j + 1) * π / ((n : ℝ) + 2)) =
      -(2 * m * (j : ℝ) * π / ((n : ℝ) + 2)) := by
    field_simp
    ring
  have e2 : m * π / ((n : ℝ) + 2) + m * ((2 * j + 1) * π / ((n : ℝ) + 2)) =
      2 * m * ((j + 1 : ℕ) : ℝ) * π / ((n : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, sin_neg]
  ring

/-- **Discrete orthogonality.** `∑_{j<n+2} cos(m (2j+1)π/(n+2)) = 0` for `0 < m < n + 2`. -/
theorem cosPolySharpAll_sum_cos_node (n m : ℕ) (hm0 : 0 < m) (hmN : m < n + 2) :
    cosPolySharpAll_S n m = 0 := by
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs : 0 < sin (m * π / ((n : ℝ) + 2)) := by
    apply sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < m := by exact_mod_cast hm0
      positivity
    · rw [div_lt_iff₀ hN]
      have : (m : ℝ) < n + 2 := by exact_mod_cast hmN
      nlinarith [pi_pos]
  have key : 2 * sin (m * π / ((n : ℝ) + 2)) * cosPolySharpAll_S n m = 0 := by
    unfold cosPolySharpAll_S
    rw [mul_sum]
    simp_rw [cosPolySharpAll_two_sin_mul_cos]
    have ht := sum_range_sub (fun j : ℕ => sin (2 * m * (j : ℝ) * π / ((n : ℝ) + 2))) (n + 2)
    rw [ht]
    have e : 2 * (m : ℝ) * ((n + 2 : ℕ) : ℝ) * π / ((n : ℝ) + 2) = ((2 * m : ℕ) : ℝ) * π := by
      push_cast
      field_simp
    rw [e, sin_nat_mul_pi]
    simp
  have h2 : 2 * sin (m * π / ((n : ℝ) + 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp key).resolve_left h2

lemma cosPolySharpAll_S_zero (n : ℕ) : cosPolySharpAll_S n 0 = (n : ℝ) + 2 := by
  simp [cosPolySharpAll_S]

lemma cosPolySharpAll_cos_mul_cos_succ (k : ℕ) (x : ℝ) :
    cos x * cos (((k + 1 : ℕ) : ℝ) * x) = (cos ((k : ℝ) * x) + cos (((k + 2 : ℕ) : ℝ) * x)) / 2 := by
  have e1 : (k : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
  have e2 : ((k + 2 : ℕ) : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
  rw [e1, e2, cos_sub, cos_add]
  ring

lemma cosPolySharpAll_T_succ (n k : ℕ) :
    cosPolySharpAll_T n (k + 1) = (cosPolySharpAll_S n k + cosPolySharpAll_S n (k + 2)) / 2 := by
  unfold cosPolySharpAll_T cosPolySharpAll_S
  rw [← sum_add_distrib, sum_div]
  exact sum_congr rfl (fun j _ => cosPolySharpAll_cos_mul_cos_succ k _)

lemma cosPolySharpAll_T_zero (n : ℕ) : cosPolySharpAll_T n 0 = 0 := by
  have h := cosPolySharpAll_sum_cos_node n 1 one_pos (by omega)
  unfold cosPolySharpAll_S at h
  unfold cosPolySharpAll_T
  simpa using h

lemma cosPolySharpAll_term (a : ℕ → ℝ) (n k : ℕ) :
    ∑ j ∈ range (n + 2), (cos (π / ((n : ℝ) + 2)) - cos (cosPolySharpAll_node n j)) *
        (a k * cos ((k : ℝ) * cosPolySharpAll_node n j)) =
      a k * (cos (π / ((n : ℝ) + 2)) * cosPolySharpAll_S n k - cosPolySharpAll_T n k) := by
  unfold cosPolySharpAll_S cosPolySharpAll_T
  rw [mul_sum, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun j _ => by ring)

/-- **Positive quadrature identity.** For `n ≥ 1`,
`∑_{j<n+2} (cos h − cos t_j) P(t_j) = (n+2)(a₀ cos h − a₁/2)` with `h = π/(n+2)`. -/
theorem cosPolySharpAll_quadrature (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range (n + 2), (cos (π / ((n : ℝ) + 2)) - cos (cosPolySharpAll_node n j)) *
        cosPoly a n (cosPolySharpAll_node n j) =
      ((n : ℝ) + 2) * (a 0 * cos (π / ((n : ℝ) + 2)) - a 1 / 2) := by
  unfold cosPoly
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [cosPolySharpAll_term]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hz : ∑ i ∈ range m, a (i + 1 + 1) *
      (cos (π / (((m + 1 : ℕ) : ℝ) + 2)) * cosPolySharpAll_S (m + 1) (i + 1 + 1) -
        cosPolySharpAll_T (m + 1) (i + 1 + 1)) = 0 := by
    refine sum_eq_zero (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [cosPolySharpAll_T_succ, cosPolySharpAll_sum_cos_node _ (i + 1 + 1) (by omega) (by omega),
      cosPolySharpAll_sum_cos_node _ (i + 1) (by omega) (by omega),
      cosPolySharpAll_sum_cos_node _ (i + 1 + 2) (by omega) (by omega)]
    ring
  rw [hz, cosPolySharpAll_T_succ, cosPolySharpAll_T_zero, cosPolySharpAll_S_zero,
    cosPolySharpAll_sum_cos_node _ (0 + 1) (by omega) (by omega),
    cosPolySharpAll_sum_cos_node _ (0 + 2) (by omega) (by omega)]
  simp only [zero_add, add_zero]
  push_cast
  ring

/-- The weights `cos(π/(n+2)) − cos(t_j)` are nonnegative. -/
lemma cosPolySharpAll_weight_nonneg (n j : ℕ) (hj : j < n + 2) :
    0 ≤ cos (π / ((n : ℝ) + 2)) - cos (cosPolySharpAll_node n j) := by
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hjN : (j : ℝ) + 1 ≤ (n : ℝ) + 2 := by
    have : j + 1 ≤ n + 2 := hj
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hh0 : 0 ≤ π / ((n : ℝ) + 2) := by positivity
  have hht : π / ((n : ℝ) + 2) ≤ cosPolySharpAll_node n j := by
    unfold cosPolySharpAll_node
    exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hN.le
  have ht2 : cosPolySharpAll_node n j ≤ 2 * π - π / ((n : ℝ) + 2) := by
    unfold cosPolySharpAll_node
    have e : (2 * j + 1) * π / ((n : ℝ) + 2) + π / ((n : ℝ) + 2) =
        2 * ((j : ℝ) + 1) * π / ((n : ℝ) + 2) := by ring
    have : 2 * ((j : ℝ) + 1) * π / ((n : ℝ) + 2) ≤ 2 * π := by
      rw [div_le_iff₀ hN]
      nlinarith [pi_pos]
    linarith
  rcases le_total (cosPolySharpAll_node n j) π with htp | htp
  · linarith [cos_le_cos_of_nonneg_of_le_pi hh0 htp hht]
  · have e : cos (cosPolySharpAll_node n j) = cos (2 * π - cosPolySharpAll_node n j) := by
      rw [cos_two_pi_sub]
    have := cos_le_cos_of_nonneg_of_le_pi hh0 (by linarith : 2 * π - cosPolySharpAll_node n j ≤ π)
      (by linarith : π / ((n : ℝ) + 2) ≤ 2 * π - cosPolySharpAll_node n j)
    linarith

/-- One-sided sharp bound: `a₁ ≤ 2 cos(π/(n+2)) a₀`. -/
theorem cosPolySharpAll_coeff_one_le (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) : a 1 ≤ 2 * cos (π / (n + 2)) * a 0 := by
  have hnn : 0 ≤ ∑ j ∈ range (n + 2), (cos (π / ((n : ℝ) + 2)) - cos (cosPolySharpAll_node n j)) *
      cosPoly a n (cosPolySharpAll_node n j) :=
    sum_nonneg (fun j hj => mul_nonneg (cosPolySharpAll_weight_nonneg n j (mem_range.mp hj)) (hP _))
  rw [cosPolySharpAll_quadrature a n hn] at hnn
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have := (mul_nonneg_iff_of_pos_left hN).mp hnn
  linarith

/-- `∑ (−1)^k a_k cos(kθ) = P(θ + π)`. -/
lemma cosPolySharpAll_cosPoly_alt (a : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    cosPoly (fun k => (-1) ^ k * a k) n θ = cosPoly a n (θ + π) := by
  unfold cosPoly
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_add, cos_add_nat_mul_pi]
  ring

/-- **Sharp Fejér–Egerváry–Szász bound, every degree.** If `n ≥ 1` and
`P(θ) = ∑_{k=0}^{n} a_k cos(kθ) ≥ 0` for all real `θ`, then `|a₁| ≤ 2 cos(π/(n+2)) a₀`. -/
theorem cosPolySharpAll_abs_coeff_one_le (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) : |a 1| ≤ 2 * cos (π / (n + 2)) * a 0 := by
  refine abs_le.mpr ⟨?_, cosPolySharpAll_coeff_one_le a n hn hP⟩
  have h := cosPolySharpAll_coeff_one_le (fun k => (-1) ^ k * a k) n hn
    (fun θ => by rw [cosPolySharpAll_cosPoly_alt]; exact hP _)
  norm_num at h
  linarith

/-- `0 ≤ 2 cos(π/(n+2))`. -/
lemma cosPolySharpAll_const_nonneg (n : ℕ) : 0 ≤ 2 * cos (π / ((n : ℝ) + 2)) := by
  have hle : π / ((n : ℝ) + 2) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le two_pos (by have := n.cast_nonneg (α := ℝ); linarith)
  have h0 : 0 ≤ π / ((n : ℝ) + 2) := by positivity
  have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩
  linarith

/-- **Sharp width numerator in every degree `n ≥ 1`.** If `P ≥ 0` and `a₀ ≤ a₁`, then
`(√a₁ − √a₀)² ≤ (√(2 cos(π/(n+2))) − 1)² a₀` (`A = a₀`, `B = a₁` in `posWidth_width`). -/
theorem cosPolySharpAll_width_num_le (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) (h01 : a 0 ≤ a 1) :
    (√(a 1) - √(a 0)) ^ 2 ≤ (√(2 * cos (π / ((n : ℝ) + 2))) - 1) ^ 2 * a 0 :=
  cosPolySharp_width_of_ratio (cosPoly_coeff_zero_nonneg a n hP) (cosPolySharpAll_const_nonneg n)
    h01 (le_trans (le_abs_self _) (cosPolySharpAll_abs_coeff_one_le a n hn hP))

/-- The width constant `(√a₁ − √a₀)² / C` is at most `(√(2 cos(π/(n+2))) − 1)² a₀ / C`. -/
theorem cosPolySharpAll_width_const_le (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hP : ∀ θ, 0 ≤ cosPoly a n θ) (h01 : a 0 ≤ a 1) {C : ℝ} (hC : 0 < C) :
    (√(a 1) - √(a 0)) ^ 2 / C ≤ (√(2 * cos (π / ((n : ℝ) + 2))) - 1) ^ 2 * a 0 / C :=
  div_le_div_of_nonneg_right (cosPolySharpAll_width_num_le a n hn hP h01) hC.le

end RiemannLab
