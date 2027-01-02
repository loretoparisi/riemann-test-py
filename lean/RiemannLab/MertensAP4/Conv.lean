import RiemannLab.MertensAP4.Defs

open Finset Real ArithmeticFunction

namespace RiemannLab.MertensAP4

/-- `chi` is completely multiplicative. -/
theorem conv_chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.cast_mul, map_mul, Int.cast_mul]

/-- `log m = ∑_{d ≤ n, d ∣ m} Λ d` for `0 < m ≤ n`. -/
theorem conv_log_eq_sum {n m : ℕ} (hm : m ∈ Ioc 0 n) :
    Real.log m = ∑ d ∈ Ioc 0 n, if d ∣ m then Λ d else 0 := by
  rw [← vonMangoldt_sum, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
  simp only [Finset.mem_Ioc] at hm
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm.1, Nat.le_trans (Nat.le_of_dvd hm.1 hd) hm.2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

/-- Inner sum over multiples of `d`. -/
theorem conv_inner {n d : ℕ} (hd : 0 < d) :
    ∑ m ∈ Ioc 0 n, (if d ∣ m then chi m * Λ d / (m : ℝ) else 0)
      = chi d * Λ d / (d : ℝ) * S (n / d) := by
  rw [S, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m => m / d) (fun e => d * e) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hm
    simp only [Finset.mem_Ioc]
    rw [Nat.mul_div_cancel_left _ hd]
    refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩
    rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2
  · intro e he
    simp only [Finset.mem_Ioc] at he
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨Nat.mul_pos hd he.1, ?_⟩, dvd_mul_right _ _⟩
    have := (Nat.le_div_iff_mul_le hd).1 he.2
    rw [mul_comm]; exact this
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    exact Nat.mul_div_cancel' hm.2
  · intro e _
    exact Nat.mul_div_cancel_left _ hd
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, _⟩, k, rfl⟩ := hm
    rw [Nat.mul_div_cancel_left _ hd, conv_chi_mul]
    have hk : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; simp at h1
      exact_mod_cast this
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp

/-- Convolution identity (`log = Λ * 1`, `χ₋₄` completely multiplicative):
`∑_{m ≤ n} χ(m) log m / m = ∑_{d ≤ n} χ(d) Λ(d)/d · S(⌊n/d⌋)`. -/
theorem A_eq_sum (n : ℕ) :
    A n = ∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * S (n / d) := by
  have h1 : ∀ m ∈ Ioc 0 n, chi m * Real.log m / (m : ℝ)
      = ∑ d ∈ Ioc 0 n, if d ∣ m then chi m * Λ d / (m : ℝ) else 0 := by
    intro m hm
    rw [conv_log_eq_sum hm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [A, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact conv_inner (Finset.mem_Ioc.1 hd).1

end RiemannLab.MertensAP4
