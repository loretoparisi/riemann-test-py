import RiemannLab.MertensAP4.Defs

open Finset Real Filter Topology

namespace RiemannLab.MertensAP4

/-- Leibniz partial sums in product form. -/
noncomputable def leibniz_L (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ) ^ i * (1 / (2 * (i : ℝ) + 1))

lemma leibniz_chi_odd (k : ℕ) : chi (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : (2 * (j + j) + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * (j + j) + 1) % 4 = 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h2, Even.neg_one_pow ⟨j, rfl⟩]
    simp
  · have h1 : (2 * (2 * j + 1) + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * (2 * j + 1) + 1) % 4 ≠ 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, Odd.neg_one_pow ⟨j, rfl⟩]
    simp

lemma leibniz_chi_even (k : ℕ) : chi (2 * k) = 0 := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have h1 : (2 * k) % 2 = 0 := by omega
  rw [ite_eq_left h1]
  simp

lemma leibniz_S_succ (n : ℕ) : S (n + 1) = S n + chi (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  unfold S
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

lemma leibniz_S_eq (k : ℕ) : S (2 * k) = leibniz_L k ∧ S (2 * k + 1) = leibniz_L (k + 1) := by
  induction k with
  | zero =>
    refine ⟨by simp [S, leibniz_L], ?_⟩
    rw [leibniz_S_succ]
    simp [S, leibniz_L, leibniz_chi_odd 0]
  | succ k ih =>
    have hA : S (2 * (k + 1)) = leibniz_L (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, leibniz_S_succ, ih.2,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, leibniz_chi_even]
      simp
    refine ⟨hA, ?_⟩
    rw [leibniz_S_succ, hA, leibniz_chi_odd, leibniz_L, leibniz_L, sum_range_succ (n := k + 1)]
    push_cast
    ring

lemma leibniz_tendsto : Tendsto leibniz_L atTop (𝓝 (π / 4)) := by
  have := Real.tendsto_sum_pi_div_four
  refine this.congr (fun k => ?_)
  unfold leibniz_L
  refine sum_congr rfl (fun i _ => ?_)
  ring

lemma leibniz_antitone : Antitone (fun i : ℕ => 1 / (2 * (i : ℝ) + 1)) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  apply one_div_le_one_div_of_le
  · positivity
  · push_cast; linarith

lemma leibniz_even_le (j : ℕ) : leibniz_L (2 * j) ≤ π / 4 :=
  Antitone.alternating_series_le_tendsto leibniz_tendsto leibniz_antitone j

lemma leibniz_le_odd (j : ℕ) : π / 4 ≤ leibniz_L (2 * j + 1) :=
  Antitone.tendsto_le_alternating_series leibniz_tendsto leibniz_antitone j

lemma leibniz_abs_L_sub_le (k : ℕ) : |leibniz_L k - π / 4| ≤ 1 / (2 * (k : ℝ) + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h1 := leibniz_even_le j
    have h2 := leibniz_le_odd j
    have h3 : leibniz_L (2 * j + 1) = leibniz_L (2 * j) + 1 / (2 * ((2 * j : ℕ) : ℝ) + 1) := by
      rw [leibniz_L, sum_range_succ, ← leibniz_L, pow_mul]
      simp
    rw [abs_le]
    constructor <;> linarith
  · have h1 := leibniz_even_le (j + 1)
    have h2 := leibniz_le_odd j
    have h3 : leibniz_L (2 * (j + 1)) =
        leibniz_L (2 * j + 1) - 1 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, leibniz_L, sum_range_succ, ← leibniz_L,
        pow_succ, pow_mul]
      simp
      ring
    rw [abs_le]
    constructor <;> linarith

/-- Leibniz remainder: `|∑_{m ≤ n} χ₋₄(m)/m - π/4| ≤ 1/n` for `n ≥ 1`. -/
theorem abs_S_sub_pi_div_four_le {n : ℕ} (hn : 1 ≤ n) :
    |S n - π / 4| ≤ 1 / (n : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(leibniz_S_eq k).1]
    refine (leibniz_abs_L_sub_le k).trans ?_
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    apply one_div_le_one_div_of_le
    · push_cast; linarith
    · push_cast; linarith
  · rw [(leibniz_S_eq k).2]
    refine (leibniz_abs_L_sub_le (k + 1)).trans ?_
    apply one_div_le_one_div_of_le
    · positivity
    · push_cast; linarith

end RiemannLab.MertensAP4
