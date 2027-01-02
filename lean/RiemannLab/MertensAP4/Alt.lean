import RiemannLab.MertensAP4.Defs

open Finset Real

namespace RiemannLab.MertensAP4

/-- `h m = log m / m`. -/
private noncomputable def alt_h (m : ℕ) : ℝ := Real.log m / (m : ℝ)

lemma alt_A_succ (n : ℕ) : A (n + 1) = A n + chi (n + 1) * alt_h (n + 1) := by
  unfold A alt_h
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  ring

lemma alt_cast4 (k r : ℕ) : ((4 * k + r : ℕ) : ZMod 4) = (r : ZMod 4) := by
  have h4 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
  push_cast
  rw [show ((4 : ZMod 4)) = ((4 : ℕ) : ZMod 4) by norm_num, h4]
  ring

lemma alt_chi1 (k : ℕ) : chi (4 * k + 1) = 1 := by
  unfold chi
  rw [ZMod.χ₄_nat_one_mod_four (by omega)]
  norm_num

lemma alt_chi3 (k : ℕ) : chi (4 * k + 3) = -1 := by
  unfold chi
  rw [ZMod.χ₄_nat_three_mod_four (by omega)]
  norm_num

lemma alt_chi2 (k : ℕ) : chi (4 * k + 2) = 0 := by
  unfold chi
  rw [alt_cast4 k 2]
  have : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
  rw [this]
  norm_num

lemma alt_chi4 (k : ℕ) : chi (4 * k + 4) = 0 := by
  unfold chi
  rw [alt_cast4 k 4]
  have : ZMod.χ₄ ((4 : ℕ) : ZMod 4) = 0 := by decide
  rw [this]
  norm_num

lemma alt_h_nonneg (m : ℕ) : 0 ≤ alt_h m := by
  unfold alt_h
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast h
    · positivity

lemma alt_h_anti {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : alt_h b ≤ alt_h a := by
  unfold alt_h
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith))
    (Set.mem_Ici.mpr (by linarith)) hab'

lemma alt_A_4k1 (k : ℕ) : A (4 * k + 1) = A (4 * k) + alt_h (4 * k + 1) := by
  rw [alt_A_succ, alt_chi1]; ring

lemma alt_A_4k2 (k : ℕ) : A (4 * k + 2) = A (4 * k + 1) := by
  rw [alt_A_succ, show 4 * k + 1 + 1 = 4 * k + 2 by ring, alt_chi2]; ring

lemma alt_A_4k3 (k : ℕ) : A (4 * k + 3) = A (4 * k + 1) - alt_h (4 * k + 3) := by
  rw [alt_A_succ, show 4 * k + 2 + 1 = 4 * k + 3 by ring, alt_chi3, alt_A_4k2]; ring

lemma alt_A_4k4 (k : ℕ) : A (4 * k + 4) = A (4 * k + 3) := by
  rw [alt_A_succ, show 4 * k + 3 + 1 = 4 * k + 4 by ring, alt_chi4]; ring

lemma alt_inv (k : ℕ) :
    -(alt_h 3) ≤ A (4 * k + 1) - alt_h (4 * k + 3) ∧ A (4 * k + 1) ≤ 0 := by
  induction k with
  | zero =>
    have h1 : A 1 = 0 := by simp [A]
    simp only [Nat.mul_zero, Nat.zero_add, h1]
    constructor <;> linarith [alt_h_nonneg 3]
  | succ k ih =>
    have e : A (4 * (k + 1) + 1) = A (4 * k + 1) - alt_h (4 * k + 3) + alt_h (4 * k + 5) := by
      have e1 : A (4 * (k + 1) + 1) = A (4 * (k + 1)) + alt_h (4 * (k + 1) + 1) :=
        alt_A_4k1 (k + 1)
      rw [e1, show 4 * (k + 1) = 4 * k + 4 by ring, alt_A_4k4, alt_A_4k3,
        show 4 * k + 4 + 1 = 4 * k + 5 by ring]
    rw [e, show 4 * (k + 1) + 3 = 4 * k + 7 by ring]
    have h1 := alt_h_anti (a := 4 * k + 3) (b := 4 * k + 5) (by omega) (by omega)
    have h2 := alt_h_anti (a := 4 * k + 5) (b := 4 * k + 7) (by omega) (by omega)
    constructor <;> linarith [ih.1, ih.2]

/-- `-log 3 / 3 ≤ ∑_{m ≤ n} χ₋₄(m) log m / m ≤ 0` (alternating series, decreasing terms from `m = 3`). -/
theorem A_mem (n : ℕ) : -(Real.log 3 / 3) ≤ A n ∧ A n ≤ 0 := by
  have h3 : alt_h 3 = Real.log 3 / 3 := by simp [alt_h]
  rw [← h3]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hi := alt_inv k
  have hn3 := alt_h_nonneg (4 * k + 3)
  have hn1 := alt_h_nonneg (4 * k + 1)
  interval_cases r
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [A]; exact alt_h_nonneg 3
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj := alt_inv j
      rw [show 4 * (j + 1) + 0 = 4 * j + 4 by ring, alt_A_4k4, alt_A_4k3]
      constructor <;> linarith [alt_h_nonneg (4 * j + 3), hj.1, hj.2]
  · constructor <;> linarith [hi.1, hi.2]
  · rw [alt_A_4k2]; constructor <;> linarith [hi.1, hi.2]
  · rw [alt_A_4k3]; constructor <;> linarith [hi.1, hi.2]

end RiemannLab.MertensAP4
