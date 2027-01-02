import RiemannLab.MertensAP4.Leibniz
import RiemannLab.MertensAP4.Alt
import RiemannLab.MertensAP4.Conv
import RiemannLab.MertensFirst

/-!
# Mertens' first theorem in the progressions mod 4, with explicit constants

CLASSICAL (Mertens 1874; Dirichlet's method). Unconditional. This is not RH, GRH or `PickHypF`,
and it contains no information about zeros of `L(s, χ₋₄)`; the only analytic input is
`L(1, χ₋₄) = π/4`.

For every `n ≥ 1` and `a ∈ {1, 3}`,
`|∑_{p ≤ n, p ≡ a (mod 4)} log p / p - (1/2) log n| ≤ C₁ ≤ 12`
(`abs_P1_sub_half_log_le`, `abs_P3_sub_half_log_le`, `..._le_twelve`), where
`C₁ = (log 4 + 4)/2 + log 2/4 + (C_B + 2)/2` and `C_B = (4/π)(log 3/3 + 2(log 4 + 4))`.

Route (real-variable; no analytic continuation or zeros of `L(s, χ₋₄)` are used; the value `π/4`
comes from Mathlib's `Real.tendsto_sum_pi_div_four`, proved via Abel's limit theorem and the
complex arctan series):
1. `|∑_{m ≤ y} χ₋₄(m)/m - π/4| ≤ 1/y` (Leibniz remainder, `MertensAP4/Leibniz.lean`);
2. `-log 3/3 ≤ ∑_{m ≤ n} χ₋₄(m) log m / m ≤ 0` (alternating, `MertensAP4/Alt.lean`);
3. `∑_{m ≤ n} χ(m) log m/m = ∑_{d ≤ n} χ(d)Λ(d)/d · S(⌊n/d⌋)` (`log = Λ * 1`, `MertensAP4/Conv.lean`);
4. hence `(π/4) B(n) = A(n) - error`, `|error| ≤ 2ψ(n)/n ≤ 2(log 4 + 4)` (Chebyshev), so
   `|∑_{d ≤ n} χ₋₄(d)Λ(d)/d| ≤ C_B` (`abs_B_le`); the prime-power tail costs `2`;
5. `2 P₁ = ∑_{p ≤ n} log p/p - e₂ + B_p`, `2 P₃ = ∑_{p ≤ n} log p/p - e₂ - B_p`, and Mertens'
   first theorem (`MertensFirst.primeMertensSum_sub_log_mem`).
The only input about `L(1, χ₋₄)` is its value `π/4 > 0` (Mathlib's Leibniz series).
-/

open Finset Real ArithmeticFunction

noncomputable section

namespace RiemannLab.MertensAP4


lemma chi_eq_if (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

lemma abs_chi_le (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_eq_if]; split_ifs <;> simp

/-- For `1 ≤ d ≤ n`: `1/⌊n/d⌋ ≤ 2d/n`. -/
lemma one_div_div_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    1 / ((n / d : ℕ) : ℝ) ≤ 2 * d / n := by
  have hq : 1 ≤ n / d := (Nat.one_le_div_iff (by omega)).2 hdn
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n (show d > 0 by omega)
  have key : n ≤ 2 * d * (n / d) := by nlinarith
  have hqpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ hqpos hnpos]
  have : (n : ℝ) ≤ 2 * d * ((n / d : ℕ) : ℝ) := by exact_mod_cast key
  linarith

/-- `(π/4) B(n) = A(n) - ∑_{d ≤ n} χ(d)Λ(d)/d (S(⌊n/d⌋) - π/4)`. -/
lemma pi_div_four_mul_B (n : ℕ) :
    π / 4 * B n = A n - ∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * (S (n / d) - π / 4) := by
  rw [A_eq_sum, B, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => by ring

/-- The error term is at most `2 (log 4 + 4)`. -/
lemma abs_err_le (n : ℕ) :
    |∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * (S (n / d) - π / 4)| ≤ 2 * (Real.log 4 + 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc |∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * (S (n / d) - π / 4)|
      ≤ ∑ d ∈ Ioc 0 n, |chi d * Λ d / (d : ℝ) * (S (n / d) - π / 4)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 n, 2 / (n : ℝ) * Λ d := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdn⟩ := mem_Ioc.1 hd
        have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hq : 1 ≤ n / d := (Nat.one_le_div_iff hd1).2 hdn
        have hS := abs_S_sub_pi_div_four_le hq
        have h2 := one_div_div_le hd1 hdn
        have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos hdpos]
        have hc := abs_chi_le d
        calc |chi d| * Λ d / d * |S (n / d) - π / 4|
            ≤ 1 * Λ d / d * (2 * d / n) := by
              gcongr
              exact hS.trans h2
          _ = 2 / (n : ℝ) * Λ d := by field_simp
    _ = 2 / (n : ℝ) * ∑ d ∈ Ioc 0 n, Λ d := by rw [mul_sum]
    _ ≤ 2 / (n : ℝ) * ((Real.log 4 + 4) * n) := by
        gcongr; exact RiemannLab.MertensFirst.sum_vonMangoldt_le n
    _ = 2 * (Real.log 4 + 4) := by field_simp

/-- The explicit constant `C_B = (4/π)(log 3/3 + 2(log 4 + 4))`. -/
def CB : ℝ := 4 / π * (Real.log 3 / 3 + 2 * (Real.log 4 + 4))

/-- **Mertens–Dirichlet for `χ₋₄`, von Mangoldt form:** `|∑_{d ≤ n} χ₋₄(d) Λ(d)/d| ≤ C_B`. -/
theorem abs_B_le (n : ℕ) : |B n| ≤ CB := by
  have h := pi_div_four_mul_B n
  have he := abs_err_le n
  obtain ⟨hA0, hA1⟩ := A_mem n
  have hpi : 0 < π / 4 := by positivity
  have : |π / 4 * B n| ≤ Real.log 3 / 3 + 2 * (Real.log 4 + 4) := by
    rw [h]
    have := abs_sub (A n) (∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * (S (n / d) - π / 4))
    have hA : |A n| ≤ Real.log 3 / 3 := by rw [abs_le]; constructor <;> linarith
    linarith
  rw [abs_mul, abs_of_pos hpi] at this
  rw [CB, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith

/-- The prime form `∑_{p ≤ n} χ₋₄(p) log p / p`. -/
def Bp (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime, chi p * Real.log p / (p : ℝ)

lemma abs_B_sub_Bp_le (n : ℕ) : |B n - Bp n| ≤ 2 := by
  have hdiff : B n - Bp n = ∑ d ∈ Ioc 0 n with ¬ d.Prime, chi d * Λ d / (d : ℝ) := by
    rw [B, Bp, ← sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime]
    have : ∑ d ∈ Ioc 0 n with d.Prime, chi d * Λ d / (d : ℝ)
        = ∑ p ∈ Ioc 0 n with p.Prime, chi p * Real.log p / (p : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      rw [vonMangoldt_apply_prime (mem_filter.1 hd).2]
    rw [this]; ring
  have htail := RiemannLab.MertensPrimeTail.sum_vonMangoldt_div_sub_primes_le n
  rw [RiemannLab.MertensPrimeTail.diff_eq] at htail
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun d _ => ?_) htail)
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  rw [abs_div, abs_mul, abs_of_nonneg hΛ, Nat.abs_cast]
  gcongr
  calc |chi d| * Λ d ≤ 1 * Λ d := by gcongr; exact abs_chi_le d
    _ = Λ d := one_mul _

theorem abs_Bp_le (n : ℕ) : |Bp n| ≤ CB + 2 := by
  have h1 := abs_B_le n
  have h2 := abs_B_sub_Bp_le n
  have := abs_sub_abs_le_abs_sub (Bp n) (B n)
  rw [abs_sub_comm] at h2
  linarith

/-- `∑_{p ≤ n, p ≡ 1 mod 4} log p / p`. -/
def P1 (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = 1, Real.log p / (p : ℝ)

/-- `∑_{p ≤ n, p ≡ 3 mod 4} log p / p`. -/
def P3 (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = 3, Real.log p / (p : ℝ)

/-- The contribution of `p = 2`. -/
def e2 (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p = 2, Real.log p / (p : ℝ)

lemma e2_mem (n : ℕ) : 0 ≤ e2 n ∧ e2 n ≤ Real.log 2 / 2 := by
  unfold e2
  by_cases h : 2 ≤ n
  · have : (Ioc 0 n).filter (fun p => p = 2) = {2} := by
      ext p; simp only [mem_filter, mem_Ioc, mem_singleton]; constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨by norm_num, h⟩, rfl⟩
    rw [this, sum_singleton]; push_cast
    exact ⟨by positivity, le_rfl⟩
  · have : (Ioc 0 n).filter (fun p => p = 2) = ∅ := by
      ext p; simp only [mem_filter, mem_Ioc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hp⟩, rfl⟩; exact h hp
    rw [this, sum_empty]
    exact ⟨le_rfl, by positivity⟩

lemma prime_mod_four {p : ℕ} (hp : p.Prime) : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h | h
  · exact Or.inl h
  · right; omega

/-- `2 P₁ = (∑_{p ≤ n} log p/p) - e₂ + B_p` and `2 P₃ = (∑_{p ≤ n} log p/p) - e₂ - B_p`. -/
lemma two_P1_eq (n : ℕ) :
    2 * P1 n = RiemannLab.MertensFirst.primeMertensSum n - e2 n + Bp n ∧
    2 * P3 n = RiemannLab.MertensFirst.primeMertensSum n - e2 n - Bp n := by
  unfold P1 P3 e2 Bp RiemannLab.MertensFirst.primeMertensSum
  simp only [sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun p _ => ?_ <;> by_cases hp : p.Prime
  set_option linter.unusedTactic false in
  all_goals first
    | (simp only [hp, false_and, ite_false]
       have : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
       simp [this])
    | (rcases prime_mod_four hp with h | h | h
       · subst h; simp [chi_eq_if, Nat.prime_two]
       · have h2 : p ≠ 2 := by omega
         have hc : chi p = 1 := by rw [chi_eq_if]; simp [h]; omega
         simp [hp, h, h2, hc]
         all_goals ring
       · have h2 : p ≠ 2 := by omega
         have hc : chi p = -1 := by rw [chi_eq_if]; simp [h]; omega
         simp [hp, h, h2, hc]
         all_goals ring)

/-- The constant of the progression form. -/
def C1 : ℝ := (Real.log 4 + 4) / 2 + Real.log 2 / 4 + (CB + 2) / 2

/-- **Mertens' first theorem for primes `≡ 1 mod 4`** (explicit):
`|∑_{p ≤ n, p ≡ 1 (4)} log p / p - (1/2) log n| ≤ C₁` for `n ≥ 1`. -/
theorem abs_P1_sub_half_log_le {n : ℕ} (hn : 1 ≤ n) : |P1 n - Real.log n / 2| ≤ C1 := by
  obtain ⟨h1, -⟩ := two_P1_eq n
  obtain ⟨m0, m1⟩ := RiemannLab.MertensFirst.primeMertensSum_sub_log_mem hn
  obtain ⟨e0, e1⟩ := e2_mem n
  have hb := abs_le.1 (abs_Bp_le n)
  have : (3 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  rw [C1, abs_le]; constructor <;> linarith

/-- **Mertens' first theorem for primes `≡ 3 mod 4`** (explicit). -/
theorem abs_P3_sub_half_log_le {n : ℕ} (hn : 1 ≤ n) : |P3 n - Real.log n / 2| ≤ C1 := by
  obtain ⟨-, h3⟩ := two_P1_eq n
  obtain ⟨m0, m1⟩ := RiemannLab.MertensFirst.primeMertensSum_sub_log_mem hn
  obtain ⟨e0, e1⟩ := e2_mem n
  have hb := abs_le.1 (abs_Bp_le n)
  have : (3 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  rw [C1, abs_le]; constructor <;> linarith

/-- Numerical value: `C₁ ≤ 12`. -/
theorem C1_le_twelve : C1 ≤ 12 := by
  have hpi := Real.pi_gt_d2
  have hl2 := Real.log_two_lt_d9
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCB : CB ≤ 4 / 3.14 * (2 / 3 + 2 * (2 * 0.6931471808 + 4)) := by
    rw [CB]
    have hpos : 0 ≤ Real.log 3 / 3 + 2 * (Real.log 4 + 4) := by rw [hl4]; positivity
    calc 4 / π * (Real.log 3 / 3 + 2 * (Real.log 4 + 4))
        ≤ 4 / 3.14 * (Real.log 3 / 3 + 2 * (Real.log 4 + 4)) := by
          gcongr
      _ ≤ 4 / 3.14 * (2 / 3 + 2 * (2 * 0.6931471808 + 4)) := by
          rw [hl4]
          gcongr
  rw [C1, hl4]
  norm_num at hCB ⊢
  linarith

theorem abs_P1_sub_half_log_le_twelve {n : ℕ} (hn : 1 ≤ n) : |P1 n - Real.log n / 2| ≤ 12 :=
  (abs_P1_sub_half_log_le hn).trans C1_le_twelve

theorem abs_P3_sub_half_log_le_twelve {n : ℕ} (hn : 1 ≤ n) : |P3 n - Real.log n / 2| ≤ 12 :=
  (abs_P3_sub_half_log_le hn).trans C1_le_twelve

end RiemannLab.MertensAP4
