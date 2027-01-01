import Mathlib
import RiemannLab.MertensPrimeTail

/-!
# Mertens' first theorem, von Mangoldt form, with explicit constants

CLASSICAL (Mertens 1874). Unconditional. This is not RH, GRH or `PickHypF`.

For every `n ≥ 1`,
`-1 ≤ ∑_{d ≤ n} Λ(d)/d - log n ≤ log 4 + 4`.

Proof: Legendre's identity `log n! = ∑_{d ≤ n} Λ(d) ⌊n/d⌋` (from `∑_{d ∣ m} Λ(d) = log m`),
the bounds `n log n - n ≤ log n! ≤ n log n` (from `n^n/n! ≤ eⁿ` and `n! ≤ nⁿ`), and
Chebyshev's bound `ψ(n) ≤ (log 4 + 4) n` (Mathlib) for the fractional parts.

Prime form (`primeMertensSum_sub_log_mem`): `-3 ≤ ∑_{p ≤ n} log p / p - log n ≤ log 4 + 4`,
using the prime-power tail bound `0 ≤ ∑ Λ(d)/d - ∑ log p / p ≤ 2` of `MertensPrimeTail`.
-/

open Finset Real ArithmeticFunction
open scoped Nat

namespace RiemannLab.MertensFirst

/-- `log n! = ∑_{m ≤ n} log m` (Mathlib's `Real.sum_log_eq_log_factorial` in `Ioc` form). -/
theorem log_factorial_eq_sum_log (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le k), add_comm]

/-- Legendre's identity in von Mangoldt form: `log n! = ∑_{d ≤ n} Λ(d) ⌊n/d⌋`. -/
theorem log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_log]
  have hdiv : ∀ m ∈ Ioc 0 n, Real.log m = ∑ d ∈ Ioc 0 n, if d ∣ m then Λ d else 0 := by
    intro m hm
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
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

/-- `log n! ≤ n log n`. -/
theorem log_factorial_le (n : ℕ) : Real.log (n ! : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

/-- `n log n - n ≤ log n!` (compare Mathlib's `Real.le_sum_log_nat`). -/
theorem le_log_factorial (n : ℕ) : n * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n ! := by positivity
  have hp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have h2 : Real.log ((n : ℝ) ^ n / n !) ≤ n := by
    calc Real.log ((n : ℝ) ^ n / n !) ≤ Real.log (Real.exp n) :=
          Real.log_le_log (div_pos hp hf) h
      _ = n := Real.log_exp _
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow] at h2
  linarith

/-- The Mertens sum `∑_{d ≤ n} Λ(d)/d`. -/
noncomputable def mertensSum (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

/-- `n · ∑ Λ(d)/d - log n! = ∑ Λ(d) {n/d} ∈ [0, ψ(n)]`. -/
theorem mul_mertensSum_sub_log_factorial_mem (n : ℕ) :
    0 ≤ n * mertensSum n - Real.log (n ! : ℝ) ∧
      n * mertensSum n - Real.log (n ! : ℝ) ≤ ∑ d ∈ Ioc 0 n, Λ d := by
  have hrw : n * mertensSum n - Real.log (n ! : ℝ) =
      ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) := by
    rw [log_factorial_eq_sum_vonMangoldt, mertensSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hrw]
  have hfrac : ∀ d ∈ Ioc 0 n, 0 ≤ (n : ℝ) / d - ((n / d : ℕ) : ℝ) ∧
      (n : ℝ) / d - ((n / d : ℕ) : ℝ) ≤ 1 := by
    intro d _
    refine ⟨sub_nonneg.mpr (Nat.cast_div_le), ?_⟩
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    have := Nat.lt_floor_add_one ((n : ℝ) / d)
    linarith
  constructor
  · exact Finset.sum_nonneg fun d hd => mul_nonneg vonMangoldt_nonneg (hfrac d hd).1
  · refine Finset.sum_le_sum fun d hd => ?_
    calc Λ d * ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) ≤ Λ d * 1 :=
          mul_le_mul_of_nonneg_left (hfrac d hd).2 vonMangoldt_nonneg
      _ = Λ d := mul_one _

/-- Chebyshev: `∑_{d ≤ n} Λ(d) ≤ (log 4 + 4) n` (Mathlib's `Chebyshev.psi_le_const_mul_self`,
`Chebyshev.sum_range_vonMangoldt_le`, in `Ioc` form). -/
theorem sum_vonMangoldt_le (n : ℕ) : ∑ d ∈ Ioc 0 n, Λ d ≤ (Real.log 4 + 4) * n := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  rwa [Chebyshev.psi, Nat.floor_natCast] at h

/-- **Mertens' first theorem** (von Mangoldt form, explicit):
for `n ≥ 1`, `-1 ≤ ∑_{d ≤ n} Λ(d)/d - log n ≤ log 4 + 4`. -/
theorem mertensSum_sub_log_mem {n : ℕ} (hn : 1 ≤ n) :
    -1 ≤ mertensSum n - Real.log n ∧ mertensSum n - Real.log n ≤ Real.log 4 + 4 := by
  obtain ⟨h0, h1⟩ := mul_mertensSum_sub_log_factorial_mem n
  have hψ := sum_vonMangoldt_le n
  have hu := log_factorial_le n
  have hl := le_log_factorial n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · -- n S ≥ log n! ≥ n log n - n
    have : (n : ℝ) * (-1) ≤ n * (mertensSum n - Real.log n) := by nlinarith
    exact le_of_mul_le_mul_left this hnpos
  · have : (n : ℝ) * (mertensSum n - Real.log n) ≤ n * (Real.log 4 + 4) := by nlinarith
    exact le_of_mul_le_mul_left this hnpos

/-- Absolute-value form: `|∑_{d ≤ n} Λ(d)/d - log n| ≤ log 4 + 4` for `n ≥ 1`. -/
theorem abs_mertensSum_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    |mertensSum n - Real.log n| ≤ Real.log 4 + 4 := by
  obtain ⟨h0, h1⟩ := mertensSum_sub_log_mem hn
  have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Real-variable form: for real `x ≥ 1`, with `S(x) = ∑_{d ≤ x} Λ(d)/d`,
`-1 - log 2 ≤ S(x) - log x ≤ log 4 + 4`. -/
theorem mertensSum_floor_sub_log_mem {x : ℝ} (hx : 1 ≤ x) :
    -1 - Real.log 2 ≤ mertensSum ⌊x⌋₊ - Real.log x ∧
      mertensSum ⌊x⌋₊ - Real.log x ≤ Real.log 4 + 4 := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  obtain ⟨h0, h1⟩ := mertensSum_sub_log_mem hfl
  have hflr : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog1 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hle
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log (⌊x⌋₊ : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  constructor <;> linarith

/-- Asymptotic form: `∑_{d ≤ n} Λ(d)/d = log n + O(1)`. -/
theorem mertensSum_sub_log_isBigO :
    (fun n : ℕ => mertensSum n - Real.log n) =O[Filter.atTop] (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa using abs_mertensSum_sub_log_le hn

/-- The prime Mertens sum `∑_{p ≤ n} log p / p`. -/
noncomputable def primeMertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (p : ℝ)

/-- **Mertens' first theorem** (prime form, explicit):
for `n ≥ 1`, `-3 ≤ ∑_{p ≤ n} log p / p - log n ≤ log 4 + 4`. -/
theorem primeMertensSum_sub_log_mem {n : ℕ} (hn : 1 ≤ n) :
    -3 ≤ primeMertensSum n - Real.log n ∧ primeMertensSum n - Real.log n ≤ Real.log 4 + 4 := by
  obtain ⟨h0, h1⟩ := mertensSum_sub_log_mem hn
  have t1 := RiemannLab.MertensPrimeTail.sum_vonMangoldt_div_sub_primes_le n
  have t0 := RiemannLab.MertensPrimeTail.sum_vonMangoldt_div_sub_primes_nonneg n
  rw [← mertensSum] at t0 t1
  rw [primeMertensSum]
  constructor <;> linarith

/-- Asymptotic prime form: `∑_{p ≤ n} log p / p = log n + O(1)`. -/
theorem primeMertensSum_sub_log_isBigO :
    (fun n : ℕ => primeMertensSum n - Real.log n) =O[Filter.atTop] (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨h0, h1⟩ := primeMertensSum_sub_log_mem hn
  have : (3 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  simp only [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end RiemannLab.MertensFirst
