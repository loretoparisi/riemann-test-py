import Mathlib
import RiemannLab.MertensFirst

/-!
# Mertens' second theorem with explicit constants

CLASSICAL (Mertens 1874). Unconditional. This is not RH, GRH or `PickHypF`.

For every `n ≥ 2`,
`1 - log log 2 - (3 + 1 / log 2) / log 2 ≤ ∑_{p ≤ n} 1/p - log log n ≤ 1 - log log 2 + (log 4 + 4) / log 2`
(numerically `≈ -5.04` and `≈ 9.14`), hence `|∑_{p ≤ n} 1/p - log log n| ≤ 10`.

Proof: discrete Abel summation against Mertens' first theorem (prime form,
`RiemannLab.MertensFirst.primeMertensSum_sub_log_mem`: `A n - log n ∈ [-3, log 4 + 4]`, where
`A n = ∑_{p ≤ n} log p / p`). With `S n = ∑_{p ≤ n} 1/p` and `G n = S n - A n / log n`, one has
`G (n+1) = G n + A n (1/log n - 1/log (n+1))` (the increment of `S` at `n + 1` is the increment
of `A` divided by `log (n + 1)`) and `G 2 = 0`. Writing `A n = log n + R n`, the `R`-part has
nonnegative weights `1/log n - 1/log (n+1)` telescoping to at most `1/log 2`; the log-part
`1 - log n / log (n+1)` is compared with `log log (n+1) - log log n` through
`1 - 1/y ≤ log y ≤ y - 1`, with error at most `(log (1 + 1/n))² / log² 2 ≤ 2 (1/n - 1/(n+1)) / log² 2`.
Everything is proved by induction on `n ≥ 2`.

Mathlib has only the weaker divergence statement `not_summable_one_div_on_primes`
(`Mathlib/NumberTheory/SumPrimeReciprocals.lean`); it has no Mertens second theorem.
-/

open Finset Real

namespace RiemannLab.MertensSecond

open RiemannLab.MertensFirst (primeMertensSum primeMertensSum_sub_log_mem)

/-- The prime reciprocal sum `∑_{p ≤ n} 1/p`. -/
noncomputable def primeRecipSum (n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime, (1 : ℝ) / p

/-- One-step recursion for `primeRecipSum`. -/
theorem primeRecipSum_succ (n : ℕ) :
    primeRecipSum (n + 1) =
      primeRecipSum n + if (n + 1).Prime then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
  unfold primeRecipSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rfl

/-- One-step recursion for `primeMertensSum`. -/
theorem primeMertensSum_succ (n : ℕ) :
    primeMertensSum (n + 1) =
      primeMertensSum n +
        if (n + 1).Prime then Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) else 0 := by
  unfold primeMertensSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rfl

/-- The Abel-summation remainder `G n = S n - A n / log n`. -/
noncomputable def abelRem (n : ℕ) : ℝ :=
  primeRecipSum n - primeMertensSum n / Real.log n

/-- `G 2 = 0`. -/
theorem abelRem_two : abelRem 2 = 0 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hS : primeRecipSum 2 = 1 / 2 := by
    rw [primeRecipSum_succ, primeRecipSum_succ]
    simp [primeRecipSum, Nat.prime_two]
    norm_num
  have hA : primeMertensSum 2 = Real.log 2 / 2 := by
    rw [primeMertensSum_succ, primeMertensSum_succ]
    simp [primeMertensSum, Nat.prime_two]
    norm_num
  rw [abelRem, hS, hA]
  push_cast
  field_simp
  ring

/-- One-step identity: `G (n+1) = G n + A n (1/log n - 1/log (n+1))` for `n ≥ 1`. -/
theorem abelRem_succ {n : ℕ} (hn : 1 ≤ n) :
    abelRem (n + 1) = abelRem n +
      primeMertensSum n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
  have hb : Real.log ((n : ℝ) + 1) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (Real.log_pos this).ne'
  have hS := primeRecipSum_succ n
  have hA := primeMertensSum_succ n
  have hinc : primeRecipSum (n + 1) - primeRecipSum n =
      (primeMertensSum (n + 1) - primeMertensSum n) / Real.log ((n : ℝ) + 1) := by
    rw [hS, hA]
    split_ifs
    · field_simp
      ring
    · simp
  unfold abelRem
  push_cast
  have : primeRecipSum (n + 1) = primeRecipSum n +
      (primeMertensSum (n + 1) - primeMertensSum n) / Real.log ((n : ℝ) + 1) := by
    linarith
  rw [this]
  ring

/-- `1 - a/b ≤ log b - log a ≤ b/a - 1` and the gap `(b/a - 1) - (1 - a/b) = (b-a)²/(ab)`. -/
theorem log_sub_log_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log b - Real.log a ∧
      Real.log b - Real.log a - (1 - a / b) ≤ (b - a) ^ 2 / (a * b) := by
  have hy : 0 < b / a := div_pos hb ha
  rw [← Real.log_div hb.ne' ha.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hy
  have h2 := Real.log_le_sub_one_of_pos hy
  rw [inv_div] at h1
  refine ⟨h1, ?_⟩
  have : (b - a) ^ 2 / (a * b) = (b / a - 1) - (1 - a / b) := by
    field_simp
  rw [this]
  linarith

/-- `log (n+1) - log n ≤ 1/n` for `n ≥ 1`. -/
theorem log_succ_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hnr.ne']
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  linarith

/-- Step error of the log-part: for `n ≥ 2`, with `a = log n`, `b = log (n+1)`,
`0 ≤ (log b - log a) - (1 - a/b) ≤ 2 (1/n - 1/(n+1)) / log² 2`. -/
theorem loglog_step_mem {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.log n / Real.log ((n : ℝ) + 1) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) ∧
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) -
          (1 - Real.log n / Real.log ((n : ℝ) + 1)) ≤
        2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) / Real.log 2 ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hab : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have ha : 0 < Real.log n := lt_of_lt_of_le hl2 ha2
  have hb : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le ha hab
  obtain ⟨h1, h2⟩ := log_sub_log_mem ha hb
  refine ⟨h1, le_trans h2 ?_⟩
  set a := Real.log n
  set b := Real.log ((n : ℝ) + 1)
  have hd : b - a ≤ 1 / n := log_succ_sub_log_le (by omega)
  have hd0 : 0 ≤ b - a := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  -- (b-a)² ≤ 1/n² ≤ 2 (1/n - 1/(n+1))
  have hsq : (b - a) ^ 2 ≤ 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    have e : 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp; ring
    rw [e]
    have h1n : (b - a) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    have : (1 / (n : ℝ)) ^ 2 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hab2 : Real.log 2 ^ 2 ≤ a * b := by
    rw [sq]; exact mul_le_mul ha2 (le_trans ha2 hab) hl2.le ha.le
  calc (b - a) ^ 2 / (a * b) ≤ (b - a) ^ 2 / Real.log 2 ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hab2
    _ ≤ 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) / Real.log 2 ^ 2 :=
        div_le_div_of_nonneg_right hsq (by positivity)

/-- The Abel remainder bounds, by induction on `n ≥ 2`:
`log log n - log log 2 - 3 (1/log 2 - 1/log n) - (1 - 2/n)/log² 2 ≤ G n` and
`G n ≤ log log n - log log 2 + (log 4 + 4) (1/log 2 - 1/log n)`. -/
theorem abelRem_mem {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log n) - Real.log (Real.log 2) - 3 * (1 / Real.log 2 - 1 / Real.log n) -
        (1 - 2 / (n : ℝ)) / Real.log 2 ^ 2 ≤ abelRem n ∧
      abelRem n ≤ Real.log (Real.log n) - Real.log (Real.log 2) +
        (Real.log 4 + 4) * (1 / Real.log 2 - 1 / Real.log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [abelRem_two]
    norm_num
  | succ n hn ih =>
    obtain ⟨ihl, ihu⟩ := ih
    rw [abelRem_succ (by omega)]
    push_cast
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hab : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have ha : 0 < Real.log n := lt_of_lt_of_le hl2 ha2
    have hb : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le ha hab
    obtain ⟨hs1, hs2⟩ := loglog_step_mem hn
    obtain ⟨hR1, hR2⟩ := primeMertensSum_sub_log_mem (show 1 ≤ n by omega)
    set a := Real.log n
    set b := Real.log ((n : ℝ) + 1)
    set A := primeMertensSum n
    have hw : 0 ≤ 1 / a - 1 / b := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
    have hsplit : A * (1 / a - 1 / b) = (1 - a / b) + (A - a) * (1 / a - 1 / b) := by
      field_simp
      ring
    have hRu : (A - a) * (1 / a - 1 / b) ≤ (Real.log 4 + 4) * (1 / a - 1 / b) :=
      mul_le_mul_of_nonneg_right hR2 hw
    have hRl : (-3) * (1 / a - 1 / b) ≤ (A - a) * (1 / a - 1 / b) :=
      mul_le_mul_of_nonneg_right hR1 hw
    have hnp : (0 : ℝ) < n := by linarith
    have he : (1 - 2 / ((n : ℝ) + 1)) = (1 - 2 / (n : ℝ)) + 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      field_simp; ring
    have he' : (1 - 2 / ((n : ℝ) + 1)) / Real.log 2 ^ 2 = (1 - 2 / (n : ℝ)) / Real.log 2 ^ 2 +
        2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) / Real.log 2 ^ 2 := by
      rw [he, add_div]
    rw [hsplit, he']
    constructor <;> linarith

/-- `S n - log log n = G n + 1 + (A n - log n)/log n` for `n ≥ 2`. -/
theorem primeRecipSum_sub_loglog_eq {n : ℕ} (hn : 2 ≤ n) :
    primeRecipSum n - Real.log (Real.log n) =
      abelRem n + 1 + (primeMertensSum n - Real.log n) / Real.log n - Real.log (Real.log n) := by
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold abelRem
  field_simp
  ring

/-- **Mertens' second theorem** (explicit): for `n ≥ 2`,
`1 - log log 2 - (3 + 1/log 2)/log 2 ≤ ∑_{p ≤ n} 1/p - log log n ≤ 1 - log log 2 + (log 4 + 4)/log 2`. -/
theorem primeRecipSum_sub_loglog_mem {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 ≤
        primeRecipSum n - Real.log (Real.log n) ∧
      primeRecipSum n - Real.log (Real.log n) ≤
        1 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have ha : 0 < Real.log n := lt_of_lt_of_le hl2 ha2
  obtain ⟨hG1, hG2⟩ := abelRem_mem hn
  obtain ⟨hR1, hR2⟩ := primeMertensSum_sub_log_mem (show 1 ≤ n by omega)
  rw [primeRecipSum_sub_loglog_eq hn]
  have hru : (primeMertensSum n - Real.log n) / Real.log n ≤ (Real.log 4 + 4) / Real.log n :=
    div_le_div_of_nonneg_right hR2 ha.le
  have hrl : (-3) / Real.log n ≤ (primeMertensSum n - Real.log n) / Real.log n :=
    div_le_div_of_nonneg_right hR1 ha.le
  have hnp : (0 : ℝ) < n := by linarith
  have h2n : 0 ≤ 2 / (n : ℝ) := by positivity
  have hsq : (1 - 2 / (n : ℝ)) / Real.log 2 ^ 2 ≤ 1 / Real.log 2 ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : (3 + 1 / Real.log 2) / Real.log 2 = 3 / Real.log 2 + 1 / Real.log 2 ^ 2 := by
    field_simp
  have e2 : (Real.log 4 + 4) * (1 / Real.log 2 - 1 / Real.log n) =
      (Real.log 4 + 4) / Real.log 2 - (Real.log 4 + 4) / Real.log n := by ring
  have e3 : 3 * (1 / Real.log 2 - 1 / Real.log n) = 3 / Real.log 2 - 3 / Real.log n := by ring
  have e4 : (-3) / Real.log n = -(3 / Real.log n) := by ring
  rw [e1]
  rw [e2] at hG2
  rw [e3] at hG1
  rw [e4] at hrl
  constructor <;> linarith

/-- Numerical form of the constants: `-10 ≤ L` and `U ≤ 10`. -/
theorem mertensSecond_consts_le :
    -10 ≤ 1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 ∧
      1 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 ≤ 10 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := by linarith
  have hll0 : Real.log (Real.log 2) < 0 := Real.log_neg hpos (by linarith)
  have hll1 := Real.one_sub_inv_le_log_of_pos hpos
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  set t := 1 / Real.log 2 with ht
  have htinv : (Real.log 2)⁻¹ = t := by rw [ht, one_div]
  have htb : t ≤ 1.45 := by
    rw [ht, div_le_iff₀ hpos]; linarith
  have ht0 : 0 < t := by positivity
  have e1 : (3 + t) / Real.log 2 = (3 + t) * t := by rw [ht]; ring
  have e2 : (Real.log 4 + 4) / Real.log 2 = 2 + 4 * t := by
    rw [h4, ht]; field_simp
  rw [e1, e2]
  rw [htinv] at hll1
  constructor <;> nlinarith

/-- Clean corollary: `|∑_{p ≤ n} 1/p - log log n| ≤ 10` for `n ≥ 2`. -/
theorem abs_primeRecipSum_sub_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |primeRecipSum n - Real.log (Real.log n)| ≤ 10 := by
  obtain ⟨h1, h2⟩ := primeRecipSum_sub_loglog_mem hn
  obtain ⟨c1, c2⟩ := mertensSecond_consts_le
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic form: `∑_{p ≤ n} 1/p = log log n + O(1)`. -/
theorem primeRecipSum_sub_loglog_isBigO :
    (fun n : ℕ => primeRecipSum n - Real.log (Real.log n)) =O[Filter.atTop]
      (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_primeRecipSum_sub_loglog_le hn

/-- Real-variable form: for real `x ≥ 2`,
`L - log 2 ≤ ∑_{p ≤ x} 1/p - log log x ≤ U` with the constants of `primeRecipSum_sub_loglog_mem`. -/
theorem primeRecipSum_floor_sub_loglog_mem {x : ℝ} (hx : 2 ≤ x) :
    1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 - Real.log 2 ≤
        primeRecipSum ⌊x⌋₊ - Real.log (Real.log x) ∧
      primeRecipSum ⌊x⌋₊ - Real.log (Real.log x) ≤
        1 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 := by
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  obtain ⟨h0, h1⟩ := primeRecipSum_sub_loglog_mem hfl
  have hflr : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlf : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_le_log (by norm_num) hflr
  have hlf0 : 0 < Real.log (⌊x⌋₊ : ℝ) := lt_of_lt_of_le hl2 hlf
  have hlog1 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hle
  -- log x ≤ log 2 + log ⌊x⌋ ≤ 2 log ⌊x⌋
  have hlog2 : Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
    have : Real.log x ≤ Real.log 2 + Real.log (⌊x⌋₊ : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hll1 : Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlf0 hlog1
  have hll2 : Real.log (Real.log x) ≤ Real.log 2 + Real.log (Real.log (⌊x⌋₊ : ℝ)) := by
    rw [← Real.log_mul (by norm_num) hlf0.ne']
    exact Real.log_le_log (by linarith) hlog2
  constructor <;> linarith

end RiemannLab.MertensSecond
