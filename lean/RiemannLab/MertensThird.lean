import Mathlib
import RiemannLab.MertensSecond

/-!
# Mertens' third theorem with explicit constants

CLASSICAL (Mertens 1874). Unconditional. This is not RH, GRH or `PickHypF`.

Let `P n = ∏_{p ≤ n} (1 - 1/p)⁻¹`. For every `n ≥ 2`, with the Mertens-second constants
`L = 1 - log log 2 - (3 + 1/log 2)/log 2` (`≈ -5.04`) and
`U = 1 - log log 2 + (log 4 + 4)/log 2` (`≈ 9.14`),
`L ≤ log P n - log log n = ∑_{p ≤ n} -log (1 - 1/p) - log log n ≤ U + 1`,
hence `exp L · log n ≤ P n ≤ exp (U + 1) · log n`,
`exp (-(U + 1)) / log n ≤ ∏_{p ≤ n} (1 - 1/p) ≤ exp (-L) / log n`,
`|log P n - log log n| ≤ 11`, and `log P n = log log n + O(1)`.

Proof: for real `p ≥ 2`, `0 ≤ -log (1 - 1/p) - 1/p ≤ 1/(p-1) - 1/p` (from `log y ≤ y - 1`
applied to `y = 1 - 1/p` and to `y = (1 - 1/p)⁻¹`), and `∑_{p ≤ n} (1/(p-1) - 1/p) ≤ 1 - 1/n ≤ 1`
by telescoping over all `2 ≤ k ≤ n`. Combine with Mertens' second theorem
`RiemannLab.MertensSecond.primeRecipSum_sub_loglog_mem`.

Mathlib has no Mertens third theorem (the Euler-product statements in
`Mathlib/NumberTheory/EulerProduct` concern convergent products, not `∏_{p ≤ n} (1 - 1/p)`).
-/

open Finset Real

namespace RiemannLab.MertensThird

open RiemannLab.MertensSecond (primeRecipSum primeRecipSum_sub_loglog_mem mertensSecond_consts_le)

/-- The Mertens product `P n = ∏_{p ≤ n} (1 - 1/p)⁻¹`. -/
noncomputable def mertensProd (n : ℕ) : ℝ :=
  ∏ p ∈ Ioc 0 n with p.Prime, (1 - (1 : ℝ) / p)⁻¹

/-- The logarithmic Euler sum `∑_{p ≤ n} -log (1 - 1/p)`. -/
noncomputable def primeLogEulerSum (n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime, -Real.log (1 - (1 : ℝ) / p)

/-- The telescoping majorant `∑_{p ≤ n} (1/(p-1) - 1/p)`. -/
noncomputable def eulerCorrSum (n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p)

/-- For real `p ≥ 2`: `0 ≤ -log (1 - 1/p) - 1/p ≤ 1/(p-1) - 1/p`. -/
theorem neg_log_one_sub_inv_mem {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ -Real.log (1 - 1 / p) - 1 / p ∧
      -Real.log (1 - 1 / p) - 1 / p ≤ 1 / (p - 1) - 1 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hy : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]; linarith
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h2
  have he : (1 - 1 / p)⁻¹ - 1 = 1 / (p - 1) := by
    field_simp
    ring
  rw [he] at h2
  constructor <;> linarith

/-- One-step recursion for `eulerCorrSum`. -/
theorem eulerCorrSum_succ (n : ℕ) :
    eulerCorrSum (n + 1) = eulerCorrSum n +
      if (n + 1).Prime then (1 : ℝ) / (((n : ℝ) + 1) - 1) - 1 / ((n : ℝ) + 1) else 0 := by
  unfold eulerCorrSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rfl

/-- Telescoping: `∑_{p ≤ n} (1/(p-1) - 1/p) ≤ 1 - 1/n` for `n ≥ 1`. -/
theorem eulerCorrSum_le {n : ℕ} (hn : 1 ≤ n) : eulerCorrSum n ≤ 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [eulerCorrSum, show (Ioc 0 1).filter Nat.Prime = ∅ by decide +kernel]
    simp
  | succ n hn ih =>
    rw [eulerCorrSum_succ]
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ((n : ℝ) + 1) - 1 = n := by ring
    rw [e]
    push_cast
    split_ifs
    · linarith
    · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / n :=
        one_div_le_one_div_of_le hnp (by linarith)
      linarith

/-- `0 ≤ ∑_{p ≤ n} -log (1 - 1/p) - ∑_{p ≤ n} 1/p ≤ 1` for `n ≥ 1`. -/
theorem primeLogEulerSum_sub_primeRecipSum_mem {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ primeLogEulerSum n - primeRecipSum n ∧ primeLogEulerSum n - primeRecipSum n ≤ 1 := by
  have hrw : primeLogEulerSum n - primeRecipSum n =
      ∑ p ∈ Ioc 0 n with p.Prime, (-Real.log (1 - (1 : ℝ) / p) - 1 / p) := by
    rw [primeLogEulerSum, primeRecipSum, ← Finset.sum_sub_distrib]
  have hmem : ∀ p ∈ (Ioc 0 n).filter Nat.Prime,
      0 ≤ -Real.log (1 - (1 : ℝ) / p) - 1 / p ∧
        -Real.log (1 - (1 : ℝ) / p) - 1 / p ≤ 1 / ((p : ℝ) - 1) - 1 / p := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact neg_log_one_sub_inv_mem h2
  have hT := eulerCorrSum_le hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [hrw]
  constructor
  · exact Finset.sum_nonneg fun p hp => (hmem p hp).1
  · calc _ ≤ eulerCorrSum n := Finset.sum_le_sum fun p hp => (hmem p hp).2
      _ ≤ 1 := by linarith

/-- The Mertens product is positive. -/
theorem mertensProd_pos (n : ℕ) : 0 < mertensProd n := by
  unfold mertensProd
  refine Finset.prod_pos fun p hp => inv_pos.mpr ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

/-- `log P n = ∑_{p ≤ n} -log (1 - 1/p)`. -/
theorem log_mertensProd (n : ℕ) : Real.log (mertensProd n) = primeLogEulerSum n := by
  unfold mertensProd primeLogEulerSum
  rw [Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ => Real.log_inv _
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    refine inv_ne_zero (ne_of_gt ?_)
    rw [sub_pos, div_lt_one (by linarith)]; linarith

/-- **Mertens' third theorem** (logarithmic form, explicit): for `n ≥ 2`,
`L ≤ ∑_{p ≤ n} -log (1 - 1/p) - log log n ≤ U + 1` with
`L = 1 - log log 2 - (3 + 1/log 2)/log 2`, `U = 1 - log log 2 + (log 4 + 4)/log 2`. -/
theorem primeLogEulerSum_sub_loglog_mem {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 ≤
        primeLogEulerSum n - Real.log (Real.log n) ∧
      primeLogEulerSum n - Real.log (Real.log n) ≤
        2 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 := by
  obtain ⟨h1, h2⟩ := primeRecipSum_sub_loglog_mem hn
  obtain ⟨e1, e2⟩ := primeLogEulerSum_sub_primeRecipSum_mem (show 1 ≤ n by omega)
  constructor <;> linarith

/-- **Mertens' third theorem** (explicit): for `n ≥ 2`, `L ≤ log P n - log log n ≤ U + 1`. -/
theorem log_mertensProd_sub_loglog_mem {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 ≤
        Real.log (mertensProd n) - Real.log (Real.log n) ∧
      Real.log (mertensProd n) - Real.log (Real.log n) ≤
        2 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 := by
  rw [log_mertensProd]
  exact primeLogEulerSum_sub_loglog_mem hn

/-- **Mertens' third theorem** (multiplicative form): for `n ≥ 2`,
`exp L · log n ≤ ∏_{p ≤ n} (1 - 1/p)⁻¹ ≤ exp (U + 1) · log n`. -/
theorem mertensProd_mem {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2) * Real.log n ≤
        mertensProd n ∧
      mertensProd n ≤
        Real.exp (2 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2) * Real.log n := by
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hP := mertensProd_pos n
  obtain ⟨h1, h2⟩ := log_mertensProd_sub_loglog_mem hn
  have key : mertensProd n =
      Real.exp (Real.log (mertensProd n) - Real.log (Real.log n)) * Real.log n := by
    rw [Real.exp_sub, Real.exp_log hP, Real.exp_log ha, div_mul_cancel₀ _ ha.ne']
  constructor
  · rw [key]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) ha.le
  · rw [key]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) ha.le

/-- **Mertens' third theorem** (inverse form): for `n ≥ 2`,
`exp (-(U + 1)) / log n ≤ ∏_{p ≤ n} (1 - 1/p) ≤ exp (-L) / log n`. -/
theorem mertensProd_inv_mem {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(2 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2)) / Real.log n ≤
        ∏ p ∈ Ioc 0 n with p.Prime, (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ Ioc 0 n with p.Prime, (1 - (1 : ℝ) / p) ≤
        Real.exp (-(1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2)) /
          Real.log n := by
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hP := mertensProd_pos n
  have hinv : ∏ p ∈ Ioc 0 n with p.Prime, (1 - (1 : ℝ) / p) = (mertensProd n)⁻¹ := by
    rw [mertensProd, Finset.prod_inv_distrib, inv_inv]
  obtain ⟨h1, h2⟩ := mertensProd_mem hn
  have e1 : ∀ A : ℝ, Real.exp (-A) / Real.log n = (Real.exp A * Real.log n)⁻¹ := by
    intro A
    rw [Real.exp_neg, mul_inv, div_eq_mul_inv]
  rw [hinv, e1, e1]
  constructor
  · exact inv_anti₀ hP h2
  · exact inv_anti₀ (by positivity) h1

/-- Numerical form of the constants: `-10 ≤ L` and `U + 1 ≤ 11`. -/
theorem mertensThird_consts_le :
    -10 ≤ 1 - Real.log (Real.log 2) - (3 + 1 / Real.log 2) / Real.log 2 ∧
      2 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2 ≤ 11 := by
  obtain ⟨c1, c2⟩ := mertensSecond_consts_le
  constructor <;> linarith

/-- Clean corollary: `|log P n - log log n| ≤ 11` for `n ≥ 2`. -/
theorem abs_log_mertensProd_sub_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (mertensProd n) - Real.log (Real.log n)| ≤ 11 := by
  obtain ⟨h1, h2⟩ := log_mertensProd_sub_loglog_mem hn
  obtain ⟨c1, c2⟩ := mertensThird_consts_le
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic form: `log ∏_{p ≤ n} (1 - 1/p)⁻¹ = log log n + O(1)`. -/
theorem log_mertensProd_sub_loglog_isBigO :
    (fun n : ℕ => Real.log (mertensProd n) - Real.log (Real.log n)) =O[Filter.atTop]
      (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 11 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_log_mertensProd_sub_loglog_le hn

end RiemannLab.MertensThird
