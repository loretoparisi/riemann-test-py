import Mathlib
import RiemannLab.MertensThird
import RiemannLab.MertensSecondAP4

/-!
# Mertens' third theorem in the progressions mod 4, with explicit constants

CLASSICAL (Mertens 1874; Dirichlet's method). Unconditional. This is not RH, GRH or `PickHypF`,
and it contains no information about zeros of `L(s, χ₋₄)`; the only analytic input, through
`RiemannLab.MertensAP4`, is `L(1, χ₋₄) = π/4`.

For `a ∈ {1, 3}` let `P_a n = ∏_{p ≤ n, p ≡ a (mod 4)} (1 - 1/p)⁻¹`. For every `n ≥ 2`,
`-19 ≤ log P_a n - (1/2) log log n ≤ 20` (`logEulerAP1_sub_half_loglog_mem`, `..3..`), hence
`exp (-19) · √(log n) ≤ P_a n ≤ exp 20 · √(log n)` (`prodAP1_mem`, `prodAP3_mem`),
`|log P_a n - (1/2) log log n| ≤ 20`, `log P_a n = (1/2) log log n + O(1)`, and
`P_a n → ∞`, `∏_{p ≤ n, p ≡ a (4)} (1 - 1/p) → 0`.

Proof: for each prime `p`, `0 ≤ -log (1 - 1/p) - 1/p ≤ 1/(p-1) - 1/p`
(`MertensThird.neg_log_one_sub_inv_mem`); summing over the primes `p ≡ a (4)` up to `n`, a
subset of all primes up to `n`, the correction lies in `[0, MertensThird.eulerCorrSum n] ⊆ [0, 1]`.
Combine with Mertens' second theorem mod 4 (`MertensSecondAP4.abs_R1_sub_half_loglog_le`,
`..._R3_...`: `|∑_{p ≤ n, p ≡ a (4)} 1/p - (1/2) log log n| ≤ 19`). The general statement
`logEulerAP_sub_half_loglog_mem_of` takes any residue `a` and any such bound `C`.
-/

open Finset Real

namespace RiemannLab.MertensThirdAP4

open RiemannLab.MertensThird (eulerCorrSum eulerCorrSum_le neg_log_one_sub_inv_mem)
open RiemannLab.MertensSecondAP4 (R abs_R1_sub_half_loglog_le abs_R3_sub_half_loglog_le)

/-- `P_a n = ∏_{p ≤ n, p ≡ a mod 4} (1 - 1/p)⁻¹`. -/
noncomputable def prodAP (a n : ℕ) : ℝ :=
  ∏ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, (1 - (1 : ℝ) / p)⁻¹

/-- `∑_{p ≤ n, p ≡ a mod 4} -log (1 - 1/p)`. -/
noncomputable def logEulerAP (a n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, -Real.log (1 - (1 : ℝ) / p)

theorem one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (1 : ℝ) / p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

theorem prodAP_pos (a n : ℕ) : 0 < prodAP a n :=
  Finset.prod_pos fun _ hp => inv_pos.mpr (one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2.1)

/-- `log P_a n = ∑_{p ≤ n, p ≡ a (4)} -log (1 - 1/p)`. -/
theorem log_prodAP (a n : ℕ) : Real.log (prodAP a n) = logEulerAP a n := by
  unfold prodAP logEulerAP
  rw [Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ => Real.log_inv _
  · intro p hp
    exact inv_ne_zero (ne_of_gt (one_sub_inv_prime_pos (Finset.mem_filter.mp hp).2.1))

theorem prodAP_eq_exp (a n : ℕ) : prodAP a n = Real.exp (logEulerAP a n) := by
  rw [← log_prodAP, Real.exp_log (prodAP_pos a n)]

/-- The Euler correction: `0 ≤ ∑_{p ≤ n, p ≡ a (4)} (-log (1 - 1/p) - 1/p) ≤ 1` for `n ≥ 1`. -/
theorem logEulerAP_sub_R_mem (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ logEulerAP a n - R a n ∧ logEulerAP a n - R a n ≤ 1 := by
  have hrw : logEulerAP a n - R a n =
      ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, (-Real.log (1 - (1 : ℝ) / p) - 1 / p) := by
    rw [logEulerAP, R, ← Finset.sum_sub_distrib]
  have hmem : ∀ p ∈ (Ioc 0 n).filter Nat.Prime,
      0 ≤ -Real.log (1 - (1 : ℝ) / p) - 1 / p ∧
        -Real.log (1 - (1 : ℝ) / p) - 1 / p ≤ 1 / ((p : ℝ) - 1) - 1 / p := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact neg_log_one_sub_inv_mem h2
  have hsub : (Ioc 0 n).filter (fun p => p.Prime ∧ p % 4 = a) ⊆ (Ioc 0 n).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hT := eulerCorrSum_le hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [hrw]
  constructor
  · exact Finset.sum_nonneg fun p hp => (hmem p (hsub hp)).1
  · calc _ ≤ ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, (1 / ((p : ℝ) - 1) - 1 / p) :=
          Finset.sum_le_sum fun p hp => (hmem p (hsub hp)).2
      _ ≤ eulerCorrSum n := by
          unfold eulerCorrSum
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun p hp _ => le_trans (hmem p hp).1 (hmem p hp).2
      _ ≤ 1 := by linarith

/-- **General form.** If `|R_a m - (1/2) log log m| ≤ C` for all `m ≥ 2`, then for `n ≥ 2`,
`-C ≤ log P_a n - (1/2) log log n ≤ C + 1`. -/
theorem logEulerAP_sub_half_loglog_mem_of (a : ℕ) {C : ℝ}
    (hC : ∀ m : ℕ, 2 ≤ m → |R a m - Real.log (Real.log m) / 2| ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    -C ≤ logEulerAP a n - Real.log (Real.log n) / 2 ∧
      logEulerAP a n - Real.log (Real.log n) / 2 ≤ C + 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (hC n hn)
  obtain ⟨e1, e2⟩ := logEulerAP_sub_R_mem a (by omega : 1 ≤ n)
  constructor <;> linarith

/-- **Mertens' third theorem for `p ≡ 1 (mod 4)`** (logarithmic form): for `n ≥ 2`,
`-19 ≤ ∑_{p ≤ n, p ≡ 1 (4)} -log (1 - 1/p) - (1/2) log log n ≤ 20`. -/
theorem logEulerAP1_sub_half_loglog_mem {n : ℕ} (hn : 2 ≤ n) :
    -19 ≤ logEulerAP 1 n - Real.log (Real.log n) / 2 ∧
      logEulerAP 1 n - Real.log (Real.log n) / 2 ≤ 20 := by
  have := logEulerAP_sub_half_loglog_mem_of 1 (fun _ hm => abs_R1_sub_half_loglog_le hm) hn
  norm_num at this ⊢
  exact this

/-- **Mertens' third theorem for `p ≡ 3 (mod 4)`** (logarithmic form): for `n ≥ 2`,
`-19 ≤ ∑_{p ≤ n, p ≡ 3 (4)} -log (1 - 1/p) - (1/2) log log n ≤ 20`. -/
theorem logEulerAP3_sub_half_loglog_mem {n : ℕ} (hn : 2 ≤ n) :
    -19 ≤ logEulerAP 3 n - Real.log (Real.log n) / 2 ∧
      logEulerAP 3 n - Real.log (Real.log n) / 2 ≤ 20 := by
  have := logEulerAP_sub_half_loglog_mem_of 3 (fun _ hm => abs_R3_sub_half_loglog_le hm) hn
  norm_num at this ⊢
  exact this

theorem abs_log_prodAP1_sub_half_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (prodAP 1 n) - Real.log (Real.log n) / 2| ≤ 20 := by
  obtain ⟨h1, h2⟩ := logEulerAP1_sub_half_loglog_mem hn
  rw [log_prodAP, abs_le]; constructor <;> linarith

theorem abs_log_prodAP3_sub_half_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (prodAP 3 n) - Real.log (Real.log n) / 2| ≤ 20 := by
  obtain ⟨h1, h2⟩ := logEulerAP3_sub_half_loglog_mem hn
  rw [log_prodAP, abs_le]; constructor <;> linarith

/-- `√x = exp ((log x)/2)` for `x > 0`. -/
theorem sqrt_eq_exp_half_log {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- Product form from a logarithmic two-sided bound. -/
theorem prodAP_mem_of {a n : ℕ} (hn : 2 ≤ n) {L U : ℝ}
    (h : L ≤ logEulerAP a n - Real.log (Real.log n) / 2 ∧
      logEulerAP a n - Real.log (Real.log n) / 2 ≤ U) :
    Real.exp L * Real.sqrt (Real.log n) ≤ prodAP a n ∧
      prodAP a n ≤ Real.exp U * Real.sqrt (Real.log n) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  rw [sqrt_eq_exp_half_log hlog, prodAP_eq_exp, ← Real.exp_add, ← Real.exp_add]
  obtain ⟨h1, h2⟩ := h
  constructor <;> exact Real.exp_le_exp.mpr (by linarith)

/-- **Mertens' third theorem for `p ≡ 1 (mod 4)`**: for `n ≥ 2`,
`exp (-19) · √(log n) ≤ ∏_{p ≤ n, p ≡ 1 (4)} (1 - 1/p)⁻¹ ≤ exp 20 · √(log n)`. -/
theorem prodAP1_mem {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-19) * Real.sqrt (Real.log n) ≤ prodAP 1 n ∧
      prodAP 1 n ≤ Real.exp 20 * Real.sqrt (Real.log n) :=
  prodAP_mem_of hn (logEulerAP1_sub_half_loglog_mem hn)

/-- **Mertens' third theorem for `p ≡ 3 (mod 4)`**: for `n ≥ 2`,
`exp (-19) · √(log n) ≤ ∏_{p ≤ n, p ≡ 3 (4)} (1 - 1/p)⁻¹ ≤ exp 20 · √(log n)`. -/
theorem prodAP3_mem {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-19) * Real.sqrt (Real.log n) ≤ prodAP 3 n ∧
      prodAP 3 n ≤ Real.exp 20 * Real.sqrt (Real.log n) :=
  prodAP_mem_of hn (logEulerAP3_sub_half_loglog_mem hn)

/-- If `∑_{p ≤ n, p ≡ a (4)} 1/p → ∞` then `P_a n → ∞`. -/
theorem tendsto_prodAP_of (a : ℕ) (hR : Filter.Tendsto (R a) Filter.atTop Filter.atTop) :
    Filter.Tendsto (prodAP a) Filter.atTop Filter.atTop := by
  have hL : Filter.Tendsto (logEulerAP a) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hR
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have := (logEulerAP_sub_R_mem a hn).1
    linarith
  have h := Real.tendsto_exp_atTop.comp hL
  exact h.congr fun n => (prodAP_eq_exp a n).symm

theorem tendsto_prodAP1_atTop : Filter.Tendsto (prodAP 1) Filter.atTop Filter.atTop :=
  tendsto_prodAP_of 1 RiemannLab.MertensSecondAP4.tendsto_R1_atTop

theorem tendsto_prodAP3_atTop : Filter.Tendsto (prodAP 3) Filter.atTop Filter.atTop :=
  tendsto_prodAP_of 3 RiemannLab.MertensSecondAP4.tendsto_R3_atTop

/-- `∏_{p ≤ n, p ≡ 1 (4)} (1 - 1/p) → 0`. -/
theorem tendsto_inv_prodAP1_zero :
    Filter.Tendsto (fun n => (prodAP 1 n)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_prodAP1_atTop.inv_tendsto_atTop

/-- `∏_{p ≤ n, p ≡ 3 (4)} (1 - 1/p) → 0`. -/
theorem tendsto_inv_prodAP3_zero :
    Filter.Tendsto (fun n => (prodAP 3 n)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_prodAP3_atTop.inv_tendsto_atTop

/-- Asymptotic form: `log P_1 n = (1/2) log log n + O(1)`. -/
theorem log_prodAP1_sub_half_loglog_isBigO :
    (fun n : ℕ => Real.log (prodAP 1 n) - Real.log (Real.log n) / 2) =O[Filter.atTop]
      (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_log_prodAP1_sub_half_loglog_le hn

/-- Asymptotic form: `log P_3 n = (1/2) log log n + O(1)`. -/
theorem log_prodAP3_sub_half_loglog_isBigO :
    (fun n : ℕ => Real.log (prodAP 3 n) - Real.log (Real.log n) / 2) =O[Filter.atTop]
      (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_log_prodAP3_sub_half_loglog_le hn

end RiemannLab.MertensThirdAP4
