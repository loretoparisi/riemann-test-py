import Mathlib

/-!
# Periodic Bernoulli functions and their sup bound (Step 4, Track 2, PR 2)

Conventions (Mathlib): `bernoulli 1 = -1/2`, `bernoulli' 1 = 1/2`, `bernoulliFun k x = B_k(x)` with
`bernoulliFun k 0 = bernoulli k`.

* `perB k x = B_k({x})`: the periodic Bernoulli function (`Int.fract`), measurable, `1`-periodic,
  continuous for `k ≠ 1`, equal to `B_k(x - n)` on `[n, n+1)`.
* `abs_bernoulliFun_le`: `|B_{2k}(x)| ≤ |B_{2k}|` on `[0,1]`, `k ≠ 0` (Fourier series);
  `abs_perB_le` its periodic form.
* `bernTab`: an explicit table of `B_0, …, B_16` (fast in the kernel; Mathlib's `bernoulli` does
  reduce under `decide +kernel` but by an exponential recursion) and `bernTab_eq`.

**Status.** Proved (no `sorry`); the comments above some proofs are the original proof sketches.
-/

namespace RiemannLab.EM

open Set Nat

/-- The periodic Bernoulli function `P_k(x) = B_k({x})`. -/
noncomputable def perB (k : ℕ) (x : ℝ) : ℝ := bernoulliFun k (Int.fract x)

theorem perB_add_one (k : ℕ) (x : ℝ) : perB k (x + 1) = perB k x := by
  -- `Int.fract_add_one`.
  simp only [perB, Int.fract_add_one]

theorem perB_eq_of_mem_Ico (k n : ℕ) {x : ℝ} (hx : x ∈ Ico (n : ℝ) (n + 1)) :
    perB k x = bernoulliFun k (x - n) := by
  -- `Int.fract_eq_iff` (or `Int.floor_eq_iff` + `Int.self_sub_floor`) gives `Int.fract x = x - n`
  -- for `n ≤ x < n + 1`; then `rfl`.
  have h : Int.fract x = x - n := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hx.1], by linarith [hx.2], n, by push_cast; ring⟩
  simp only [perB, h]

theorem perB_natCast (k n : ℕ) : perB k n = bernoulli k := by
  -- `Int.fract_natCast`, `bernoulliFun_eval_zero`.
  simp only [perB, Int.fract_natCast, bernoulliFun_eval_zero]

theorem measurable_perB (k : ℕ) : Measurable (perB k) := by
  -- `(continuous_bernoulliFun k).measurable.comp measurable_fract` (`Int.measurable_fract`
  -- / `measurable_fract`).
  exact (Polynomial.continuous _).measurable.comp measurable_fract

theorem continuous_perB {k : ℕ} (hk : k ≠ 1) : Continuous (perB k) := by
  -- `perB k = periodizedBernoulli k ∘ (↑)` (both are `bernoulliFun k` on `[0,1)` extended
  -- 1-periodically; `AddCircle.liftIco_coe_apply`), and `periodizedBernoulli.continuous hk`
  -- composed with `AddCircle.continuous_mk'`. Alternatively `ContinuousOn.comp_fract`
  -- with `bernoulliFun_endpoints_eq_of_ne_one hk`.
  have := ContinuousOn.comp_fract'' (f := bernoulliFun k) (Polynomial.continuous _).continuousOn
    (bernoulliFun_endpoints_eq_of_ne_one hk).symm
  exact this

/-- `|B_{2k}(x)| ≤ |B_{2k}|` on `[0, 1]` for `k ≠ 0`. -/
theorem abs_bernoulliFun_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| := by
  -- `hasSum_one_div_nat_pow_mul_cos hk hx`: `Σ cos(2πnx)/n^{2k} = c_k · B_{2k}(x)` with
  -- `c_k = (-1)^{k+1} (2π)^{2k} / 2 / (2k)! ≠ 0`. Bound the sum termwise by `Σ 1/n^{2k}`
  -- (`hasSum_le` with `Real.abs_cos_le_one`), and that sum is the same identity at `x = 0`
  -- (where `cos = 1` and `B_{2k}(0) = bernoulli (2k)`, `bernoulliFun_eval_zero`). Divide by `|c_k|`.
  have h1 := hasSum_one_div_nat_pow_mul_cos hk hx
  have h0 := hasSum_one_div_nat_pow_mul_cos hk (x := 0) ⟨le_rfl, zero_le_one⟩
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  set c : ℝ := (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / (2 * k)! with hc
  change HasSum _ (c * bernoulliFun (2 * k) x) at h1
  change HasSum _ (c * bernoulliFun (2 * k) 0) at h0
  rw [bernoulliFun_eval_zero] at h0
  have hcne : c ≠ 0 := by
    rw [hc]
    have := Real.pi_pos
    have : ((2 * k)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (2 * Real.pi) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
    field_simp
    simp_all
  have hle : c * bernoulliFun (2 * k) x ≤ c * (bernoulli (2 * k) : ℝ) := by
    refine hasSum_le (fun n => ?_) h1 h0
    have := Real.cos_le_one (2 * Real.pi * n * x)
    have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k) := by positivity
    nlinarith
  have hge : -(c * (bernoulli (2 * k) : ℝ)) ≤ c * bernoulliFun (2 * k) x := by
    refine hasSum_le (fun n => ?_) h0.neg h1
    have := Real.neg_one_le_cos (2 * Real.pi * n * x)
    have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k) := by positivity
    nlinarith
  have habs : |c| * |bernoulliFun (2 * k) x| ≤ |c| * |(bernoulli (2 * k) : ℝ)| := by
    rw [← abs_mul, ← abs_mul]
    exact (abs_le.mpr ⟨hge, hle⟩).trans (le_abs_self _)
  exact le_of_mul_le_mul_left habs (abs_pos.mpr hcne)

theorem abs_perB_le {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    |perB (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| := by
  -- `abs_bernoulliFun_le hk ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩`.
  exact abs_bernoulliFun_le hk ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- `B_0, …, B_16` as explicit rationals (`0` beyond the table). -/
def bernTab : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | 2 => 1 / 6
  | 4 => -1 / 30
  | 6 => 1 / 42
  | 8 => -1 / 30
  | 10 => 5 / 66
  | 12 => -691 / 2730
  | 14 => 7 / 6
  | 16 => -3617 / 510
  | _ => 0

private lemma bernTabAux_step (n : ℕ) (hn : n ≠ 0) (ih : ∀ k < n, bernoulli k = bernTab k)
    (hc : bernTab n * (n + 1) = -∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) * bernTab k) :
    bernoulli n = bernTab n := by
  have h := sum_bernoulli (n + 1)
  simp only [show n + 1 ≠ 1 by omega, ite_false] at h
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h
  rw [Finset.sum_congr rfl (fun k hk => by rw [ih k (Finset.mem_range.mp hk)])] at h
  have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h hpos
  apply mul_right_cancel₀ hpos
  linarith

theorem bernTab_eq {n : ℕ} (hn : n ≤ 16) : bernTab n = bernoulli n := by
  -- `interval_cases n <;> decide +kernel` (measured: `bernoulli 12` reduces in the kernel; the
  -- recursion is `2^n`, fine up to 16). Odd `n ≥ 3`: or `bernoulli_eq_zero_of_odd`.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [bernTab]
    refine (bernTabAux_step n hpos.ne' (fun k hk => (ih k hk (by omega)).symm) ?_).symm
    interval_cases n <;> decide +kernel

end RiemannLab.EM
