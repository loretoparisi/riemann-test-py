import Mathlib
import RiemannLab.MertensAP4
import RiemannLab.MertensSecond

/-!
# Mertens' second theorem in the progressions mod 4, with explicit constants

CLASSICAL (Mertens 1874; Dirichlet's method). Unconditional. This is not RH, GRH or `PickHypF`,
and it contains no information about zeros of `L(s, χ₋₄)`; the only analytic input, through
`RiemannLab.MertensAP4`, is `L(1, χ₋₄) = π/4`.

For every `n ≥ 2` and `a ∈ {1, 3}`,
`|∑_{p ≤ n, p ≡ a (mod 4)} 1/p - (1/2) log log n| ≤ 19`
(`abs_R1_sub_half_loglog_le`, `abs_R3_sub_half_loglog_le`), hence both reciprocal sums
diverge (`tendsto_R1_atTop`, `tendsto_R3_atTop`): a quantitative form of Dirichlet's theorem
for the modulus 4.

Proof: the same discrete Abel summation as `RiemannLab.MertensSecond`, now against Mertens'
first theorem in the progressions mod 4 (`MertensAP4.abs_P1_sub_half_log_le_twelve`,
`..._P3_...`: `|P_a n - (1/2) log n| ≤ 12`). The general statement
`R_sub_half_loglog_mem_of` takes any residue `a` and any bound `|P_a n - (1/2) log n| ≤ K`.
With `G n = R_a n - P_a n / log n` one has `G 2 = 0` and
`G (n+1) = G n + P_a n (1/log n - 1/log (n+1))`; the `(1/2) log n` part of `P_a n` produces
`(1/2)(log log (n+1) - log log n)` up to the step error of `MertensSecond.loglog_step_mem`,
and the remainder has nonnegative weights telescoping to at most `1/log 2`.
-/

open Finset Real

namespace RiemannLab.MertensSecondAP4

open RiemannLab.MertensSecond (loglog_step_mem)

/-- `∑_{p ≤ n, p ≡ a mod 4} log p / p`. -/
noncomputable def P (a n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, Real.log p / (p : ℝ)

/-- `∑_{p ≤ n, p ≡ a mod 4} 1 / p`. -/
noncomputable def R (a n : ℕ) : ℝ :=
  ∑ p ∈ Ioc 0 n with p.Prime ∧ p % 4 = a, (1 : ℝ) / p

theorem P_one_eq (n : ℕ) : P 1 n = RiemannLab.MertensAP4.P1 n := rfl

theorem P_three_eq (n : ℕ) : P 3 n = RiemannLab.MertensAP4.P3 n := rfl

theorem R_succ (a n : ℕ) :
    R a (n + 1) =
      R a n + if (n + 1).Prime ∧ (n + 1) % 4 = a then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
  unfold R
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rfl

theorem P_succ (a n : ℕ) :
    P a (n + 1) =
      P a n + if (n + 1).Prime ∧ (n + 1) % 4 = a then
        Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) else 0 := by
  unfold P
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  rfl

/-- The only prime `≤ 2` is `2`, so `P_a 2 = log 2 · R_a 2`. -/
theorem P_two_eq (a : ℕ) : P a 2 = Real.log 2 * R a 2 := by
  unfold P R
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have h2 : p = 2 := by
    have := hp.2.1.two_le
    omega
  subst h2
  push_cast
  ring

/-- The Abel-summation remainder `G n = R_a n - P_a n / log n`. -/
noncomputable def G (a n : ℕ) : ℝ := R a n - P a n / Real.log n

theorem G_two (a : ℕ) : G a 2 = 0 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold G
  rw [P_two_eq]
  push_cast
  field_simp
  ring

theorem G_succ (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    G a (n + 1) = G a n + P a n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
  have hb : Real.log ((n : ℝ) + 1) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (Real.log_pos this).ne'
  have hS := R_succ a n
  have hA := P_succ a n
  have hinc : R a (n + 1) = R a n + (P a (n + 1) - P a n) / Real.log ((n : ℝ) + 1) := by
    rw [hS, hA]
    split_ifs
    · field_simp
      ring
    · simp
  unfold G
  push_cast
  rw [hinc]
  ring

/-- Abel remainder bounds, by induction on `n ≥ 2`, assuming `|P_a m - (1/2) log m| ≤ K`
for all `m ≥ 1`. -/
theorem G_mem_of (a : ℕ) {K : ℝ} (hK : ∀ m : ℕ, 1 ≤ m → |P a m - Real.log m / 2| ≤ K)
    {n : ℕ} (hn : 2 ≤ n) :
    (Real.log (Real.log n) - Real.log (Real.log 2)) / 2 - K * (1 / Real.log 2 - 1 / Real.log n) -
        (1 - 2 / (n : ℝ)) / (2 * Real.log 2 ^ 2) ≤ G a n ∧
      G a n ≤ (Real.log (Real.log n) - Real.log (Real.log 2)) / 2 +
        K * (1 / Real.log 2 - 1 / Real.log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [G_two]
    norm_num
  | succ n hn ih =>
    obtain ⟨ihl, ihu⟩ := ih
    rw [G_succ a (by omega)]
    push_cast
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hab : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have ha : 0 < Real.log n := lt_of_lt_of_le hl2 ha2
    have hb : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le ha hab
    obtain ⟨hs1, hs2⟩ := loglog_step_mem hn
    have hE := abs_le.mp (hK n (by omega))
    set x := Real.log n
    set y := Real.log ((n : ℝ) + 1)
    set A := P a n
    have hw : 0 ≤ 1 / x - 1 / y := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
    have hsplit : A * (1 / x - 1 / y) = (1 - x / y) / 2 + (A - x / 2) * (1 / x - 1 / y) := by
      field_simp
      ring
    have hRu : (A - x / 2) * (1 / x - 1 / y) ≤ K * (1 / x - 1 / y) :=
      mul_le_mul_of_nonneg_right hE.2 hw
    have hRl : (-K) * (1 / x - 1 / y) ≤ (A - x / 2) * (1 / x - 1 / y) :=
      mul_le_mul_of_nonneg_right hE.1 hw
    have hnp : (0 : ℝ) < n := by linarith
    have he : (1 - 2 / ((n : ℝ) + 1)) / (2 * Real.log 2 ^ 2) =
        (1 - 2 / (n : ℝ)) / (2 * Real.log 2 ^ 2) +
          (2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) / Real.log 2 ^ 2) / 2 := by
      field_simp; ring
    rw [hsplit, he]
    constructor <;> nlinarith

/-- General form: for `n ≥ 2`, assuming `|P_a m - (1/2) log m| ≤ K` for all `m ≥ 1`,
`1/2 - (log log 2)/2 - K/log 2 - 1/(2 log² 2) ≤ R_a n - (1/2) log log n
  ≤ 1/2 - (log log 2)/2 + K/log 2`. -/
theorem R_sub_half_loglog_mem_of (a : ℕ) {K : ℝ}
    (hK : ∀ m : ℕ, 1 ≤ m → |P a m - Real.log m / 2| ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 - Real.log (Real.log 2) / 2 - K / Real.log 2 - 1 / (2 * Real.log 2 ^ 2) ≤
        R a n - Real.log (Real.log n) / 2 ∧
      R a n - Real.log (Real.log n) / 2 ≤ 1 / 2 - Real.log (Real.log 2) / 2 + K / Real.log 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have ha : 0 < Real.log n := lt_of_lt_of_le hl2 ha2
  obtain ⟨hG1, hG2⟩ := G_mem_of a hK hn
  have hE := abs_le.mp (hK n (by omega))
  have heq : R a n - Real.log (Real.log n) / 2 =
      G a n + 1 / 2 + (P a n - Real.log n / 2) / Real.log n - Real.log (Real.log n) / 2 := by
    unfold G
    field_simp
    ring
  rw [heq]
  have hru : (P a n - Real.log n / 2) / Real.log n ≤ K / Real.log n :=
    div_le_div_of_nonneg_right hE.2 ha.le
  have hrl : (-K) / Real.log n ≤ (P a n - Real.log n / 2) / Real.log n :=
    div_le_div_of_nonneg_right hE.1 ha.le
  have hnp : (0 : ℝ) < n := by linarith
  have h2n : 0 ≤ 2 / (n : ℝ) := by positivity
  have hsq : (1 - 2 / (n : ℝ)) / (2 * Real.log 2 ^ 2) ≤ 1 / (2 * Real.log 2 ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : K * (1 / Real.log 2 - 1 / Real.log n) = K / Real.log 2 - K / Real.log n := by ring
  have e4 : (-K) / Real.log n = -(K / Real.log n) := by ring
  rw [e2] at hG1 hG2
  rw [e4] at hrl
  constructor <;> linarith

/-- Numerical form of the constants for `K = 12`: both lie in `[-19, 19]`. -/
theorem consts_twelve_le :
    -19 ≤ 1 / 2 - Real.log (Real.log 2) / 2 - 12 / Real.log 2 - 1 / (2 * Real.log 2 ^ 2) ∧
      1 / 2 - Real.log (Real.log 2) / 2 + 12 / Real.log 2 ≤ 19 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := by linarith
  have hll0 : Real.log (Real.log 2) < 0 := Real.log_neg hpos (by linarith)
  have hll1 := Real.one_sub_inv_le_log_of_pos hpos
  set t := 1 / Real.log 2 with ht
  have htinv : (Real.log 2)⁻¹ = t := by rw [ht, one_div]
  have htb : t ≤ 1.45 := by
    rw [ht, div_le_iff₀ hpos]; linarith
  have ht0 : 0 < t := by positivity
  have e1 : 12 / Real.log 2 = 12 * t := by rw [ht]; ring
  have e2 : 1 / (2 * Real.log 2 ^ 2) = t ^ 2 / 2 := by rw [ht]; field_simp
  rw [e1, e2]
  rw [htinv] at hll1
  constructor <;> nlinarith

/-- **Mertens' second theorem for `p ≡ 1 (mod 4)`**: `|∑_{p ≤ n, p ≡ 1 (4)} 1/p - (1/2) log log n| ≤ 19`
for `n ≥ 2`. -/
theorem abs_R1_sub_half_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |R 1 n - Real.log (Real.log n) / 2| ≤ 19 := by
  have hK : ∀ m : ℕ, 1 ≤ m → |P 1 m - Real.log m / 2| ≤ 12 := fun m hm => by
    rw [P_one_eq]; exact RiemannLab.MertensAP4.abs_P1_sub_half_log_le_twelve hm
  obtain ⟨h1, h2⟩ := R_sub_half_loglog_mem_of 1 hK hn
  obtain ⟨c1, c2⟩ := consts_twelve_le
  rw [abs_le]
  constructor <;> linarith

/-- **Mertens' second theorem for `p ≡ 3 (mod 4)`**: `|∑_{p ≤ n, p ≡ 3 (4)} 1/p - (1/2) log log n| ≤ 19`
for `n ≥ 2`. -/
theorem abs_R3_sub_half_loglog_le {n : ℕ} (hn : 2 ≤ n) :
    |R 3 n - Real.log (Real.log n) / 2| ≤ 19 := by
  have hK : ∀ m : ℕ, 1 ≤ m → |P 3 m - Real.log m / 2| ≤ 12 := fun m hm => by
    rw [P_three_eq]; exact RiemannLab.MertensAP4.abs_P3_sub_half_log_le_twelve hm
  obtain ⟨h1, h2⟩ := R_sub_half_loglog_mem_of 3 hK hn
  obtain ⟨c1, c2⟩ := consts_twelve_le
  rw [abs_le]
  constructor <;> linarith

/-- `log log n → ∞` along the naturals. -/
theorem tendsto_loglog_atTop :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log n)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_of_abs_sub_half_loglog_le {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n : ℕ, 2 ≤ n → |f n - Real.log (Real.log n) / 2| ≤ C) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun n : ℕ => Real.log (Real.log n) / 2 - C) Filter.atTop
      Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right _ (-C)
      (tendsto_loglog_atTop.atTop_div_const (show (0 : ℝ) < 2 by norm_num))).congr
        (fun n => by ring)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have := (abs_le.mp (hf n hn)).1
  linarith

/-- Quantitative Dirichlet mod 4: `∑_{p ≡ 1 (4)} 1/p` diverges. -/
theorem tendsto_R1_atTop : Filter.Tendsto (R 1) Filter.atTop Filter.atTop :=
  tendsto_of_abs_sub_half_loglog_le (fun _ hn => abs_R1_sub_half_loglog_le hn)

/-- Quantitative Dirichlet mod 4: `∑_{p ≡ 3 (4)} 1/p` diverges. -/
theorem tendsto_R3_atTop : Filter.Tendsto (R 3) Filter.atTop Filter.atTop :=
  tendsto_of_abs_sub_half_loglog_le (fun _ hn => abs_R3_sub_half_loglog_le hn)

/-- Asymptotic form: `∑_{p ≤ n, p ≡ 1 (4)} 1/p = (1/2) log log n + O(1)`. -/
theorem R1_sub_half_loglog_isBigO :
    (fun n : ℕ => R 1 n - Real.log (Real.log n) / 2) =O[Filter.atTop] (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 19 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_R1_sub_half_loglog_le hn

/-- Asymptotic form: `∑_{p ≤ n, p ≡ 3 (4)} 1/p = (1/2) log log n + O(1)`. -/
theorem R3_sub_half_loglog_isBigO :
    (fun n : ℕ => R 3 n - Real.log (Real.log n) / 2) =O[Filter.atTop] (fun _ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 19 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa using abs_R3_sub_half_loglog_le hn

end RiemannLab.MertensSecondAP4
