import Mathlib

/-!
# The prime-power tail of `∑ Λ(d)/d`

CLASSICAL, elementary, unconditional. This is not RH, GRH or `PickHypF`.

We show that the contribution of proper prime powers `p^k` (`k ≥ 2`) to the Mertens sum
`∑_{d ≤ n} Λ(d)/d` is bounded by the absolute constant `2`:

`0 ≤ ∑_{d ≤ n} Λ(d)/d - ∑_{p ≤ n} log p / p ≤ 2`.

Proof: the difference is `∑_{p^k ≤ n, k ≥ 2} log p / p^k ≤ ∑_{p ≤ n} log p / (p(p-1))
≤ ∑_{m=2}^{n} log m / (m(m-1))`, and the last sum telescopes against
`h(m) = (log m + 2)/m`, with `h(1) = 2` and `h ≥ 0`.
-/

namespace RiemannLab.MertensPrimeTail

open Finset Real ArithmeticFunction

/-- One telescoping step: for `N ≥ 1`, `g(N+1) + h(N+1) ≤ h(N)` with
`g(m) = log m/(m(m-1))`, `h(m) = (log m + 2)/m`. -/
lemma step (N : ℝ) (hN : 1 ≤ N) :
    Real.log (N + 1) / ((N + 1) * (N + 1 - 1)) + (Real.log (N + 1) + 2) / (N + 1)
      ≤ (Real.log N + 2) / N := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N + 1 := by linarith
  have hkey : Real.log (N + 1) - Real.log N ≤ 1 / N := by
    rw [← Real.log_div hN1.ne' hN0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hN1 hN0)
    have : (N + 1) / N = 1 + 1 / N := by rw [add_div, div_self hN0.ne']
    rw [this] at h ⊢
    linarith
  have hinv : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have h2 : (N + 1) * (Real.log (N + 1) - Real.log N) ≤ 2 := by
    have : (N + 1) * (Real.log (N + 1) - Real.log N) ≤ (N + 1) * (1 / N) :=
      mul_le_mul_of_nonneg_left hkey hN1.le
    have h3 : (N + 1) * (1 / N) = 1 + 1 / N := by
      rw [add_mul, one_mul, mul_one_div, div_self hN0.ne']
    linarith
  have hL : Real.log (N + 1) / ((N + 1) * (N + 1 - 1)) + (Real.log (N + 1) + 2) / (N + 1)
      = ((N + 1) * Real.log (N + 1) + 2 * N) / ((N + 1) * N) := by
    have : N + 1 - 1 = N := by ring
    rw [this]
    field_simp
    ring
  have hR : (Real.log N + 2) / N = ((N + 1) * (Real.log N + 2)) / ((N + 1) * N) := by
    rw [mul_div_mul_left _ _ hN1.ne']
  rw [hL, hR]
  apply div_le_div_of_nonneg_right _ (mul_pos hN1 hN0).le
  nlinarith

/-- Telescoping bound: `∑_{m=2}^{n} log m/(m(m-1)) + (log n + 2)/n ≤ 2` for `n ≥ 1`. -/
lemma telescope (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) + (Real.log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := step (N : ℝ) hN'
    push_cast
    linarith

/-- `∑_{m=2}^{n} log m/(m(m-1)) ≤ 2`. -/
lemma sum_log_div_le_two (n : ℕ) :
    ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h := telescope n hn
    have : 0 ≤ (Real.log n + 2) / n := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      linarith
    linarith

/-- Geometric tail for a fixed prime. -/
lemma prime_geom {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k ≤ Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : (1 : ℝ) / p < 1 := by rw [div_lt_one hp0]; linarith
  have hsum : ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k
      = Real.log p * ∑ k ∈ Ico 2 (n + 1), (1 / (p : ℝ)) ^ k := by
    rw [mul_sum, Finset.Ico_add_one_right_eq_Icc]
    refine sum_congr rfl fun k _ => ?_
    rw [one_div_pow, mul_one_div]
  rw [hsum]
  have hg := geom_sum_Ico_le_of_lt_one (m := 2) (n := n + 1) hr0 hr1
  have heq : (1 / (p : ℝ)) ^ 2 / (1 - 1 / p) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp
  rw [heq] at hg
  calc Real.log p * ∑ k ∈ Ico 2 (n + 1), (1 / (p : ℝ)) ^ k
      ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hg hlog
    _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [mul_one_div]

/-- The difference is the sum over non-primes. -/
lemma diff_eq (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (p : ℝ)
      = ∑ d ∈ Ioc 0 n with ¬ d.Prime, Λ d / (d : ℝ) := by
  rw [← sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime]
  have : ∑ d ∈ Ioc 0 n with d.Prime, Λ d / (d : ℝ)
      = ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (p : ℝ) := by
    refine sum_congr rfl fun d hd => ?_
    rw [vonMangoldt_apply_prime (mem_filter.1 hd).2]
  rw [this]
  ring

/-- Nonnegativity of the prime-power tail. -/
theorem sum_vonMangoldt_div_sub_primes_nonneg (n : ℕ) :
    0 ≤ ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (p : ℝ) := by
  rw [diff_eq]
  exact sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- The prime-power tail of the Mertens sum is at most `2`. -/
theorem sum_vonMangoldt_div_sub_primes_le (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ) - ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (p : ℝ) ≤ 2 := by
  rw [diff_eq]
  set P := (Ioc 0 n).filter Nat.Prime with hP
  set S := (Ioc 0 n).filter (fun d => ¬ d.Prime) with hS
  set T := (P ×ˢ Icc 2 n).image (fun x : ℕ × ℕ => x.1 ^ x.2) with hT
  have hnn : ∀ d : ℕ, 0 ≤ Λ d / (d : ℝ) :=
    fun d => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  -- restrict to prime powers
  have h1 : ∑ d ∈ S, Λ d / (d : ℝ) = ∑ d ∈ S with IsPrimePow d, Λ d / (d : ℝ) := by
    refine (sum_filter_of_ne fun d _ hd => ?_).symm
    rw [← vonMangoldt_ne_zero_iff]
    intro h0
    exact hd (by rw [h0, zero_div])
  have hsub : S.filter IsPrimePow ⊆ T := by
    intro d hd
    simp only [hS, mem_filter, mem_Ioc] at hd
    obtain ⟨⟨⟨hd0, hdn⟩, hnp⟩, hpp⟩ := hd
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hkn : k ≤ n := by
      have := Nat.lt_pow_self (n := k) hp.one_lt
      omega
    have hpn : p ≤ n := le_trans (Nat.le_self_pow (by omega) p) hdn
    simp only [hT, hP, mem_image, mem_product, mem_filter, mem_Ioc, mem_Icc, Prod.exists]
    exact ⟨p, k, ⟨⟨⟨hp.pos, hpn⟩, hp⟩, by omega, hkn⟩, rfl⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 ^ x.2) ↑(P ×ˢ Icc 2 n) := by
    rintro ⟨p, k⟩ hx ⟨q, j⟩ hy hpq
    simp only [hP, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_Icc] at hx hy
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj' hx.1.2 hy.1.2 (by omega) (by omega) hpq
    simp only at h2
    rw [h1, h2]
  have hT_eq : ∑ d ∈ T, Λ d / (d : ℝ)
      = ∑ p ∈ P, ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k := by
    rw [hT, sum_image hinj, sum_product]
    refine sum_congr rfl fun p hp => sum_congr rfl fun k hk => ?_
    have hp' : p.Prime := (mem_filter.1 hp).2
    have hk' : k ≠ 0 := by have := (mem_Icc.1 hk).1; omega
    simp only
    rw [vonMangoldt_apply_pow hk', vonMangoldt_apply_prime hp', Nat.cast_pow]
  have hPsub : P ⊆ Icc 2 n := by
    intro p hp
    simp only [hP, mem_filter, mem_Ioc] at hp
    exact mem_Icc.2 ⟨hp.2.two_le, hp.1.2⟩
  have hg_nn : ∀ m ∈ Icc 2 n, m ∉ P → 0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm _
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
    apply div_nonneg (Real.log_nonneg (by linarith))
    apply mul_nonneg <;> linarith
  calc ∑ d ∈ S, Λ d / (d : ℝ)
      = ∑ d ∈ S with IsPrimePow d, Λ d / (d : ℝ) := h1
    _ ≤ ∑ d ∈ T, Λ d / (d : ℝ) := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hnn d
    _ = ∑ p ∈ P, ∑ k ∈ Icc 2 n, Real.log p / (p : ℝ) ^ k := hT_eq
    _ ≤ ∑ p ∈ P, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) :=
        sum_le_sum fun p hp => prime_geom (mem_filter.1 hp).2 n
    _ ≤ ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg hPsub hg_nn
    _ ≤ 2 := sum_log_div_le_two n

end RiemannLab.MertensPrimeTail
