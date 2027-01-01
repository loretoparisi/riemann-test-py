import Mathlib

/-!
# The Pólya–Vinogradov inequality for primitive Dirichlet characters (classical)

CLASSICAL batch; unconditional; not progress on PickHypF, ZeroFreeRe or GRH.
(A formalisation of a known result, Step 5 batch, 1 Jan 2027.)

For every primitive Dirichlet character `χ` modulo `N > 1` and every interval of integers
`M ≤ n < M + H`,
`‖∑_{M ≤ n < M+H} χ(n)‖ ≤ √N · H_N ≤ √N (1 + log N)` (`polyaVinogradov`),
where `H_N` is the harmonic number. The bound is independent of `M` and `H`.

Proof (the classical one):

* `χ(m) τ(χ̄) = ∑_a χ̄(a) e(am/N)` for primitive `χ` (Mathlib's
  `gaussSum_mulShift_of_isPrimitive`), and `‖τ(χ̄)‖ = √N` (`norm_gaussSum_stdAddChar`);
* the geometric sum `∑_{n<H} z^n` with `‖z‖ = 1`, `z ≠ 1` has norm `≤ 2/‖1 - z‖`
  (`pv_geom_norm_le`);
* the chord bound `2/‖1 - e(k/N)‖ = 1/sin(πk/N) ≤ (N/2)(1/k + 1/(N-k))` for `0 < k < N`, from
  Jordan's inequality (`pv_inv_chord_le`);
* `∑_{0<k<N} (1/k + 1/(N-k)) ≤ 2 H_N` (`pv_harmonic_sum_le`).
-/

open Complex Finset

namespace RiemannLab.PolyaVinogradov

/-- Geometric sums on the unit circle: `‖∑_{n<H} z^n‖ ≤ 2 / ‖1 - z‖` for `‖z‖ = 1`, `z ≠ 1`. -/
theorem pv_geom_norm_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (H : ℕ) :
    ‖∑ n ∈ range H, z ^ n‖ ≤ 2 / ‖1 - z‖ := by
  rw [geom_sum_eq h1, norm_div, norm_sub_rev z 1]
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
  gcongr
  calc ‖z ^ H - 1‖ ≤ ‖z ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

/-- Jordan's inequality on `[0, π]` in symmetric form: `sin x ≥ (2/π) min(x, π - x)`. -/
theorem pv_sin_ge_min {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) :
    2 / Real.pi * min x (Real.pi - x) ≤ Real.sin x := by
  rcases le_total x (Real.pi / 2) with h | h
  · calc 2 / Real.pi * min x (Real.pi - x) ≤ 2 / Real.pi * x := by
          gcongr; exact min_le_left _ _
      _ ≤ Real.sin x := Real.mul_le_sin hx0 h
  · calc 2 / Real.pi * min x (Real.pi - x) ≤ 2 / Real.pi * (Real.pi - x) := by
          gcongr; exact min_le_right _ _
      _ ≤ Real.sin (Real.pi - x) := Real.mul_le_sin (by linarith) (by linarith)
      _ = Real.sin x := Real.sin_pi_sub x

/-- The standard additive character at `k`: `e(k) = exp(I · (2πk/N))`. -/
theorem pv_stdAddChar_natCast (N : ℕ) [NeZero N] (k : ℕ) :
    (ZMod.stdAddChar (k : ZMod N) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * k / N : ℝ) : ℂ)) := by
  have := ZMod.stdAddChar_coe (N := N) (k : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]
  congr 1
  push_cast
  ring

/-- The chord bound: for `0 < k < N`, `2/‖1 - e(k/N)‖ ≤ (N/2)(1/k + 1/(N-k))`. -/
theorem pv_inv_chord_le {N k : ℕ} [NeZero N] (hk0 : 0 < k) (hkN : k < N) :
    2 / ‖1 - (ZMod.stdAddChar (k : ZMod N) : ℂ)‖ ≤
      (N / 2 : ℝ) * (1 / (k : ℝ) + 1 / ((N : ℝ) - k)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (hk0.trans hkN)
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
  set x : ℝ := Real.pi * k / N with hxdef
  have hx0 : 0 < x := by positivity
  have hxπ : x < Real.pi := by
    rw [hxdef, div_lt_iff₀ hN]; nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  -- the chord length is `2 sin x`
  have hchord : ‖1 - (ZMod.stdAddChar (k : ZMod N) : ℂ)‖ = 2 * Real.sin x := by
    rw [norm_sub_rev, pv_stdAddChar_natCast, Complex.norm_exp_I_mul_ofReal_sub_one]
    have : (2 * Real.pi * k / N : ℝ) / 2 = x := by rw [hxdef]; ring
    rw [this, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hchord]
  -- Jordan: `sin x ≥ (2/π) min(x, π - x) = 2 min(k, N-k)/N`
  have hJ := pv_sin_ge_min hx0.le hxπ.le
  have hmin : min x (Real.pi - x) = Real.pi / N * min (k : ℝ) (N - k) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · rw [hxdef]; ring
    · rw [hxdef]; field_simp
  rw [hmin] at hJ
  have hπ := Real.pi_pos
  have hJ' : 2 / N * min (k : ℝ) (N - k) ≤ Real.sin x := by
    have : 2 / Real.pi * (Real.pi / N * min (k : ℝ) (N - k)) = 2 / N * min (k : ℝ) (N - k) := by
      field_simp
    linarith
  have hm : 0 < min (k : ℝ) (N - k) := lt_min hk (by linarith)
  -- `1 / min(k, N-k) ≤ 1/k + 1/(N-k)`
  have hinv : 1 / min (k : ℝ) (N - k) ≤ 1 / (k : ℝ) + 1 / ((N : ℝ) - k) := by
    have h1 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h2 : 0 ≤ 1 / ((N : ℝ) - k) := by have : 0 < (N : ℝ) - k := by linarith
                                          positivity
    rcases min_choice (k : ℝ) (N - k) with h | h <;> rw [h] <;> linarith
  calc 2 / (2 * Real.sin x) = 1 / Real.sin x := by field_simp
    _ ≤ 1 / (2 / N * min (k : ℝ) (N - k)) := one_div_le_one_div_of_le (by positivity) hJ'
    _ = (N / 2 : ℝ) * (1 / min (k : ℝ) (N - k)) := by field_simp
    _ ≤ (N / 2 : ℝ) * (1 / (k : ℝ) + 1 / ((N : ℝ) - k)) := by gcongr

/-- `∑_{k<N} 1/k ≤ H_N` (with `1/0 = 0`). -/
theorem pv_sum_inv_le_harmonic (N : ℕ) :
    ∑ k ∈ range N, 1 / (k : ℝ) ≤ (harmonic N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ', harmonic_succ, harmonic, Rat.cast_add, Rat.cast_sum]
  simp only [Nat.cast_zero, div_zero, add_zero, Nat.cast_add, Nat.cast_one, Rat.cast_inv,
    Rat.cast_natCast, Rat.cast_add, Rat.cast_one, one_div]
  have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- `∑_{k<N} 1/(N-k) = H_N`. -/
theorem pv_sum_inv_reflect (N : ℕ) :
    ∑ k ∈ range N, 1 / (((N - k : ℕ) : ℝ)) = (harmonic N : ℝ) := by
  rw [harmonic, Rat.cast_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj : j < N := mem_range.mp hj
  have : N - (N - 1 - j) = j + 1 := by omega
  rw [this]; push_cast; rw [one_div]

/-- `∑_{0<k<N} (1/k + 1/(N-k)) ≤ 2 H_N`. -/
theorem pv_harmonic_sum_le (N : ℕ) :
    ∑ k ∈ range N, (if k = 0 then 0 else 1 / (k : ℝ) + 1 / ((N : ℝ) - k)) ≤
      2 * (harmonic N : ℝ) := by
  have h1 := pv_sum_inv_le_harmonic N
  have h2 := pv_sum_inv_reflect N
  calc ∑ k ∈ range N, (if k = 0 then 0 else 1 / (k : ℝ) + 1 / ((N : ℝ) - k))
      ≤ ∑ k ∈ range N, (1 / (k : ℝ) + 1 / (((N - k : ℕ) : ℝ))) := by
        refine sum_le_sum fun k hk => ?_
        have hk : k < N := mem_range.mp hk
        split_ifs with h0
        · subst h0
          have : (0 : ℝ) ≤ 1 / ((N - 0 : ℕ) : ℝ) := by positivity
          simp
        · rw [Nat.cast_sub hk.le]
    _ = ∑ k ∈ range N, 1 / (k : ℝ) + ∑ k ∈ range N, 1 / (((N - k : ℕ) : ℝ)) := sum_add_distrib
    _ ≤ 2 * (harmonic N : ℝ) := by rw [h2]; linarith

/-- The additive character twisted sum over an interval: for `a ≠ 0` in `ZMod N`,
`‖∑_{n<H} e(a(M+n))‖ ≤ (N/2)(1/k + 1/(N-k))` with `k = a.val`. -/
theorem pv_interval_exp_sum_le {N : ℕ} [NeZero N] (a : ZMod N) (ha : a ≠ 0) (M H : ℕ) :
    ‖∑ n ∈ range H, (ZMod.stdAddChar (a * ((M + n : ℕ) : ZMod N)) : ℂ)‖ ≤
      (N / 2 : ℝ) * (1 / (a.val : ℝ) + 1 / ((N : ℝ) - a.val)) := by
  set e : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have hnorm : ∀ j : ZMod N, ‖e j‖ = 1 := fun j => by
    simp [e, ZMod.stdAddChar_apply]
  have hsplit : ∀ n : ℕ, e (a * ((M + n : ℕ) : ZMod N)) = e (a * M) * (e a) ^ n := by
    intro n
    rw [Nat.cast_add, mul_add, AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      mul_comm (n : ZMod N) a]
  simp_rw [hsplit]
  rw [← mul_sum, norm_mul, hnorm, one_mul]
  have hne : e a ≠ 1 := by
    intro h
    apply ha
    apply ZMod.injective_stdAddChar
    rw [show (ZMod.stdAddChar a : ℂ) = e a from rfl, h, AddChar.map_zero_eq_one]
  have hk0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
  have hkN : a.val < N := ZMod.val_lt a
  calc ‖∑ n ∈ range H, e a ^ n‖ ≤ 2 / ‖1 - e a‖ := pv_geom_norm_le (hnorm a) hne H
    _ = 2 / ‖1 - (ZMod.stdAddChar ((a.val : ℕ) : ZMod N) : ℂ)‖ := by
        rw [ZMod.natCast_zmod_val]
    _ ≤ _ := pv_inv_chord_le hk0 hkN

/-- **Pólya–Vinogradov, harmonic form.** For a primitive Dirichlet character `χ` modulo `N > 1`
and all `M H : ℕ`, `‖∑_{n<H} χ(M+n)‖ ≤ √N · H_N`. -/
theorem polyaVinogradov_harmonic {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (M H : ℕ) :
    ‖∑ n ∈ range H, χ ((M + n : ℕ) : ZMod N)‖ ≤ Real.sqrt N * (harmonic N : ℝ) := by
  have : Fact (1 < N) := ⟨hN⟩
  set e : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ : ℂ := gaussSum χ⁻¹ e
  have hτ : ‖τ‖ = Real.sqrt N := DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  -- `χ(m) τ = ∑_a χ⁻¹(a) e(a m)`
  have hrep : ∀ m : ZMod N, χ m * τ = ∑ a, χ⁻¹ a * e (a * m) := by
    intro m
    have := gaussSum_mulShift_of_isPrimitive e hχ.inv m
    rw [inv_inv] at this
    rw [← this, gaussSum]
    refine sum_congr rfl fun a _ => ?_
    rw [AddChar.mulShift_apply, mul_comm m a]
  have hS : (∑ n ∈ range H, χ ((M + n : ℕ) : ZMod N)) * τ =
      ∑ a, χ⁻¹ a * ∑ n ∈ range H, e (a * ((M + n : ℕ) : ZMod N)) := by
    rw [sum_mul]
    simp_rw [hrep, mul_sum]
    exact sum_comm
  -- bound each term
  set b : ZMod N → ℝ := fun a =>
    if a.val = 0 then 0 else (N / 2 : ℝ) * (1 / (a.val : ℝ) + 1 / ((N : ℝ) - a.val))
  have hterm : ∀ a : ZMod N,
      ‖χ⁻¹ a * ∑ n ∈ range H, e (a * ((M + n : ℕ) : ZMod N))‖ ≤ b a := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [b, MulChar.map_zero]
    · have hv : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr ha
      simp only [b, hv, ite_false, norm_mul]
      calc ‖χ⁻¹ a‖ * ‖∑ n ∈ range H, e (a * ((M + n : ℕ) : ZMod N))‖
          ≤ 1 * ‖∑ n ∈ range H, e (a * ((M + n : ℕ) : ZMod N))‖ := by
            gcongr; exact DirichletCharacter.norm_le_one _ _
        _ ≤ _ := by rw [one_mul]; exact pv_interval_exp_sum_le a ha M H
  -- reindex `∑_a b a` over `range N`
  have hreindex : ∑ a : ZMod N, b a = ∑ k ∈ range N,
      (N / 2 : ℝ) * (if k = 0 then 0 else 1 / (k : ℝ) + 1 / ((N : ℝ) - k)) := by
    refine sum_nbij' (fun a => a.val) (fun k => (k : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro a _; simpa using ZMod.val_lt a
    · intro k _; simp
    · intro a _; simp
    · intro k hk
      exact ZMod.val_cast_of_lt (mem_range.mp hk)
    · intro a _
      simp only [b]
      split_ifs <;> simp
  have hsum : ∑ a : ZMod N, b a ≤ (N : ℝ) * (harmonic N : ℝ) := by
    rw [hreindex, ← mul_sum]
    have := pv_harmonic_sum_le N
    calc (N / 2 : ℝ) * ∑ k ∈ range N, (if k = 0 then 0 else 1 / (k : ℝ) + 1 / ((N : ℝ) - k))
        ≤ (N / 2 : ℝ) * (2 * (harmonic N : ℝ)) := by gcongr
      _ = (N : ℝ) * (harmonic N : ℝ) := by ring
  have hmain : ‖∑ n ∈ range H, χ ((M + n : ℕ) : ZMod N)‖ * Real.sqrt N ≤
      Real.sqrt N * Real.sqrt N * (harmonic N : ℝ) := by
    rw [← hτ, ← norm_mul, hS, hτ, Real.mul_self_sqrt hNpos.le]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun a _ => hterm a).trans hsum)
  have hmain' : ‖∑ n ∈ range H, χ ((M + n : ℕ) : ZMod N)‖ * Real.sqrt N ≤
      (Real.sqrt N * (harmonic N : ℝ)) * Real.sqrt N := by linarith
  exact le_of_mul_le_mul_right hmain' hsq

/-- **Pólya–Vinogradov.** For a primitive Dirichlet character `χ` modulo `N > 1` and all
`M H : ℕ`, `‖∑_{n<H} χ(M+n)‖ ≤ √N (1 + log N)`. -/
theorem polyaVinogradov {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (M H : ℕ) :
    ‖∑ n ∈ range H, χ ((M + n : ℕ) : ZMod N)‖ ≤ Real.sqrt N * (1 + Real.log N) :=
  (polyaVinogradov_harmonic hN χ hχ M H).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Real.sqrt_nonneg _))

/-- **Pólya–Vinogradov for prime moduli.** Every nontrivial Dirichlet character modulo a prime `p`
is primitive, so `‖∑_{n<H} χ(M+n)‖ ≤ √p (1 + log p)`. -/
theorem polyaVinogradov_prime {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (M H : ℕ) :
    ‖∑ n ∈ range H, χ ((M + n : ℕ) : ZMod p)‖ ≤ Real.sqrt p * (1 + Real.log p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hp.eq_one_or_self_of_dvd _ (DirichletCharacter.conductor_dvd_level χ) with h | h
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) hχ
    · exact h
  exact polyaVinogradov hp.one_lt χ hprim M H

end RiemannLab.PolyaVinogradov

