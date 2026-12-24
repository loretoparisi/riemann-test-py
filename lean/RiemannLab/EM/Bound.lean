import RiemannLab.EM.Hurwitz

/-!
# Explicit bound for the Euler–Maclaurin remainder (Step 4, Track 2, PR 2)

For `a > 0`, `K ≥ 1`, `σ = Re s > 1 - 2K`:

```
|emRem s a N K| ≤ |B_{2K}|/(2K)! · |(s)_{2K}| · (N+a)^{1-σ-2K} / (σ + 2K - 1)
               = |B_{2K}|/(2K)! · |(s)_{2K}| · |(N+a)^{-s}| / ((N+a)^{2K-1} (σ + 2K - 1)).
```

The second form (`norm_emRem_le`) is the one the box evaluator uses: `|(N+a)^{-s}|` is bounded by
the `normBound` of the box already computed for `(N+a)^{-s}`, so no real powers are needed.
mpmath at `s = 1/2 + 14i`, `N = 15`, `K = 4`: bound `2.25e-7, 3.23e-7, 2.54e-7` for
`a = 1, 1/4, 3/4` against true errors `2.8e-9, 4.4e-9, 3.2e-9` (both forms agree).

**Status.** Proved.
-/

namespace RiemannLab.EM

open Set MeasureTheory Complex Filter Topology

private lemma emBound_integral_add_rpow {a c m : ℝ} (ha : a < -1) (hc : 0 < c + m) :
    ∫ x in Ioi c, (x + m) ^ a = (c + m) ^ (a + 1) / (-(a + 1)) := by
  have hd : ∀ x ∈ Ici c, HasDerivAt (fun t ↦ (t + m) ^ (a + 1) / (a + 1)) ((x + m) ^ a) x := by
    intro x hx
    convert! (((hasDerivAt_id _).add_const _).rpow_const _).div_const _ using 1
    · simp [show a + 1 ≠ 0 by linarith]
    left; linarith [mem_Ici.mp hx, id_eq x]
  have ht : Tendsto (fun t ↦ ((t + m) ^ (a + 1)) / (a + 1)) atTop (nhds (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ m tendsto_id) |>.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt ha (by linarith)) ht]
  rw [div_neg]; ring

theorem norm_emRem_le_rpow {s : ℂ} {a : ℝ} (ha : 0 < a) (N : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    ‖emRem s a N K‖ ≤
      |(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ) * ‖poch s (2 * K)‖ *
        (((N : ℝ) + a) ^ (1 - s.re - 2 * K) / (s.re + 2 * K - 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + a := by positivity
  have hr : -(s.re + 2 * K) < -1 := by linarith
  have hint : IntegrableOn (fun x : ℝ => |(bernoulli (2 * K) : ℝ)| * (x + a) ^ (-(s.re + 2 * K)))
      (Ioi (N : ℝ)) :=
    (integrableOn_add_rpow_Ioi_of_lt hr (by linarith)).const_mul _
  have hle : ‖∫ x in Ioi (N : ℝ), emRemIntegrand s a K x‖ ≤
      ∫ x in Ioi (N : ℝ), |(bernoulli (2 * K) : ℝ)| * (x + a) ^ (-(s.re + 2 * K)) := by
    refine norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono
      fun x hx => ?_)
    have hx0 : 0 < x + a := by
      have : (N : ℝ) < x := hx
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    rw [emRemIntegrand, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
      Real.norm_eq_abs]
    have hre : (-s - ((2 * K : ℕ) : ℂ)).re = -(s.re + 2 * K) := by
      simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (abs_perB_le (by omega) x) (Real.rpow_nonneg hx0.le _)
  rw [integral_const_mul, emBound_integral_add_rpow hr hN] at hle
  have hpos : (0 : ℝ) < ((2 * K).factorial : ℝ) := by positivity
  rw [emRem, norm_mul, norm_neg, norm_div, Complex.norm_natCast]
  calc ‖poch s (2 * K)‖ / ((2 * K).factorial : ℝ) * ‖∫ x in Ioi (N : ℝ), emRemIntegrand s a K x‖
      ≤ ‖poch s (2 * K)‖ / ((2 * K).factorial : ℝ) *
          (|(bernoulli (2 * K) : ℝ)| * (((N : ℝ) + a) ^ (-(s.re + 2 * K) + 1) /
            -(-(s.re + 2 * K) + 1))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
        rw [show -(s.re + 2 * K) + 1 = 1 - s.re - 2 * K by ring,
          show -(1 - s.re - 2 * (K : ℝ)) = s.re + 2 * K - 1 by ring]
        ring

theorem norm_emRem_le {s : ℂ} {a : ℝ} (ha : 0 < a) (N : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    ‖emRem s a N K‖ ≤
      |(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ) * ‖poch s (2 * K)‖ *
        ‖((((N : ℝ) + a : ℝ)) : ℂ) ^ (-s)‖ / (((N : ℝ) + a) ^ (2 * K - 1) * (s.re + 2 * K - 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + a := by positivity
  refine (norm_emRem_le_rpow ha N hK hs).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos hN, neg_re]
  have hsplit : ((N : ℝ) + a) ^ (1 - s.re - 2 * K) =
      ((N : ℝ) + a) ^ (-s.re) / ((N : ℝ) + a) ^ (2 * K - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega), ← Real.rpow_sub hN]
    push_cast
    ring_nf
  rw [hsplit]
  field_simp

end RiemannLab.EM
