import RiemannLab.EM.Bernoulli

/-!
# Finite Euler–Maclaurin summation (Step 4, Track 2, PR 2)

For `g : ℕ → ℝ → ℂ` with `g (k+1) = (g k)'` on `[N, M]` (`k < p`) and `g p` continuous there:

```
Σ_{N ≤ n < M} g₀(n) = ∫_N^M g₀ + Σ_{k<p} B_{k+1}/(k+1)! (g_k(M) - g_k(N))
                      + (-1)^{p+1}/p! ∫_N^M P_p(x) g_p(x) dx,
```

with Mathlib's `B_1 = -1/2` (so the `k = 0` term is `(g₀(N) - g₀(M))/2`) and `P_p = perB p`.
Checked numerically with mpmath for `p = 1..4`, `g_k = (-1)^k (s)_k (x+a)^{-s-k}`.

* `em_base`: the case `p = 1` (integration by parts on each `[n, n+1]` with `P_1 = x - n - 1/2`).
* `em_ibp_step`: `∫ P_p g_p = B_{p+1}/(p+1) (g_p(M) - g_p(N)) - 1/(p+1) ∫ P_{p+1} g_{p+1}` (`p ≥ 1`).
* `em_finite`: the general formula, by induction from the two.

**Status.** Proved.
-/

namespace RiemannLab.EM

open Set MeasureTheory intervalIntegral

private lemma emF_perB_bound (k : ℕ) : ∃ C, ∀ x, ‖(perB k x : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [Complex.norm_real]
  exact hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma emF_intInt (k : ℕ) {a b : ℝ} {v : ℝ → ℂ} (hv : ContinuousOn v (uIcc a b)) :
    IntervalIntegrable (fun x => (perB k x : ℂ) * v x) volume a b := by
  obtain ⟨C, hC⟩ := emF_perB_bound k
  have h1 : IntervalIntegrable (fun x => (perB k x : ℂ)) volume a b := by
    refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
    · exact (Complex.measurable_ofReal.comp (measurable_perB k)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => hC x
  exact h1.mul_continuousOn hv

private lemma emF_congr (n k : ℕ) (f : ℝ → ℂ) :
    (∫ x in (n:ℝ)..(n+1), (perB k x : ℂ) * f x) =
      ∫ x in (n:ℝ)..(n+1), (bernoulliFun k (x - n) : ℂ) * f x := by
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [perB_eq_of_mem_Ico k n ⟨hx.1.le, hx.2⟩]

private lemma emF_unit (n k : ℕ) (v v' : ℝ → ℂ)
    (hv : ∀ x ∈ Icc (n:ℝ) (n+1), HasDerivAt v (v' x) x)
    (hc : ContinuousOn v' (Icc (n:ℝ) (n+1))) :
    (∫ x in (n:ℝ)..(n+1), (perB k x : ℂ) * v x) =
      (bernoulliFun (k+1) 1 : ℂ) / ((k:ℂ)+1) * v (n+1) -
        (bernoulliFun (k+1) 0 : ℂ) / ((k:ℂ)+1) * v n -
        1 / ((k:ℂ)+1) * ∫ x in (n:ℝ)..(n+1), (perB (k+1) x : ℂ) * v' x := by
  have hle : (n:ℝ) ≤ n + 1 := by linarith
  rw [emF_congr, emF_congr]
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hu : ∀ x ∈ uIcc (n:ℝ) (n+1), HasDerivAt
      (fun x => (bernoulliFun (k+1) (x - n) : ℂ) / ((k:ℂ)+1)) (bernoulliFun k (x - n) : ℂ) x := by
    intro x _
    have h := ((antideriv_bernoulliFun k (x - n)).comp_sub_const x n).ofReal_comp
    convert h using 1
    funext y
    push_cast
    rfl
  have hv2 : ∀ x ∈ uIcc (n:ℝ) (n+1), HasDerivAt v (v' x) x := by
    intro x hx; rw [uIcc_of_le hle] at hx; exact hv x hx
  have hu' : IntervalIntegrable (fun x => (bernoulliFun k (x - n) : ℂ)) volume (n:ℝ) (n+1) :=
    (Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun k).comp (continuous_sub_right _))).intervalIntegrable _ _
  have hv' : IntervalIntegrable v' volume (n:ℝ) (n+1) :=
    (hc.mono (by rw [uIcc_of_le hle])).intervalIntegrable
  have key := integral_mul_deriv_eq_deriv_mul hu hv2 hu' hv'
  have e1 : (∫ x in (n:ℝ)..(n+1), (bernoulliFun (k+1) (x - n) : ℂ) / ((k:ℂ)+1) * v' x) =
      1 / ((k:ℂ)+1) * ∫ x in (n:ℝ)..(n+1), (bernoulliFun (k+1) (x - n) : ℂ) * v' x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  rw [e1] at key
  simp only [add_sub_cancel_left, sub_self] at key
  rw [key]; ring

theorem em_base {N M : ℕ} (hNM : N ≤ M) (g : ℕ → ℝ → ℂ)
    (hg : ∀ x ∈ Icc (N : ℝ) M, HasDerivAt (g 0) (g 1 x) x)
    (hc : ContinuousOn (g 1) (Icc (N : ℝ) M)) :
    ∑ n ∈ Finset.Ico N M, g 0 n =
      (∫ x in (N : ℝ)..M, g 0 x) + (bernoulli 1 : ℂ) * (g 0 M - g 0 N) +
        ∫ x in (N : ℝ)..M, (perB 1 x : ℂ) * g 1 x := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N:ℝ) ≤ M := by exact_mod_cast hNM
    have hsub : Icc (N:ℝ) M ⊆ Icc (N:ℝ) ((M+1:ℕ):ℝ) :=
      Icc_subset_Icc_right (by push_cast; linarith)
    have hsub2 : Icc (M:ℝ) (M+1) ⊆ Icc (N:ℝ) ((M+1:ℕ):ℝ) :=
      (Icc_subset_Icc_left hNM' : Icc (M:ℝ) (M+1) ⊆ Icc (N:ℝ) (M+1)).trans
        (by push_cast; exact le_rfl)
    have ih' := ih (fun x hx => hg x (hsub hx)) (hc.mono hsub)
    have hg0 : ContinuousOn (g 0) (Icc (N:ℝ) ((M+1:ℕ):ℝ)) :=
      fun x hx => (hg x hx).continuousAt.continuousWithinAt
    have hu := emF_unit M 0 (g 0) (g 1) (fun x hx => hg x (hsub2 hx)) (hc.mono hsub2)
    have e0 : ∀ a b : ℝ, (∫ x in a..b, (perB 0 x : ℂ) * g 0 x) = ∫ x in a..b, g 0 x := by
      intro a b; simp [perB, bernoulliFun_zero]
    rw [e0] at hu
    simp only [bernoulliFun_one, Nat.cast_zero, zero_add, div_one,
      one_mul] at hu
    have i1 : IntervalIntegrable (g 0) volume (N:ℝ) M :=
      (hg0.mono (by rw [uIcc_of_le hNM']; exact hsub)).intervalIntegrable
    have i2 : IntervalIntegrable (g 0) volume (M:ℝ) (M+1) :=
      (hg0.mono (by rw [uIcc_of_le (by linarith)]; exact hsub2)).intervalIntegrable
    have j1 : IntervalIntegrable (fun x => (perB 1 x : ℂ) * g 1 x) volume (N:ℝ) M :=
      emF_intInt 1 ((hc.mono hsub).mono (by rw [uIcc_of_le hNM']))
    have j2 : IntervalIntegrable (fun x => (perB 1 x : ℂ) * g 1 x) volume (M:ℝ) (M+1) :=
      emF_intInt 1 ((hc.mono hsub2).mono (by rw [uIcc_of_le (by linarith)]))
    rw [Finset.sum_Ico_succ_top hNM, ih']
    push_cast
    rw [← integral_add_adjacent_intervals i1 i2, ← integral_add_adjacent_intervals j1 j2, hu,
      bernoulli_one]
    push_cast
    ring

theorem em_ibp_step {N M p : ℕ} (hNM : N ≤ M) (hp : 1 ≤ p) (g : ℕ → ℝ → ℂ)
    (hg : ∀ x ∈ Icc (N : ℝ) M, HasDerivAt (g p) (g (p + 1) x) x)
    (hc : ContinuousOn (g (p + 1)) (Icc (N : ℝ) M)) :
    (∫ x in (N : ℝ)..M, (perB p x : ℂ) * g p x) =
      (bernoulli (p + 1) : ℂ) / ((p : ℂ) + 1) * (g p M - g p N) -
        1 / ((p : ℂ) + 1) * ∫ x in (N : ℝ)..M, (perB (p + 1) x : ℂ) * g (p + 1) x := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N:ℝ) ≤ M := by exact_mod_cast hNM
    have hsub : Icc (N:ℝ) M ⊆ Icc (N:ℝ) ((M+1:ℕ):ℝ) :=
      Icc_subset_Icc_right (by push_cast; linarith)
    have hsub2 : Icc (M:ℝ) (M+1) ⊆ Icc (N:ℝ) ((M+1:ℕ):ℝ) :=
      (Icc_subset_Icc_left hNM' : Icc (M:ℝ) (M+1) ⊆ Icc (N:ℝ) (M+1)).trans
        (by push_cast; exact le_rfl)
    have ih' := ih (fun x hx => hg x (hsub hx)) (hc.mono hsub)
    have hgp : ContinuousOn (g p) (Icc (N:ℝ) ((M+1:ℕ):ℝ)) :=
      fun x hx => (hg x hx).continuousAt.continuousWithinAt
    have hu := emF_unit M p (g p) (g (p+1)) (fun x hx => hg x (hsub2 hx)) (hc.mono hsub2)
    have hp1 : p + 1 ≠ 1 := by omega
    rw [bernoulliFun_endpoints_eq_of_ne_one hp1, bernoulliFun_eval_zero] at hu
    have i1 : IntervalIntegrable (fun x => (perB p x : ℂ) * g p x) volume (N:ℝ) M :=
      emF_intInt p ((hgp.mono hsub).mono (by rw [uIcc_of_le hNM']))
    have i2 : IntervalIntegrable (fun x => (perB p x : ℂ) * g p x) volume (M:ℝ) (M+1) :=
      emF_intInt p ((hgp.mono hsub2).mono (by rw [uIcc_of_le (by linarith)]))
    have j1 : IntervalIntegrable (fun x => (perB (p+1) x : ℂ) * g (p+1) x) volume (N:ℝ) M :=
      emF_intInt (p+1) ((hc.mono hsub).mono (by rw [uIcc_of_le hNM']))
    have j2 : IntervalIntegrable (fun x => (perB (p+1) x : ℂ) * g (p+1) x) volume (M:ℝ) (M+1) :=
      emF_intInt (p+1) ((hc.mono hsub2).mono (by rw [uIcc_of_le (by linarith)]))
    push_cast
    rw [← integral_add_adjacent_intervals i1 i2, ← integral_add_adjacent_intervals j1 j2, hu, ih']
    push_cast
    ring

theorem em_finite {N M p : ℕ} (hNM : N ≤ M) (hp : 1 ≤ p) (g : ℕ → ℝ → ℂ)
    (hg : ∀ k < p, ∀ x ∈ Icc (N : ℝ) M, HasDerivAt (g k) (g (k + 1) x) x)
    (hc : ContinuousOn (g p) (Icc (N : ℝ) M)) :
    ∑ n ∈ Finset.Ico N M, g 0 n =
      (∫ x in (N : ℝ)..M, g 0 x) +
        ∑ k ∈ Finset.range p,
          (bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ) * (g k M - g k N) +
        (-1 : ℂ) ^ (p + 1) / (p.factorial : ℂ) * ∫ x in (N : ℝ)..M, (perB p x : ℂ) * g p x := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [em_base hNM g (hg 0 (by norm_num)) hc]
    simp
  | succ p hp ih =>
    have hcp : ContinuousOn (g p) (Icc (N : ℝ) M) := fun x hx =>
      (hg p (by omega) x hx).continuousAt.continuousWithinAt
    rw [ih (fun k hk => hg k (by omega)) hcp,
      em_ibp_step hNM hp g (hg p (by omega)) hc, Finset.sum_range_succ]
    have hB : (-1 : ℂ) ^ (p + 1) * (bernoulli (p + 1) : ℂ) = (bernoulli (p + 1) : ℂ) := by
      rcases Nat.even_or_odd (p + 1) with h | h
      · rw [h.neg_one_pow, one_mul]
      · rw [bernoulli_eq_zero_of_odd h (by omega)]; simp
    have hf : ((p + 1).factorial : ℂ) = ((p : ℂ) + 1) * (p.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hpf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    rw [hf]
    field_simp
    linear_combination (g p M - g p N) * hB

end RiemannLab.EM
