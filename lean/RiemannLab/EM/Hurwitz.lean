import RiemannLab.EM.Formula
import RiemannLab.GRHFromNorm

/-!
# Euler–Maclaurin for the Hurwitz zeta function (Step 4, Track 2, PR 2)

For `0 < a ≤ 1`, `N : ℕ`, `K ≥ 1`, `s ≠ 1`, `Re s > 1 - 2K` (`ζ(s, a) = Σ_{n ≥ 0} (n + a)^{-s}`):

```
ζ(s, a) = Σ_{n<N} (n+a)^{-s} + (N+a)^{1-s}/(s-1) + (N+a)^{-s}/2
          + Σ_{j=1}^{K} B_{2j}/(2j)! · (s)_{2j-1} · (N+a)^{-s-2j+1}           (emMain)
          - (s)_{2K}/(2K)! · ∫_N^∞ P_{2K}(x) (x+a)^{-s-2K} dx                  (emRem)
```

with `(s)_n = s(s+1)⋯(s+n-1)` (`poch`). This is `em_finite` with `p = 2K`,
`g_k(x) = (-1)^k (s)_k (x+a)^{-s-k}` (`hzDeriv`), `M → ∞` for `Re s > 1`
(`hurwitzZeta_eq_em_of_one_lt_re`), then the identity theorem (`hurwitzZeta_eq_em`).
mpmath: `s = 1/2 + 14i`, `N = 15`, `K = 4`, `a ∈ {1, 1/4, 3/4}`: `|ζ(s,a) - emMain| ≈ 2.8e-9,
4.4e-9, 3.2e-9`, and `emMain + emRem` (quadrature) matches `ζ(s, 1/4)` to `1e-19`.

Bridge (a): `riemannZeta_eq_em`, `riemannZeta₁_eq_em` (`a = 1`, since `(1 : UnitAddCircle) = 0`).

**Status.** Proved.
-/

namespace RiemannLab.EM

open Set MeasureTheory Complex HurwitzZeta Filter Topology

noncomputable section

/-- The rising factorial `(s)_n = s (s+1) ⋯ (s+n-1)`. -/
def poch (s : ℂ) (n : ℕ) : ℂ := ∏ i ∈ Finset.range n, (s + i)

/-- `g_k(x) = (-1)^k (s)_k (x + a)^{-s-k}`, the `k`-th derivative of `x ↦ (x + a)^{-s}`. -/
def hzDeriv (s : ℂ) (a : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (-1 : ℂ) ^ k * poch s k * (((x + a : ℝ)) : ℂ) ^ (-s - k)

theorem hasDerivAt_hzDeriv (s : ℂ) (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x + a) :
    HasDerivAt (hzDeriv s a k) (hzDeriv s a (k + 1) x) x := by
  have hc := (hasStrictDerivAt_cpow_const (c := -s - k)
    (ofReal_mem_slitPlane.2 hx)).hasDerivAt.comp_ofReal
  have h3 := (hc.comp_add_const x a).const_mul ((-1 : ℂ) ^ k * poch s k)
  unfold hzDeriv
  convert h3 using 1
  simp only [poch, Finset.prod_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
  rw [show -s - ((k : ℂ) + 1) = -s - k - 1 by ring]
  ring

/-- Main part of the Euler–Maclaurin expansion of `ζ(s, a)` with `N` terms and `K` corrections. -/
def emMain (s : ℂ) (a : ℝ) (N K : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) +
    (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - s) / (s - 1) + (((N : ℝ) + a : ℝ) : ℂ) ^ (-s) / 2 +
    ∑ j ∈ Finset.range K, (bernoulli (2 * j + 2) : ℂ) / ((2 * j + 2).factorial : ℂ) *
      poch s (2 * j + 1) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-s - ((2 * j + 1 : ℕ) : ℂ))

/-- The integrand of the remainder: `P_{2K}(x) (x + a)^{-s-2K}`. -/
def emRemIntegrand (s : ℂ) (a : ℝ) (K : ℕ) (x : ℝ) : ℂ :=
  (perB (2 * K) x : ℂ) * (((x + a : ℝ)) : ℂ) ^ (-s - ((2 * K : ℕ) : ℂ))

/-- The Euler–Maclaurin remainder `-(s)_{2K}/(2K)! ∫_N^∞ P_{2K}(x) (x+a)^{-s-2K} dx`. -/
def emRem (s : ℂ) (a : ℝ) (N K : ℕ) : ℂ :=
  -(poch s (2 * K) / ((2 * K).factorial : ℂ)) * ∫ x in Ioi (N : ℝ), emRemIntegrand s a K x

private lemma hzEM_emb (a : ℝ) : MeasurableEmbedding fun x : ℝ => x + a :=
  (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding

private lemma hzEM_preimage (b a : ℝ) : (fun x : ℝ => x + a) ⁻¹' Ioi (b + a) = Ioi b := by
  ext x; simp

private lemma hzEM_integral_shift (g : ℝ → ℂ) (b a : ℝ) :
    ∫ x in Ioi b, g (x + a) = ∫ t in Ioi (b + a), g t := by
  rw [← (measurePreserving_add_right volume a).setIntegral_preimage_emb (hzEM_emb a) g,
    hzEM_preimage]

private lemma hzEM_integrableOn_shift (g : ℝ → ℂ) (b a : ℝ) :
    IntegrableOn (fun x => g (x + a)) (Ioi b) ↔ IntegrableOn g (Ioi (b + a)) := by
  rw [← (measurePreserving_add_right volume a).integrableOn_comp_preimage (hzEM_emb a)
    (f := g) (s := Ioi (b + a)), hzEM_preimage]; rfl

/-- The shifted integrand `t ↦ P_{2K}(t - a) t^{-s-2K}`. -/
private def hzEM_shifted (s : ℂ) (a : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  (perB (2 * K) (t - a) : ℂ) * (t : ℂ) ^ (-s - ((2 * K : ℕ) : ℂ))

private lemma hzEM_shifted_eq (s : ℂ) (a : ℝ) (K : ℕ) (x : ℝ) :
    emRemIntegrand s a K x = hzEM_shifted s a K (x + a) := by
  simp [emRemIntegrand, hzEM_shifted]

private lemma hzEM_integrableOn_shifted {s : ℂ} {a b : ℝ} (hb : 0 < b) {K : ℕ} (hK : 1 ≤ K)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    IntegrableOn (hzEM_shifted s a K) (Ioi b) := by
  have hint : IntegrableOn (fun t : ℝ => |(bernoulli (2 * K) : ℝ)| * t ^ (-(s.re + 2 * K)))
      (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hb).const_mul _
  refine hint.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  · refine (((measurable_perB _).comp (measurable_id.sub_const a)).complex_ofReal
      ).aestronglyMeasurable.mul ?_
    exact ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_ofReal_cpow_const _ _
      (Or.inr (hb.trans (show b < t from ht)).ne')).continuousWithinAt) measurableSet_Ioi
  · have ht0 : (0:ℝ) < t := hb.trans ht
    rw [hzEM_shifted, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_eq_abs]
    have hre : (-s - ((2 * K : ℕ) : ℂ)).re = -(s.re + 2 * K) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (abs_perB_le (by omega) _) (Real.rpow_nonneg ht0.le _)

theorem integrableOn_emRemIntegrand {s : ℂ} {a : ℝ} (ha : 0 < a) (N : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    IntegrableOn (emRemIntegrand s a K) (Ioi (N : ℝ)) := by
  have h := (hzEM_integrableOn_shift (hzEM_shifted s a K) N a).2
    (hzEM_integrableOn_shifted (by positivity) hK hs)
  simpa only [← hzEM_shifted_eq] using h

private lemma hzEM_tendsto_cpow {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun M : ℕ => ((((M : ℝ) + a : ℝ)) : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (y := -c.re) (by linarith)).comp
    (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)
  refine h.congr fun M => ?_
  simp only [Function.comp, neg_neg]
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]

private lemma hzEM_sum_two_mul (f : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (2 * K), f k = ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma hzEM_boundary (s : ℂ) (a : ℝ) (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (2 * K),
        (bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ) * (0 - hzDeriv s a k N) =
      (((N : ℝ) + a : ℝ) : ℂ) ^ (-s) / 2 +
        ∑ j ∈ Finset.range K, (bernoulli (2 * j + 2) : ℂ) / ((2 * j + 2).factorial : ℂ) *
          poch s (2 * j + 1) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-s - ((2 * j + 1 : ℕ) : ℂ)) := by
  rw [hzEM_sum_two_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
    · simp [hzDeriv, poch, bernoulli_one]
      ring
    · intro j _ hj
      rw [bernoulli_eq_zero_of_odd ⟨j, rfl⟩ (by omega)]
      simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hzDeriv, pow_succ, pow_mul]
    ring

/-- EM identity in the convergence range `Re s > 1`. -/
theorem hurwitzZeta_eq_em_of_one_lt_re {s : ℂ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ)
    {K : ℕ} (hK : 1 ≤ K) (hs : 1 < s.re) :
    hurwitzZeta (a : UnitAddCircle) s = emMain s a N K + emRem s a N K := by
  set g := hzDeriv s a with hgdef
  set X : ℂ := (((N : ℝ) + a : ℝ) : ℂ) with hX
  have hpos : ∀ x : ℝ, (N : ℝ) ≤ x → 0 < x + a := fun x hx => by
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hg0 : ∀ x : ℝ, g 0 x = (((x + a : ℝ)) : ℂ) ^ (-s) := fun x => by
    simp [hgdef, hzDeriv, poch]
  -- partial sums
  have hF : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (hurwitzZeta (a : UnitAddCircle) s)) := by
    have h := (hasSum_hurwitzZeta_of_one_lt_re ⟨ha.le, ha1⟩ hs).tendsto_sum_nat
    refine h.congr fun M => Finset.sum_congr rfl fun n _ => ?_
    rw [cpow_neg, one_div]; push_cast; rfl
  -- the finite formula, rearranged
  set G : ℕ → ℂ := fun M =>
    (∑ n ∈ Finset.range N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) +
      (((((M : ℝ) + a : ℝ)) : ℂ) ^ (1 - s) - X ^ (1 - s)) / (1 - s) +
      ∑ k ∈ Finset.range (2 * K),
        (bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ) * (g k M - g k N) +
      (-1 : ℂ) ^ (2 * K + 1) / ((2 * K).factorial : ℂ) *
        (poch s (2 * K) * ∫ x in (N : ℝ)..M, emRemIntegrand s a K x) with hG
  have hFG : ∀ M : ℕ, N ≤ M →
      ∑ n ∈ Finset.range M, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s) = G M := by
    intro M hNM
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hem := em_finite (N := N) (M := M) (p := 2 * K) hNM (by omega) g
      (fun k _ x hx => hasDerivAt_hzDeriv s a k (hpos x hx.1))
      (fun x hx => (hasDerivAt_hzDeriv s a (2 * K) (hpos x hx.1)).continuousAt.continuousWithinAt)
    have hint : ∫ x in (N : ℝ)..M, g 0 x =
        (((((M : ℝ) + a : ℝ)) : ℂ) ^ (1 - s) - X ^ (1 - s)) / (1 - s) := by
      have hd : ∀ x ∈ uIcc (N : ℝ) M, HasDerivAt
          (fun y : ℝ => (((y + a : ℝ)) : ℂ) ^ (1 - s) / (1 - s)) (g 0 x) x := by
        intro x hx
        rw [uIcc_of_le hNM'] at hx
        have hc := (hasStrictDerivAt_cpow_const (c := 1 - s)
          (ofReal_mem_slitPlane.2 (hpos x hx.1))).hasDerivAt.comp_ofReal
        have h3 := (hc.comp_add_const x a).div_const (1 - s)
        convert h3 using 1
        rw [hg0, show 1 - s - 1 = -s by ring]
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, sub_div]
      · refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [uIcc_of_le hNM'] at hx
        exact (hasDerivAt_hzDeriv s a 0 (hpos x hx.1)).continuousAt.continuousWithinAt
    have hrem : ∫ x in (N : ℝ)..M, (perB (2 * K) x : ℂ) * g (2 * K) x =
        poch s (2 * K) * ∫ x in (N : ℝ)..M, emRemIntegrand s a K x := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x
      simp only [hgdef, hzDeriv, emRemIntegrand, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
    have hsum : ∑ n ∈ Finset.Ico N M, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Ico N M, g 0 n := Finset.sum_congr rfl fun n _ => (hg0 n).symm
    rw [hsum, hem, hint, hrem, hG]
    ring
  -- limits
  have hlimg : ∀ k : ℕ, Tendsto (fun M : ℕ => g k M) atTop (𝓝 0) := by
    intro k
    have h := (hzEM_tendsto_cpow ha (c := -s - k) (by simp; linarith [k.cast_nonneg (α := ℝ)])
      ).const_mul ((-1 : ℂ) ^ k * poch s k)
    rw [mul_zero] at h
    exact h
  have hlim1 := hzEM_tendsto_cpow ha (c := 1 - s) (by simp; linarith)
  have hlimI : Tendsto (fun M : ℕ => ∫ x in (N : ℝ)..M, emRemIntegrand s a K x) atTop
      (𝓝 (∫ x in Ioi (N : ℝ), emRemIntegrand s a K x)) :=
    intervalIntegral_tendsto_integral_Ioi _
      (integrableOn_emRemIntegrand ha N hK (by linarith)) tendsto_natCast_atTop_atTop
  have hGlim : Tendsto G atTop (𝓝 (
      (∑ n ∈ Finset.range N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) + (0 - X ^ (1 - s)) / (1 - s) +
      ∑ k ∈ Finset.range (2 * K),
        (bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ) * (0 - g k N) +
      (-1 : ℂ) ^ (2 * K + 1) / ((2 * K).factorial : ℂ) *
        (poch s (2 * K) * ∫ x in Ioi (N : ℝ), emRemIntegrand s a K x))) := by
    refine (((tendsto_const_nhds.add ((hlim1.sub tendsto_const_nhds).div_const _)).add
      (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
        ((hlimg k).sub tendsto_const_nhds))).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hlimI)))
  have hlim := tendsto_nhds_unique (hF.congr' (eventually_atTop.2 ⟨N, hFG⟩)) hGlim
  rw [hlim, hzEM_boundary s a N hK, emMain, emRem]
  have hs1' : s - 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow]
  field_simp
  ring

theorem differentiableAt_emMain {s : ℂ} {a : ℝ} (ha : 0 < a) (N K : ℕ) (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun z => emMain z a N K) s := by
  have hc : ∀ n : ℕ, ((((n : ℝ) + a : ℝ)) : ℂ) ≠ 0 := fun n =>
    ofReal_ne_zero.2 (by positivity)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  unfold emMain poch
  fun_prop (disch := first | exact hc _ | exact Or.inl (hc _) | exact hs1)

theorem differentiableAt_emRem {s : ℂ} {a : ℝ} (ha : 0 < a) (N : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    DifferentiableAt ℂ (fun z => emRem z a N K) s := by
  have hb : (0:ℝ) < N + a := by positivity
  have heq : ∀ z, (∫ x in Ioi (N : ℝ), emRemIntegrand z a K x) =
      mellinOn (Ioi ((N : ℝ) + a)) (fun t => (perB (2 * K) (t - a) : ℂ))
        (1 - z - ((2 * K : ℕ) : ℂ)) := by
    intro z
    simp only [hzEM_shifted_eq]
    rw [hzEM_integral_shift (hzEM_shifted z a K)]
    simp only [mellinOn, hzEM_shifted, smul_eq_mul]
    congr 1; funext t
    rw [mul_comm, show 1 - z - ((2 * K : ℕ) : ℂ) - 1 = -z - ((2 * K : ℕ) : ℂ) by ring]
  have hM : DifferentiableAt ℂ (mellinOn (Ioi ((N : ℝ) + a))
      (fun t => (perB (2 * K) (t - a) : ℂ))) (1 - s - ((2 * K : ℕ) : ℂ)) := by
    refine mellinOn_differentiableAt measurableSet_Ioi (fun t ht => hb.trans ht)
      ((measurable_perB _).comp (measurable_id.sub_const a)).complex_ofReal.aestronglyMeasurable
      (v := (s.re + 2 * K - 1) / 4) (by linarith) ?_
    intro j hj
    have hre : (1 - s - ((2 * K : ℕ) : ℂ)).re = 1 - s.re - 2 * K := by simp
    rw [hre] at hj
    have hint : IntegrableOn (fun t : ℝ => |(bernoulli (2 * K) : ℝ)| * t ^ (j - 1))
        (Ioi ((N : ℝ) + a)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hj.2]) hb).const_mul _
    refine hint.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht => (Real.continuousAt_rpow_const _ _
        (Or.inl (hb.trans (show _ < t from ht)).ne')).continuousWithinAt) measurableSet_Ioi).mul
        ((measurable_perB _).comp (measurable_id.sub_const a)).complex_ofReal.norm.aestronglyMeasurable
    · have ht0 : (0:ℝ) < t := hb.trans ht
      have hp : 0 ≤ t ^ (j - 1) := Real.rpow_nonneg ht0.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (norm_nonneg _)), Complex.norm_real,
        Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_perB_le (by omega) _) hp
  have hpoch : DifferentiableAt ℂ (fun z => poch z (2 * K)) s := by
    unfold poch; fun_prop
  simp only [emRem, heq]
  refine ((hpoch.div_const _).neg).mul ?_
  have hlin : DifferentiableAt ℂ (fun z : ℂ => 1 - z - ((2 * K : ℕ) : ℂ)) s := by fun_prop
  have hc := hM.comp s hlin
  exact hc

private lemma hzEM_isPreconnected (K : ℕ) (hK : 1 ≤ K) :
    IsPreconnected ({z : ℂ | 1 - 2 * (K : ℝ) < z.re} \ {1}) := by
  set A : Set ℂ := {z | 1 - 2 * (K : ℝ) < z.re} ∩ {z | 0 < z.im}
  set B : Set ℂ := {z | 1 - 2 * (K : ℝ) < z.re} ∩ {z | z.im < 0}
  set C : Set ℂ := {z | 1 < z.re}
  set D : Set ℂ := {z | 1 - 2 * (K : ℝ) < z.re} ∩ {z | z.re < 1}
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hA : IsPreconnected A :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected C := (convex_halfSpace_re_gt _).isPreconnected
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h1 : IsPreconnected (A ∪ C) :=
    hA.union (2 + I) ⟨by simp; linarith, by simp⟩ (by simp [C]) hC
  have h2 : IsPreconnected (A ∪ C ∪ B) :=
    h1.union (2 - I) (Or.inr (by simp [C])) ⟨by simp; linarith, by simp⟩ hB
  have h3 : IsPreconnected (A ∪ C ∪ B ∪ D) :=
    h2.union ((1/2 : ℂ) + I) (Or.inl (Or.inl ⟨by simp; linarith, by simp⟩))
      ⟨by simp; linarith, by simp; norm_num⟩ hD
  convert h3 using 1
  ext z
  simp only [A, B, C, D, Set.mem_sdiff, Set.mem_ofPred_eq, mem_singleton_iff, mem_union, mem_inter_iff]

  constructor
  · rintro ⟨hre, hne⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hre, h⟩)
    · rcases lt_trichotomy z.re 1 with h' | h' | h'
      · exact Or.inr ⟨hre, h'⟩
      · exact absurd (Complex.ext (by simpa using h') (by simpa using h)) hne
      · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inl (Or.inl (Or.inl ⟨hre, h⟩))
  · rintro (((⟨hre, h⟩ | h) | ⟨hre, h⟩) | ⟨hre, h⟩)
    · exact ⟨hre, fun e => by subst e; simp at h⟩
    · exact ⟨by linarith, fun e => by subst e; simp at h⟩
    · exact ⟨hre, fun e => by subst e; simp at h⟩
    · exact ⟨hre, fun e => by subst e; simp at h⟩

/-- **EM identity for `ζ(s, a)`** on `Re s > 1 - 2K`, `s ≠ 1`. -/
theorem hurwitzZeta_eq_em {s : ℂ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (N : ℕ) {K : ℕ}
    (hK : 1 ≤ K) (hs1 : s ≠ 1) (hs : 1 - 2 * (K : ℝ) < s.re) :
    hurwitzZeta (a : UnitAddCircle) s = emMain s a N K + emRem s a N K := by
  set U : Set ℂ := {z : ℂ | 1 - 2 * (K : ℝ) < z.re} \ {1} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hf : AnalyticOnNhd ℂ (fun z => hurwitzZeta (a : UnitAddCircle) z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun z => emMain z a N K + emRem z a N K) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      ((differentiableAt_emMain ha N K hz.2).add
        (differentiableAt_emRem ha N hK hz.1)).differentiableWithinAt) hUo
  have h2 : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
  have hfg : (fun z => hurwitzZeta (a : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)]
      fun z => emMain z a N K + emRem z a N K :=
    Filter.eventuallyEq_of_mem hV fun z (hz : 1 < z.re) =>
      hurwitzZeta_eq_em_of_one_lt_re ha ha1 N hK hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (hzEM_isPreconnected K hK) h2 hfg ⟨hs, hs1⟩

/-- Bridge (a): `ζ(s)` by Euler–Maclaurin at `a = 1`. -/
theorem riemannZeta_eq_em {s : ℂ} (N : ℕ) {K : ℕ} (hK : 1 ≤ K) (hs1 : s ≠ 1)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    riemannZeta s = emMain s 1 N K + emRem s 1 N K := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  rw [← hurwitzZeta_eq_em one_pos le_rfl N hK hs1 hs, h1, hurwitzZeta_zero]

/-- Bridge (a'): `ζ₁(s) = (s - 1) ζ(s)` by Euler–Maclaurin at `a = 1`. -/
theorem riemannZeta₁_eq_em {s : ℂ} (N : ℕ) {K : ℕ} (hK : 1 ≤ K) (hs1 : s ≠ 1)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    riemannZeta₁ s = (s - 1) * (emMain s 1 N K + emRem s 1 N K) := by
  rw [← riemannZeta_eq_em N hK hs1 hs, riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.2 hs1), one_mul]

end

end RiemannLab.EM
