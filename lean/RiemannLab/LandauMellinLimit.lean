import RiemannLab.LandauMellin
import RiemannLab.LogDerivOrder

/-!
# Landau's theorem at the boundary: a quantitative one-sided bound at a zero on `Re s = β`

`LandauMellin.lean` turns a one-sided bound `S(n) ≤ n + C n^β` into "no zeros on `Re s > β`".
This file treats zeros **on** the line `Re s = β`, where the qualitative bridge says nothing, and
extracts an explicit lower bound on the constant `C`.

Setting: `a ≥ 0` with partial sums `S(n) = Σ_{k ≤ n} a k ≤ K₁ n`, an entire `E` with
`LSeries a = 1/(s-1) - E'/E` on `Re s > 1`, `E` nonzero on the real ray `[β, ∞)`, and a sign
`ε = ±1`. Assume the one-sided bound
`ε (n - S(n)) + C n^β + K ≥ 0` for all `n ≥ 1` (`K ≥ 0`),
i.e. `S(n) ≤ n + C n^β + K` (`ε = 1`) or `S(n) ≥ n - C n^β - K` (`ε = -1`).
If `E(ρ) = 0` with `Re ρ = β`, then `1/‖ρ‖ ≤ C` (`inv_norm_le_of_partialSum_defect`).

**Proof.** The defect `T(n) = ε (n - S(n)) + C n^β + K ≥ 0` has the Dirichlet series
`D(s) = Σ T(n) n^{-1-s}` with nonnegative coefficients. On `Re s > 1`
`E · D = Q := ε (E (Z₀ + 1/s - R) + E'/s) + E (C ζ(s+1-β) + K ζ(s+1))`, where
`ζ = Z₀ + 1/(s-1)` and `R(s) = Σ S(n) g_n(s)` is holomorphic on `Re s > 0`. `Q` is holomorphic on
`Re s > β`, so by Landau's theorem (`LandauNonneg.lean`) `D` converges absolutely there, and
`‖D(σ + it)‖ ≤ D(σ)` for `σ > β` (nonnegative coefficients). As `h → 0⁺`:
* `h · D(β + h) → C` (the pole of `C ζ(s+1-β)` at `s = β`; `E(β) ≠ 0`);
* `h · D(ρ + h) → ε m/ρ`, where `m ≥ 1` is the order of the zero of `E` at `ρ`
  (`(z - ρ) E'(z)/E(z) → m`, `LogDerivOrder.lean`).
Hence `m/‖ρ‖ ≤ C`, and `1/‖ρ‖ ≤ C`.

**Honesty label.** Classical (Landau 1905; this is the mechanism behind E. Schmidt's 1903
theorem `ψ(x) - x = Ω±(x^{1/2})`, cf. Ingham, *The distribution of prime numbers*, Ch. V), newly
formalised here in the discrete Abel-summation form. The one-sided bound is an input. See
`OmegaPsiHalf.lean` for the unconditional applications at `β = 1/2`.
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- A Dirichlet series with nonnegative coefficients is dominated on vertical lines by its value
on the real axis. -/
lemma norm_LSeries_le_re_of_nonneg {d : ℕ → ℂ} (hd : 0 ≤ d) {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv d < s.re) : ‖LSeries d s‖ ≤ (LSeries d (s.re : ℂ)).re := by
  have hsum : LSeriesSummable d s := LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  have hsum' : LSeriesSummable d (s.re : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hs)
  have heq : ∀ n, ‖LSeries.term d s n‖ = (LSeries.term d (s.re : ℂ) n).re := by
    intro n
    have hnn := LSeries.term_nonneg (hd n) s.re
    rw [← Complex.re_eq_norm.mpr hnn |>.symm.trans rfl, LSeries.norm_term_eq,
      LSeries.norm_term_eq]
    simp
  rw [LSeries, LSeries, Complex.re_tsum hsum']
  calc ‖∑' n, LSeries.term d s n‖ ≤ ∑' n, ‖LSeries.term d s n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsum)
    _ = _ := tsum_congr heq

/-- **Log-derivative at a zero, with the analytic order.** If `E` is analytic at `ρ`, `E ρ = 0`
and `E` is not identically zero near `ρ`, then `m := analyticOrderNatAt E ρ ≥ 1`, `E ≠ 0` on a
punctured neighbourhood of `ρ`, and `(z - ρ) E'(z)/E(z) → m`. (Same proof as
`tendsto_sub_mul_logDeriv_of_zero`, with `m` identified as Mathlib's analytic order.) -/
theorem tendsto_sub_mul_logDeriv_analyticOrderNatAt {E : ℂ → ℂ} {ρ : ℂ}
    (hE : AnalyticAt ℂ E ρ) (h0 : E ρ = 0) (hnz : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0) :
    1 ≤ analyticOrderNatAt E ρ ∧ (∀ᶠ z in 𝓝[≠] ρ, E z ≠ 0) ∧
      Tendsto (fun z => (z - ρ) * deriv E z / E z) (𝓝[≠] ρ)
        (𝓝 ((analyticOrderNatAt E ρ : ℕ) : ℂ)) := by
  have hne : analyticOrderAt E ρ ≠ ⊤ := fun h => hnz (analyticOrderAt_eq_top.mp h)
  have hcast : analyticOrderAt E ρ = (analyticOrderNatAt E ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hne).symm
  obtain ⟨g, hg, hg0, hEq⟩ := hE.analyticOrderAt_eq_natCast.mp hcast
  generalize analyticOrderNatAt E ρ = n at hEq ⊢
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have := hEq.self_of_nhds
      simp [h, h0] at this
      exact hg0 this.symm
    · exact h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hD : ∀ᶠ z in 𝓝 ρ, deriv E z =
      ((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * g z + (z - ρ) ^ (k + 1) * deriv g z := by
    filter_upwards [hEq.eventually_nhds, hg.eventually_analyticAt] with z hz hgz
    have h1 : HasDerivAt (fun w => (w - ρ) ^ (k + 1) * g w)
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * 1 * g z + (z - ρ) ^ (k + 1) * deriv g z) z := by
      have hp : HasDerivAt (fun w => (w - ρ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ (k + 1 - 1) * 1) z :=
        HasDerivAt.fun_pow ((hasDerivAt_id z).sub_const ρ) (k + 1)
      have := HasDerivAt.mul hp hgz.differentiableAt.hasDerivAt
      simp only [Nat.add_sub_cancel] at this
      exact this
    have h2 : HasDerivAt E
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * 1 * g z + (z - ρ) ^ (k + 1) * deriv g z) z :=
      h1.congr_of_eventuallyEq (hz.mono fun w hw => by simpa using hw)
    rw [h2.deriv, mul_one]
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hpunct : ∀ᶠ z in 𝓝[≠] ρ, z ≠ ρ := self_mem_nhdsWithin
  have hEne : ∀ᶠ z in 𝓝[≠] ρ, E z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hEq, nhdsWithin_le_nhds hgne, hpunct] with z hz hgz hzρ
    rw [hz, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzρ)) hgz
  refine ⟨hn, hEne, ?_⟩
  have hlim : Tendsto (fun z => ((k + 1 : ℕ) : ℂ) + (z - ρ) * deriv g z / g z) (𝓝 ρ)
      (𝓝 (((k + 1 : ℕ) : ℂ) + (ρ - ρ) * deriv g ρ / g ρ)) := by
    have hc : ContinuousAt (fun z => ((k + 1 : ℕ) : ℂ) + (z - ρ) * deriv g z / g z) ρ := by
      refine continuousAt_const.add (ContinuousAt.div ?_ hg.continuousAt hg0)
      exact (continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt
    exact hc.tendsto
  rw [sub_self, zero_mul, zero_div, add_zero] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hEq, nhdsWithin_le_nhds hD, nhdsWithin_le_nhds hgne,
    hpunct] with z hz hdz hgz hzρ
  have hs : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  rw [hz, hdz, smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **Landau's theorem at the boundary.** Let `a ≥ 0` with `S(n) ≤ K₁ n`, `E` entire with
`E(s) · LSeries a s = E(s)/(s-1) - E'(s)` on `Re s > 1`, `E(x) ≠ 0` for real `x ≥ β`
(`0 < β < 1`), and `ε = ±1`, `K ≥ 0` with `ε (n - S(n)) + C n^β + K ≥ 0` for every `n ≥ 1`.
If `E(ρ) = 0` with `Re ρ = β`, then `m / ‖ρ‖ ≤ C`, where `m = analyticOrderNatAt E ρ ≥ 1` is
the order of the zero. -/
theorem order_div_norm_le_of_partialSum_defect {a : ℕ → ℂ} (ha : 0 ≤ a) {β C K K₁ ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 ≤ K)
    (hSK : ∀ n : ℕ, (S a n).re ≤ K₁ * n)
    (hT : ∀ n : ℕ, 1 ≤ n → 0 ≤ ε * ((n : ℝ) - (S a n).re) + C * (n : ℝ) ^ β + K)
    {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hreal : ∀ x : ℝ, β ≤ x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s)
    {ρ : ℂ} (hρ : ρ.re = β) (hρ0 : E ρ = 0) :
    (analyticOrderNatAt E ρ : ℝ) / ‖ρ‖ ≤ C := by
  have hΩo : IsOpen {s : ℂ | β < s.re} := isOpen_lt continuous_const continuous_re
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- partial sums are real and nonnegative
  have hSnn : ∀ n, 0 ≤ S a n := fun n => Finset.sum_nonneg fun k _ => ha k
  have hSre : ∀ n, S a n = ((S a n).re : ℂ) := fun n =>
    (Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hSnn n)).2.symm]))
  have hSre0 : ∀ n, 0 ≤ (S a n).re := fun n => (Complex.nonneg_iff.mp (hSnn n)).1
  have hS0 : S a 0 = 0 := by simp [S]
  have hK₁ : ∀ n : ℕ, (S a n).re ≤ |K₁| * n := fun n =>
    (hSK n).trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) (Nat.cast_nonneg n))
  have hSnorm : ∀ n : ℕ, ‖S a n‖ ≤ |K₁| * n := by
    intro n
    rw [hSre n, Complex.norm_real, Real.norm_of_nonneg (hSre0 n)]
    exact hK₁ n
  have hpow : ∀ n : ℕ, (n : ℝ) ^ β ≤ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hβ0.ne']
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1.le
  -- the nonnegative defect
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℝ,
      ∀ n, T n = ε * ((n : ℝ) - (S a n).re) + C * (n : ℝ) ^ β + K := ⟨_, fun _ => rfl⟩
  set B : ℝ := 1 + |K₁| + |C| + K with hB
  have hTle : ∀ n : ℕ, 1 ≤ n → |T n| ≤ B * n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [hTdef]
    calc |ε * ((n : ℝ) - (S a n).re) + C * (n : ℝ) ^ β + K|
        ≤ |ε * ((n : ℝ) - (S a n).re)| + |C * (n : ℝ) ^ β| + |K| := abs_add_three _ _ _
      _ = |(n : ℝ) - (S a n).re| + |C| * (n : ℝ) ^ β + K := by
          rw [abs_mul, hεabs, one_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hK]
      _ ≤ ((n : ℝ) + |K₁| * n) + |C| * n + K * n := by
          gcongr
          · rw [abs_le]; constructor <;> nlinarith [hSre0 n, hK₁ n, abs_nonneg K₁]
          · exact hpow n
          · nlinarith
      _ = B * n := by rw [hB]; ring
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, ∀ n, d n = ((T n / n : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hdnn : 0 ≤ d := fun n => by
    rw [hd, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Complex.zero_le_real.mpr (div_nonneg (by rw [hTdef]; exact hT n hn) (Nat.cast_nonneg n))
  have hdfin : LSeries.abscissaOfAbsConv d ≤ 1 := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := d) (x := 0)
      ⟨B, fun n hn => by
        have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [hd, Complex.norm_real, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_div,
          abs_of_pos hn', div_le_iff₀ hn']
        exact hTle n (Nat.pos_of_ne_zero hn)⟩
    simpa using this
  -- the remainder `R(s) = Σ S(n) g_n(s)`
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun s => ∑' n, S a n * MellinKernels.g n s := ⟨_, rfl⟩
  have hRd : DifferentiableOn ℂ R {s | 0 < s.re} := hR ▸ differentiableOn_tsum_g hS0 hSnorm
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  have hζshift : DifferentiableOn ℂ (fun s => riemannZeta (s + 1 - β)) {s : ℂ | β < s.re} := by
    intro s hs
    have hs' : s + 1 - β ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hsβ : β < s.re := hs
      linarith
    exact ((differentiableAt_riemannZeta hs').comp s
      (((differentiableAt_id.add_const 1).sub_const (β : ℂ)))).differentiableWithinAt
  have hζone : DifferentiableOn ℂ (fun s => riemannZeta (s + 1)) {s : ℂ | β < s.re} := by
    intro s hs
    have hs' : s + 1 ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hsβ : β < s.re := hs
      linarith
    exact ((differentiableAt_riemannZeta hs').comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hs0 : ∀ s ∈ {s : ℂ | β < s.re}, s ≠ 0 := by
    intro s hs h
    have hsβ : β < s.re := hs
    rw [h, zero_re] at hsβ; linarith
  have hE' : Differentiable ℂ (deriv E) := fun z =>
    ((hE.differentiableOn.deriv isOpen_univ) z (mem_univ z)).differentiableAt univ_mem
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun s =>
      ε * (E s * (Z₀ s + 1 / s - R s) + deriv E s / s) +
        E s * (C * riemannZeta (s + 1 - β) + K * riemannZeta (s + 1)) := ⟨_, rfl⟩
  have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) {s : ℂ | β < s.re} :=
    (differentiableOn_const 1).div differentiableOn_id hs0
  have hRd' : DifferentiableOn ℂ R {s : ℂ | β < s.re} :=
    hRd.mono fun s (hs : β < s.re) => show 0 < s.re by linarith
  have hQd : DifferentiableOn ℂ Q {s | β < s.re} := by
    rw [hQ]
    refine ((differentiableOn_const _).mul ((hE.differentiableOn.mul
      ((hZ₀d.differentiableOn.add hinv).sub hRd')).add
      (hE'.differentiableOn.div differentiableOn_id hs0))).add
      (hE.differentiableOn.mul (((differentiableOn_const _).mul hζshift).add
        ((differentiableOn_const _).mul hζone)))
  -- the identity `E · LSeries d = Q` on `Re s > 1`
  have hrel : ∀ s : ℂ, 1 < s.re → E s * LSeries d s = Q s := by
    intro s hs
    have hsβ : β < s.re := by linarith
    have hsne : s ≠ 0 := hs0 s hsβ
    have hs1 : s - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsb : 1 < (s + 1 - β).re := by simp; linarith
    have hsbne : s + 1 - (β : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs1' : 1 < (s + 1).re := by simp; linarith
    have hs1ne : s + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hterm : ∀ n : ℕ, LSeries.term d s n = ε * (1 / (n : ℂ) ^ s -
        S a n * (n : ℂ) ^ (-(s + 1))) + (C * (1 / (n : ℂ) ^ (s + 1 - β)) +
        K * (1 / (n : ℂ) ^ (s + 1))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_def, hS0, zero_cpow hsne, zero_cpow hsbne, zero_cpow hs1ne]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [LSeries.term_def, if_neg hn.ne', hd, hTdef]
        have hcast : ((ε * ((n : ℝ) - (S a n).re) + C * (n : ℝ) ^ β + K) / n : ℝ) =
            (ε * ((n : ℂ) - S a n) + C * (n : ℂ) ^ (β : ℂ) + K) / n := by
          push_cast
          rw [← hSre n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          push_cast; ring
        rw [hcast, cpow_neg, cpow_add _ _ hn0, cpow_sub _ _ hn0, cpow_add _ _ hn0, cpow_one]
        have h1 : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
        have h2 : (n : ℂ) ^ (β : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
        field_simp
        ring
    have hA : Summable fun n : ℕ => 1 / (n : ℂ) ^ s := summable_one_div_nat_cpow.mpr hs
    have hB' : Summable fun n : ℕ => 1 / (n : ℂ) ^ (s + 1 - β) :=
      summable_one_div_nat_cpow.mpr hsb
    have hB1 : Summable fun n : ℕ => 1 / (n : ℂ) ^ (s + 1) :=
      summable_one_div_nat_cpow.mpr hs1'
    have hD : Summable fun n : ℕ => S a n * (n : ℂ) ^ (-(s + 1)) := by
      refine Summable.of_norm_bounded
        ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left |K₁|) ?_
      intro n
      rw [norm_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hS0]
        exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg le_rfl _)
      · rw [Complex.norm_natCast_cpow_of_pos hn]
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        calc ‖S a n‖ * (n : ℝ) ^ (-(s + 1)).re ≤ |K₁| * n * (n : ℝ) ^ (-(s + 1)).re :=
              mul_le_mul_of_nonneg_right (hSnorm n) (Real.rpow_nonneg hnr.le _)
          _ = |K₁| * (n : ℝ) ^ (-s.re) := by
              rw [mul_assoc]; congr 1
              rw [show (-(s + 1)).re = -s.re - 1 by simp; ring, Real.rpow_sub hnr, Real.rpow_one]
              field_simp
    have hLd : LSeries d s = ε * (riemannZeta s - (LSeries a s / s + R s)) +
        (C * riemannZeta (s + 1 - β) + K * riemannZeta (s + 1)) := by
      rw [LSeries, tsum_congr hterm, Summable.tsum_add ((hA.sub hD).mul_left _)
        ((hB'.mul_left _).add (hB1.mul_left _)), tsum_mul_left, Summable.tsum_sub hA hD,
        Summable.tsum_add (hB'.mul_left _) (hB1.mul_left _), tsum_mul_left, tsum_mul_left,
        ← zeta_eq_tsum_one_div_nat_cpow hs, ← zeta_eq_tsum_one_div_nat_cpow hsb,
        ← zeta_eq_tsum_one_div_nat_cpow hs1',
        tsum_S_mul_cpow_eq hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), hR]
    have hζ := hZ₀ s (fun h => hs1 (by rw [h, sub_self]))
    have key : 1 / (s - 1) - 1 / (s - 1) / s - 1 / s = 0 := by
      field_simp; ring
    rw [hLd, hζ, hQ]
    linear_combination (-(ε : ℂ) / s) * hlog s hs + (ε : ℂ) * E s * key
  have hrelW := mul_LSeries_eq_of_rel hdfin hE.differentiableOn hQd hrel
  -- Landau: absolute convergence on `Re s > β`
  have hUo : IsOpen ({s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ) :=
    hE.continuous.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hray : ∀ x : ℝ, β < x → (x : ℂ) ∈ {s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ := fun x hx =>
    ⟨show β < (x : ℂ).re by simpa using hx, hreal x hx.le⟩
  have hdβ : LSeries.abscissaOfAbsConv d ≤ β := by
    refine LSeries.abscissaOfAbsConv_le_of_real_ray hdnn hUo hray
      (f := fun s => Q s / E s) ((hQd.mono inter_subset_left).div
        (hE.differentiableOn.mono inter_subset_left) fun s hs => hs.2) ?_
        (lt_of_le_of_lt hdfin (EReal.coe_lt_top _))
    intro s hs hsc
    show Q s / E s = _
    rw [← hrelW s hs.1 hsc, mul_div_cancel_left₀ _ hs.2]
  have hDQ : ∀ s : ℂ, β < s.re → E s ≠ 0 → LSeries d s =
      ε * (Z₀ s + 1 / s - R s) + ε * (deriv E s / (E s * s)) +
        (C * riemannZeta (s + 1 - β) + K * riemannZeta (s + 1)) := by
    intro s hs hEs
    have h := hrelW s hs (lt_of_le_of_lt hdβ (by exact_mod_cast hs))
    have hsne := hs0 s hs
    have h' : LSeries d s = Q s / E s := by rw [← h, mul_div_cancel_left₀ _ hEs]
    rw [h', hQ]
    field_simp
  -- the inequality on vertical lines
  have hineq : ∀ s : ℂ, β < s.re → ‖LSeries d s‖ ≤ (LSeries d (s.re : ℂ)).re := fun s hs =>
    norm_LSeries_le_re_of_nonneg hdnn (lt_of_le_of_lt hdβ (by exact_mod_cast hs))
  -- limits along `h → 0⁺`
  have hβne : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
  have hEβ : E β ≠ 0 := hreal β le_rfl
  have hρne : ρ ≠ 0 := by intro h; rw [h, zero_re] at hρ; linarith
  have hρim : ρ.im ≠ 0 := by
    intro h
    have : ρ = (β : ℂ) := Complex.ext (by simp [hρ]) (by simp [h])
    exact hEβ (this ▸ hρ0)
  -- the order of the zero
  have hnz : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0 := by
    intro h
    have hA : AnalyticOnNhd ℂ E univ := hE.differentiableOn.analyticOnNhd isOpen_univ
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ ρ) h (mem_univ (2 : ℂ))
    exact hreal 2 (by linarith) (by simpa using this)
  obtain ⟨hm1, hEne, hord⟩ :=
    tendsto_sub_mul_logDeriv_analyticOrderNatAt (hE.analyticAt ρ) hρ0 hnz
  generalize analyticOrderNatAt E ρ = m at hm1 hord ⊢
  -- continuity of the regular parts
  have hRc : ∀ s : ℂ, 0 < s.re → ContinuousAt R s := fun s hs =>
    (hRd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)).continuousAt
  have hζc : ∀ s : ℂ, s ≠ 1 → ContinuousAt riemannZeta s := fun s hs =>
    (differentiableAt_riemannZeta hs).continuousAt
  obtain ⟨A, hAdef⟩ : ∃ A : ℂ → ℂ, A = fun s => ε * (Z₀ s + 1 / s - R s) +
    ε * (deriv E s / (E s * s)) + K * riemannZeta (s + 1) := ⟨_, rfl⟩
  have hζ1 : ∀ z : ℂ, z + 1 ≠ 1 → ContinuousAt (fun s : ℂ => riemannZeta (s + 1)) z :=
    fun z hz => ((differentiableAt_riemannZeta hz).comp z
      (differentiableAt_id.add_const (1 : ℂ))).continuousAt
  have hζβ : ∀ z : ℂ, z + 1 - β ≠ 1 →
      ContinuousAt (fun s : ℂ => riemannZeta (s + 1 - β)) z :=
    fun z hz => ((differentiableAt_riemannZeta hz).comp z
      ((differentiableAt_id.add_const (1 : ℂ)).sub_const (β : ℂ))).continuousAt
  have hc1 : ∀ z : ℂ, 0 < z.re → ContinuousAt (fun s : ℂ => Z₀ s + 1 / s - R s) z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; exact lt_irrefl _ hz
    have h1 : ContinuousAt (fun s : ℂ => 1 / s) z := continuousAt_const.div continuousAt_id hz0
    exact (hZ₀d.continuous.continuousAt.add h1).sub (hRc z hz)
  have hc2 : ContinuousAt (fun s : ℂ => deriv E s / (E s * s)) (β : ℂ) := by
    have h1 : ContinuousAt (fun s : ℂ => E s * s) (β : ℂ) :=
      hE.continuous.continuousAt.mul continuousAt_id
    exact hE'.continuous.continuousAt.div h1 (mul_ne_zero hEβ hβne)
  have hAc : ContinuousAt A β := by
    rw [hAdef]
    have h3 := hζ1 (β : ℂ) (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
    have h4 := hc1 (β : ℂ) (by simpa using hβ0)
    exact ((h4.const_mul (ε : ℂ)).add (hc2.const_mul (ε : ℂ))).add (h3.const_mul (K : ℂ))
  obtain ⟨Bf, hBdef⟩ : ∃ Bf : ℂ → ℂ, Bf = fun s => ε * (Z₀ s + 1 / s - R s) +
    (C * riemannZeta (s + 1 - β) + K * riemannZeta (s + 1)) := ⟨_, rfl⟩
  have hBc : ContinuousAt Bf ρ := by
    rw [hBdef]
    have h1 := hζβ ρ (by
      intro h; have := congrArg Complex.im h; simp at this; exact hρim this)
    have h2 := hζ1 ρ (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
    have h4 := hc1 ρ (by rw [hρ]; exact hβ0)
    exact (h4.const_mul (ε : ℂ)).add ((h1.const_mul (C : ℂ)).add (h2.const_mul (K : ℂ)))
  -- paths `h ↦ β + h`, `h ↦ ρ + h`, `h ↦ 1 + h`
  have hpath : ∀ z₀ : ℂ, Tendsto (fun h : ℝ => z₀ + (h : ℂ)) (𝓝[>] 0) (𝓝 z₀) := by
    intro z₀
    have : Tendsto (fun h : ℝ => z₀ + (h : ℂ)) (𝓝 0) (𝓝 (z₀ + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hpath' : ∀ z₀ : ℂ, Tendsto (fun h : ℝ => z₀ + (h : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
    intro z₀
    refine tendsto_nhdsWithin_iff.mpr ⟨hpath z₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    show z₀ + (h : ℂ) ≠ z₀
    intro heq
    have : (h : ℂ) = 0 := by linear_combination heq
    exact hh.ne' (by exact_mod_cast this)
  have hh0 : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hpath 0
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  -- the real limit: `h · D(β + h) → C`
  have hres : Tendsto (fun h : ℝ => (h : ℂ) * riemannZeta (1 + h)) (𝓝[>] 0) (𝓝 1) := by
    have := riemannZeta_residue_one.comp (hpath' 1)
    refine this.congr fun h => ?_
    simp [Function.comp]
  have hlimR : Tendsto (fun h : ℝ => (h : ℂ) * LSeries d ((β : ℂ) + h)) (𝓝[>] 0)
      (𝓝 (C : ℂ)) := by
    have hlim : Tendsto (fun h : ℝ => (h : ℂ) * A ((β : ℂ) + h) +
        C * ((h : ℂ) * riemannZeta (1 + h))) (𝓝[>] 0) (𝓝 (0 * A β + C * 1)) :=
      (hh0.mul ((hAc.tendsto).comp (hpath β))).add (tendsto_const_nhds.mul hres)
    rw [zero_mul, zero_add, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hpos] with h hh
    have hs : β < ((β : ℂ) + h).re := by simp; linarith
    have hEs : E ((β : ℂ) + h) ≠ 0 := by
      have := hreal (β + h) (by linarith)
      simpa using this
    rw [hDQ _ hs hEs, hAdef]
    have : (β : ℂ) + h + 1 - β = 1 + h := by ring
    rw [this]
    ring
  -- the complex limit: `h · D(ρ + h) → ε m / ρ`
  have hordh : Tendsto (fun h : ℝ => (h : ℂ) * deriv E (ρ + h) / E (ρ + h)) (𝓝[>] 0)
      (𝓝 (m : ℂ)) := by
    refine (hord.comp (hpath' ρ)).congr fun h => ?_
    simp [Function.comp]
  have hlimC : Tendsto (fun h : ℝ => (h : ℂ) * LSeries d (ρ + h)) (𝓝[>] 0)
      (𝓝 (ε * ((m : ℂ) / ρ))) := by
    have hlim : Tendsto (fun h : ℝ => (h : ℂ) * Bf (ρ + h) +
        ε * ((h : ℂ) * deriv E (ρ + h) / E (ρ + h) / (ρ + h))) (𝓝[>] 0)
        (𝓝 (0 * Bf ρ + ε * ((m : ℂ) / ρ))) :=
      (hh0.mul ((hBc.tendsto).comp (hpath ρ))).add
        (tendsto_const_nhds.mul (hordh.div (hpath ρ) hρne))
    rw [zero_mul, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hpos, (hpath' ρ).eventually hEne] with h hh hEs
    have hs : β < (ρ + h).re := by simp [hρ]; linarith
    have hs0' : ρ + (h : ℂ) ≠ 0 := hs0 _ hs
    rw [hDQ _ hs hEs, hBdef]
    simp only [mul_inv, div_eq_mul_inv]
    ring
  -- compare
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(h : ℂ) * LSeries d (ρ + h)‖ ≤
      ((h : ℂ) * LSeries d ((β : ℂ) + h)).re := by
    filter_upwards [hpos] with h hh
    have hs : β < (ρ + h).re := by simp [hρ]; linarith
    have h1 := hineq _ hs
    have hre : (((ρ + h).re : ℝ) : ℂ) = (β : ℂ) + h := by simp [hρ]
    rw [hre] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left h1 hh.le
  have hfin := le_of_tendsto_of_tendsto hlimC.norm (Complex.continuous_re.tendsto _ |>.comp hlimR) hle
  have hn : ‖(ε : ℂ) * ((m : ℂ) / ρ)‖ = (m : ℝ) / ‖ρ‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hεabs, one_mul,
      Complex.norm_natCast]
  rw [hn] at hfin
  exact hfin

/-- **Landau's theorem at the boundary** (order-free form): under the hypotheses of
`order_div_norm_le_of_partialSum_defect`, `1 / ‖ρ‖ ≤ C`. -/
theorem inv_norm_le_of_partialSum_defect {a : ℕ → ℂ} (ha : 0 ≤ a) {β C K K₁ ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 ≤ K)
    (hSK : ∀ n : ℕ, (S a n).re ≤ K₁ * n)
    (hT : ∀ n : ℕ, 1 ≤ n → 0 ≤ ε * ((n : ℝ) - (S a n).re) + C * (n : ℝ) ^ β + K)
    {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hreal : ∀ x : ℝ, β ≤ x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s)
    {ρ : ℂ} (hρ : ρ.re = β) (hρ0 : E ρ = 0) :
    1 / ‖ρ‖ ≤ C := by
  have h := order_div_norm_le_of_partialSum_defect ha hε hβ0 hβ1 hK hSK hT hE hreal hlog hρ hρ0
  have hnz : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0 := by
    intro h
    have hA : AnalyticOnNhd ℂ E univ := hE.differentiableOn.analyticOnNhd isOpen_univ
    have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ ρ) h (mem_univ (2 : ℂ))
    exact hreal 2 (by linarith) (by simpa using this)
  have hm1 := (tendsto_sub_mul_logDeriv_analyticOrderNatAt (hE.analyticAt ρ) hρ0 hnz).1
  have hm : (1 : ℝ) / ‖ρ‖ ≤ (analyticOrderNatAt E ρ : ℝ) / ‖ρ‖ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm1) (norm_nonneg _)
  exact hm.trans h

end RiemannLab
