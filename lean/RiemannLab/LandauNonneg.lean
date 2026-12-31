import Mathlib

/-!
# Landau's theorem for Dirichlet series with nonnegative coefficients

Classical theorem of Landau (1905), formalised here:

* `LSeries.summable_of_taylor_nonneg` (Taylor step): if `a ≥ 0`, `F` is holomorphic on the ball
  `B(c, r)` around a real point `c` of absolute convergence and agrees with `LSeries a` near `c`,
  then `LSeries a` converges absolutely at every real `y < c` with `c - y < r`. Proof: the Taylor
  coefficients of `F` at `c` are `(-1)^n/n! · Σ a_k (log k)^n k^{-c}`, all terms of the Taylor
  series at `y` are nonnegative, and swapping the nonnegative double sum gives `Σ a_k k^{-y}`.
* `LSeries.abscissaOfAbsConv_le_of_real_ray` (strong form): only the real axis matters. If `f`
  is holomorphic on an open set containing the real ray `(σ, ∞)` and agrees with `LSeries a`
  where the latter converges absolutely, then the abscissa of absolute convergence is `≤ σ`.
* Half-plane corollaries `LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane` and
  `LSeries.eqOn_of_differentiableOn_halfPlane`.

This file is abstract (no L-functions); see `LandauZeroFree.lean` for the Dirichlet `L` corollary.
-/

open Complex LSeries
open scoped ComplexOrder Nat

namespace RiemannLab


/-- Iterated `logMul`. -/
lemma iterate_logMul_apply (a : ℕ → ℂ) (n k : ℕ) :
    (LSeries.logMul^[n] a) k = (Complex.log k) ^ n * a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih]
    ring

/-- The real exponential series. -/
lemma real_exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- **Landau, Taylor step.** If `a ≥ 0`, `c` is a real point right of the abscissa of absolute
convergence, `F` is holomorphic on `B(c, r)` and agrees with `LSeries a` near `c`, then
`LSeries a` converges absolutely at every real `y < c` with `c - y < r`. -/
theorem LSeries.summable_of_taylor_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {F : ℂ → ℂ} {c r y : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (hF : DifferentiableOn ℂ F (Metric.ball (c : ℂ) r))
    (hFeq : F =ᶠ[nhds (c : ℂ)] LSeries a) (hy : y < c) (hyr : c - y < r) :
    LSeriesSummable a y := by
  -- the nonnegative real double sequence
  set b : ℕ → ℕ → ℝ := fun n k =>
    if k = 0 then 0 else (c - y) ^ n * (Real.log k) ^ n / n ! * (‖a k‖ / (k : ℝ) ^ c) with hb
  have hb0 : ∀ n k, 0 ≤ b n k := by
    intro n k
    simp only [hb]
    split_ifs with hk
    · exact le_rfl
    · have : 0 ≤ Real.log k := Real.log_natCast_nonneg k
      have : 0 ≤ c - y := by linarith
      positivity
  -- termwise identification
  have hterm : ∀ n k, ((n ! : ℂ)⁻¹ * ((y : ℂ) - c) ^ n * (-1) ^ n) *
      term (LSeries.logMul^[n] a) c k = (b n k : ℂ) := by
    intro n k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hb]
    · rw [term_of_ne_zero hk, iterate_logMul_apply]
      have hak : a k = ((‖a k‖ : ℝ) : ℂ) := Complex.eq_coe_norm_of_nonneg (ha k)
      have hkc : ((k : ℝ) ^ c : ℝ) = ((k : ℂ) ^ (c : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg k)]; simp
      have hkpos : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) c
      have hkne : ((k : ℂ) ^ (c : ℂ)) ≠ 0 := by
        rw [← hkc]; exact_mod_cast hkpos.ne'
      simp only [hb, hk, ↓reduceIte]
      conv_lhs => rw [hak]
      rw [← hkc, ← Complex.natCast_log]
      have hfac : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hpow : ((y : ℂ) - c) ^ n * (-1) ^ n = ((c : ℂ) - y) ^ n := by
        rw [← mul_pow]; ring
      push_cast
      rw [mul_assoc ((n ! : ℂ)⁻¹), hpow]
      field_simp
  -- summability in k for each n, and value of the inner sum
  have hsumk : ∀ n, Summable (fun k => b n k) := by
    intro n
    have hs : LSeriesSummable (LSeries.logMul^[n] a) c :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
    have : Summable (fun k => (b n k : ℂ)) := by
      simp_rw [← hterm]
      exact hs.mul_left _
    exact Complex.summable_ofReal.mp this
  have hcoef : ∀ n, (n ! : ℂ)⁻¹ • ((y : ℂ) - c) ^ n • iteratedDeriv n F c
      = ((∑' k, b n k : ℝ) : ℂ) := by
    intro n
    rw [(hFeq.iteratedDeriv_eq n), LSeries_iteratedDeriv n (by simpa using hc), LSeries,
      Complex.ofReal_tsum, smul_eq_mul, smul_eq_mul, ← tsum_mul_left, ← tsum_mul_left,
      ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← hterm]
    ring
  -- Taylor series at y
  have hyball : (y : ℂ) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball hF hyball
  simp_rw [hcoef] at htaylor
  have hsumn : Summable (fun n => ∑' k, b n k) :=
    Complex.summable_ofReal.mp htaylor.summable
  -- the product sum
  have hprod : Summable (fun p : ℕ × ℕ => b p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hb0 p.1 p.2)).mpr ⟨hsumk, hsumn⟩
  have hswap : Summable (fun p : ℕ × ℕ => b p.2 p.1) := hprod.prod_symm
  have hk : Summable (fun k => ∑' n, b n k) :=
    ((summable_prod_of_nonneg (fun p => hb0 p.2 p.1)).mp hswap).2
  -- inner sum in n: exponential series
  have hinner : ∀ k, ∑' n, b n k = if k = 0 then 0 else ‖a k‖ / (k : ℝ) ^ y := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hb]
    · simp only [hb, hk0, ↓reduceIte]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have he := (real_exp_hasSum ((c - y) * Real.log k)).mul_right (‖a k‖ / (k : ℝ) ^ c)
      rw [show (fun n : ℕ => (c - y) ^ n * Real.log k ^ n / n ! * (‖a k‖ / (k : ℝ) ^ c)) =
          fun n : ℕ => ((c - y) * Real.log k) ^ n / n ! * (‖a k‖ / (k : ℝ) ^ c) by
          funext n; rw [mul_pow]]
      rw [he.tsum_eq, ← Real.log_rpow hkpos, Real.exp_log (Real.rpow_pos_of_pos hkpos _)]
      rw [Real.rpow_sub hkpos]
      have h1 : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos hkpos c
      have h2 : (0 : ℝ) < (k : ℝ) ^ y := Real.rpow_pos_of_pos hkpos y
      field_simp
  -- conclude
  unfold LSeriesSummable
  refine Summable.of_norm ?_
  have : (fun k => ‖term a (y : ℂ) k‖) = fun k => ∑' n, b n k := by
    funext k
    rw [norm_term_eq, hinner, Complex.ofReal_re]
  rw [this]
  exact hk


/-- Strong Landau theorem: if `f` is holomorphic on an open set containing the real ray
`(σ, ∞)` and agrees with `LSeries a` where the latter converges absolutely, then the
abscissa of absolute convergence is at most `σ`. -/
theorem LSeries.abscissaOfAbsConv_le_of_real_ray {a : ℕ → ℂ} (ha : 0 ≤ a) {σ : ℝ}
    {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hray : ∀ x : ℝ, σ < x → (x : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    (hfeq : ∀ s ∈ U, LSeries.abscissaOfAbsConv a < s.re → f s = LSeries a s)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) :
    LSeries.abscissaOfAbsConv a ≤ σ := by
  by_contra hlt
  push Not at hlt
  -- the abscissa is a real number `t > σ`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, LSeries.abscissaOfAbsConv a = t := by
    induction h : LSeries.abscissaOfAbsConv a with
    | bot => rw [h] at hlt; exact absurd hlt (not_lt_bot)
    | top => rw [h] at hfin; exact absurd hfin (lt_irrefl _)
    | coe t => exact ⟨t, rfl⟩
  rw [ht] at hlt hfin hfeq
  have hσt : σ < t := mod_cast hlt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (t : ℂ) (hray t hσt)
  set c : ℝ := t + ε / 3
  set r : ℝ := 2 * ε / 3
  set y : ℝ := t - ε / 6
  have hsub : Metric.ball (c : ℂ) r ⊆ U := by
    refine subset_trans (Metric.ball_subset_ball' ?_) hball
    rw [dist_comm, Complex.dist_eq, ← Complex.ofReal_sub]
    simp only [Complex.norm_real, Real.norm_eq_abs, c, r]
    rw [show t - (t + ε / 3) = -(ε / 3) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hcU : (c : ℂ) ∈ U := hsub (Metric.mem_ball_self (by positivity))
  have hc : ((t : ℝ) : EReal) < (c : ℝ) := by
    exact_mod_cast (show t < c by simp only [c]; linarith)
  have hFeq : f =ᶠ[nhds (c : ℂ)] LSeries a := by
    have hopen : IsOpen {s : ℂ | t < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (c : ℂ) ∈ {s : ℂ | t < s.re} := by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re, c]; linarith
    filter_upwards [hU.mem_nhds hcU, hopen.mem_nhds hmem] with s hs hs'
    exact hfeq s hs (by exact_mod_cast hs')
  have hsum : LSeriesSummable a y :=
    LSeries.summable_of_taylor_nonneg ha (ht ▸ hc) (hf.mono hsub) hFeq
      (by simp only [y, c]; linarith) (by simp only [y, c, r]; linarith)
  have := hsum.abscissaOfAbsConv_le
  rw [ht, Complex.ofReal_re] at this
  have : t ≤ y := mod_cast this
  simp only [y] at this
  linarith

/-- Identity-theorem step: a function holomorphic on `{σ < re}` agreeing with `LSeries a` on
`{x₀ < re}` agrees with it wherever both make sense. -/
theorem LSeries.eq_of_differentiableOn_halfPlane_of_lt {a : ℕ → ℂ} {σ x₀ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | σ < s.re})
    (hfeq : Set.EqOn f (LSeries a) {s | x₀ < s.re}) :
    ∀ s : ℂ, σ < s.re → LSeries.abscissaOfAbsConv a < s.re → f s = LSeries a s := by
  intro s hσ hA
  obtain ⟨m, hAm, hms⟩ := EReal.exists_between_coe_real hA
  have hms' : m < s.re := mod_cast hms
  set W : Set ℂ := {z | max σ m < z.re}
  have hWopen : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hWsubU : W ⊆ {z | σ < z.re} := fun z (hz : max σ m < z.re) =>
    show σ < z.re from lt_of_le_of_lt (le_max_left _ _) hz
  have hWsubA : W ⊆ {z | LSeries.abscissaOfAbsConv a < z.re} := fun z (hz : max σ m < z.re) => by
    show LSeries.abscissaOfAbsConv a < (z.re : EReal)
    have : m < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    exact lt_trans hAm (by exact_mod_cast this)
  have hfa : AnalyticOnNhd ℂ f W := (hf.mono hWsubU).analyticOnNhd hWopen
  have hLa : AnalyticOnNhd ℂ (LSeries a) W :=
    ((LSeries_differentiableOn a).mono hWsubA).analyticOnNhd hWopen
  have hWconv : Convex ℝ W := convex_halfSpace_re_gt _
  set z₀ : ℂ := ((max (max σ m) x₀ + 1 : ℝ) : ℂ)
  have hz₀W : z₀ ∈ W := by
    simp only [W, z₀, Set.mem_ofPred_eq, Complex.ofReal_re]
    have := le_max_left (max σ m) x₀; linarith
  have hz₀ : f =ᶠ[nhds z₀] LSeries a := by
    have hopen : IsOpen {z : ℂ | x₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : z₀ ∈ {z : ℂ | x₀ < z.re} := by
      simp only [z₀, Set.mem_ofPred_eq, Complex.ofReal_re]
      have := le_max_right (max σ m) x₀; linarith
    filter_upwards [hopen.mem_nhds hmem] with z hz using hfeq hz
  have hsW : s ∈ W := by
    simp only [W, Set.mem_ofPred_eq]; exact max_lt hσ hms'
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hLa hWconv.isPreconnected hz₀W hz₀ hsW

/-- Landau, half-plane form. -/
theorem LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane {a : ℕ → ℂ} (ha : 0 ≤ a)
    {σ x₀ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | σ < s.re}) (hx₀ : LSeries.abscissaOfAbsConv a ≤ x₀)
    (hfeq : Set.EqOn f (LSeries a) {s | x₀ < s.re}) :
    LSeries.abscissaOfAbsConv a ≤ σ :=
  LSeries.abscissaOfAbsConv_le_of_real_ray ha (isOpen_lt continuous_const Complex.continuous_re)
    (fun x hx => by simpa using hx) hf
    (fun s hs hA => LSeries.eq_of_differentiableOn_halfPlane_of_lt hf hfeq s hs hA)
    (lt_of_le_of_lt hx₀ (EReal.coe_lt_top x₀))

/-- Landau, half-plane form: `f` equals `LSeries a` on the whole half-plane `{σ < re}`. -/
theorem LSeries.eqOn_of_differentiableOn_halfPlane {a : ℕ → ℂ} (ha : 0 ≤ a)
    {σ x₀ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s | σ < s.re}) (hx₀ : LSeries.abscissaOfAbsConv a ≤ x₀)
    (hfeq : Set.EqOn f (LSeries a) {s | x₀ < s.re}) :
    Set.EqOn f (LSeries a) {s | σ < s.re} := by
  intro s hs
  have hA := LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane ha hf hx₀ hfeq
  exact LSeries.eq_of_differentiableOn_halfPlane_of_lt hf hfeq s hs
    (lt_of_le_of_lt hA (by exact_mod_cast (show σ < s.re from hs)))

end RiemannLab
