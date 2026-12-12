import RiemannLab.MuSum
import RiemannLab.Converse

/-!
# Unconditional behaviour of `M_χ` at infinity

For a non-principal Dirichlet character `χ`, with no hypothesis on the zeros of `L(s, χ)`:

* `tendsto_M_atTop`: `M_χ(x) → 0` as `x → ∞`;
* `exists_bound_M_Ici`: `M_χ` is bounded on `[1, ∞)`;
* `integrableOn_M_tail_of_one_lt`: the tail `∫₁^∞ |M_χ(x)|² x^{1-2α} dx` is finite for `α > 1`.

The limit comes from partial summation against the convergent partial sums
`s(n) = Σ_{k ≤ n} μ(k)χ(k)/k → 1/L(1, χ)` (`tendsto_sum_mu_div`, itself a consequence of
Landau's `Σ_{n ≤ X} μ(n)χ(n) = o(X)`). Writing `r(n) = s(n) - 1/L(1, χ)` and
`v(n) = e^{-x/n²}`, which is increasing in `n` with values in `(0, 1]`,
`Σ_{n ≤ X} μ(n)χ(n)/n · v(n) = r(X) v(X) + v(1)/L(1, χ) - Σ_{n < X} r(n) (v(n+1) - v(n))`.
Since the increments of `v` are nonnegative and telescope, the last sum is at most
`R · v(n₀) + ε` when `|r(n)| ≤ ε` for `n ≥ n₀` and `|r(n)| ≤ R` for `n < n₀`; and `v(n₀) → 0`,
`v(1) → 0` as `x → ∞`.

(The full norm over `(0, ∞)` is still infinite for `α ≥ 1`, because of `x → 0`:
see `not_normFinite_of_one_le`.)
-/

open Complex MeasureTheory Set Filter Topology Finset DirichletCharacter
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Discrete Abel summation** against a shifted partial-sum sequence. For any `c`, `v`, `L`,
with `r(n) = Σ_{k ≤ n} c(k) - L`,
`Σ_{0 < n ≤ X} c(n) v(n) = r(X) v(X) + L v(0) - Σ_{n < X} r(n) (v(n+1) - v(n))`. -/
lemma abel_sum_sub (c v : ℕ → ℂ) (L : ℂ) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, c n * v n = (∑ k ∈ Ioc 0 X, c k - L) * v X + L * v 0
      - ∑ n ∈ range X, (∑ k ∈ Ioc 0 n, c k - L) * (v (n + 1) - v n) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le X), sum_Ioc_succ_top (Nat.zero_le X), sum_range_succ, ih]
    ring

/-- The weight `v_x(n) = e^{-x/max(n,1)²}`; it agrees with `e^{-x/n²}` for `n ≥ 1`. -/
def vw (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x / ((max n 1 : ℕ) : ℝ) ^ 2)

lemma vw_nonneg (x : ℝ) (n : ℕ) : 0 ≤ vw x n := (Real.exp_pos _).le

lemma vw_le_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : vw x n ≤ 1 := by
  unfold vw
  rw [Real.exp_le_one_iff]
  have : 0 ≤ x / ((max n 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [neg_div]; linarith

lemma vw_mono {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : vw x n ≤ vw x (n + 1) := by
  unfold vw
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  have h1 : (1:ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right n 1
  have h2 : ((max n 1 : ℕ) : ℝ) ≤ ((max (n + 1) 1 : ℕ) : ℝ) := by
    exact_mod_cast max_le_max (Nat.le_succ n) le_rfl
  apply div_le_div_of_nonneg_left hx (by positivity)
  exact pow_le_pow_left₀ (by linarith) h2 2

lemma vw_zero (x : ℝ) : vw x 0 = Real.exp (-x) := by simp [vw]

/-- **Key uniform bound.** For every `ε > 0` there are `n₀ ≥ 1` and `R` such that for all `x > 0`,
`‖M_χ(x)‖ ≤ 2ε + ‖1/L(1, χ)‖ e^{-x} + R e^{-x/n₀²}`. -/
lemma norm_M_le_aux (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, 0 < x →
      ‖M χ x‖ ≤ 2 * ε + ‖1 / LFunction χ 1‖ * Real.exp (-x) + R * vw x n₁ := by
  set L : ℂ := 1 / LFunction χ 1 with hL
  set c : ℕ → ℂ := fun n => χ n * (μ n : ℂ) / n with hc
  set r : ℕ → ℂ := fun n => ∑ k ∈ Ioc 0 n, c k - L with hr
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_mu_div χ hχ) ε hε
  have hrε : ∀ n, n₀ ≤ n → ‖r n‖ ≤ ε := by
    intro n hn
    have := hn₀ n hn
    rw [dist_eq_norm] at this
    exact this.le
  refine ⟨max n₀ 1, le_max_right _ _, ∑ n ∈ range (max n₀ 1), ‖r n‖,
    sum_nonneg fun _ _ => norm_nonneg _, fun x hx => ?_⟩
  set n₁ := max n₀ 1 with hn₁
  set R : ℝ := ∑ n ∈ range n₁, ‖r n‖ with hR
  have hRle : ∀ n ∈ range n₁, ‖r n‖ ≤ R := fun n hn =>
    single_le_sum (f := fun n => ‖r n‖) (fun _ _ => norm_nonneg _) hn
  set v : ℕ → ℂ := fun n => ((vw x n : ℝ) : ℂ) with hv
  have hnormΔ : ∀ n, ‖v (n + 1) - v n‖ = vw x (n + 1) - vw x n := by
    intro n
    rw [hv]
    simp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr (vw_mono hx.le n))]
  -- bound on each partial sum
  have hpart : ∀ X : ℕ, n₁ ≤ X →
      ‖∑ n ∈ Ioc 0 X, c n * v n‖ ≤ 2 * ε + ‖L‖ * Real.exp (-x) + R * vw x n₁ := by
    intro X hX
    rw [abel_sum_sub c v L X]
    have hT1 : ‖r X * v X‖ ≤ ε := by
      rw [norm_mul, hv]
      simp only
      rw [Complex.norm_real, Real.norm_of_nonneg (vw_nonneg x X)]
      have := hrε X ((le_max_left _ _).trans hX)
      have h1 := vw_le_one hx.le X
      nlinarith [norm_nonneg (r X), vw_nonneg x X]
    have hT2 : ‖L * v 0‖ = ‖L‖ * Real.exp (-x) := by
      rw [norm_mul, hv]
      simp only
      rw [Complex.norm_real, vw_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hT3 : ‖∑ n ∈ range X, r n * (v (n + 1) - v n)‖ ≤ R * vw x n₁ + ε := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul, hnormΔ]
      rw [← sum_range_add_sum_Ico _ hX]
      have hA : ∑ n ∈ range n₁, ‖r n‖ * (vw x (n + 1) - vw x n) ≤ R * vw x n₁ := by
        calc ∑ n ∈ range n₁, ‖r n‖ * (vw x (n + 1) - vw x n)
            ≤ ∑ n ∈ range n₁, R * (vw x (n + 1) - vw x n) :=
              sum_le_sum fun n hn =>
                mul_le_mul_of_nonneg_right (hRle n hn) (sub_nonneg.mpr (vw_mono hx.le n))
          _ = R * (vw x n₁ - vw x 0) := by rw [← mul_sum, sum_range_sub (vw x)]
          _ ≤ R * vw x n₁ := by
              have := vw_nonneg x 0
              have hR0 : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
              nlinarith
      have hB : ∑ n ∈ Ico n₁ X, ‖r n‖ * (vw x (n + 1) - vw x n) ≤ ε := by
        calc ∑ n ∈ Ico n₁ X, ‖r n‖ * (vw x (n + 1) - vw x n)
            ≤ ∑ n ∈ Ico n₁ X, ε * (vw x (n + 1) - vw x n) :=
              sum_le_sum fun n hn =>
                mul_le_mul_of_nonneg_right
                  (hrε n ((le_max_left _ _).trans (mem_Ico.mp hn).1))
                  (sub_nonneg.mpr (vw_mono hx.le n))
          _ ≤ ∑ n ∈ range X, ε * (vw x (n + 1) - vw x n) := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
                mul_nonneg hε.le (sub_nonneg.mpr (vw_mono hx.le n))
              intro n hn
              exact mem_range.mpr (mem_Ico.mp hn).2
          _ = ε * (vw x X - vw x 0) := by rw [← mul_sum, sum_range_sub (vw x)]
          _ ≤ ε := by
              have := vw_nonneg x 0
              have := vw_le_one hx.le X
              nlinarith
      linarith
    calc _ ≤ ‖r X * v X + L * v 0‖ + ‖∑ n ∈ range X, r n * (v (n + 1) - v n)‖ :=
          norm_sub_le _ _
      _ ≤ ‖r X * v X‖ + ‖L * v 0‖ + ‖∑ n ∈ range X, r n * (v (n + 1) - v n)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [hT2]; linarith
  -- pass to the limit
  have hlim := (tendsto_M_partial χ hχ hx).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n₁] with X hX
  have heq : ∑ n ∈ Ioc 0 X, χ n * (μ n : ℂ) / n * ((Real.exp (-x / (n : ℝ) ^ 2) : ℝ) : ℂ)
      = ∑ n ∈ Ioc 0 X, c n * v n := by
    refine sum_congr rfl fun n hn => ?_
    have h1 : max n 1 = n := max_eq_left (mem_Ioc.mp hn).1
    simp only [hc, hv, vw, h1]
  rw [heq]
  exact hpart X hX

/-- **`M_χ(x) → 0` as `x → ∞`** (partial summation against Landau's
`Σ_{n ≤ X} μ(n)χ(n) = o(X)`, through `Σ_{n ≤ X} μ(n)χ(n)/n → 1/L(1, χ)`). Unconditional. -/
theorem tendsto_M_atTop (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (M χ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n₁, hn₁, R, hR0, hb⟩ := norm_M_le_aux χ hχ (ε := ε / 4) (by positivity)
  have hn₁r : (0:ℝ) < ((max n₁ 1 : ℕ) : ℝ) := by
    have : 1 ≤ max n₁ 1 := le_max_right _ _
    exact_mod_cast this
  have hv : Tendsto (fun x : ℝ => vw x n₁) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_div_const (pow_pos hn₁r 2))
    refine h.congr fun x => ?_
    simp [vw, neg_div]
  have hsmall : Tendsto (fun x : ℝ => ‖1 / LFunction χ 1‖ * Real.exp (-x) + R * vw x n₁) atTop
      (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ‖1 / LFunction χ 1‖).add
      (hv.const_mul R)
    simpa using this
  filter_upwards [(hsmall.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 4))),
    eventually_gt_atTop 0] with x hx hx0
  rw [dist_zero_right]
  have := hb x hx0
  linarith

/-- **`M_χ` is bounded on `[1, ∞)`.** Unconditional, for `χ ≠ 1`. -/
lemma exists_bound_M_Ici (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ B, ∀ x, 1 ≤ x → ‖M χ x‖ ≤ B := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((tendsto_M_atTop χ hχ).norm.eventually (ge_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1)))
  have hsub : Icc (1:ℝ) (max a 1) ⊆ Ioi 0 := fun x hx => by
    simp only [Set.mem_Ioi]; linarith [hx.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_M χ).mono hsub)
  refine ⟨max C 1, fun x hx => ?_⟩
  rcases le_or_gt x (max a 1) with h | h
  · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
  · exact (ha x ((le_max_left _ _).trans h.le)).trans (le_max_right _ _)

/-- **The tail is finite for `α > 1`:** `∫₁^∞ |M_χ(x)|² x^{1-2α} dx < ∞`. Unconditional, for
`χ ≠ 1`. (The full norm over `(0, ∞)` is still infinite for `α ≥ 1` because of `x → 0`,
`not_normFinite_of_one_le`.) -/
theorem integrableOn_M_tail_of_one_lt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : 1 < α) :
    IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
  obtain ⟨B, hB⟩ := exists_bound_M_Ici χ hχ
  have hint : IntegrableOn (fun x : ℝ => B ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have hcont : ContinuousOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
    have hsub : Ioi (1:ℝ) ⊆ Ioi 0 := fun x hx => by simp only [Set.mem_Ioi] at hx ⊢; linarith
    refine (((continuousOn_M χ).mono hsub).norm.pow 2).mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
      simp only [Set.mem_Ioi] at hx; linarith)
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  simp only [Set.mem_Ioi] at hx
  have hxp : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg (by linarith) _
  have hM := hB x hx.le
  rw [Real.norm_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖M χ x‖ := norm_nonneg _
  gcongr

end RiemannLab
