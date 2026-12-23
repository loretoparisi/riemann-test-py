import RiemannLab.MixLower

/-!
# A dyadic model mixture with `f(x) ≍ x^{-σ}`

For `σ > 0` let `r = 2^{-σ}` and consider the dyadic bump series
`f(x) = Σ_{j ≥ 0} r^{j+1} (e^{-x 2^{-(j+1)}} - e^{-x 2^{-j}})`.
It is a `LaplaceMix` with two nodes per bump: index `2k` carries weight `r^{k+1}` at node
`2^{-(k+1)}`, index `2k+1` carries weight `-r^{k+1}` at node `2^{-k}` (the `-1`s of
`g t = e^{-t} - 1` cancel inside each bump). With `φ(y) = e^{-y} - e^{-2y}` each bump is
`r^{j+1} φ(x 2^{-(j+1)})`, and `0 ≤ φ(y) ≤ min(1, y, 1/y)`.

**Proved here (no `sorry`).**
* `dyadicMix σ hσ : LaplaceMix` (for `0 < σ`).
* `dyadicMix_f_eq_bump`, `dyadicMix_f_eq_pow`, `dyadicMix_f_eq`: `f` equals the real bump series
  (in the `φ` form, the natural-power form and the `rpow` form `2^{-(j+1)σ}`, `2^{-(j+1)}`).
* `dyadicMix_upper` (`0 < σ < 1/2`): `‖f x‖ ≤ C x^{-σ}` for `x ≥ 1`
  (the proof only needs `σ < 1`).
* `dyadicMix_lower` (`0 < σ`): `c x^{-σ} ≤ ‖f x‖` for `x ≥ 1`, with `c > 0`.
* `dyadicMix_mean_square_upper`, `dyadicMix_mean_square_lower`:
  `∫_{(X, 2X]} ‖f‖² ≍ X^{1-2σ}`.
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

/-- The dyadic ratio `r = 2^{-σ}`. -/
def dyadicRatio (σ : ℝ) : ℝ := (2 : ℝ) ^ (-σ)

lemma dyadicRatio_pos (σ : ℝ) : 0 < dyadicRatio σ := Real.rpow_pos_of_pos two_pos _

lemma dyadicRatio_lt_one {σ : ℝ} (hσ : 0 < σ) : dyadicRatio σ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσ)

lemma dyadicRatio_two_mul_gt_one {σ : ℝ} (hσ1 : σ < 1) : 1 < 2 * dyadicRatio σ := by
  unfold dyadicRatio
  have h : (2 : ℝ) * 2 ^ (-σ) = 2 ^ (1 - σ) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [h]
  exact Real.one_lt_rpow one_lt_two (by linarith)

/-- `(2^k)^{-σ} = r^k`. -/
lemma dyadicRatio_pow (σ : ℝ) (k : ℕ) : ((2 : ℝ) ^ k) ^ (-σ) = dyadicRatio σ ^ k := by
  unfold dyadicRatio
  rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The weights: `r^{k+1}` at index `2k`, `-r^{k+1}` at index `2k+1`. -/
def dyadicW (σ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then dyadicRatio σ ^ (n / 2 + 1) else -dyadicRatio σ ^ (n / 2 + 1)

/-- The nodes: `2^{-(k+1)}` at index `2k`, `2^{-k}` at index `2k+1`. -/
def dyadicNode (n : ℕ) : ℝ :=
  if n % 2 = 0 then (1 / 2 : ℝ) ^ (n / 2 + 1) else (1 / 2 : ℝ) ^ (n / 2)

@[simp] lemma dyadicW_even (σ : ℝ) (k : ℕ) : dyadicW σ (2 * k) = dyadicRatio σ ^ (k + 1) := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp [dyadicW, h1, h2]

@[simp] lemma dyadicW_odd (σ : ℝ) (k : ℕ) :
    dyadicW σ (2 * k + 1) = -dyadicRatio σ ^ (k + 1) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [dyadicW, h1, h2]

@[simp] lemma dyadicNode_even (k : ℕ) : dyadicNode (2 * k) = (1 / 2 : ℝ) ^ (k + 1) := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp [dyadicNode, h1, h2]

@[simp] lemma dyadicNode_odd (k : ℕ) : dyadicNode (2 * k + 1) = (1 / 2 : ℝ) ^ k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [dyadicNode, h1, h2]

lemma dyadicNode_nonneg (n : ℕ) : 0 ≤ dyadicNode n := by
  unfold dyadicNode; split_ifs <;> positivity

lemma dyadicNode_le_one (n : ℕ) : dyadicNode n ≤ 1 := by
  unfold dyadicNode; split_ifs <;> exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma dyadic_summable_ratio {σ : ℝ} (hσ : 0 < σ) :
    Summable fun k : ℕ => dyadicRatio σ ^ (k + 1) := by
  have h := summable_geometric_of_lt_one (dyadicRatio_pos σ).le (dyadicRatio_lt_one hσ)
  simpa [pow_succ] using h.mul_right (dyadicRatio σ)

private lemma dyadic_half_moment_term_le (σ : ℝ) (n : ℕ) (k : ℕ)
    (hw : |dyadicW σ n| = dyadicRatio σ ^ (k + 1)) :
    ‖((dyadicW σ n : ℝ) : ℂ)‖ * Real.sqrt (dyadicNode n) ≤ dyadicRatio σ ^ (k + 1) := by
  rw [Complex.norm_real, Real.norm_eq_abs, hw]
  have hs : Real.sqrt (dyadicNode n) ≤ 1 := Real.sqrt_le_one.mpr (dyadicNode_le_one n)
  have hr : 0 ≤ dyadicRatio σ ^ (k + 1) := pow_nonneg (dyadicRatio_pos σ).le _
  nlinarith

/-- **The dyadic model mixture.** -/
def dyadicMix (σ : ℝ) (hσ : 0 < σ) : LaplaceMix where
  w n := ((dyadicW σ n : ℝ) : ℂ)
  β n := dyadicNode n
  β_nonneg := dyadicNode_nonneg
  β_le_one := dyadicNode_le_one
  half_moment := by
    have hr := (dyadicRatio_pos σ).le
    refine Summable.even_add_odd ?_ ?_ <;>
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (dyadic_summable_ratio hσ)
    · exact dyadic_half_moment_term_le σ _ k (by
        rw [dyadicW_even, abs_of_nonneg (pow_nonneg hr _)])
    · exact dyadic_half_moment_term_le σ _ k (by
        rw [dyadicW_odd, abs_neg, abs_of_nonneg (pow_nonneg hr _)])

@[simp] lemma dyadicMix_w (σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    (dyadicMix σ hσ).w n = ((dyadicW σ n : ℝ) : ℂ) := rfl

@[simp] lemma dyadicMix_β (σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    (dyadicMix σ hσ).β n = dyadicNode n := rfl

/-! ### The bump `φ(y) = e^{-y} - e^{-2y}` -/

/-- The bump profile `φ(y) = e^{-y} - e^{-2y}`. -/
def dyadicBump (y : ℝ) : ℝ := Real.exp (-y) - Real.exp (-(2 * y))

private lemma dyadicBump_eq (y : ℝ) :
    dyadicBump y = Real.exp (-y) * (1 - Real.exp (-y)) := by
  unfold dyadicBump
  have : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

lemma dyadicBump_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ dyadicBump y := by
  rw [dyadicBump_eq]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-y)
  nlinarith

lemma dyadicBump_le_one {y : ℝ} (hy : 0 ≤ y) : dyadicBump y ≤ 1 := by
  rw [dyadicBump_eq]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-y)
  nlinarith

lemma dyadicBump_le_self {y : ℝ} (hy : 0 ≤ y) : dyadicBump y ≤ y := by
  rw [dyadicBump_eq]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-y)
  have h2 := Real.add_one_le_exp (-y)
  nlinarith

lemma dyadicBump_le_inv {y : ℝ} (hy : 0 < y) : dyadicBump y ≤ 1 / y := by
  rw [dyadicBump_eq, le_div_iff₀ hy]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-y)
  have h2 := Real.add_one_le_exp y
  have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  -- `y e^{-y} ≤ e^y e^{-y} = 1`
  have h4 : y * Real.exp (-y) ≤ 1 := by nlinarith
  nlinarith

/-- On `[1/2, 1]`, `φ(y) ≥ e^{-1}(1 - e^{-1/2}) > 0`. -/
lemma dyadicBump_ge {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 1) :
    Real.exp (-1) * (1 - Real.exp (-(1 / 2))) ≤ dyadicBump y := by
  rw [dyadicBump_eq]
  have ha : Real.exp (-1) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  have hb : Real.exp (-y) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hc : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h0 := Real.exp_pos (-1)
  nlinarith

lemma dyadicBump_const_pos : 0 < Real.exp (-1) * (1 - Real.exp (-(1 / 2))) := by
  have hc : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h0 := Real.exp_pos (-1)
  nlinarith

/-! ### The bump series -/

/-- The `j`-th term `r^{j+1} φ(2^{-(j+1)} x)` of the bump series. -/
def dyadicTerm (σ x : ℝ) (j : ℕ) : ℝ :=
  dyadicRatio σ ^ (j + 1) * dyadicBump ((1 / 2 : ℝ) ^ (j + 1) * x)

lemma dyadicTerm_nonneg (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ dyadicTerm σ x j :=
  mul_nonneg (pow_nonneg (dyadicRatio_pos σ).le _) (dyadicBump_nonneg (by positivity))

lemma dyadicTerm_le (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    dyadicTerm σ x j ≤ dyadicRatio σ ^ (j + 1) := by
  unfold dyadicTerm
  have := dyadicBump_le_one (y := (1 / 2 : ℝ) ^ (j + 1) * x) (by positivity)
  have hr := pow_nonneg (dyadicRatio_pos σ).le (j + 1)
  nlinarith

lemma dyadicTerm_summable {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (dyadicTerm σ x) :=
  Summable.of_nonneg_of_le (dyadicTerm_nonneg σ hx) (dyadicTerm_le σ hx)
    (dyadic_summable_ratio hσ)

lemma dyadicTerm_tsum_nonneg (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ∑' j, dyadicTerm σ x j :=
  tsum_nonneg (dyadicTerm_nonneg σ hx)

private lemma dyadic_pair_eq (σ x : ℝ) (k : ℕ) :
    ((dyadicW σ (2 * k) : ℝ) : ℂ) * g (dyadicNode (2 * k) * x) +
      ((dyadicW σ (2 * k + 1) : ℝ) : ℂ) * g (dyadicNode (2 * k + 1) * x) =
      ((dyadicTerm σ x k : ℝ) : ℂ) := by
  rw [dyadicW_even, dyadicW_odd, dyadicNode_even, dyadicNode_odd]
  unfold dyadicTerm dyadicBump g
  have h2 : (1 / 2 : ℝ) ^ k * x = 2 * ((1 / 2 : ℝ) ^ (k + 1) * x) := by ring
  rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  ring

/-- `f` is the real bump series `Σ_j r^{j+1} φ(2^{-(j+1)} x)`. -/
theorem dyadicMix_f_eq_bump {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    (dyadicMix σ hσ).f x = ((∑' j : ℕ, dyadicTerm σ x j : ℝ) : ℂ) := by
  have hs : Summable fun n => ((dyadicW σ n : ℝ) : ℂ) * g (dyadicNode n * x) :=
    (dyadicMix σ hσ).summable_f hx
  have he : Summable fun k => ((dyadicW σ (2 * k) : ℝ) : ℂ) * g (dyadicNode (2 * k) * x) :=
    hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable fun k =>
      ((dyadicW σ (2 * k + 1) : ℝ) : ℂ) * g (dyadicNode (2 * k + 1) * x) :=
    hs.comp_injective fun a b h => by simpa using h
  have hf : (dyadicMix σ hσ).f x = ∑' n, ((dyadicW σ n : ℝ) : ℂ) * g (dyadicNode n * x) := rfl
  rw [hf, ← tsum_even_add_odd (f := fun n => ((dyadicW σ n : ℝ) : ℂ) * g (dyadicNode n * x))
    he ho, ← he.tsum_add ho, Complex.ofReal_tsum]
  exact tsum_congr fun k => dyadic_pair_eq σ x k

/-- `f` as a bump series with natural powers. -/
theorem dyadicMix_f_eq_pow {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    (dyadicMix σ hσ).f x = ((∑' j : ℕ, ((2 : ℝ) ^ (-σ)) ^ (j + 1) *
      (Real.exp (-(x * (1 / 2 : ℝ) ^ (j + 1))) - Real.exp (-(x * (1 / 2 : ℝ) ^ j))) : ℝ) : ℂ) := by
  rw [dyadicMix_f_eq_bump hσ hx]
  congr 2
  funext j
  unfold dyadicTerm dyadicBump dyadicRatio
  have h1 : (1 / 2 : ℝ) ^ (j + 1) * x = x * (1 / 2 : ℝ) ^ (j + 1) := mul_comm _ _
  have h2 : 2 * (x * (1 / 2 : ℝ) ^ (j + 1)) = x * (1 / 2 : ℝ) ^ j := by ring
  rw [h1, h2]

/-- **`f` as a bump series** (rpow form):
`f(x) = Σ_j 2^{-(j+1)σ} (e^{-x 2^{-(j+1)}} - e^{-x 2^{-j}})`. -/
theorem dyadicMix_f_eq {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    (dyadicMix σ hσ).f x = ((∑' j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * σ) *
      (Real.exp (-(x * 2 ^ (-((j + 1 : ℕ) : ℝ)))) - Real.exp (-(x * 2 ^ (-(j : ℝ))))) : ℝ) : ℂ) := by
  rw [dyadicMix_f_eq_pow hσ hx]
  congr 2
  funext j
  have hw : ((2 : ℝ) ^ (-σ)) ^ (j + 1) = (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * σ) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1; ring
  have hn : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := fun m => by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [hw, hn, hn]

/-- `‖f x‖` is the (nonnegative) bump series. -/
lemma dyadicMix_norm_f {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(dyadicMix σ hσ).f x‖ = ∑' j : ℕ, dyadicTerm σ x j := by
  rw [dyadicMix_f_eq_bump hσ hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dyadicTerm_tsum_nonneg σ hx)]

/-! ### Pointwise bounds on a dyadic block `[2^k, 2^{k+1})` -/

private lemma dyadic_geom_sum_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (q - 1) * ∑ j ∈ range k, q ^ (j + 1) ≤ q ^ (k + 1) := by
  have h : (q - 1) * ∑ j ∈ range k, q ^ (j + 1) = q ^ (k + 1) - q := by
    induction k with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  rw [h]; linarith

private lemma dyadic_sum_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {x : ℝ} {k : ℕ}
    (hk1 : (2 : ℝ) ^ k ≤ x) (hk2 : x < 2 ^ (k + 1)) :
    ∑' j, dyadicTerm σ x j ≤ (2 / (2 * dyadicRatio σ - 1) + 2) * dyadicRatio σ ^ (k + 1) := by
  set r := dyadicRatio σ with hr_def
  have hr0 : 0 < r := dyadicRatio_pos σ
  have hr1 : r < 1 := dyadicRatio_lt_one hσ
  have hq : 1 < 2 * r := dyadicRatio_two_mul_gt_one hσ1
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le h2k hk1
  rw [← (dyadicTerm_summable hσ hx0.le).sum_add_tsum_nat_add k, add_mul]
  refine add_le_add ?_ ?_
  · -- the terms `j < k`: `t_j ≤ (2r)^{j+1} / x`
    have hterm : ∀ j ∈ range k, dyadicTerm σ x j ≤ (2 * r) ^ (j + 1) / x := by
      intro j _
      unfold dyadicTerm
      have hy : 0 < (1 / 2 : ℝ) ^ (j + 1) * x := by positivity
      have hb := dyadicBump_le_inv hy
      have hrj := pow_pos hr0 (j + 1)
      calc r ^ (j + 1) * dyadicBump ((1 / 2 : ℝ) ^ (j + 1) * x)
          ≤ r ^ (j + 1) * (1 / ((1 / 2 : ℝ) ^ (j + 1) * x)) :=
            mul_le_mul_of_nonneg_left hb hrj.le
        _ = (2 * r) ^ (j + 1) / x := by
            rw [mul_pow, one_div_pow]; field_simp
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_div]
    have hS0 : 0 ≤ ∑ j ∈ range k, (2 * r) ^ (j + 1) := sum_nonneg fun j _ => by positivity
    have hgeo := dyadic_geom_sum_le hq k
    have hq1 : 0 < 2 * r - 1 := by linarith
    rw [div_le_iff₀ hx0]
    -- `S ≤ (2r)^{k+1}/(2r-1) = 2^{k+1} r^{k+1}/(2r-1) ≤ 2/(2r-1) r^{k+1} x`
    have hS : ∑ j ∈ range k, (2 * r) ^ (j + 1) ≤ (2 * r) ^ (k + 1) / (2 * r - 1) := by
      rw [le_div_iff₀ hq1]; linarith
    have hpow : (2 * r) ^ (k + 1) = 2 * 2 ^ k * r ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    have hrk := pow_pos hr0 (k + 1)
    have hmono : (2 * r) ^ (k + 1) / (2 * r - 1) ≤ 2 / (2 * r - 1) * r ^ (k + 1) * x := by
      rw [hpow, div_le_iff₀ hq1]
      have : 2 / (2 * r - 1) * r ^ (k + 1) * x * (2 * r - 1) = 2 * r ^ (k + 1) * x := by
        field_simp
      rw [this]; nlinarith
    linarith
  · -- the terms `j ≥ k`: `t_{m+k} ≤ r^{k+1} (1/2)^m`
    have hterm : ∀ m : ℕ, dyadicTerm σ x (m + k) ≤ r ^ (k + 1) * (1 / 2 : ℝ) ^ m := by
      intro m
      unfold dyadicTerm
      have hy0 : 0 ≤ (1 / 2 : ℝ) ^ (m + k + 1) * x := by positivity
      have hb := dyadicBump_le_self hy0
      have hb0 := dyadicBump_nonneg hy0
      have hy : (1 / 2 : ℝ) ^ (m + k + 1) * x ≤ (1 / 2 : ℝ) ^ m := by
        have h1 : (1 / 2 : ℝ) ^ (m + k + 1) * 2 ^ (k + 1) = (1 / 2 : ℝ) ^ m := by
          rw [show m + k + 1 = m + (k + 1) by ring, pow_add, mul_assoc, ← mul_pow]; norm_num
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hk2.le (by positivity)
      have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0.le hr1.le
      have hsplit : r ^ (m + k + 1) = r ^ m * r ^ (k + 1) := by ring
      rw [hsplit]
      have hrk := pow_pos hr0 (k + 1)
      have hrm0 := pow_nonneg hr0.le m
      calc r ^ m * r ^ (k + 1) * dyadicBump ((1 / 2 : ℝ) ^ (m + k + 1) * x)
          ≤ r ^ (k + 1) * dyadicBump ((1 / 2 : ℝ) ^ (m + k + 1) * x) := by
            have := mul_le_mul_of_nonneg_right hrm (mul_nonneg hrk.le hb0)
            nlinarith
        _ ≤ r ^ (k + 1) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (hb.trans hy) hrk.le
    have hsum : Summable fun m : ℕ => r ^ (k + 1) * (1 / 2 : ℝ) ^ m :=
      summable_geometric_two.mul_left _
    refine (Summable.tsum_le_tsum hterm
      ((summable_nat_add_iff k).mpr (dyadicTerm_summable hσ hx0.le)) hsum).trans ?_
    rw [tsum_mul_left, tsum_geometric_two, mul_comm]

private lemma dyadic_sum_ge (σ : ℝ) {x : ℝ} {k : ℕ} (hσ : 0 < σ)
    (hk1 : (2 : ℝ) ^ k ≤ x) (hk2 : x < 2 ^ (k + 1)) :
    Real.exp (-1) * (1 - Real.exp (-(1 / 2))) * dyadicRatio σ ^ (k + 1) ≤
      ∑' j, dyadicTerm σ x j := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le h2k hk1
  refine le_trans ?_ ((dyadicTerm_summable hσ hx0.le).le_tsum k
    fun j _ => dyadicTerm_nonneg σ hx0.le j)
  unfold dyadicTerm
  have hy1 : 1 / 2 ≤ (1 / 2 : ℝ) ^ (k + 1) * x := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ k = 1 / 2 := by
      rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (k + 1) * 2 ^ k := h1.symm
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) * x :=
        mul_le_mul_of_nonneg_left hk1 (pow_nonneg (by norm_num) _)
  have hy2 : (1 / 2 : ℝ) ^ (k + 1) * x ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (k + 1) * x ≤ (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hk2.le (pow_nonneg (by norm_num) _)
      _ = 1 := h1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (dyadicBump_ge hy1 hy2)
    (pow_nonneg (dyadicRatio_pos σ).le _)

/-! ### Main pointwise bounds -/

/-- **Upper bound** `‖f x‖ ≤ C x^{-σ}` on `[1, ∞)`. -/
theorem dyadicMix_upper {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C, ∀ x : ℝ, 1 ≤ x → ‖(dyadicMix σ hσ).f x‖ ≤ C * x ^ (-σ) := by
  set r := dyadicRatio σ
  have hq : 1 < 2 * r := dyadicRatio_two_mul_gt_one (by linarith)
  have hC : 0 ≤ 2 / (2 * r - 1) + 2 := by
    have : 0 < 2 * r - 1 := by linarith
    positivity
  refine ⟨2 / (2 * r - 1) + 2, fun x hx => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx one_lt_two
  have hx0 : 0 < x := by linarith
  rw [dyadicMix_norm_f hσ hx0.le]
  refine (dyadic_sum_le hσ (by linarith) hk1 hk2).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← dyadicRatio_pow]
  exact Real.rpow_le_rpow_of_nonpos hx0 hk2.le (by linarith)

/-- **Lower bound** `c x^{-σ} ≤ ‖f x‖` on `[1, ∞)`. -/
theorem dyadicMix_lower {σ : ℝ} (hσ : 0 < σ) :
    ∃ c > 0, ∀ x : ℝ, 1 ≤ x → c * x ^ (-σ) ≤ ‖(dyadicMix σ hσ).f x‖ := by
  set r := dyadicRatio σ
  have hr0 : 0 < r := dyadicRatio_pos σ
  set c0 := Real.exp (-1) * (1 - Real.exp (-(1 / 2)))
  have hc0 : 0 < c0 := dyadicBump_const_pos
  refine ⟨c0 * r, mul_pos hc0 hr0, fun x hx => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx one_lt_two
  have hx0 : 0 < x := by linarith
  rw [dyadicMix_norm_f hσ hx0.le]
  refine le_trans ?_ (dyadic_sum_ge σ hσ hk1 hk2)
  have hxk : x ^ (-σ) ≤ r ^ k := by
    rw [← dyadicRatio_pow]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith)
  rw [pow_succ]
  have := mul_le_mul_of_nonneg_left hxk (mul_nonneg hc0.le hr0.le)
  nlinarith

/-! ### Mean-square consequences -/

private lemma dyadic_integrableOn_sq (F : LaplaceMix) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖F.f x‖ ^ 2) (Ioi 0) :=
    ((F.continuousOn_f).mono Ioi_subset_Ici_self).norm.pow 2
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma dyadic_rpow_identity {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    X ^ (1 - 2 * σ) = X * (X ^ (-σ)) ^ 2 := by
  rw [show 1 - 2 * σ = 1 + (-σ) + (-σ) by ring, Real.rpow_add hX, Real.rpow_add hX,
    Real.rpow_one]
  ring

/-- **Mean-square upper bound** `∫_{(X, 2X]} ‖f‖² ≤ B X^{1-2σ}`. -/
theorem dyadicMix_mean_square_upper {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ B, ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖(dyadicMix σ hσ).f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ) := by
  obtain ⟨C, hC⟩ := dyadicMix_upper hσ hσ1
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨C ^ 2, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X), ‖(dyadicMix σ hσ).f x‖ ^ 2 ≤ (C * X ^ (-σ)) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have h1 := hC x hx1
    have h2 : x ^ (-σ) ≤ X ^ (-σ) := Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
    have h3 : C * x ^ (-σ) ≤ C * X ^ (-σ) := mul_le_mul_of_nonneg_left h2 hC0
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h3) 2
  calc ∫ x in Ioc X (2 * X), ‖(dyadicMix σ hσ).f x‖ ^ 2
      ≤ ∫ _ in Ioc X (2 * X), (C * X ^ (-σ)) ^ 2 :=
        setIntegral_mono_on (dyadic_integrableOn_sq _ hX0) (integrableOn_const (by simp))
          measurableSet_Ioc hpt
    _ = C ^ 2 * X ^ (1 - 2 * σ) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          dyadic_rpow_identity hX0, smul_eq_mul]
        ring

/-- **Mean-square lower bound** `c X^{1-2σ} ≤ ∫_{(X, 2X]} ‖f‖²`. -/
theorem dyadicMix_mean_square_lower {σ : ℝ} (hσ : 0 < σ) :
    ∃ c > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X ≥ X₀,
      c * X ^ (1 - 2 * σ) ≤ ∫ x in Ioc X (2 * X), ‖(dyadicMix σ hσ).f x‖ ^ 2 := by
  obtain ⟨c, hc, hcx⟩ := dyadicMix_lower hσ
  set d := (2 : ℝ) ^ (-σ)
  have hd : 0 < d := Real.rpow_pos_of_pos two_pos _
  refine ⟨c ^ 2 * d ^ 2, by positivity, 1, le_rfl, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X), (c * (d * X ^ (-σ))) ^ 2 ≤ ‖(dyadicMix σ hσ).f x‖ ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have h1 := hcx x hx1
    have h2 : (2 * X) ^ (-σ) ≤ x ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hX0.le] at h2
    have h3 : c * (d * X ^ (-σ)) ≤ c * x ^ (-σ) := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 : 0 ≤ c * (d * X ^ (-σ)) := by positivity
    exact pow_le_pow_left₀ h4 (h3.trans h1) 2
  calc c ^ 2 * d ^ 2 * X ^ (1 - 2 * σ)
      = ∫ _ in Ioc X (2 * X), (c * (d * X ^ (-σ))) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          dyadic_rpow_identity hX0, smul_eq_mul]
        ring
    _ ≤ ∫ x in Ioc X (2 * X), ‖(dyadicMix σ hσ).f x‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const (by simp)) (dyadic_integrableOn_sq _ hX0)
          measurableSet_Ioc hpt

end RiemannLab
