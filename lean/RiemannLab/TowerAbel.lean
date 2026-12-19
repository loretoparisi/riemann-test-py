import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Abel summation and tail-weight lemmas for the tower rate

Two abstract analytic inputs for the tower tail rate (`/tmp/step3_route.md`, lemmas L6 and L10).
Neither uses number theory; GRH enters L10 only through its integrability hypothesis (in the
application, `integrableOn_fM_of_GRH`).

**Proved here (no `sorry`).**

* `abel_alt_bound` (L6): for `m ≥ 1`, weights `0 ≤ d_1 ≤ ⋯ ≤ d_m` with `d_k ≤ 1/(m-k+1)`, and
  `v` with `‖v_k - v_{k+1}‖ ≤ B k^{-1/2}` (`1 ≤ k ≤ m`) and `v_{m+1} = 0`,

    `‖Σ_{k=1}^m d_k (-1)^k v_k‖ ≤ 2 B (1 + log m) m^{-1/2}`.

  Proof: write `v_k = Σ_{j ≥ k} (v_j - v_{j+1})` and swap sums (`sum_mul_eq_abel`). The alternating
  partial sums satisfy `|Σ_{k ≤ j} d_k (-1)^k| ≤ d_j` (`abs_alt_partial_sum_le`), so the sum is at
  most `B Σ_j j^{-1/2}/(m-j+1)`. The partial-fraction bound `rpow_neg_half_div_le` gives
  `≤ B m^{-1/2} Σ_j (1/j + 1/(m+1-j)) ≤ 2 B m^{-1/2} (1 + log m)`. No split at `m/2` is needed.
* `tail_weight_shift` (L10): if `‖f x‖² x^{1-2α'}` is integrable on `(0, ∞)`, `α' ≤ α` and
  `X ≥ 1`, then `‖f x‖² x^{1-2α}` is integrable on `(X, ∞)` and

    `∫_{x > X} ‖f x‖² x^{1-2α} ≤ X^{2α'-2α} ∫_{x > 0} ‖f x‖² x^{1-2α'}`.

The constant 2 in L6 is not sharp. On random monotone weights and adversarial `v`, the observed
ratio is below 1.
-/

open Finset

namespace RiemannLab

/-- Partial sums of an alternating sum with nonnegative nondecreasing weights:
`0 ≤ (-1)^j Σ_{k=1}^j d_k (-1)^k ≤ d_j`. -/
lemma alt_partial_sum_bounds (d : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hd0 : ∀ k, 1 ≤ k → k ≤ j → 0 ≤ d k)
    (hmono : ∀ k, 1 ≤ k → k < j → d k ≤ d (k + 1)) :
    0 ≤ (-1 : ℝ) ^ j * ∑ k ∈ Icc 1 j, d k * (-1) ^ k ∧
      (-1 : ℝ) ^ j * ∑ k ∈ Icc 1 j, d k * (-1) ^ k ≤ d j := by
  induction j, hj using Nat.le_induction with
  | base => simp [hd0 1 le_rfl le_rfl]
  | succ n hn ih =>
    have ih' := ih (fun k h1 h2 => hd0 k h1 (by omega)) (fun k h1 h2 => hmono k h1 (by omega))
    rw [sum_Icc_succ_top (by omega)]
    have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have key : (-1 : ℝ) ^ (n + 1) * (∑ k ∈ Icc 1 n, d k * (-1) ^ k + d (n + 1) * (-1) ^ (n + 1))
        = d (n + 1) - (-1) ^ n * ∑ k ∈ Icc 1 n, d k * (-1) ^ k := by
      rw [pow_succ]
      linear_combination d (n + 1) * hsq
    rw [key]
    have h1 := hmono n hn (by omega)
    have h2 := hd0 (n + 1) (by omega) le_rfl
    constructor <;> linarith [ih'.1, ih'.2]

/-- `|Σ_{k=1}^j d_k (-1)^k| ≤ d_j` for nonnegative nondecreasing weights. -/
lemma abs_alt_partial_sum_le (d : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hd0 : ∀ k, 1 ≤ k → k ≤ j → 0 ≤ d k)
    (hmono : ∀ k, 1 ≤ k → k < j → d k ≤ d (k + 1)) :
    |∑ k ∈ Icc 1 j, d k * (-1) ^ k| ≤ d j := by
  obtain ⟨h1, h2⟩ := alt_partial_sum_bounds d hj hd0 hmono
  have : |(-1 : ℝ) ^ j * ∑ k ∈ Icc 1 j, d k * (-1) ^ k| = |∑ k ∈ Icc 1 j, d k * (-1) ^ k| := by
    rw [abs_mul]; simp
  rw [← this, abs_of_nonneg h1]; exact h2

/-- Abel summation in the "tail" form: `Σ_{k=1}^m c_k v_k = Σ_{j=1}^m (v_j - v_{j+1}) C_j +
v_{m+1} C_m` with `C_j = Σ_{k=1}^j c_k`. -/
lemma sum_mul_eq_abel (c v : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Icc 1 m, c k * v k =
      ∑ j ∈ Icc 1 m, (v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k +
        v (m + 1) * ∑ k ∈ Icc 1 m, c k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]
    ring


/-- `(1/√j)·1/(m-j+1) ≤ m^{-1/2}(1/j + 1/(m-j+1))` for `1 ≤ j ≤ m`; this is the partial-fraction
identity `1/(j(m+1-j)) = (1/j + 1/(m+1-j))/(m+1)` together with `√j ≤ √m`. -/
lemma rpow_neg_half_div_le {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1)) ≤
      (m : ℝ) ^ (-1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((m : ℝ) - j + 1)) := by
  have hr : ∀ x : ℝ, 0 ≤ x → x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
    intro x hx
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  rw [hr _ (by positivity), hr _ (by positivity)]
  set a := √(j : ℝ) with ha_def
  set b := √(m : ℝ) with hb_def
  have ha2 : a ^ 2 = j := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = m := Real.sq_sqrt (by positivity)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt hjm'
  have ht : 0 < (m : ℝ) - j + 1 := by linarith
  rw [← ha2]
  rw [← ha2] at ht
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_add_div _ _ (by positivity) ht.ne', ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (m : ℝ) = b ^ 2 := hb2.symm
  rw [hm] at ht ⊢
  have : a * b ≤ b ^ 2 + 1 := by nlinarith
  have hpos : 0 < b ^ 2 - a ^ 2 + 1 := ht
  nlinarith [mul_pos ha hpos, mul_pos (mul_pos ha ha) hpos]

/-- Reflection `j ↦ m + 1 - j` of the harmonic sum. -/
lemma sum_Icc_inv_reflect (m : ℕ) :
    ∑ j ∈ Icc 1 m, 1 / ((m : ℝ) - j + 1) = ∑ j ∈ Icc 1 m, 1 / (j : ℝ) := by
  refine sum_nbij' (fun j => m + 1 - j) (fun j => m + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro j hj
    simp only [mem_Icc] at hj
    rw [Nat.cast_sub (by omega)]
    push_cast; ring_nf

/-- The harmonic sum `Σ_{j=1}^m 1/j ≤ 1 + log m` (Mathlib's `harmonic_le_one_add_log`). -/
lemma sum_Icc_one_div_le_log (m : ℕ) : ∑ j ∈ Icc 1 m, 1 / (j : ℝ) ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

/-- `Σ_{j=1}^m j^{-1/2}/(m-j+1) ≤ 2 (1 + log m) m^{-1/2}`. -/
lemma sum_rpow_neg_half_div_le (m : ℕ) :
    ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1)) ≤
      2 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
  calc ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1))
      ≤ ∑ j ∈ Icc 1 m, (m : ℝ) ^ (-1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((m : ℝ) - j + 1)) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        exact rpow_neg_half_div_le hj.1 hj.2
    _ = (m : ℝ) ^ (-1 / 2 : ℝ) * (2 * ∑ j ∈ Icc 1 m, 1 / (j : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_Icc_inv_reflect]; ring
    _ ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * (2 * (1 + Real.log m)) := by
        gcongr
        exact sum_Icc_one_div_le_log m
    _ = 2 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- **L6 (`abel_alt_bound`).** Alternating sums with slowly varying weights. Let `m ≥ 1`, let
`0 ≤ d_1 ≤ ⋯ ≤ d_m` with `d_k ≤ 1/(m-k+1)`, and let `v` satisfy `‖v_k - v_{k+1}‖ ≤ B k^{-1/2}`
for `1 ≤ k ≤ m` and `v_{m+1} = 0`. Then
`‖Σ_{k=1}^m d_k (-1)^k v_k‖ ≤ 2 B (1 + log m) m^{-1/2}`. -/
theorem abel_alt_bound {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℝ} {v : ℕ → ℂ} {B : ℝ}
    (hd0 : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ d k)
    (hdmono : ∀ k, 1 ≤ k → k < m → d k ≤ d (k + 1))
    (hdle : ∀ k, 1 ≤ k → k ≤ m → d k ≤ 1 / ((m : ℝ) - k + 1))
    (hv : ∀ k, 1 ≤ k → k ≤ m → ‖v k - v (k + 1)‖ ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hvm : v (m + 1) = 0) :
    ‖∑ k ∈ Icc 1 m, (d k : ℂ) * (-1) ^ k * v k‖ ≤
      2 * B * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
  have hB : 0 ≤ B := by
    have h := hv 1 le_rfl hm
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set c : ℕ → ℂ := fun k => (d k : ℂ) * (-1) ^ k with hc_def
  have hS : ∑ k ∈ Icc 1 m, (d k : ℂ) * (-1) ^ k * v k =
      ∑ j ∈ Icc 1 m, (v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k := by
    have h := sum_mul_eq_abel c v m
    rw [hvm, zero_mul, add_zero] at h
    exact h
  have hT : ∀ j ∈ Icc 1 m, ‖(v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖ ≤
      B * ((j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1))) := by
    intro j hj
    rw [mem_Icc] at hj
    have hc : ∑ k ∈ Icc 1 j, c k = ((∑ k ∈ Icc 1 j, d k * (-1) ^ k : ℝ) : ℂ) := by
      simp [hc_def]
    rw [norm_mul, hc, Complex.norm_real, Real.norm_eq_abs]
    have habs := abs_alt_partial_sum_le d hj.1 (fun k h1 h2 => hd0 k h1 (by omega))
      (fun k h1 h2 => hdmono k h1 (by omega))
    have hdj := hdle j hj.1 hj.2
    calc ‖v j - v (j + 1)‖ * |∑ k ∈ Icc 1 j, d k * (-1) ^ k|
        ≤ (B * (j : ℝ) ^ (-1 / 2 : ℝ)) * d j :=
          mul_le_mul (hv j hj.1 hj.2) habs (abs_nonneg _) (by positivity)
      _ ≤ (B * (j : ℝ) ^ (-1 / 2 : ℝ)) * (1 / ((m : ℝ) - j + 1)) :=
          mul_le_mul_of_nonneg_left hdj (by positivity)
      _ = B * ((j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1))) := by ring
  rw [hS]
  calc ‖∑ j ∈ Icc 1 m, (v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖
      ≤ ∑ j ∈ Icc 1 m, ‖(v j - v (j + 1)) * ∑ k ∈ Icc 1 j, c k‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Icc 1 m, B * ((j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1))) := sum_le_sum hT
    _ = B * ∑ j ∈ Icc 1 m, (j : ℝ) ^ (-1 / 2 : ℝ) * (1 / ((m : ℝ) - j + 1)) := by rw [mul_sum]
    _ ≤ B * (2 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_half_div_le m) hB
    _ = 2 * B * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by ring

open MeasureTheory Set in
/-- **L10 (`tail_weight_shift`).** Lowering the weight exponent on a tail. If
`‖f x‖² x^{1-2α'}` is integrable on `(0, ∞)`, `α' ≤ α` and `X ≥ 1`, then `‖f x‖² x^{1-2α}` is
integrable on `(X, ∞)` and
`∫_{x > X} ‖f x‖² x^{1-2α} ≤ X^{2α'-2α} ∫_{x > 0} ‖f x‖² x^{1-2α'}`. -/
theorem tail_weight_shift {f : ℝ → ℂ} {α α' X : ℝ} (hαα : α' ≤ α) (hX : 1 ≤ X)
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α')) (Ioi 0)) :
    IntegrableOn (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) ∧
      ∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α) ≤
        X ^ (2 * α' - 2 * α) * ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (1 - 2 * α') := by
  have hsub : Ioi X ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  have hfX := hf.mono_set hsub
  have hp : 2 * α' - 2 * α ≤ 0 := by linarith
  have heq : EqOn (fun x => x ^ (2 * α' - 2 * α) * (‖f x‖ ^ 2 * x ^ (1 - 2 * α')))
      (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) (le_of_lt (mem_Ioi.1 hx))
    simp only
    rw [mul_left_comm, ← Real.rpow_add hx0]
    congr 2; ring
  have hint : IntegrableOn (fun x => x ^ (2 * α' - 2 * α) * (‖f x‖ ^ 2 * x ^ (1 - 2 * α')))
      (Ioi X) := by
    refine Integrable.bdd_mul (c := 1) hfX ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_id.rpow_const fun x hx =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith) (le_of_lt (mem_Ioi.1 hx))))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx1 : 1 ≤ x := hX.trans (le_of_lt (mem_Ioi.1 hx))
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 hp
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  have hX0 : 0 < X := by linarith
  calc ∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α)
      = ∫ x in Ioi X, x ^ (2 * α' - 2 * α) * (‖f x‖ ^ 2 * x ^ (1 - 2 * α')) :=
        (setIntegral_congr_fun measurableSet_Ioi heq).symm
    _ ≤ ∫ x in Ioi X, X ^ (2 * α' - 2 * α) * (‖f x‖ ^ 2 * x ^ (1 - 2 * α')) := by
        refine setIntegral_mono_on hint (hfX.const_mul _) measurableSet_Ioi fun x hx => ?_
        have hxX : X ≤ x := le_of_lt (mem_Ioi.1 hx)
        have hx0 : 0 < x := lt_of_lt_of_le hX0 hxX
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hX0 hxX hp)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
    _ = X ^ (2 * α' - 2 * α) * ∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α') :=
        integral_const_mul _ _
    _ ≤ X ^ (2 * α' - 2 * α) * ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (1 - 2 * α') := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hf ?_ ?_) (Real.rpow_nonneg hX0.le _)
        · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx =>
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt (mem_Ioi.1 hx)) _))
        · exact Filter.Eventually.of_forall hsub

end RiemannLab
