import RiemannLab.SysRate

/-!
# Tail-to-integral transfer with a `n^{1-2α} log² n` error

`coeff_tail_le_integral_tail` (`SysPointwise.lean`) bounds the log factor of the pointwise
error by `81 y^{1/4}`, giving the error `n^{5/4-2α}`. Keeping the log, the error terms are
`Σ_{m≥n} (m+1)^{-2α}(1 + log(m+1))² ≤ C n^{1-2α}(1 + log n)²` and `C₃ n^{1-2α}`, for any
`1/2 < α ≤ 1`. For `σ ≥ 1/2` a dyadic mean-square bound `X^{1-2σ}` makes the integral term
`O(n^{2-2α-2σ}) = O(n^{1-2α})`, so the tail is `O(n^{1-2α}(1 + log n)²)`.

**Proved here (no `sorry`).** `sum_Ico_rpow_log_sq_le`, `TowerSys.coeff_tail_le_integral_tail_log`,
`TowerSys.coeff_tail_upper_log`.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

/-- `Σ_{n ≤ m < M} (m+1)^{-1-a}(1 + log(m+1))² ≤ C n^{-a}(1 + log n)²` for `a > 0`. -/
theorem sum_Ico_rpow_log_sq_le {a : ℝ} (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - a) * (1 + Real.log ((m : ℝ) + 1)) ^ 2 ≤
        C * (n : ℝ) ^ (-a) * (1 + Real.log n) ^ 2 := by
  have hb : 0 < a / 2 := by linarith
  set K := (1 + 2 / (a / 2)) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  refine ⟨K * (a / 2)⁻¹, by positivity, fun n hn M => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hln := Real.log_nonneg hn1
  have hterm : ∀ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-1 - a) * (1 + Real.log ((m : ℝ) + 1)) ^ 2 ≤
      K * (n : ℝ) ^ (-(a / 2)) * (1 + Real.log n) ^ 2 * ((m : ℝ) + 1) ^ (-1 - a / 2) := by
    intro m hm
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have ht1 : 1 ≤ ((m : ℝ) + 1) / n := by rw [le_div_iff₀ hn0]; linarith
    have hlt := Real.log_nonneg ht1
    have hlog : Real.log ((m : ℝ) + 1) = Real.log n + Real.log (((m : ℝ) + 1) / n) := by
      rw [Real.log_div hm0.ne' hn0.ne']; ring
    have h1 : (1 + Real.log ((m : ℝ) + 1)) ^ 2 ≤
        (1 + Real.log n) ^ 2 * (1 + Real.log (((m : ℝ) + 1) / n)) ^ 2 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by rw [hlog]; positivity)
      rw [hlog]; nlinarith [mul_nonneg hln hlt]
    have h2 := one_add_log_sq_le_rpow hb ht1
    have hd : (((m : ℝ) + 1) / n) ^ (a / 2) = ((m : ℝ) + 1) ^ (a / 2) * (n : ℝ) ^ (-(a / 2)) := by
      rw [Real.div_rpow hm0.le hn0.le, div_eq_mul_inv, Real.rpow_neg hn0.le]
    rw [← hK, hd] at h2
    have e : ((m : ℝ) + 1) ^ (-1 - a) * ((1 + Real.log n) ^ 2 *
        (K * (((m : ℝ) + 1) ^ (a / 2) * (n : ℝ) ^ (-(a / 2))))) =
        K * (n : ℝ) ^ (-(a / 2)) * (1 + Real.log n) ^ 2 * ((m : ℝ) + 1) ^ (-1 - a / 2) := by
      rw [show (-1 - a / 2) = (-1 - a) + a / 2 by ring, Real.rpow_add hm0]; ring
    rw [← e]
    gcongr
    exact h1.trans (by gcongr)
  calc _ ≤ _ := sum_le_sum hterm
    _ = K * (n : ℝ) ^ (-(a / 2)) * (1 + Real.log n) ^ 2 *
          ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - a / 2) := by rw [mul_sum]
    _ ≤ K * (n : ℝ) ^ (-(a / 2)) * (1 + Real.log n) ^ 2 * ((a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2))) := by
        gcongr; exact sum_Ico_rpow_le hb hn M
    _ = _ := by
        rw [show -a = -(a / 2) + -(a / 2) by ring, Real.rpow_add hn0]; ring

namespace TowerSys

/-- `|F.f|²` is integrable on every `(a, b]` with `a > 0`. -/
private lemma sysLog_integrableOn_sq_Ioc (F : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2) (Ioc a b) :=
  (integrableOn_f_weight_Ioc F (1 / 2) (b := b) ha).congr_fun
    (fun x _ => by norm_num) measurableSet_Ioc

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma sysLog_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
    (hloc : ∀ c, IntegrableOn g (Ioc a c)) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {S : ℝ}
    (hS : ∀ᶠ j in atTop, ∫ x in Ioc a (b j), g x ≤ S) :
    IntegrableOn g (Ioi a) ∧ ∫ x in Ioi a, g x ≤ S := by
  have hev : ∀ᶠ j in atTop, ∫ x in a..b j, g x ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rwa [intervalIntegral.integral_of_le hja]
  have hnorm : ∀ᶠ j in atTop, ∫ x in a..b j, ‖g x‖ ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rw [intervalIntegral.integral_of_le hja]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) hj
    exact Real.norm_of_nonneg (hg0 x hx.1)
  have hI : IntegrableOn g (Ioi a) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded S a (fun j => hloc (b j)) hb hnorm
  exact ⟨hI, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hI hb) hev⟩

/-- From a dyadic mean-square bound: the weighted tail `∫_{X₀}^∞ |f|² x^{1-2α}` is finite and
`≤ B' X₀^{2-2α-2σ}` for `X₀ ≥ 1`, provided `2 - 2α - 2σ < 0`. -/
private lemma sysLog_weighted_tail (F : TowerSys) {α σ B : ℝ}
    (hq : 2 - 2 * α - 2 * σ < 0) (hB : 0 ≤ B) (hα : 1 / 2 ≤ α)
    (hms : ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X₀) ∧
        (∫ x in Ioi X₀, ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) ≤ B' * X₀ ^ (2 - 2 * α - 2 * σ) := by
  set q := 2 - 2 * α - 2 * σ with hqdef
  set r := (2 : ℝ) ^ q with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  set g : ℝ → ℝ := fun x => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) with hg
  have hblock : ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), g x ≤ B * X ^ q := by
    intro X hX
    have hX0 : 0 < X := by linarith
    have hI := sysLog_integrableOn_sq_Ioc F (b := 2 * X) hX0
    have hle := hms X hX
    calc ∫ x in Ioc X (2 * X), g x ≤ ∫ x in Ioc X (2 * X), X ^ (1 - 2 * α) * ‖F.f x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_f_weight_Ioc F α hX0) (hI.const_mul _)
            measurableSet_Ioc fun x hx => ?_
          have hw : x ^ (1 - 2 * α) ≤ X ^ (1 - 2 * α) :=
            Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
          simp only [hg]
          rw [mul_comm (X ^ (1 - 2 * α))]
          exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = X ^ (1 - 2 * α) * ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 := integral_const_mul _ _
      _ ≤ X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hX0.le _)
      _ = B * X ^ q := by
          rw [show X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) =
            B * (X ^ (1 - 2 * α) * X ^ (1 - 2 * σ)) by ring, ← Real.rpow_add hX0]
          congr 2; rw [hqdef]; ring
  refine ⟨B * (1 - r)⁻¹, mul_nonneg hB (inv_nonneg.mpr (by linarith)), fun X₀ hX₀ => ?_⟩
  have hX₀0 : 0 < X₀ := by linarith
  have hXq : 0 ≤ X₀ ^ q := Real.rpow_nonneg hX₀0.le _
  have key : ∀ j : ℕ, ∫ x in Ioc X₀ (X₀ * 2 ^ j), g x ≤
      ∑ k ∈ range j, B * X₀ ^ q * r ^ k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hXj : 1 ≤ X₀ * 2 ^ j := by nlinarith
      have hle : X₀ ≤ X₀ * 2 ^ j := by nlinarith
      have hsplit : Ioc X₀ (X₀ * 2 ^ (j + 1)) = Ioc X₀ (X₀ * 2 ^ j) ∪
          Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hle (by linarith)]; congr 1; ring
      rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_f_weight_Ioc F α hX₀0)
        (integrableOn_f_weight_Ioc F α (by linarith)), sum_range_succ]
      have hb := hblock _ hXj
      have e : (X₀ * 2 ^ j) ^ q = X₀ ^ q * r ^ j := by
        rw [Real.mul_rpow hX₀0.le (by positivity), hr, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          mul_comm (j : ℝ) q]
      rw [e] at hb
      have : B * (X₀ ^ q * r ^ j) = B * X₀ ^ q * r ^ j := by ring
      linarith
  have hgeom : ∀ j : ℕ, ∑ k ∈ range j, B * X₀ ^ q * r ^ k ≤ B * (1 - r)⁻¹ * X₀ ^ q := by
    intro j
    rw [← mul_sum, ← tsum_geometric_of_lt_one hr0 hr1,
      show B * (∑' k, r ^ k) * X₀ ^ q = B * X₀ ^ q * ∑' k, r ^ k by ring]
    exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
      fun i _ => pow_nonneg hr0 i) (mul_nonneg hB hXq)
  refine sysLog_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_f_weight_Ioc F α hX₀0) (b := fun j : ℕ => X₀ * 2 ^ j)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hX₀0) ?_
  · have : 0 < x := lt_trans hX₀0 hx
    positivity
  · filter_upwards with j
    exact (key j).trans (hgeom j)


/-- **Tower tail from the weighted integral tail, error `n^{1-2α}(1 + log n)²`.** -/
theorem coeff_tail_le_integral_tail_log (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤
        K₁ * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          K₂ * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
  have hC := F.coeff_pointwise (α := α) hα hα1
  set C := 3 + 24 * F.S with hCdef
  have hC3 := F.sum_f_sq_le_integral_of (α := α) hα hα1 hint F.norm_f_sub_le
  rw [abs_of_nonneg F.S_nonneg] at hC3
  set C3 := 6 + F.S ^ 2 / (2 * α - 1) with hC3def
  have ha : 0 < 2 * α - 1 := by linarith
  obtain ⟨CL, hCL0, hCL⟩ := sum_Ico_rpow_log_sq_le ha
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  refine ⟨2 * C ^ 2 * |C3|, 2 * C ^ 2 * (|C3| + CL), by positivity, by positivity, ?_⟩
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hterm : ∀ m ∈ Finset.Ico n M, ‖F.coeff α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 +
        81 * ((((m : ℝ) + 1) ^ (-1 - (2 * α - 1)) * (1 + Real.log ((m : ℝ) + 1)) ^ 2) / 81)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ?_ (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · rw [sq, ← Real.rpow_add hx]; congr 1; ring
    · have hy2 : (((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2, show (-1 - (2 * α - 1)) = -(2 * α - 1) + (-1 : ℝ) by ring, Real.rpow_add hx]
      apply le_of_eq; ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib] at hsum
  have hE : ∑ m ∈ Finset.Ico n M,
      81 * ((((m : ℝ) + 1) ^ (-1 - (2 * α - 1)) * (1 + Real.log ((m : ℝ) + 1)) ^ 2) / 81) ≤
      CL * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
    have h := hCL n hn M
    rw [show -(2 * α - 1) = 1 - 2 * α by ring] at h
    refine le_of_eq_of_le (sum_congr rfl fun m _ => ?_) h
    ring
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    linarith
  have hL1 : 1 ≤ (1 + Real.log n) ^ 2 := by
    have := Real.log_nonneg hn1; nlinarith
  have hp : (n : ℝ) ^ (-(2 * α - 1)) ≤ (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
    rw [show -(2 * α - 1) = 1 - 2 * α by ring]
    have := Real.rpow_nonneg hn0.le (1 - 2 * α)
    nlinarith
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤
      |C3| * ((n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2) :=
    mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          |C3| * ((n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2)) +
          CL * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add le_rfl hint2)) hE) hC2
    _ = _ := by ring

/-- **Upper tail `O(n^{1-2α} log² n)` for `σ ≥ 1/2`.** -/
theorem coeff_tail_upper_log (F : TowerSys) {α σ : ℝ} (hα : α ∈ Ioc (1 / 2 : ℝ) 1)
    (hσ : 1 / 2 ≤ σ)
    (hup : ∃ B, ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    Summable (fun m => ‖F.coeff α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖F.coeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
  obtain ⟨B, hB⟩ := hup
  have hB' : ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ max B 0 * X ^ (1 - 2 * σ) := fun X hX =>
    (hB X hX).trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (Real.rpow_nonneg (by linarith) _))
  have hq : 2 - 2 * α - 2 * σ < 0 := by linarith [hα.1]
  obtain ⟨B', hB'0, hT⟩ := sysLog_weighted_tail F hq (le_max_right B 0)
    (by linarith [hα.1]) hB'
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ :=
    F.coeff_tail_le_integral_tail_log hα.1 hα.2 (hT 1 le_rfl).1
  have hpart : ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤
        (K₁ * B' + K₂) * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
    intro n hn M
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h2n := (hT (2 * n) (by linarith)).2
    have hpow : (2 * (n : ℝ)) ^ (2 - 2 * α - 2 * σ) ≤ (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by linarith) hq.le
    have hpow2 : (n : ℝ) ^ (2 - 2 * α - 2 * σ) ≤ (n : ℝ) ^ (1 - 2 * α) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hL1 : 1 ≤ (1 + Real.log n) ^ 2 := by
      have := Real.log_nonneg hn1; nlinarith
    have hpow3 : (n : ℝ) ^ (1 - 2 * α) ≤ (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
      have := Real.rpow_nonneg hn0.le (1 - 2 * α)
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left
      (h2n.trans (mul_le_mul_of_nonneg_left ((hpow.trans hpow2).trans hpow3) hB'0)) hK₁
    calc _ ≤ _ := hK n hn M
      _ ≤ K₁ * (B' * ((n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2)) +
            K₂ * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 :=
          add_le_add h1 le_rfl
      _ = _ := by ring
  have hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖F.coeff α 0‖ ^ 2 +
      (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (1 - 2 * α) * (1 + Real.log ((1 : ℕ) : ℝ)) ^ 2)
      (fun _ => sq_nonneg _) fun M => ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      have : (0 : ℝ) ≤
          (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (1 - 2 * α) * (1 + Real.log ((1 : ℕ) : ℝ)) ^ 2 := by
        positivity
      linarith [sq_nonneg ‖F.coeff α 0‖]
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hM,
        Finset.sum_Ico_succ_top (le_refl 0), Finset.Ico_self, Finset.sum_empty, zero_add]
      exact add_le_add le_rfl (hpart 1 le_rfl M)
  refine ⟨hsum, K₁ * B' + K₂, fun n hn => ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun M => ?_
  have e : ∑ i ∈ range M, ‖F.coeff α (i + n)‖ ^ 2 = ∑ m ∈ Ico n (M + n), ‖F.coeff α m‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm n]
  rw [e]
  exact hpart n hn (M + n)

end TowerSys

end RiemannLab
