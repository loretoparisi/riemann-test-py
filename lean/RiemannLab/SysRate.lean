import RiemannLab.SysPointwise
import RiemannLab.SysLower
import RiemannLab.TowerTransfer

/-!
# Two-sided coefficient tail rates for a tower system from dyadic mean squares

Let `F` be a `TowerSys`, `c_m = F.coeff α m`, `T_n = Σ_{m ≥ n} |c_m|²` and
`p = 2 - 2α - 2σ`. This file turns dyadic mean-square bounds `∫_X^{2X} |F.f|² ≍ X^{1-2σ}` into
the tail rate `T_n ≍ n^p`, generalising `tower_tail_rate_of_mean_square` (`TowerTransfer.lean`)
from `fM χ` to any tower system (copied from `MixRate.lean`).

**Proved here (no `sorry`).**

* `coeff_tail_rate_of_mean_square` (`3/4 < α ≤ 1`, `1 - α < σ ≤ 3/8`, upper dyadic bound
  `∫_X^{2X} |f|² ≤ B X^{1-2σ}` for `X ≥ 1`): `Σ |c_m|² < ∞` and `T_n ≤ C n^p` for `n ≥ 1`.
  The dyadic blocks of `∫_{X₀}^∞ |f|² x^{1-2α}` are `≤ B X^p` and sum geometrically (`p < 0`);
  then `coeff_tail_le_integral_tail` applies, with `n^{5/4-2α} ≤ n^p` since `σ ≤ 3/8`.
* `coeff_tail_lower_of_mean_square` (`3/4 < α ≤ 1`, `1 - α ≤ σ < 3/4 - α/2`, `Σ |c_m|² < ∞`,
  lower dyadic bound `c X^{1-2σ} ≤ ∫_X^{2X} |f|²` for `X ≥ X₀`): `c n^p ≤ T_n` for `n ≥ 1`.
  From `integral_tail_le_coeff_tail`, `c' n^p ≤ ∫_{2n}^{4n} |f|² x^{1-2α} ≤ K T_n + K n^{-a/2}`
  (`a = 2α - 1`); `p > -a/2` makes the error at most `(c'/2) n^p` for `n ≥ n₀`, and for
  `n < n₀` one uses `T_n ≥ T_{n₀}` and `n^p ≤ 1`. Relative to the first draft, the hypothesis
  `1 - α ≤ σ` (i.e. `p ≤ 0`) was added for this last step.
* `coeff_tail_two_sided`: both bounds together.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- `|F.f|²` is integrable on every `(a, b]` with `a > 0`. -/
private lemma sysRate_integrableOn_sq_Ioc (F : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2) (Ioc a b) :=
  (integrableOn_f_weight_Ioc F (1 / 2) (b := b) ha).congr_fun
    (fun x _ => by norm_num) measurableSet_Ioc

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma sysRate_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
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
private lemma sysRate_weighted_tail (F : TowerSys) {α σ B : ℝ}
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
    have hI := sysRate_integrableOn_sq_Ioc F (b := 2 * X) hX0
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
  refine sysRate_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_f_weight_Ioc F α hX₀0) (b := fun j : ℕ => X₀ * 2 ^ j)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hX₀0) ?_
  · have : 0 < x := lt_trans hX₀0 hx
    positivity
  · filter_upwards with j
    exact (key j).trans (hgeom j)

/-- **Coefficient tail rate from a dyadic mean-square upper bound (unconditional).** Requires
`1 - α < σ ≤ 3/8`. Gives square-summability and `Σ_{m ≥ n} |c_m|² ≤ C n^{2-2α-2σ}`. -/
theorem coeff_tail_rate_of_mean_square (F : TowerSys) {α σ : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hσα : 1 - α < σ) (hσ : σ ≤ 3 / 8)
    (hup : ∃ B, ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    Summable (fun m => ‖F.coeff α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖F.coeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
  obtain ⟨B, hB⟩ := hup
  have hB' : ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ max B 0 * X ^ (1 - 2 * σ) := fun X hX =>
    (hB X hX).trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (Real.rpow_nonneg (by linarith) _))
  have hq : 2 - 2 * α - 2 * σ < 0 := by linarith [hα.1]
  obtain ⟨B', hB'0, hT⟩ := sysRate_weighted_tail F hq (le_max_right B 0)
    (by linarith [hα.1]) hB'
  have hK := F.coeff_tail_le_integral_tail hα (hT 1 le_rfl).1
  set K₁ := 2 * (3 + 24 * F.S) ^ 2 * |6 + F.S ^ 2 / (2 * α - 1)| with hK₁def
  set K₂ := 2 * (3 + 24 * F.S) ^ 2 * (|6 + F.S ^ 2 / (2 * α - 1)| + 81 * (2 * α - 5 / 4)⁻¹)
    with hK₂def
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by
    have : 0 < 2 * α - 5 / 4 := by linarith [hα.1]
    positivity
  have hpart : ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤ (K₁ * B' + K₂) * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
    intro n hn M
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h2n := (hT (2 * n) (by linarith)).2
    have hpow : (2 * (n : ℝ)) ^ (2 - 2 * α - 2 * σ) ≤ (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by linarith) hq.le
    have hpow2 : (n : ℝ) ^ (5 / 4 - 2 * α) ≤ (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (h2n.trans (mul_le_mul_of_nonneg_left hpow hB'0)) hK₁
    have h2 := mul_le_mul_of_nonneg_left hpow2 hK₂
    calc _ ≤ _ := hK n hn M
      _ ≤ K₁ * (B' * (n : ℝ) ^ (2 - 2 * α - 2 * σ)) + K₂ * (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
          add_le_add h1 h2
      _ = _ := by ring
  have hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖F.coeff α 0‖ ^ 2 +
      (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (2 - 2 * α - 2 * σ)) (fun _ => sq_nonneg _) fun M => ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      have : (0 : ℝ) ≤ (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (2 - 2 * α - 2 * σ) := by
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

/-- **Coefficient tail lower rate from a dyadic mean-square lower bound (unconditional).**
Requires `3/4 < α ≤ 1`, `1 - α ≤ σ < 3/4 - α/2` and square-summability. -/
theorem coeff_tail_lower_of_mean_square (F : TowerSys) {α σ : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hσα : 1 - α ≤ σ) (hσ' : σ < 3 / 4 - α / 2)
    (hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2))
    (hlow : ∃ c > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X ≥ X₀,
      c * X ^ (1 - 2 * σ) ≤ ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (2 - 2 * α - 2 * σ) ≤ ∑' m, ‖F.coeff α (m + n)‖ ^ 2 := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨c, hc, X₀, hX₀, hlow⟩ := hlow
  obtain ⟨K₃, hK₃⟩ := integral_tail_le_coeff_tail F (α := α) (by linarith) hα1 hsum
  set p := 2 - 2 * α - 2 * σ with hpdef
  set e := p + (2 * α - 1) / 2 with hedef
  have he : 0 < e := by rw [hedef, hpdef]; linarith
  have hp0 : p ≤ 0 := by rw [hpdef]; linarith
  set K := max K₃ 1 with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c' := c * (4 : ℝ) ^ (1 - 2 * α) * (2 : ℝ) ^ (1 - 2 * σ) with hc'def
  have hc' : 0 < c' := by positivity
  set T : ℕ → ℝ := fun n => ∑' m, ‖F.coeff α (m + n)‖ ^ 2 with hTdef
  have hT0 : ∀ n, 0 ≤ T n := fun n => tsum_nonneg fun _ => sq_nonneg _
  -- lower bound for large `n`
  have hbig : ∀ n : ℕ, 1 ≤ n → X₀ ≤ 2 * (n : ℝ) →
      c' * (n : ℝ) ^ p ≤ K * T n + K * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
    intro n hn hXn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2n0 : (0 : ℝ) < 2 * n := by linarith
    obtain ⟨hI, hle⟩ := hK₃ n hn
    have hsub : ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) ≤
        ∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) := by
      refine setIntegral_mono_set hI ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have : 0 < x := lt_trans h2n0 hx
      simp only [Pi.zero_apply]
      positivity
    have hblock : (2 * (2 * (n : ℝ))) ^ (1 - 2 * α) * (c * (2 * (n : ℝ)) ^ (1 - 2 * σ)) ≤
        ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) := by
      calc _ ≤ (2 * (2 * (n : ℝ))) ^ (1 - 2 * α) *
            ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖F.f x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hlow _ hXn) (Real.rpow_nonneg (by positivity) _)
        _ = ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))),
              (2 * (2 * (n : ℝ))) ^ (1 - 2 * α) * ‖F.f x‖ ^ 2 := (integral_const_mul _ _).symm
        _ ≤ _ := by
          refine setIntegral_mono_on ((sysRate_integrableOn_sq_Ioc F h2n0).const_mul _)
            (integrableOn_f_weight_Ioc F α h2n0) measurableSet_Ioc fun x hx => ?_
          have hx0 : 0 < x := lt_trans h2n0 hx.1
          have hw : (2 * (2 * (n : ℝ))) ^ (1 - 2 * α) ≤ x ^ (1 - 2 * α) :=
            Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)
          rw [mul_comm (‖F.f x‖ ^ 2)]
          exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    have heq : (2 * (2 * (n : ℝ))) ^ (1 - 2 * α) * (c * (2 * (n : ℝ)) ^ (1 - 2 * σ)) =
        c' * (n : ℝ) ^ p := by
      rw [show 2 * (2 * (n : ℝ)) = 4 * n by ring, Real.mul_rpow (by norm_num) hn0.le,
        Real.mul_rpow (by norm_num) hn0.le, hc'def, hpdef,
        show (2 : ℝ) - 2 * α - 2 * σ = (1 - 2 * α) + (1 - 2 * σ) by ring,
        Real.rpow_add hn0]
      ring
    have hS := hT0 n
    have hp := Real.rpow_nonneg hn0.le (-(2 * α - 1) / 2)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K₃ 1) hS
    have h2 := mul_le_mul_of_nonneg_right (le_max_left K₃ 1) hp
    rw [heq] at hblock
    simp only [hTdef] at h1 hS ⊢
    linarith
  -- choose `n₀`
  have hev : ∀ᶠ n : ℕ in atTop, 2 * K / c' ≤ (n : ℝ) ^ e ∧ X₀ ≤ 2 * (n : ℝ) ∧ 1 ≤ n := by
    refine (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (2 * K / c')).and (((tendsto_natCast_atTop_atTop.const_mul_atTop
        (two_pos : (0 : ℝ) < 2)).eventually_ge_atTop X₀).and (eventually_ge_atTop 1))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  have hlarge : ∀ n : ℕ, n₀ ≤ n → c' / (2 * K) * (n : ℝ) ^ p ≤ T n := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hn₀ n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
    have hb := hbig n h3 h2
    have hsplit : (n : ℝ) ^ p = (n : ℝ) ^ (-(2 * α - 1) / 2) * (n : ℝ) ^ e := by
      rw [← Real.rpow_add hn0, hedef]; congr 1; ring
    have hpow0 := Real.rpow_nonneg hn0.le (-(2 * α - 1) / 2)
    have h1' : 2 * K ≤ c' * (n : ℝ) ^ e := by
      rw [div_le_iff₀ hc'] at h1
      linarith
    have herr : 2 * (K * (n : ℝ) ^ (-(2 * α - 1) / 2)) ≤ c' * (n : ℝ) ^ p := by
      rw [hsplit]
      have := mul_le_mul_of_nonneg_right h1' hpow0
      linarith
    have hKT : c' / 2 * (n : ℝ) ^ p ≤ K * T n := by linarith
    rw [show c' / (2 * K) * (n : ℝ) ^ p = (c' / 2 * (n : ℝ) ^ p) / K by field_simp]
    rw [div_le_iff₀ hK0]
    linarith
  have hn₀1 : 1 ≤ n₀ := (hn₀ n₀ le_rfl).2.2
  have hn₀0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀1
  refine ⟨c' / (2 * K) * (n₀ : ℝ) ^ p, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : (n : ℝ) ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 hp0
  have hn₀p : (n₀ : ℝ) ^ p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn₀1) hp0
  have hc0 : 0 < c' / (2 * K) := by positivity
  rcases le_or_gt n₀ n with h | h
  · calc c' / (2 * K) * (n₀ : ℝ) ^ p * (n : ℝ) ^ p ≤ c' / (2 * K) * 1 * (n : ℝ) ^ p := by
          gcongr
      _ = c' / (2 * K) * (n : ℝ) ^ p := by ring
      _ ≤ T n := hlarge n h
  · have hmono : T n₀ ≤ T n := by
      have hs : ∀ k, Summable (fun m => ‖F.coeff α (m + k)‖ ^ 2) := fun k =>
        (summable_nat_add_iff (f := fun m => ‖F.coeff α m‖ ^ 2) k).mpr hsum
      simp only [hTdef]
      refine (hs n₀).tsum_le_tsum_of_inj (fun m => m + (n₀ - n)) (add_left_injective _)
        (fun _ _ => sq_nonneg _) (fun i => le_of_eq ?_) (hs n)
      have hi : i + (n₀ - n) + n = i + n₀ := by omega
      simp only [hi]
    calc c' / (2 * K) * (n₀ : ℝ) ^ p * (n : ℝ) ^ p ≤ c' / (2 * K) * (n₀ : ℝ) ^ p * 1 := by
          gcongr
      _ = c' / (2 * K) * (n₀ : ℝ) ^ p := by ring
      _ ≤ T n₀ := hlarge n₀ le_rfl
      _ ≤ T n := hmono

/-- **Two-sided coefficient tail rate (unconditional).** Under `3/4 < α ≤ 1`,
`1 - α < σ ≤ 3/8`, `σ < 3/4 - α/2` and two-sided dyadic mean-square bounds, `Σ |c_m|² < ∞` and
`Σ_{m ≥ n} |c_m|² ≍ n^{2-2α-2σ}`. -/
theorem coeff_tail_two_sided (F : TowerSys) {α σ : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hσα : 1 - α < σ) (hσ : σ ≤ 3 / 8)
    (hσ' : σ < 3 / 4 - α / 2)
    (hup : ∃ B, ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ))
    (hlow : ∃ c > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X ≥ X₀,
      c * X ^ (1 - 2 * σ) ≤ ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2) :
    Summable (fun m => ‖F.coeff α m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 - 2 * α - 2 * σ) ≤ ∑' m, ‖F.coeff α (m + n)‖ ^ 2 ∧
          ∑' m, ‖F.coeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
  obtain ⟨hsum, C, hC⟩ := coeff_tail_rate_of_mean_square F hα hσα hσ hup
  obtain ⟨c, hc, hlo⟩ := coeff_tail_lower_of_mean_square F hα hσα.le hσ' hsum hlow
  exact ⟨hsum, c, C, hc, fun n hn => ⟨hlo n hn, hC n hn⟩⟩

end TowerSys

end RiemannLab
