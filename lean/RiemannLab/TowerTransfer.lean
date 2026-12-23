import RiemannLab.TowerTail
import RiemannLab.TowerLower
import RiemannLab.TowerConverse

/-!
# Unconditional transfer between tower tails and weighted integral tails

Let `a = 2α - 1`, `c_m = towerCoeff χ α m` and `I_α(X) = ∫_X^∞ |f_χ(x)|² x^{1-2α} dx`.
This file isolates the unconditional content of the GRH tail theorem `tower_tail_grh_partial`
(`TowerTail.lean`) and of the reverse comparison `integral_tail_le_of_tower` (`TowerLower.lean`):
the tower tail and the weighted integral tail control each other, up to power-saving errors,
with no hypothesis on the zeros of `L(s, χ)`.

**Proved here (no `sorry`).**

* `tower_tail_le_integral_tail` (`3/4 < α ≤ 1`, `|f_χ|² x^{1-2α}` integrable on `(1, ∞)`):
  `Σ_{m ∈ [n, M)} |c_m|² ≤ K₁ I_α(2n) + K₂ n^{5/4-2α}`. This is the proof of
  `tower_tail_grh_partial` stopped before GRH is used to bound `I_α(2n)`: the squared pointwise
  bound `towerCoeff_pointwise` splits into the sampled part (`sum_fM_sq_le_integral`) and the
  error `81 Σ (m+1)^{-1-δ} ≤ 81 δ⁻¹ n^{-δ}`, `δ = 2α - 5/4`; also `n^{-a} ≤ n^{-δ}`.
* `integral_tail_le_tower_tail` (`1/2 < α ≤ 1`, `Σ |c_m|² < ∞`): `|f_χ|² x^{1-2α}` is integrable
  on `(2n, ∞)` and `I_α(2n) ≤ K₃ Σ_{m ≥ n} |c_m|² + K₃ n^{-a/2}`. This is the limit `M → ∞` of
  `integral_tail_le_of_tower`; integrability comes from
  `integrableOn_Ioi_of_intervalIntegral_norm_bounded`, as in `TowerConverse.lean`.
* `tower_tail_rate_of_mean_square` (`3/4 < α ≤ 1`, `1 - α < σ ≤ 3/8`): a dyadic mean-square
  bound `∫_X^{2X} |f_χ|² ≤ B X^{1-2σ}` gives `Σ_{m ∈ [n, M)} |c_m|² ≤ C n^{2-2α-2σ}`. On `(X, 2X]`
  the weight is `≤ X^{1-2α}`, so the dyadic blocks of `I_α` are `≤ B X^{2-2α-2σ}` and sum
  geometrically (this is where `σ > 1 - α` is needed: the exponent `2 - 2α - 2σ` must be negative);
  then `tower_tail_le_integral_tail` applies and `n^{5/4-2α} ≤ n^{2-2α-2σ}` because `σ ≤ 3/8`.
  Relative to the first draft of the statement, the hypothesis `1 - α < σ` was added and
  `σ < 3/8` was weakened to `σ ≤ 3/8`.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma towerTransfer_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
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

/-- **Tower tail from the weighted integral tail (unconditional).** -/
theorem tower_tail_le_integral_tail (χ : DirichletCharacter ℂ N) {α : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
        K₁ * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
          K₂ * (n : ℝ) ^ (5 / 4 - 2 * α) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨C, hC⟩ := towerCoeff_pointwise χ (α := α) (by linarith) hα1
  obtain ⟨C3, hC3⟩ := sum_fM_sq_le_integral χ (α := α) (by linarith) hα1 hint
  set δ := 2 * α - 5 / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  refine ⟨2 * C ^ 2 * |C3|, 2 * C ^ 2 * (|C3| + 81 * δ⁻¹), by positivity,
    mul_nonneg hC2 (by have := inv_pos.mpr hδ0; positivity), fun n hn M => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hterm : ∀ m ∈ Finset.Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 +
        81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ?_ (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · rw [sq, ← Real.rpow_add hx]; congr 1; ring
    · have hy2 : (((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2]
      have hL := one_add_log_sq_le hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-1 : ℝ) *
          (81 * ((m : ℝ) + 1) ^ (1 / 4 : ℝ))) = 81 * ((m : ℝ) + 1) ^ (-1 - δ) := by
        rw [show ∀ A B D : ℝ, A * (B * (81 * D)) = 81 * (A * B * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        congr 2; ring
      rw [← e]
      gcongr
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hB := sum_Ico_rpow_le hδ0 hn M
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    linarith
  have hp1 : (n : ℝ) ^ (-(2 * α - 1)) ≤ (n : ℝ) ^ (5 / 4 - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp2 : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (5 / 4 - 2 * α) := by rw [hδ]; congr 1; ring
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤ |C3| * (n : ℝ) ^ (5 / 4 - 2 * α) :=
    mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  rw [hp2] at hB
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
          |C3| * (n : ℝ) ^ (5 / 4 - 2 * α)) + 81 * (δ⁻¹ * (n : ℝ) ^ (5 / 4 - 2 * α))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add le_rfl hint2)) ?_) hC2
        exact mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring

/-- **Weighted integral tail from the tower tail (unconditional).** -/
theorem integral_tail_le_tower_tail (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2)) :
    ∃ K₃ : ℝ, ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) ∧
        (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) ≤
          K₃ * ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
  obtain ⟨C, hC⟩ := integral_tail_le_of_tower χ hα hα1
  refine ⟨max C 0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ (n : ℝ) ^ (-(2 * α - 1) / 2) := Real.rpow_nonneg hn0.le _
  refine towerTransfer_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_fM_weight_Ioc χ α (by positivity))
    (b := fun j : ℕ => 2 * (j : ℝ))
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos) ?_
  · have : 0 < x := lt_trans (by positivity) hx
    positivity
  · filter_upwards with M
    have h := hC n M hn
    have hs := sum_Ico_le_tsum_add (fun m => sq_nonneg ‖towerCoeff χ α m‖) hsum n M
    have hs0 : 0 ≤ ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) hs0
    have h2 := mul_le_mul_of_nonneg_left hs (le_max_right C 0)
    have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hp
    linarith

/-- From a dyadic mean-square bound: the weighted tail `∫_{X₀}^∞ |f_χ|² x^{1-2α}` is finite and
`≤ B' X₀^{2-2α-2σ}` for `X₀ ≥ 1`, provided `2 - 2α - 2σ < 0`. -/
private lemma towerTransfer_weighted_tail (χ : DirichletCharacter ℂ N) {α σ B : ℝ}
    (hq : 2 - 2 * α - 2 * σ < 0) (hB : 0 ≤ B) (hα : 1 / 2 ≤ α)
    (hms : ∀ X : ℝ, 1 ≤ X → IntegrableOn (fun x => ‖fM χ x‖ ^ 2) (Ioc X (2 * X)) ∧
      ∫ x in Ioc X (2 * X), ‖fM χ x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X₀) ∧
        (∫ x in Ioi X₀, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) ≤ B' * X₀ ^ (2 - 2 * α - 2 * σ) := by
  set q := 2 - 2 * α - 2 * σ with hqdef
  set r := (2 : ℝ) ^ q with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  set g : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hg
  -- one dyadic block
  have hblock : ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), g x ≤ B * X ^ q := by
    intro X hX
    have hX0 : 0 < X := by linarith
    obtain ⟨hI, hle⟩ := hms X hX
    calc ∫ x in Ioc X (2 * X), g x ≤ ∫ x in Ioc X (2 * X), X ^ (1 - 2 * α) * ‖fM χ x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_fM_weight_Ioc χ α hX0) (hI.const_mul _)
            measurableSet_Ioc fun x hx => ?_
          have hx0 : 0 < x := lt_trans hX0 hx.1
          have hw : x ^ (1 - 2 * α) ≤ X ^ (1 - 2 * α) :=
            Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
          simp only [hg]
          rw [mul_comm (X ^ (1 - 2 * α))]
          exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = X ^ (1 - 2 * α) * ∫ x in Ioc X (2 * X), ‖fM χ x‖ ^ 2 := integral_const_mul _ _
      _ ≤ X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hX0.le _)
      _ = B * X ^ q := by
          rw [show X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) =
            B * (X ^ (1 - 2 * α) * X ^ (1 - 2 * σ)) by ring, ← Real.rpow_add hX0]
          congr 2; rw [hqdef]; ring
  refine ⟨B * (1 - r)⁻¹, mul_nonneg hB (inv_nonneg.mpr (by linarith)), fun X₀ hX₀ => ?_⟩
  have hX₀0 : 0 < X₀ := by linarith
  have hXq : 0 ≤ X₀ ^ q := Real.rpow_nonneg hX₀0.le _
  -- partial integrals over `(X₀, 2^j X₀]`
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
        (integrableOn_fM_weight_Ioc χ α hX₀0)
        (integrableOn_fM_weight_Ioc χ α (by linarith)), sum_range_succ]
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
  refine towerTransfer_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_fM_weight_Ioc χ α hX₀0) (b := fun j : ℕ => X₀ * 2 ^ j)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hX₀0) ?_
  · have : 0 < x := lt_trans hX₀0 hx
    positivity
  · filter_upwards with j
    exact (key j).trans (hgeom j)

/-- **Tower tail rate from a dyadic mean-square bound (unconditional).** Requires
`1 - α < σ ≤ 3/8`. -/
theorem tower_tail_rate_of_mean_square (χ : DirichletCharacter ℂ N) {α σ : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hσα : 1 - α < σ) (hσ : σ ≤ 3 / 8)
    (hms : ∃ B, ∀ X : ℝ, 1 ≤ X → IntegrableOn (fun x => ‖fM χ x‖ ^ 2) (Ioc X (2 * X)) ∧
      ∫ x in Ioc X (2 * X), ‖fM χ x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    ∃ C, ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
  obtain ⟨B, hB⟩ := hms
  have hB' : ∀ X : ℝ, 1 ≤ X → IntegrableOn (fun x => ‖fM χ x‖ ^ 2) (Ioc X (2 * X)) ∧
      ∫ x in Ioc X (2 * X), ‖fM χ x‖ ^ 2 ≤ max B 0 * X ^ (1 - 2 * σ) := fun X hX =>
    ⟨(hB X hX).1, (hB X hX).2.trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (Real.rpow_nonneg (by linarith) _))⟩
  have hq : 2 - 2 * α - 2 * σ < 0 := by linarith
  obtain ⟨B', hB'0, hT⟩ := towerTransfer_weighted_tail χ hq (le_max_right B 0)
    (by linarith [hα.1]) hB'
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := tower_tail_le_integral_tail χ hα (hT 1 le_rfl).1
  refine ⟨K₁ * B' + K₂, fun n hn M => ?_⟩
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

end RiemannLab
