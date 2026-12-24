import RiemannLab.DirSeqMellin
import RiemannLab.SysLower

/-!
# The tower of a `DirSeq` and the converse from a tail rate

`f_A = M̃_A - C_A (e^{-x} - 1)` is a discrete Laplace mixture (`DirSeq.mix`): weights `a(n)/n` at
the nodes `1/n²` and the atom `-C_A` at the node `1`, as `mixChi` (`LaplaceMix.lean`) for `fM χ`.
The half-moment is `|C_A| + Σ |a(n)|/n² < ∞`. So the tower machinery of `TowerSys` applies, and a
tail rate of the tower gives a finite weighted norm of `M_A` (generalising
`normFinite_of_tower_tail`, `TowerConverse.lean`).

**Proved here (no `sorry`).** `mix`, `mix_f`, `mix_coeff`, `integrableOn_f_tail_of_tower`,
`normFinite_of_tower_tail`.
-/

open Complex MeasureTheory Set Filter Topology Finset

noncomputable section

namespace RiemannLab

namespace DirSeq

variable (A : DirSeq)

private lemma dsTow_coef_zero : A.coef 0 = 0 := by simp [coef]

private lemma dsTow_summable_coef_sqrt_b :
    Summable (fun n => ‖A.coef n‖ * Real.sqrt (b n)) := by
  refine (A.summable_Z (θ := 1 / 2) (by norm_num)).congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [coef, CharP.cast_eq_zero, div_zero, norm_zero, zero_mul]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sqrt_b, coef, norm_div, Complex.norm_natCast,
      show (-1 - 2 * (1 / 2) : ℝ) = -2 by norm_num, Real.rpow_neg hn0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

/-- `f_A` as a discrete Laplace mixture. -/
def mix : LaplaceMix where
  w n := Nat.casesOn n (-A.Cd) fun n => A.coef (n + 1)
  β n := Nat.casesOn n 1 fun n => b (n + 1)
  β_nonneg n := by cases n <;> simp [b_nonneg']
  β_le_one n := by cases n <;> simp [b_le_one]
  half_moment := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using (summable_nat_add_iff 1).mpr (dsTow_summable_coef_sqrt_b A)

@[simp] lemma mix_w_zero : A.mix.w 0 = -A.Cd := rfl
@[simp] lemma mix_w_succ (n : ℕ) : A.mix.w (n + 1) = A.coef (n + 1) := rfl
@[simp] lemma mix_β_zero : A.mix.β 0 = 1 := rfl
@[simp] lemma mix_β_succ (n : ℕ) : A.mix.β (n + 1) = b (n + 1) := rfl

theorem mix_f {x : ℝ} (hx : 0 < x) : A.mix.f x = A.f x := by
  unfold LaplaceMix.f f Mt
  rw [(A.mix.summable_f hx.le).tsum_eq_zero_add, (A.summable_Mt_terms hx.le).tsum_eq_zero_add]
  simp only [mix_w_zero, mix_w_succ, mix_β_zero, mix_β_succ, dsTow_coef_zero, zero_mul,
    zero_add, one_mul]
  ring

theorem mix_coeff (α : ℝ) (m : ℕ) : A.mix.toTowerSys.coeff α m = A.towerCoeff α m := by
  show towerCoeffOf A.mix.f α m = towerCoeffOf A.f α m
  unfold towerCoeffOf
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [A.mix_f hx]

/-- A tail rate `Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}` gives `∫_X^∞ |f_A|² x^{1-2α} ≤ K X^{-δ}` with
`δ = min η ((2α-1)/2)`, for `X ≥ 2`. -/
theorem integrableOn_f_tail_of_tower {α η : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hη : 0 < η)
    (hsum : Summable (fun m => ‖A.towerCoeff α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) :
    ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X →
      IntegrableOn (fun x : ℝ => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) ∧
        ∫ x in Ioi X, ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α) ≤ K * X ^ (-min η ((2 * α - 1) / 2)) := by
  have hsum' : Summable (fun m => ‖A.mix.toTowerSys.coeff α m‖ ^ 2) := by
    simpa only [mix_coeff] using hsum
  obtain ⟨K₃, hK₃⟩ := A.mix.toTowerSys.integral_tail_le_coeff_tail hα hα1 hsum'
  obtain ⟨C, hC⟩ := htail
  set δ := min η ((2 * α - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hη (by linarith)
  refine ⟨(4 : ℝ) ^ δ * (max K₃ 0 * (max C 0 + 1)), fun X hX => ?_⟩
  set n := ⌊X / 2⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have h2n : 2 * (n : ℝ) ≤ X := by
    have := Nat.floor_le (a := X / 2) (by linarith); linarith
  have hnX : X / 4 ≤ n := by
    have := Nat.lt_floor_add_one (X / 2); rw [← hn] at this; linarith
  obtain ⟨hI, hle⟩ := hK₃ n hn1
  have heq : EqOn (fun x : ℝ => ‖A.mix.toTowerSys.f x‖ ^ 2 * x ^ (1 - 2 * α))
      (fun x : ℝ => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) := by
    intro x hx
    have hx0 : 0 < x := lt_trans (by positivity : (0 : ℝ) < 2 * n) hx
    show ‖A.mix.f x‖ ^ 2 * x ^ (1 - 2 * α) = _
    rw [A.mix_f hx0]
  have hI' : IntegrableOn (fun x : ℝ => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) :=
    hI.congr_fun heq measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi heq] at hle
  simp only [mix_coeff] at hle
  have hsub : Ioi X ⊆ Ioi (2 * (n : ℝ)) := Ioi_subset_Ioi h2n
  refine ⟨hI'.mono_set hsub, ?_⟩
  have hmono : ∫ x in Ioi X, ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α) := by
    refine setIntegral_mono_set hI' ?_ (Eventually.of_forall hsub)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans (by positivity : (0 : ℝ) < 2 * n) (mem_Ioi.mp hx)
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hT0 : 0 ≤ ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hpη : (n : ℝ) ^ (-η) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [min_le_left η ((2 * α - 1) / 2)])
  have hpa : (n : ℝ) ^ (-(2 * α - 1) / 2) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [min_le_right η ((2 * α - 1) / 2)])
  have hpδ0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
  have hpη0 : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
  have hK0 : 0 ≤ max K₃ 0 := le_max_right _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hstep : K₃ * ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) / 2)
      ≤ max K₃ 0 * (max C 0 + 1) * (n : ℝ) ^ (-δ) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K₃ 0) hT0
    have h2 := mul_le_mul_of_nonneg_left
      ((hC n hn1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpη0)) hK0
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpη hC0) hK0
    have h4 := mul_le_mul_of_nonneg_right (le_max_left K₃ 0) (Real.rpow_nonneg hn0.le
      (-(2 * α - 1) / 2))
    have h5 := mul_le_mul_of_nonneg_left hpa hK0
    nlinarith
  have hX0 : 0 < X := by linarith
  have hnδ : (n : ℝ) ^ (-δ) ≤ (4 : ℝ) ^ δ * X ^ (-δ) := by
    calc (n : ℝ) ^ (-δ) ≤ (X / 4) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hnX (by linarith)
      _ = (4 : ℝ) ^ δ * X ^ (-δ) := by
          rw [Real.div_rpow hX0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
          field_simp
  have hB0 : 0 ≤ max K₃ 0 * (max C 0 + 1) := by positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := hle
    _ ≤ _ := hstep
    _ ≤ max K₃ 0 * (max C 0 + 1) * ((4 : ℝ) ^ δ * X ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hnδ hB0
    _ = _ := by ring

private lemma dsTow_rpow_block {p X x : ℝ} (hX : 0 < X) (h1 : X ≤ x) (h2 : x ≤ 2 * X) :
    x ^ p ≤ (2 : ℝ) ^ |p| * X ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow (by norm_num) hX.le]
    exact Real.rpow_le_rpow (by linarith) h2 hp
  · have h := Real.rpow_le_rpow_of_nonpos hX h1 hp.le
    have h2p : (1 : ℝ) ≤ 2 ^ |p| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    have := Real.rpow_nonneg hX.le p
    nlinarith

private lemma dsTow_weight_Ioc (γ : ℝ) {a c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioc a c) := by
  have hc : ContinuousOn (fun x : ℝ => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioi 0) :=
    ((A.continuousOn_f).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  exact ((hc.mono fun x (hx : x ∈ Icc a c) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

omit A in
private lemma dsTow_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
    (hloc : ∀ c, IntegrableOn g (Ioc a c)) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {S : ℝ}
    (hS : ∀ᶠ j in atTop, ∫ x in Ioc a (b j), g x ≤ S) :
    IntegrableOn g (Ioi a) := by
  have hnorm : ∀ᶠ j in atTop, ∫ x in a..b j, ‖g x‖ ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rw [intervalIntegral.integral_of_le hja]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) hj
    exact Real.norm_of_nonneg (hg0 x hx.1)
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded S a (fun j => hloc (b j)) hb hnorm

/-- **Finite norm from a tower tail rate.** If the tower at `α ∈ (1/2, 1]` is square-summable
with `Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}`, `η > 0`, then `M_A` has a finite norm at every `α'' < 1`
with `α - min η ((2α-1)/2) / 2 < α''`. -/
theorem normFinite_of_tower_tail {α η α'' : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hη : 0 < η)
    (hα'' : α - min η ((2 * α - 1) / 2) / 2 < α'') (hα''1 : α'' < 1)
    (hsum : Summable (fun m => ‖A.towerCoeff α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖A.towerCoeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) :
    A.NormFinite α'' := by
  obtain ⟨K, hK⟩ := A.integrableOn_f_tail_of_tower hα hα1 hη hsum htail
  set δ := min η ((2 * α - 1) / 2) with hδ
  set p := 2 * α - 2 * α'' with hp
  set q := p - δ with hq
  have hq0 : q < 0 := by rw [hq, hp]; linarith
  set r := (2 : ℝ) ^ q with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq0
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  set B := (2 : ℝ) ^ |p| * max K 0 with hB
  have hB0 : 0 ≤ B := by positivity
  set F : ℝ → ℝ := fun x => ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α'') with hF
  have hblock : ∀ X : ℝ, 2 ≤ X → ∫ x in Ioc X (2 * X), F x ≤ B * X ^ q := by
    intro X hX
    have hX0 : 0 < X := by linarith
    obtain ⟨hI, hle⟩ := hK X hX
    have hXp : 0 ≤ (2 : ℝ) ^ |p| * X ^ p := by positivity
    calc ∫ x in Ioc X (2 * X), F x
        ≤ ∫ x in Ioc X (2 * X), (2 : ℝ) ^ |p| * X ^ p * (‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)) := by
          refine setIntegral_mono_on (A.dsTow_weight_Ioc α'' hX0)
            ((A.dsTow_weight_Ioc α hX0).const_mul _) measurableSet_Ioc fun x hx => ?_
          have hx0 : 0 < x := lt_trans hX0 hx.1
          have hw := dsTow_rpow_block (p := p) hX0 hx.1.le hx.2
          have hsplit : x ^ (1 - 2 * α'') = x ^ p * x ^ (1 - 2 * α) := by
            rw [← Real.rpow_add hx0, hp]; congr 1; ring
          simp only [hF]
          rw [hsplit, show ‖A.f x‖ ^ 2 * (x ^ p * x ^ (1 - 2 * α))
            = x ^ p * (‖A.f x‖ ^ 2 * x ^ (1 - 2 * α)) by ring]
          exact mul_le_mul_of_nonneg_right hw
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
      _ = (2 : ℝ) ^ |p| * X ^ p * ∫ x in Ioc X (2 * X), ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α) :=
          integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ |p| * X ^ p * ∫ x in Ioi X, ‖A.f x‖ ^ 2 * x ^ (1 - 2 * α) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hI ?_
            (Eventually.of_forall Ioc_subset_Ioi_self)) hXp
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
          exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (lt_trans hX0 hx).le _)
      _ ≤ (2 : ℝ) ^ |p| * X ^ p * (max K 0 * X ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hX0.le _))) hXp
      _ = B * X ^ q := by
          rw [hB, hq, sub_eq_add_neg, Real.rpow_add hX0]; ring
  have key : ∀ j : ℕ, ∫ x in Ioc 2 (2 * 2 ^ j), F x ≤
      ∑ k ∈ range j, B * (2 : ℝ) ^ q * r ^ k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hXj : 2 ≤ 2 * (2 : ℝ) ^ j := by nlinarith
      have hsplit : Set.Ioc (2 : ℝ) (2 * 2 ^ (j + 1)) = Set.Ioc (2 : ℝ) (2 * 2 ^ j) ∪
          Set.Ioc (2 * (2 : ℝ) ^ j) (2 * (2 * 2 ^ j)) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hXj (by linarith)]; congr 1; ring
      rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (A.dsTow_weight_Ioc α'' (by norm_num))
        (A.dsTow_weight_Ioc α'' (by linarith)), sum_range_succ]
      have hb := hblock _ hXj
      have e : (2 * (2 : ℝ) ^ j) ^ q = (2 : ℝ) ^ q * r ^ j := by
        rw [Real.mul_rpow (by norm_num) (by positivity), hr, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          mul_comm (j : ℝ) q]
      rw [e] at hb
      have : B * ((2 : ℝ) ^ q * r ^ j) = B * (2 : ℝ) ^ q * r ^ j := by ring
      linarith
  have hgeom : ∀ j : ℕ, ∑ k ∈ range j, B * (2 : ℝ) ^ q * r ^ k ≤
      B * (2 : ℝ) ^ q * (1 - r)⁻¹ := by
    intro j
    rw [← mul_sum, ← tsum_geometric_of_lt_one hr0 hr1]
    exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
      fun i _ => pow_nonneg hr0 i) (mul_nonneg hB0 (Real.rpow_nonneg (by norm_num) _))
  have hfI : IntegrableOn F (Ioi 2) := by
    refine dsTow_Ioi_of_bound (fun x hx => ?_) (fun c => A.dsTow_weight_Ioc α'' (by norm_num))
      (b := fun j : ℕ => 2 * 2 ^ j)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop two_pos)
      (S := B * (2 : ℝ) ^ q * (1 - r)⁻¹) (Eventually.of_forall fun j => (key j).trans (hgeom j))
    have : 0 < x := lt_trans two_pos hx
    positivity
  -- the integrand `‖M‖² x^{1-2α''}`
  have hw : -1 < 1 - 2 * α'' := by linarith
  have hcM : ContinuousOn (fun x : ℝ => ‖A.M x‖ ^ 2 * x ^ (1 - 2 * α'')) (Ioi 0) :=
    ((A.continuousOn_M).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  have hM_eq : ∀ x : ℝ, A.M x = A.f x + A.Cd * ((Real.exp (-x) : ℝ) : ℂ) := by
    intro x; simp only [M, f, g]; push_cast; ring
  -- `(0, 2]`
  set B₀ := 2 * A.Z 1 + ‖A.Cd‖ with hB₀
  have hlow : IntegrableOn (fun x : ℝ => ‖A.M x‖ ^ 2 * x ^ (1 - 2 * α'')) (Ioc 0 2) := by
    have hpow : IntegrableOn (fun x : ℝ => x ^ (1 - 2 * α'')) (Ioc 0 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' hw)
    refine (hpow.const_mul (B₀ ^ 2)).mono' ((hcM.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have hxw := Real.rpow_nonneg hx0.le (1 - 2 * α'')
    have hMt := A.norm_Mt_le hx0 (θ := 1) one_pos le_rfl
    rw [Real.rpow_one] at hMt
    have hZ := A.Z_nonneg 1
    have hMle : ‖A.M x‖ ≤ B₀ := by
      calc ‖A.M x‖ ≤ ‖A.Mt x‖ + ‖A.Cd‖ := norm_add_le _ _
        _ ≤ _ := by rw [hB₀]; nlinarith [hx.2]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hxw)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hMle 2) hxw
  -- `(2, ∞)`
  have hhigh : IntegrableOn (fun x : ℝ => ‖A.M x‖ ^ 2 * x ^ (1 - 2 * α'')) (Ioi 2) := by
    have hG : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α'') - 1)) (Ioi 2) :=
      (Real.GammaIntegral_convergent (s := 2 - 2 * α'') (by linarith)).mono_set
        (Ioi_subset_Ioi (by norm_num))
    refine ((hfI.const_mul 2).add (hG.const_mul (2 * ‖A.Cd‖ ^ 2))).mono'
      ((hcM.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans two_pos hx
    have hxw := Real.rpow_nonneg hx0.le (1 - 2 * α'')
    have he0 := Real.exp_pos (-x)
    have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hMle : ‖A.M x‖ ≤ ‖A.f x‖ + ‖A.Cd‖ * Real.exp (-x) := by
      rw [hM_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he0.le]
    have hsq : ‖A.M x‖ ^ 2 ≤ 2 * ‖A.f x‖ ^ 2 + 2 * ‖A.Cd‖ ^ 2 * Real.exp (-x) := by
      have h0 := norm_nonneg (A.M x)
      have h1 := norm_nonneg (A.f x)
      have h2 := norm_nonneg A.Cd
      have hsq1 : ‖A.M x‖ ^ 2 ≤ (‖A.f x‖ + ‖A.Cd‖ * Real.exp (-x)) ^ 2 :=
        pow_le_pow_left₀ h0 hMle 2
      have hee : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by nlinarith
      nlinarith [sq_nonneg (‖A.f x‖ - ‖A.Cd‖ * Real.exp (-x)),
        mul_le_mul_of_nonneg_left hee (sq_nonneg ‖A.Cd‖)]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hxw),
      show (2 - 2 * α'') - 1 = 1 - 2 * α'' by ring]
    simp only [hF, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right hsq hxw]
  unfold NormFinite
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
  exact hlow.union hhigh

end DirSeq

end RiemannLab
