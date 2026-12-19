import RiemannLab.TowerLower
import RiemannLab.ConverseTower
import RiemannLab.ConverseTheta

/-!
# The single-α converse: a GRH tail rate of the tower at one `α` forces GRH

Let `a = 2α - 1` and `c_m = towerCoeff χ α m`. `tower_tail_grh` (`TowerTail.lean`) shows that under
GRH the tower has the tail rate `Σ_{m≥n} |c_m|² ≤ C n^{2α'-2α}` for every `α' ∈ (3/4, α)`. Here the
rate at one fixed `α ∈ (3/4, 1]` (`TowerTailRate χ α`) is shown to give GRH back.

**Proved here (no `sorry`).**

* `normFinite_of_tower_tail`: the tail rate with exponent `2α'-2α` gives `NormFinite χ α''` for
  every `α'' ∈ (α', α)`. On a dyadic block `(2n, 4n]` the reverse comparison
  `integral_tail_le_of_tower` (`TowerLower.lean`, with `M = 2n`) and the tail rate bound the
  `α`-weighted integral by `C (n^{2α'-2α} + n^{-a/2})`; trading the weight `x^{1-2α}` for
  `x^{1-2α''}` costs `(4n)^{2α-2α''}` (`dyadic_block_le`). At `n = 2^j` both exponents
  `2α'-2α''` and `α + 1/2 - 2α''` are negative (the latter since `α'' > 3/4 ≥ (α + 1/2)/2`), so the
  blocks form a geometric series and `integrableOn_Ioi_of_intervalIntegral_norm_bounded` gives
  `f_χ ∈ L²(x^{1-2α''})`; `(0, 2]` is `truncF_integrable` and `integrableOn_M_of_fM` passes to `M_χ`.
* `grh_of_tower_tail`: for primitive `χ ≠ 1`, `TowerTailRate χ α` forces `Re ρ ≤ 2α'' - 1` for
  every zero and every admissible `α''`, hence `Θ_χ = 1/2`, i.e. GRH (`Theta_eq_half_iff`).
* `grh_iff_tower_tail`: GRH ⇔ `TowerTailRate χ α`, for any single `α ∈ (3/4, 1]`.

The only unconditional input beyond earlier files is `integral_tail_le_of_tower` (`TowerLower.lean`).
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The GRH tail rate of Majorana's tower at one fixed `α`. -/
def TowerTailRate (χ : DirichletCharacter ℂ N) (α : ℝ) : Prop :=
  Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
    ∀ α' ∈ Ioo (3 / 4 : ℝ) α, ∃ C, ∀ n : ℕ, 1 ≤ n →
      ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α)

/-- A finite block of a nonnegative summable sequence is bounded by its shifted tail. -/
lemma sum_Ico_le_tsum_add {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) (hs : Summable g) (n M : ℕ) :
    ∑ m ∈ Ico n M, g m ≤ ∑' m, g (m + n) := by
  rw [sum_Ico_eq_sum_range]
  have hs' : Summable (fun m => g (m + n)) := (summable_nat_add_iff n).mpr hs
  calc ∑ k ∈ range (M - n), g (n + k) = ∑ k ∈ range (M - n), g (k + n) := by
        simp only [add_comm n]
    _ ≤ _ := hs'.sum_le_tsum _ (fun i _ => hg _)

/-- Weight comparison on `(0, 4n]`: `x^{1-2β} ≤ (4n)^{2α-2β} x^{1-2α}` for `β ≤ α`. -/
lemma rpow_weight_le_block {α β x n : ℝ} (hβ : β ≤ α) (hx : 0 < x) (hxn : x ≤ 4 * n) :
    x ^ (1 - 2 * β) ≤ (4 * n) ^ (2 * α - 2 * β) * x ^ (1 - 2 * α) := by
  have h : x ^ (1 - 2 * β) = x ^ (2 * α - 2 * β) * x ^ (1 - 2 * α) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxn (by linarith))
    (Real.rpow_nonneg hx.le _)

/-- The weighted integrand `|f_χ|² x^{1-2γ}` is integrable on every `(a, b]` with `0 < a`. -/
lemma integrableOn_fM_weight_Ioc (χ : DirichletCharacter ℂ N) (γ : ℝ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioi 0) :=
    ((continuousOn_fM χ).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

/-- **Dyadic block bound.** Under the tail rate at `α`, the `α''`-weighted integral over
`(2n, 4n]` is `≪ n^{2α'-2α''} + n^{2α-2α''-(2α-1)/2}`. -/
lemma dyadic_block_le (χ : DirichletCharacter ℂ N) {α α' β : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hβ : β < α) (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α)) :
    ∃ K1 K2 : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * β)
        ≤ K1 * (n : ℝ) ^ (2 * α' - 2 * β) + K2 * (n : ℝ) ^ (2 * α - 2 * β - (2 * α - 1) / 2) := by
  obtain ⟨C1, hC1⟩ := htail
  obtain ⟨C, hC⟩ := integral_tail_le_of_tower χ (α := α) (by linarith [hα.1]) hα.2
  refine ⟨(4 : ℝ) ^ (2 * α - 2 * β) * max C 0 * max C1 0, (4 : ℝ) ^ (2 * α - 2 * β) * max C 0,
    fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI := hC n (2 * n) hn
  push_cast at hI
  have hS0 : 0 ≤ ∑ m ∈ Ico n (2 * n), ‖towerCoeff χ α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hS := (sum_Ico_le_tsum_add (fun m => sq_nonneg ‖towerCoeff χ α m‖) hsum n (2 * n)).trans
    (hC1 n hn)
  have hp1 : (0 : ℝ) ≤ (n : ℝ) ^ (2 * α' - 2 * α) := Real.rpow_nonneg hn0.le _
  have hp2 : (0 : ℝ) ≤ (n : ℝ) ^ (-(2 * α - 1) / 2) := Real.rpow_nonneg hn0.le _
  calc ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * β)
      ≤ ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))),
          (4 * (n : ℝ)) ^ (2 * α - 2 * β) * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) := by
        refine setIntegral_mono_on (integrableOn_fM_weight_Ioc χ β (by positivity))
          ((integrableOn_fM_weight_Ioc χ α (by positivity)).const_mul _) measurableSet_Ioc
          fun x hx => ?_
        have hx0 : 0 < x := lt_trans (by positivity) hx.1
        have hw := rpow_weight_le_block (α := α) (n := n) hβ.le hx0 (by linarith [hx.2])
        calc _ ≤ ‖fM χ x‖ ^ 2 * ((4 * (n : ℝ)) ^ (2 * α - 2 * β) * x ^ (1 - 2 * α)) :=
              mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = _ := by ring
    _ = (4 * (n : ℝ)) ^ (2 * α - 2 * β) *
          ∫ x in Ioc (2 * (n : ℝ)) (2 * (2 * (n : ℝ))), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
        integral_const_mul _ _
    _ ≤ (4 * (n : ℝ)) ^ (2 * α - 2 * β) * (max C 0 * (max C1 0 * (n : ℝ) ^ (2 * α' - 2 * α))
          + max C 0 * (n : ℝ) ^ (-(2 * α - 1) / 2)) := by
        refine mul_le_mul_of_nonneg_left (hI.trans ?_) (by positivity)
        have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) hS0
        have h2 := hS.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) hp1)
        have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hp2
        have h4 := mul_le_mul_of_nonneg_left h2 (le_max_right C 0)
        linarith
    _ = _ := by
        rw [Real.mul_rpow (by norm_num) hn0.le]
        have ha : (n : ℝ) ^ (2 * α - 2 * β) * (n : ℝ) ^ (2 * α' - 2 * α)
            = (n : ℝ) ^ (2 * α' - 2 * β) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        have hb : (n : ℝ) ^ (2 * α - 2 * β) * (n : ℝ) ^ (-(2 * α - 1) / 2)
            = (n : ℝ) ^ (2 * α - 2 * β - (2 * α - 1) / 2) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [← ha, ← hb]; ring

/-- `(2^k)^p = (2^p)^k`. -/
lemma two_pow_rpow (k : ℕ) (p : ℝ) : (((2 ^ k : ℕ) : ℝ)) ^ p = ((2 : ℝ) ^ p) ^ k := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- A tail rate `n^{2α'-2α}` at `α` gives finite norm at every `α'' ∈ (α', α)`. -/
theorem normFinite_of_tower_tail (χ : DirichletCharacter ℂ N) {α α' α'' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : 3 / 4 < α') (hα'' : α' < α'') (hα''α : α'' < α)
    (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α)) :
    NormFinite χ α'' := by
  have hβ1 : α'' < 1 := lt_of_lt_of_le hα''α hα.2
  obtain ⟨K1, K2, hK⟩ := dyadic_block_le χ hα hα''α hsum htail
  have hp1 : 2 * α' - 2 * α'' < 0 := by linarith
  have hp2 : 2 * α - 2 * α'' - (2 * α - 1) / 2 < 0 := by linarith [hα.2]
  set r1 := (2 : ℝ) ^ (2 * α' - 2 * α'') with hr1
  set r2 := (2 : ℝ) ^ (2 * α - 2 * α'' - (2 * α - 1) / 2) with hr2
  have hr1' : r1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp1
  have hr2' : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp2
  have hr10 : 0 ≤ r1 := Real.rpow_nonneg (by norm_num) _
  have hr20 : 0 ≤ r2 := Real.rpow_nonneg (by norm_num) _
  set F : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α'') with hF
  have hFn : ∀ x, 0 < x → ‖F x‖ = F x := fun x hx =>
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.le _))
  have hII : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun x => ‖F x‖) volume a b :=
    fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((truncF_integrable χ hβ1 b).mono_set (Ioc_subset_Ioc_left ha)).norm
  set A := ∫ x in (0 : ℝ)..2, ‖F x‖ with hA
  have key : ∀ j : ℕ, ∫ x in (0 : ℝ)..2 * 2 ^ j, ‖F x‖
      ≤ A + ∑ k ∈ range j, (max K1 0 * r1 ^ k + max K2 0 * r2 ^ k) := by
    intro j
    induction j with
    | zero => simp [hA]
    | succ j ih =>
      have h2j : (0 : ℝ) < 2 * 2 ^ j := by positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * 2 ^ j)
        (hII _ _ le_rfl h2j.le) (hII _ _ h2j.le (by rw [pow_succ]; nlinarith)), sum_range_succ]
      have hpiece : ∫ x in (2 * 2 ^ j : ℝ)..2 * 2 ^ (j + 1), ‖F x‖
          = ∫ x in Ioc (2 * (((2 ^ j : ℕ) : ℝ))) (2 * (2 * (((2 ^ j : ℕ) : ℝ)))),
              ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α'') := by
        rw [intervalIntegral.integral_of_le (by rw [pow_succ]; nlinarith)]
        push_cast
        rw [pow_succ, show (2 : ℝ) * (2 ^ j * 2) = 2 * (2 * 2 ^ j) by ring]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx => hFn x (lt_trans h2j hx.1)
      have hb := hK (2 ^ j) Nat.one_le_two_pow
      rw [two_pow_rpow, two_pow_rpow] at hb
      have hq1 : K1 * r1 ^ j ≤ max K1 0 * r1 ^ j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr10 _)
      have hq2 : K2 * r2 ^ j ≤ max K2 0 * r2 ^ j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr20 _)
      rw [hpiece]
      linarith
  have hgeom : ∀ j : ℕ, ∑ k ∈ range j, (max K1 0 * r1 ^ k + max K2 0 * r2 ^ k)
      ≤ max K1 0 * (1 - r1)⁻¹ + max K2 0 * (1 - r2)⁻¹ := by
    intro j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← tsum_geometric_of_lt_one hr10 hr1',
      ← tsum_geometric_of_lt_one hr20 hr2']
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr10 hr1').sum_le_tsum _
        fun i _ => pow_nonneg hr10 i) (le_max_right _ _))
      (mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr20 hr2').sum_le_tsum _
        fun i _ => pow_nonneg hr20 i) (le_max_right _ _))
  have hw : IntegrableOn F (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (A + (max K1 0 * (1 - r1)⁻¹ + max K2 0 * (1 - r2)⁻¹)) 0 (l := Filter.atTop)
      (b := fun j : ℕ => 2 * 2 ^ j) (fun j => truncF_integrable χ hβ1 _) ?_
      (Filter.Eventually.of_forall fun j => (key j).trans (by linarith [hgeom j]))
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop two_pos
  exact integrableOn_M_of_fM χ hβ1 hw

/-- **Single-α converse.** For primitive `χ ≠ 1` and one fixed `α ∈ (3/4, 1]`, the tail rate forces GRH. -/
theorem grh_of_tower_tail (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (h : TowerTailRate χ α) : GRH χ := by
  obtain ⟨hsum, hrate⟩ := h
  rw [← Theta_eq_half_iff χ hprim hχ]
  refine le_antisymm (Theta_le_of_forall χ le_rfl fun ρ hρ => ?_) (half_le_Theta χ)
  by_contra hgt
  rw [not_le] at hgt
  set t := min α ((1 + ρ.re) / 2) with ht
  have ht1 : t ≤ α := min_le_left _ _
  have ht2 : t ≤ (1 + ρ.re) / 2 := min_le_right _ _
  have ht3 : 3 / 4 < t := lt_min hα.1 (by linarith)
  have hfin := normFinite_of_tower_tail χ (α' := 3 / 4 + (t - 3 / 4) / 3)
    (α'' := 3 / 4 + 2 * (t - 3 / 4) / 3) hα (by linarith) (by linarith) (by linarith) hsum
    (hrate _ ⟨by linarith, by linarith⟩)
  have := (re_le_of_normFinite χ hχ hfin).2 ρ hρ
  linarith

/-- **GRH ⇔ the tower tail rate at any single `α ∈ (3/4, 1]`.** -/
theorem grh_iff_tower_tail (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) : GRH χ ↔ TowerTailRate χ α := by
  refine ⟨fun hG => ⟨(tower_tail_grh χ hχ hG hα (α' := (3 / 4 + α) / 2)
    ⟨by linarith [hα.1], by linarith [hα.1]⟩).1,
      fun α' hα' => (tower_tail_grh χ hχ hG hα hα').2⟩, grh_of_tower_tail χ hprim hχ hα⟩

end RiemannLab
