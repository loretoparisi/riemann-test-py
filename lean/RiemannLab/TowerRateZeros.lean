import RiemannLab.TowerConverse
import RiemannLab.TowerTransfer

/-!
# A tower tail rate bounds the zeros, for every rate (unconditional)

`normFinite_of_tower_tail` (`TowerConverse.lean`) needs the rate `n^{2α'-2α}` with `α' > 3/4`.
Using `integral_tail_le_tower_tail` (error `n^{-(2α-1)/2}`) directly, a rate `n^{-η}` gives
`∫_{2n}^∞ |f_χ|² x^{1-2α} ≪ n^{-δ}`, `δ = min(η, α - 1/2)`, hence `NormFinite χ α''` for every
`α - δ/2 < α'' < 1`, and every nontrivial zero has `Re ρ ≤ 2α - 1 - δ`. For `α < 1` the threshold
`α - (α - 1/2)/2` is below `3/4`, so rates faster than the GRH rate are also covered.

**Proved here (no `sorry`).** `normFinite_of_tower_rate`, `re_le_of_tower_rate`.
-/

open MeasureTheory Set Finset Filter

namespace RiemannLab

variable {N : ℕ} [NeZero N]

private lemma trz_tail (χ : DirichletCharacter ℂ N) {α η : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hη : 0 < η) (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) :
    ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X →
      IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) ∧
        ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤ K * X ^ (-min η ((2 * α - 1) / 2)) := by
  obtain ⟨K₃, hK₃⟩ := integral_tail_le_tower_tail χ hα hα1 hsum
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
  obtain ⟨hI', hle⟩ := hK₃ n hn1
  have hsub : Ioi X ⊆ Ioi (2 * (n : ℝ)) := Ioi_subset_Ioi h2n
  refine ⟨hI'.mono_set hsub, ?_⟩
  have hmono : ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
    refine setIntegral_mono_set hI' ?_ (Eventually.of_forall hsub)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans (by positivity : (0 : ℝ) < 2 * n) (mem_Ioi.mp hx)
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hT0 : 0 ≤ ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hpη : (n : ℝ) ^ (-η) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [min_le_left η ((2 * α - 1) / 2)])
  have hpa : (n : ℝ) ^ (-(2 * α - 1) / 2) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [min_le_right η ((2 * α - 1) / 2)])
  have hpη0 : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
  have hK0 : 0 ≤ max K₃ 0 := le_max_right _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hstep : K₃ * ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) / 2)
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

private lemma trz_rpow_block {p X x : ℝ} (hX : 0 < X) (h1 : X ≤ x) (h2 : x ≤ 2 * X) :
    x ^ p ≤ (2 : ℝ) ^ |p| * X ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow (by norm_num) hX.le]
    exact Real.rpow_le_rpow (by linarith) h2 hp
  · have h := Real.rpow_le_rpow_of_nonpos hX h1 hp.le
    have h2p : (1 : ℝ) ≤ 2 ^ |p| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    have := Real.rpow_nonneg hX.le p
    nlinarith

private lemma trz_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
    (hloc : ∀ c, IntegrableOn g (Ioc a c)) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {S : ℝ}
    (hS : ∀ᶠ j in atTop, ∫ x in Ioc a (b j), g x ≤ S) :
    IntegrableOn g (Ioi a) := by
  have hnorm : ∀ᶠ j in atTop, ∫ x in a..b j, ‖g x‖ ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rw [intervalIntegral.integral_of_le hja]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) hj
    exact Real.norm_of_nonneg (hg0 x hx.1)
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded S a (fun j => hloc (b j)) hb hnorm

theorem normFinite_of_tower_rate (χ : DirichletCharacter ℂ N) {α η α'' : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hη : 0 < η) (hα'' : α - min η (α - 1 / 2) / 2 < α'') (hα''1 : α'' < 1)
    (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) :
    NormFinite χ α'' := by
  have hδeq : min η (α - 1 / 2) = min η ((2 * α - 1) / 2) := by congr 1; ring
  rw [hδeq] at hα''
  obtain ⟨K, hK⟩ := trz_tail χ hα hα1 hη hsum htail
  set δ := min η ((2 * α - 1) / 2) with hδ
  set p := 2 * α - 2 * α'' with hp
  set q := p - δ with hq
  have hq0 : q < 0 := by rw [hq, hp]; linarith
  set r := (2 : ℝ) ^ q with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq0
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  set B := (2 : ℝ) ^ |p| * max K 0 with hB
  have hB0 : 0 ≤ B := by positivity
  set F : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α'') with hF
  have hblock : ∀ X : ℝ, 2 ≤ X → ∫ x in Ioc X (2 * X), F x ≤ B * X ^ q := by
    intro X hX
    have hX0 : 0 < X := by linarith
    obtain ⟨hI, hle⟩ := hK X hX
    have hXp : 0 ≤ (2 : ℝ) ^ |p| * X ^ p := by positivity
    calc ∫ x in Ioc X (2 * X), F x
        ≤ ∫ x in Ioc X (2 * X), (2 : ℝ) ^ |p| * X ^ p * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) := by
          refine setIntegral_mono_on (integrableOn_fM_weight_Ioc χ α'' hX0)
            ((integrableOn_fM_weight_Ioc χ α hX0).const_mul _) measurableSet_Ioc fun x hx => ?_
          have hx0 : 0 < x := lt_trans hX0 hx.1
          have hw := trz_rpow_block (p := p) hX0 hx.1.le hx.2
          have hsplit : x ^ (1 - 2 * α'') = x ^ p * x ^ (1 - 2 * α) := by
            rw [← Real.rpow_add hx0, hp]; congr 1; ring
          simp only [hF]
          rw [hsplit, show ‖fM χ x‖ ^ 2 * (x ^ p * x ^ (1 - 2 * α))
            = x ^ p * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) by ring]
          exact mul_le_mul_of_nonneg_right hw
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
      _ = (2 : ℝ) ^ |p| * X ^ p * ∫ x in Ioc X (2 * X), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
          integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ |p| * X ^ p * ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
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
        (integrableOn_fM_weight_Ioc χ α'' (by norm_num))
        (integrableOn_fM_weight_Ioc χ α'' (by linarith)), sum_range_succ]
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
    refine trz_Ioi_of_bound (fun x hx => ?_)
      (fun c => integrableOn_fM_weight_Ioc χ α'' (by norm_num))
      (b := fun j : ℕ => 2 * 2 ^ j)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop two_pos)
      (S := B * (2 : ℝ) ^ q * (1 - r)⁻¹) (Eventually.of_forall fun j => (key j).trans (hgeom j))
    have : 0 < x := lt_trans two_pos hx
    positivity
  have hw : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
    exact (truncF_integrable χ hα''1 2).union hfI
  exact integrableOn_M_of_fM χ hα''1 hw

/-- **Any tail rate is a zero-free region.** If the tower at `α ∈ (1/2, 1]` is square-summable with
`Σ_{m≥n} |c_m(α)|² ≤ C n^{-η}`, `η > 0`, then every nontrivial zero has
`Re ρ ≤ 2α - 1 - min(η, α - 1/2)`. -/
theorem re_le_of_tower_rate (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α η : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hη : 0 < η)
    (hsum : Summable (fun m => ‖towerCoeff χ α m‖ ^ 2))
    (htail : ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-η)) :
    ∀ ρ ∈ zeros χ, ρ.re ≤ 2 * α - 1 - min η (α - 1 / 2) := by
  intro ρ hρ
  set δ := min η (α - 1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hη (by linarith)
  have hlt : α - δ / 2 < 1 := by linarith
  have key : ∀ α'' : ℝ, α - δ / 2 < α'' → α'' < 1 → ρ.re ≤ 2 * α'' - 1 := fun α'' h1 h2 =>
    (re_le_of_normFinite χ hχ (normFinite_of_tower_rate χ hα hα1 hη h1 h2 hsum htail)).2 ρ hρ
  have hle : ρ.re ≤ 2 * (α - δ / 2) - 1 := by
    by_contra hc
    rw [not_le] at hc
    set e := min ((ρ.re - (2 * (α - δ / 2) - 1)) / 4) ((1 - (α - δ / 2)) / 2) with he
    have he1 : e ≤ (ρ.re - (2 * (α - δ / 2) - 1)) / 4 := min_le_left _ _
    have he2 : e ≤ (1 - (α - δ / 2)) / 2 := min_le_right _ _
    have he0 : 0 < e := lt_min (by linarith) (by linarith)
    have := key (α - δ / 2 + e) (by linarith) (by linarith)
    linarith
  linarith

end RiemannLab
