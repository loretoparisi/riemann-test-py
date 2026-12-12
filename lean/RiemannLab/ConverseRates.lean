import RiemannLab.ConverseTheta

/-!
# Rates of the truncated weighted norm

For `X > 0` let `N_α(X) = ∫₀^X |M_χ(x)|² x^{1-2α} dx` (`truncNormSq`). We prove the two rates of
plan item (e):

* `truncNormSq_isBigO` (upper rate): under quasi-GRH, `N_α(X) = O(X^{1+Θ_χ+ε-2α})` for every
  `ε > 0` with `Θ_χ + ε < 1` and every `α ≤ (1 + Θ_χ + ε)/2`. Proof: with
  `α' = (1 + Θ_χ + ε)/2` the full norm at `α'` is finite (`normFinite_iff`), and
  `x^{1-2α} ≤ X^{2α'-2α} x^{1-2α'}` on `(0, X]`.
* `truncNormSq_not_isBigO` (Ω rate): a nontrivial zero `ρ` forbids `N_α(X) = O(X^η)` for every
  `η < 1 + Re ρ - 2α`. Proof: such a bound, summed over dyadic blocks `(A 2^k, A 2^{k+1}]`, makes
  the full norm finite at some `α' < (1 + Re ρ)/2`, contradicting `not_normFinite_of_zero`.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The truncated weighted norm `∫₀^X |M_χ|² x^{1-2α} dx`. -/
def truncNormSq (χ : DirichletCharacter ℂ N) (α X : ℝ) : ℝ :=
  ∫ x in Ioc 0 X, ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)

/-- The weight `|M_χ(x)|² x^{1-2α}` is continuous on `(0, ∞)`. -/
lemma continuousOn_weight (χ : DirichletCharacter ℂ N) (α : ℝ) :
    ContinuousOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) :=
  ((continuousOn_M χ).norm.pow 2).mul
    (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))

/-- The weight `|M_χ(x)|² x^{1-2α}` is nonnegative for `x ≥ 0`. -/
lemma weight_nonneg (χ : DirichletCharacter ℂ N) (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx _)

/-- `|M_χ(x)| ≤ Z(1) x + |1/L(1, χ)|` for `x > 0`. -/
lemma norm_M_le (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    ‖M χ x‖ ≤ Z 1 * x + ‖Cχ χ‖ := by
  have hMt : ‖Mt χ x‖ ≤ Z 1 * x := by
    simpa only [Real.rpow_one] using norm_Mt_le χ hx one_pos le_rfl
  have hM : M χ x = Mt χ x + Cχ χ := by simp [M, Cχ]
  rw [hM]
  exact (norm_add_le _ _).trans (by linarith)

/-- For `α < 1` the weight `|M_χ|² x^{1-2α}` is integrable on every `(0, X]`. -/
lemma integrableOn_weight_Ioc (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : α < 1) (X : ℝ) :
    IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioc 0 X) := by
  rcases le_or_gt X 0 with hX | hX
  · rw [Ioc_eq_empty (not_lt.mpr hX)]
    exact integrableOn_empty
  have hpow : IntegrableOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioc 0 X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine Integrable.mono' (hpow.const_mul ((Z 1 * X + ‖Cχ χ‖) ^ 2))
    (((continuousOn_weight χ α).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg χ α hx.1.le)]
  have h1 : ‖M χ x‖ ≤ Z 1 * X + ‖Cχ χ‖ := by
    have := mul_le_mul_of_nonneg_left hx.2 (Z_nonneg 1)
    linarith [norm_M_le χ hx.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Real.rpow_nonneg hx.1.le _)

/-- `N_α(X) ≥ 0`. -/
lemma truncNormSq_nonneg (χ : DirichletCharacter ℂ N) (α X : ℝ) : 0 ≤ truncNormSq χ α X :=
  setIntegral_nonneg measurableSet_Ioc fun _ hx => weight_nonneg χ α hx.1.le

/-- For `0 < x ≤ X` and `a ≤ b`: `x^{1-2a} ≤ X^{2b-2a} x^{1-2b}`. -/
lemma rpow_weight_le {x X a b : ℝ} (hx : 0 < x) (hxX : x ≤ X) (hab : a ≤ b) :
    x ^ (1 - 2 * a) ≤ X ^ (2 * b - 2 * a) * x ^ (1 - 2 * b) := by
  rw [show 1 - 2 * a = (2 * b - 2 * a) + (1 - 2 * b) by ring, Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxX (by linarith))
    (Real.rpow_nonneg hx.le _)

/-- For `0 < t ≤ x` and `a ≤ b`: `x^{1-2b} ≤ t^{-(2b-2a)} x^{1-2a}`. -/
lemma rpow_weight_le' {x t a b : ℝ} (ht : 0 < t) (htx : t ≤ x) (hab : a ≤ b) :
    x ^ (1 - 2 * b) ≤ t ^ (-(2 * b - 2 * a)) * x ^ (1 - 2 * a) := by
  have hx : 0 < x := ht.trans_le htx
  rw [show 1 - 2 * b = (-(2 * b - 2 * a)) + (1 - 2 * a) by ring, Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht htx (by linarith))
    (Real.rpow_nonneg hx.le _)

/-- **Monotonicity in `α`.** For `a ≤ b < 1`: `N_a(X) ≤ X^{2b-2a} N_b(X)`. -/
lemma truncNormSq_le_rpow_mul (χ : DirichletCharacter ℂ N) {a b : ℝ} (hab : a ≤ b) (hb : b < 1)
    (X : ℝ) : truncNormSq χ a X ≤ X ^ (2 * b - 2 * a) * truncNormSq χ b X := by
  unfold truncNormSq
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_weight_Ioc χ (by linarith) X)
    ((integrableOn_weight_Ioc χ hb X).const_mul _) measurableSet_Ioc fun x hx => ?_
  have := rpow_weight_le (a := a) (b := b) hx.1 hx.2 hab
  calc ‖M χ x‖ ^ 2 * x ^ (1 - 2 * a)
      ≤ ‖M χ x‖ ^ 2 * (X ^ (2 * b - 2 * a) * x ^ (1 - 2 * b)) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = X ^ (2 * b - 2 * a) * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * b)) := by ring

/-- The truncated norm is at most the full norm when the latter is finite. -/
lemma truncNormSq_le_normSq (χ : DirichletCharacter ℂ N) {b : ℝ} (hfin : NormFinite χ b)
    (X : ℝ) : truncNormSq χ b X ≤ normSq χ b :=
  setIntegral_mono_set hfin
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun _ hx => weight_nonneg χ b (le_of_lt hx)))
    (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)

/-- **Upper rate.** Under quasi-GRH, `N_α(X) = O(X^{1+Θ+ε-2α})`. -/
theorem truncNormSq_isBigO (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {α ε : ℝ} (hε : 0 < ε) (hq : Theta χ + ε < 1) (hα : α ≤ (1 + Theta χ + ε) / 2) :
    (fun X => truncNormSq χ α X) =O[atTop] (fun X => X ^ (1 + Theta χ + ε - 2 * α)) := by
  have hfin : NormFinite χ ((1 + Theta χ + ε) / 2) :=
    (normFinite_iff χ hprim hχ).1 ⟨by linarith, by linarith⟩
  refine IsBigO.of_bound (normSq χ ((1 + Theta χ + ε) / 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Real.norm_of_nonneg (truncNormSq_nonneg χ α X),
    Real.norm_of_nonneg (Real.rpow_nonneg hX.le _)]
  have h1 := truncNormSq_le_rpow_mul χ hα (by linarith) X
  have h2 := truncNormSq_le_normSq χ hfin X
  rw [show 2 * ((1 + Theta χ + ε) / 2) - 2 * α = 1 + Theta χ + ε - 2 * α by ring] at h1
  calc truncNormSq χ α X
      ≤ X ^ (1 + Theta χ + ε - 2 * α) * truncNormSq χ ((1 + Theta χ + ε) / 2) X := h1
    _ ≤ X ^ (1 + Theta χ + ε - 2 * α) * normSq χ ((1 + Theta χ + ε) / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hX.le _)
    _ = normSq χ ((1 + Theta χ + ε) / 2) * X ^ (1 + Theta χ + ε - 2 * α) := mul_comm _ _

/-- **Dyadic summation.** If `N_α(X) ≤ C X^η` for `X ≥ A ≥ 1`, then the full norm is finite at
`α + γ/2` for every `γ > max(η, 0)` with `α + γ/2 < 1`: the block `(A 2^k, A 2^{k+1}]` contributes
at most `C 2^η (2^{η-γ})^k`, a convergent geometric series. -/
lemma normFinite_of_truncNormSq_le (χ : DirichletCharacter ℂ N) {α η γ C A : ℝ} (hA : 1 ≤ A)
    (hα : α < 1) (hγ : 0 < γ) (hηγ : η < γ) (hγ1 : α + γ / 2 < 1) (hC : 0 ≤ C)
    (hbound : ∀ X, A ≤ X → truncNormSq χ α X ≤ C * X ^ η) : NormFinite χ (α + γ / 2) := by
  have hA0 : 0 < A := by linarith
  have hfi : ∀ X, IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2)))
      (Ioc 0 X) := integrableOn_weight_Ioc χ hγ1
  have hr0 : (0:ℝ) ≤ (2:ℝ) ^ (η - γ) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2:ℝ) ^ (η - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha0 : ∀ k : ℕ, 0 < A * 2 ^ k := fun k => by positivity
  have hsucc : ∀ k : ℕ, A * 2 ^ (k + 1) = 2 * (A * 2 ^ k) := fun k => by rw [pow_succ]; ring
  have hle : ∀ k : ℕ, A * 2 ^ k ≤ A * 2 ^ (k + 1) := fun k => by
    rw [hsucc]; linarith [ha0 k]
  have hblock : ∀ k : ℕ, ∫ x in (A * 2 ^ k)..(A * 2 ^ (k + 1)),
      ‖‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))‖ ≤ C * 2 ^ η * ((2:ℝ) ^ (η - γ)) ^ k := by
    intro k
    rw [intervalIntegral.integral_of_le (hle k)]
    have hsub : Ioc (A * 2 ^ k) (A * 2 ^ (k + 1)) ⊆ Ioc 0 (A * 2 ^ (k + 1)) :=
      Ioc_subset_Ioc_left (ha0 k).le
    have hg : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
        (Ioc (A * 2 ^ k) (A * 2 ^ (k + 1))) :=
      (integrableOn_weight_Ioc χ hα _).mono_set hsub
    have hAk : A ≤ A * 2 ^ (k + 1) := le_mul_of_one_le_right hA0.le (one_le_pow₀ (by norm_num))
    have h2k : (2:ℝ) ^ k ≤ A * 2 ^ k := le_mul_of_one_le_left (by positivity) hA
    calc ∫ x in Ioc (A * 2 ^ k) (A * 2 ^ (k + 1)),
          ‖‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))‖
        ≤ ∫ x in Ioc (A * 2 ^ k) (A * 2 ^ (k + 1)),
          (A * 2 ^ k) ^ (-γ) * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) := by
          refine setIntegral_mono_on ((hfi _).mono_set hsub).norm (hg.const_mul _)
            measurableSet_Ioc fun x hx => ?_
          have hx0 : 0 < x := (ha0 k).trans hx.1
          rw [Real.norm_of_nonneg (weight_nonneg χ _ hx0.le)]
          have := rpow_weight_le' (a := α) (b := α + γ / 2) (ha0 k) hx.1.le (by linarith)
          rw [show 2 * (α + γ / 2) - 2 * α = γ by ring] at this
          calc ‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))
              ≤ ‖M χ x‖ ^ 2 * ((A * 2 ^ k) ^ (-γ) * x ^ (1 - 2 * α)) :=
                mul_le_mul_of_nonneg_left this (sq_nonneg _)
            _ = (A * 2 ^ k) ^ (-γ) * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) := by ring
      _ = (A * 2 ^ k) ^ (-γ) * ∫ x in Ioc (A * 2 ^ k) (A * 2 ^ (k + 1)),
          ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) := integral_const_mul _ _
      _ ≤ (A * 2 ^ k) ^ (-γ) * truncNormSq χ α (A * 2 ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ha0 k).le _)
          exact setIntegral_mono_set (integrableOn_weight_Ioc χ hα _)
            ((ae_restrict_iff' measurableSet_Ioc).mpr
              (Eventually.of_forall fun x hx => weight_nonneg χ α hx.1.le))
            (Eventually.of_forall fun _ hx => hsub hx)
      _ ≤ (A * 2 ^ k) ^ (-γ) * (C * (A * 2 ^ (k + 1)) ^ η) :=
          mul_le_mul_of_nonneg_left (hbound _ hAk) (Real.rpow_nonneg (ha0 k).le _)
      _ = C * 2 ^ η * (A * 2 ^ k) ^ (η - γ) := by
          rw [hsucc, Real.mul_rpow (by norm_num) (ha0 k).le, show η - γ = -γ + η by ring,
            Real.rpow_add (ha0 k)]
          ring
      _ ≤ C * 2 ^ η * ((2:ℝ) ^ (η - γ)) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
          calc (A * 2 ^ k) ^ (η - γ) ≤ ((2:ℝ) ^ k) ^ (η - γ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2k (by linarith)
            _ = ((2:ℝ) ^ (η - γ)) ^ k := by
                rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
                  Real.rpow_mul_natCast (by norm_num)]
  have hIoi : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))) (Ioi A) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (C * 2 ^ η * (1 / (1 - (2:ℝ) ^ (η - γ)))) A (b := fun n : ℕ => A * 2 ^ n) (l := atTop)
      (fun n => (hfi _).mono_set (Ioc_subset_Ioc_left hA0.le)) ?_
      (Eventually.of_forall fun n => ?_)
    · exact Tendsto.const_mul_atTop hA0 (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    · have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x => ‖‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))‖) (μ := volume)
        (a := fun k : ℕ => A * 2 ^ k) (n := n) (fun k _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)).mpr
            (((hfi _).mono_set (Ioc_subset_Ioc_left (ha0 k).le)).norm))
      simp only [pow_zero, mul_one] at hsum
      rw [← hsum]
      calc ∑ k ∈ Finset.range n, ∫ x in (A * 2 ^ k)..(A * 2 ^ (k + 1)),
            ‖‖M χ x‖ ^ 2 * x ^ (1 - 2 * (α + γ / 2))‖
          ≤ ∑ k ∈ Finset.range n, C * 2 ^ η * ((2:ℝ) ^ (η - γ)) ^ k :=
            Finset.sum_le_sum fun k _ => hblock k
        _ = C * 2 ^ η * ∑ k ∈ Finset.range n, ((2:ℝ) ^ (η - γ)) ^ k := (Finset.mul_sum ..).symm
        _ ≤ C * 2 ^ η * (1 / (1 - (2:ℝ) ^ (η - γ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
            have h := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
              (fun i _ => pow_nonneg hr0 i)
            rwa [tsum_geometric_of_lt_one hr0 hr1, ← one_div] at h
  unfold NormFinite
  rw [← Ioc_union_Ioi_eq_Ioi hA0.le]
  exact (hfi A).union hIoi

/-- **Ω rate.** A zero `ρ` forbids `N_α(X) = O(X^η)` for every `η < 1 + Re ρ - 2α`. -/
theorem truncNormSq_not_isBigO (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α η : ℝ} (hα1 : α < 1) (hη : η < 1 + ρ.re - 2 * α) :
    ¬ (fun X => truncNormSq χ α X) =O[atTop] (fun X => X ^ η) := by
  intro hO
  obtain ⟨C, hC, hOC⟩ := hO.exists_pos
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hOC.bound
  have hA1 : (1:ℝ) ≤ max A₀ 1 := le_max_right _ _
  have hbound : ∀ X, max A₀ 1 ≤ X → truncNormSq χ α X ≤ C * X ^ η := fun X hX => by
    have h := hA₀ X ((le_max_left _ _).trans hX)
    have hX0 : 0 < X := lt_of_lt_of_le one_pos (hA1.trans hX)
    rwa [Real.norm_of_nonneg (truncNormSq_nonneg χ α X),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  -- Lower `α` to `α₁ ≤ Re ρ / 2 < (1 + Re ρ)/2`, which only shifts the exponent.
  obtain ⟨α₁, hα₁α, hα₁β⟩ : ∃ α₁, α₁ ≤ α ∧ α₁ ≤ ρ.re / 2 :=
    ⟨min α (ρ.re / 2), min_le_left _ _, min_le_right _ _⟩
  have hβ1 := hρ.2.1
  have hbound₁ : ∀ X, max A₀ 1 ≤ X →
      truncNormSq χ α₁ X ≤ C * X ^ (η + (2 * α - 2 * α₁)) := fun X hX => by
    have hX0 : 0 < X := lt_of_lt_of_le one_pos (hA1.trans hX)
    calc truncNormSq χ α₁ X ≤ X ^ (2 * α - 2 * α₁) * truncNormSq χ α X :=
          truncNormSq_le_rpow_mul χ hα₁α hα1 X
      _ ≤ X ^ (2 * α - 2 * α₁) * (C * X ^ η) :=
          mul_le_mul_of_nonneg_left (hbound X hX) (Real.rpow_nonneg hX0.le _)
      _ = C * X ^ (η + (2 * α - 2 * α₁)) := by
          rw [Real.rpow_add hX0]
          ring
  obtain ⟨γ, hγ0, hηγ, hγβ⟩ : ∃ γ, 0 < γ ∧ η + (2 * α - 2 * α₁) < γ ∧
      2 * α₁ + γ < 1 + ρ.re := by
    refine ⟨(max (η + (2 * α - 2 * α₁)) 0 + (1 + ρ.re - 2 * α₁)) / 2, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left (η + (2 * α - 2 * α₁)) 0, le_max_right (η + (2 * α - 2 * α₁)) 0,
        max_lt (show η + (2 * α - 2 * α₁) < 1 + ρ.re - 2 * α₁ by linarith)
          (show (0:ℝ) < 1 + ρ.re - 2 * α₁ by linarith [hρ.1])]
  have hfin := normFinite_of_truncNormSq_le χ hA1 (by linarith) hγ0 hηγ (by linarith) hC.le
    hbound₁
  exact not_normFinite_of_zero χ hχ hρ (by linarith) hfin

end RiemannLab
