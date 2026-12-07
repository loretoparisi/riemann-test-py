import RiemannLab.CutoffLaw

/-!
# The Laguerre tail against the x-tail: `TowerTailComparison`

Work in progress. The route: a one-sided Chebyshev bound for Majorana's Laguerre operator.
-/

open Complex Filter Topology MeasureTheory Set Finset

open scoped InnerProductSpace ENNReal

noncomputable section

namespace RiemannLab

/-! ### Derivatives of the Laguerre polynomials and the Laguerre equation -/

/-- `λ_n'`. -/
def lagD (a : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), lagC a n j * ((j : ℝ) * y ^ (j - 1))

/-- `λ_n''`. -/
def lagDD (a : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), lagC a n j * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * y ^ (j - 1 - 1)))

lemma hasDerivAt_lag (a : ℝ) (n : ℕ) (y : ℝ) : HasDerivAt (lag a n) (lagD a n y) y := by
  unfold lag lagD
  have h := HasDerivAt.sum (u := range (n + 1)) (A := fun j y => lagC a n j * y ^ j)
    (A' := fun j => lagC a n j * ((j : ℝ) * y ^ (j - 1))) (x := y)
    (fun j _ => (hasDerivAt_pow j y).const_mul (lagC a n j))
  convert h using 1
  ext z; simp

lemma hasDerivAt_lagD (a : ℝ) (n : ℕ) (y : ℝ) : HasDerivAt (lagD a n) (lagDD a n y) y := by
  unfold lagD lagDD
  have h := HasDerivAt.sum (u := range (n + 1)) (A := fun j y => lagC a n j * ((j : ℝ) * y ^ (j - 1)))
    (A' := fun j => lagC a n j * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * y ^ (j - 1 - 1)))) (x := y)
    (fun j _ => ((hasDerivAt_pow (j - 1) y).const_mul (j : ℝ)).const_mul (lagC a n j))
  convert h using 1
  ext z; simp

lemma lagC_succ_rel {a : ℝ} (ha : -1 < a) {n k : ℕ} (hk : k < n) :
    lagC a n (k + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a)) + lagC a n k * ((n : ℝ) - k) = 0 := by
  have hpos : 0 < a + k + 1 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
  have hG : Real.Gamma (a + ((k + 1 : ℕ) : ℝ) + 1) = (a + k + 1) * Real.Gamma (a + k + 1) := by
    rw [show a + ((k + 1 : ℕ) : ℝ) + 1 = (a + k + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne']
  have hG0 : Real.Gamma (a + k + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hch : ((n.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have := Nat.choose_succ_right_eq n k
    have h2 : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub hk.le] at h2
    linarith
  unfold lagC
  rw [hG, show ((k : ℝ) + 1 + a) = a + k + 1 by ring]
  field_simp
  linear_combination (-(-1 : ℝ) ^ k) * hch

/-- **The Laguerre equation** `y λ_n'' + (a + 1 − y) λ_n' + n λ_n = 0`. -/
theorem lag_ode {a : ℝ} (ha : -1 < a) (n : ℕ) (y : ℝ) :
    y * lagDD a n y + (a + 1 - y) * lagD a n y + n * lag a n y = 0 := by
  have h1 : y * lagDD a n y + (a + 1) * lagD a n y
      = ∑ j ∈ range (n + 1), lagC a n j * ((j : ℝ) * ((j : ℝ) + a)) * y ^ (j - 1) := by
    unfold lagDD lagD
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with _ | _ | j
    · simp
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring
  have h2 : -(y * lagD a n y) + n * lag a n y
      = ∑ j ∈ range (n + 1), lagC a n j * ((n : ℝ) - j) * y ^ j := by
    unfold lagD lag
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with _ | j
    · simp; ring
    · rw [show j + 1 - 1 = j by omega, pow_succ]
      push_cast
      ring
  have h3 : ∑ j ∈ range (n + 1), lagC a n j * ((j : ℝ) * ((j : ℝ) + a)) * y ^ (j - 1)
      = ∑ k ∈ range n, lagC a n (k + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a)) * y ^ k := by
    rw [Finset.sum_range_succ']
    simp
  have h4 : ∑ j ∈ range (n + 1), lagC a n j * ((n : ℝ) - j) * y ^ j
      = ∑ k ∈ range n, lagC a n k * ((n : ℝ) - k) * y ^ k := by
    rw [Finset.sum_range_succ]
    simp
  have h5 : ∑ k ∈ range n, lagC a n (k + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + a)) * y ^ k
      + ∑ k ∈ range n, lagC a n k * ((n : ℝ) - k) * y ^ k = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := lagC_succ_rel ha (Finset.mem_range.mp hk)
    linear_combination y ^ k * this
  linear_combination h1 + h2 + h3 + h4 + h5

/-! ### The level functions without the power factor -/

/-- `q_m(x) = K_m e^{-x} λ_m(2x)`, so that `ψ_m(x) x^{1-2α} = q_m(x)` and `x^{(1-2α)/2} ψ_m = x^{a/2} q_m`. -/
def levelQ (α : ℝ) (m : ℕ) (x : ℝ) : ℝ := levelNorm α m * Real.exp (-x) * lag (2 * α - 1) m (2 * x)

def levelQ1 (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  levelNorm α m * Real.exp (-x) * (2 * lagD (2 * α - 1) m (2 * x) - lag (2 * α - 1) m (2 * x))

def levelQ2 (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  levelNorm α m * Real.exp (-x) * (lag (2 * α - 1) m (2 * x) - 4 * lagD (2 * α - 1) m (2 * x)
    + 4 * lagDD (2 * α - 1) m (2 * x))

lemma hasDerivAt_levelQ (α : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (levelQ α m) (levelQ1 α m x) x := by
  have hl := (hasDerivAt_lag (2 * α - 1) m (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h := (he.const_mul (levelNorm α m)).mul hl
  unfold levelQ levelQ1
  convert h using 1
  · ext z; simp [Function.comp_def]
  · simp; ring

lemma hasDerivAt_levelQ1 (α : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (levelQ1 α m) (levelQ2 α m x) x := by
  have hl := (hasDerivAt_lag (2 * α - 1) m (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hd := (hasDerivAt_lagD (2 * α - 1) m (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h := (he.const_mul (levelNorm α m)).mul ((hd.const_mul 2).sub hl)
  unfold levelQ1 levelQ2
  convert h using 1
  · ext z; simp [Function.comp_def]
  · simp [Function.comp_def]; ring

/-- **The Laguerre equation for `q_m`:** `−x q'' − (a + 1) q' + x q = (2m + a + 1) q`, `a = 2α − 1`. -/
theorem levelQ_ode {α : ℝ} (hα : 0 < α) (m : ℕ) (x : ℝ) :
    -(x * levelQ2 α m x) - 2 * α * levelQ1 α m x + x * levelQ α m x
      = (2 * m + 2 * α) * levelQ α m x := by
  have h := lag_ode (a := 2 * α - 1) (by linarith) m (2 * x)
  unfold levelQ levelQ1 levelQ2
  linear_combination (-2 * levelNorm α m * Real.exp (-x)) * h

lemma continuous_levelQ (α : ℝ) (m : ℕ) : Continuous (levelQ α m) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_levelQ α m x).continuousAt

lemma continuous_levelQ1 (α : ℝ) (m : ℕ) : Continuous (levelQ1 α m) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_levelQ1 α m x).continuousAt

lemma continuous_levelQ2 (α : ℝ) (m : ℕ) : Continuous (levelQ2 α m) := by
  unfold levelQ2 lag lagD lagDD
  fun_prop

/-! ### Green's identity on `[0, L]` -/

/-- The conjugated operator `T h = −x h'' − (2 − 2α) h' + x h`. It is `x^{a/2}` times Majorana's
Laguerre operator `−(x G')' + (x + a²/(4x)) G` applied to `G = x^{-a/2} h`. -/
def opT (α : ℝ) (h h1 h2 : ℝ → ℂ) (x : ℝ) : ℂ := -(x * h2 x) - (2 - 2 * α) * h1 x + x * h x

/-- **Green's identity.** If `h(0) = 0` and `h(L) = h'(L) = 0`, then
`∫₀^L (T h) q_m = (2m + 2α) ∫₀^L h q_m`. -/
theorem integral_opT_mul_levelQ {α : ℝ} (hα : 0 < α) (m : ℕ) {h h1 h2 : ℝ → ℂ}
    (hd : ∀ x, HasDerivAt h (h1 x) x) (hd1 : ∀ x, HasDerivAt h1 (h2 x) x) (hc2 : Continuous h2)
    {L : ℝ} (h0 : h 0 = 0) (hL : h L = 0) (hL1 : h1 L = 0) :
    ∫ x in (0:ℝ)..L, opT α h h1 h2 x * (levelQ α m x : ℂ)
      = (2 * m + 2 * α) * ∫ x in (0:ℝ)..L, h x * (levelQ α m x : ℂ) := by
  set q : ℝ → ℂ := fun x => (levelQ α m x : ℂ) with hq
  set q1 : ℝ → ℂ := fun x => (levelQ1 α m x : ℂ) with hq1
  set q2 : ℝ → ℂ := fun x => (levelQ2 α m x : ℂ) with hq2
  have hdq : ∀ x, HasDerivAt q (q1 x) x := fun x => (hasDerivAt_levelQ α m x).ofReal_comp
  have hdq1 : ∀ x, HasDerivAt q1 (q2 x) x := fun x => (hasDerivAt_levelQ1 α m x).ofReal_comp
  have hch : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hch1 : Continuous h1 := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have hcq : Continuous q := Complex.continuous_ofReal.comp (continuous_levelQ α m)
  have hcq1 : Continuous q1 := Complex.continuous_ofReal.comp (continuous_levelQ1 α m)
  have hcq2 : Continuous q2 := Complex.continuous_ofReal.comp (continuous_levelQ2 α m)
  set F : ℝ → ℂ := fun x => -((x : ℂ) * h1 x * q x) + h x * (q x + (x : ℂ) * q1 x)
      - (2 - 2 * (α : ℂ)) * h x * q x with hF
  set F' : ℝ → ℂ := fun x => opT α h h1 h2 x * q x
      - h x * (-((x : ℂ) * q2 x) - 2 * (α : ℂ) * q1 x + (x : ℂ) * q x) with hF'
  have hX : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := fun x => (hasDerivAt_id x).ofReal_comp
  have hFd : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h1' := (((hX x).mul (hd1 x)).mul (hdq x)).neg
    have h2' := (hd x).mul ((hdq x).add ((hX x).mul (hdq1 x)))
    have h3' := ((hd x).const_mul (2 - 2 * (α : ℂ))).mul (hdq x)
    have := (h1'.add h2').sub h3'
    convert this using 1
    rw [hF']; simp only [opT, Pi.add_apply, Pi.mul_apply]; ring
  have hF'c : Continuous F' := by
    simp only [hF', opT]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => hFd x) (hF'c.intervalIntegrable _ _)
  have hFL : F L = 0 := by simp [hF, hL, hL1]
  have hF0 : F 0 = 0 := by simp [hF, h0]
  rw [hFL, hF0, sub_zero] at hftc
  have hode : ∀ x : ℝ, (-((x : ℂ) * q2 x) - 2 * (α : ℂ) * q1 x + (x : ℂ) * q x)
      = (2 * m + 2 * α) * q x := by
    intro x
    have := levelQ_ode hα m x
    simp only [hq, hq1, hq2]
    exact_mod_cast this
  have hi1 : IntervalIntegrable (fun x => opT α h h1 h2 x * q x) volume 0 L := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [opT]; fun_prop
  have hi2 : IntervalIntegrable (fun x => h x * ((2 * m + 2 * α) * q x)) volume 0 L :=
    (hch.mul (continuous_const.mul hcq)).intervalIntegrable _ _
  simp only [hF', hode] at hftc
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  rw [← intervalIntegral.integral_const_mul]
  have : ∫ x in (0:ℝ)..L, h x * ((2 * m + 2 * α) * q x)
      = ∫ x in (0:ℝ)..L, (2 * m + 2 * α) * (h x * q x) := by
    congr 1; ext x; ring
  rw [this] at hftc
  exact sub_eq_zero.mp hftc

/-! ### The Chebyshev bound for the high levels -/

/-- A function `h` on `[0, L]`, `C²`, with `h(0) = 0` and vanishing (with its derivatives) beyond `L`. -/
structure TestFun (h h1 h2 : ℝ → ℂ) (L : ℝ) : Prop where
  d : ∀ x, HasDerivAt h (h1 x) x
  d1 : ∀ x, HasDerivAt h1 (h2 x) x
  c2 : Continuous h2
  zero : h 0 = 0
  out : ∀ x, L ≤ x → h x = 0 ∧ h1 x = 0 ∧ h2 x = 0

lemma TestFun.cont {h h1 h2 : ℝ → ℂ} {L : ℝ} (ht : TestFun h h1 h2 L) : Continuous h :=
  continuous_iff_continuousAt.mpr fun x => (ht.d x).continuousAt

lemma TestFun.cont1 {h h1 h2 : ℝ → ℂ} {L : ℝ} (ht : TestFun h h1 h2 L) : Continuous h1 :=
  continuous_iff_continuousAt.mpr fun x => (ht.d1 x).continuousAt

/-- `x^{(1-2α)/2} u(x)` is in `L²(0, ∞)` when `u` is continuous and vanishes beyond `L`, for `α < 1`. -/
lemma memLp_weight_mul {α : ℝ} (hα1 : α < 1) {u : ℝ → ℂ} (hu : Continuous u) {L : ℝ}
    (hout : ∀ x, L ≤ x → u x = 0) :
    MemLp (fun x => ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x) 2 νpos := by
  have hm : AEStronglyMeasurable (fun x => ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x) νpos := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ hu.continuousOn
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  rw [memLp_two_iff_integrable_sq_norm hm]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := max L 0)).exists_bound_of_continuousOn
    (hu.norm.pow 2).continuousOn
  have hint : IntegrableOn (fun x : ℝ => K * x ^ (1 - 2 * α)) (Ioc 0 (max L 0)) := by
    exact (intervalIntegral.intervalIntegrable_rpow' (r := 1 - 2 * α) (a := 0) (b := max L 0)
      (by linarith)).1.const_mul K
  have hsupp : ∀ x ∈ Ioi (0:ℝ), x ∉ Ioc 0 (max L 0) →
      ‖((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x‖ ^ 2 = 0 := by
    intro x hx hn
    have : max L 0 < x := by
      by_contra h; exact hn ⟨hx, not_lt.mp h⟩
    rw [hout x (le_trans (le_max_left L 0) this.le), mul_zero, norm_zero]; norm_num
  have hI : IntegrableOn (fun x => ‖((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x‖ ^ 2) (Ioc 0 (max L 0)) := by
    refine hint.mono' ((hm.norm.pow 2).mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
    have hx0 : (0:ℝ) < x := hx.1
    rw [norm_pow, norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
    have hk : ‖u x‖ ^ 2 ≤ K := by
      have := hK x ⟨hx0.le, hx.2⟩
      simp only [Pi.pow_apply] at this
      rwa [Real.norm_of_nonneg (by positivity)] at this
    rw [show (1 - 2 * α) / 2 * ((2 : ℕ) : ℝ) = 1 - 2 * α by push_cast; ring, mul_comm]
    exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hx0.le _)
  have : IntegrableOn (fun x => ‖((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x‖ ^ 2) (Ioi 0) := by
    have hsplit : Ioi (0:ℝ) = Ioc 0 (max L 0) ∪ Ioi (max L 0) :=
      (Ioc_union_Ioi_eq_Ioi (le_max_right L 0)).symm
    rw [hsplit]
    refine hI.union ?_
    refine (integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : max L 0 < x := hx
    rw [hout x (le_trans (le_max_left L 0) hx'.le), mul_zero, norm_zero]; norm_num
  exact this

/-- The pairing of a level vector with `x^{(1-2α)/2} u` is `∫ q_m u`. -/
lemma levelVecFun_mul_weight (α : ℝ) (m : ℕ) (u : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    levelVecFun α m x * (((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x) = (levelQ α m x : ℂ) * u x := by
  rw [levelVecFun, levelFun, levelQ]
  have h : x ^ (2 * α - 1) * x ^ ((1 - 2 * α) / 2) * x ^ ((1 - 2 * α) / 2) = 1 := by
    rw [mul_assoc, rpow_half_sq hx, ← Real.rpow_add hx]; simp
  have : ((levelNorm α m * x ^ (2 * α - 1) * Real.exp (-x) * lag (2 * α - 1) m (2 * x) *
      x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ)
      = ((levelNorm α m * Real.exp (-x) * lag (2 * α - 1) m (2 * x) *
        (x ^ (2 * α - 1) * x ^ ((1 - 2 * α) / 2) * x ^ ((1 - 2 * α) / 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [← mul_assoc, this, h, mul_one]

lemma inner_levelVec_weight {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (m : ℕ) {u : ℝ → ℂ}
    (hu : Continuous u) {L : ℝ} (hL : 0 ≤ L) (hout : ∀ x, L ≤ x → u x = 0) :
    ⟪levelVec hα m, (memLp_weight_mul hα1 hu hout).toLp _⟫_ℂ
      = ∫ x in (0:ℝ)..L, (levelQ α m x : ℂ) * u x := by
  rw [inner_levelVec]
  rw [integral_congr_ae (g := fun x => levelVecFun α m x * (((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * u x))
    (by filter_upwards [(memLp_weight_mul hα1 hu hout).coeFn_toLp] with x hx; rw [hx])]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => levelVecFun_mul_weight α m u hx)]
  rw [intervalIntegral.integral_of_le hL, ← Ioc_union_Ioi_eq_Ioi hL,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ)) (fun x hx => by
      simp [hout x (le_of_lt hx)]), integral_zero, add_zero]
  · exact ((Complex.continuous_ofReal.comp (continuous_levelQ α m)).mul hu).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact (integrableOn_zero).congr_fun (fun x hx => by simp [hout x (le_of_lt hx)]) measurableSet_Ioi

lemma continuous_opT (α : ℝ) {h h1 h2 : ℝ → ℂ} {L : ℝ} (ht : TestFun h h1 h2 L) :
    Continuous (opT α h h1 h2) := by
  have := ht.cont; have := ht.cont1; have := ht.c2
  unfold opT; fun_prop

lemma opT_out (α : ℝ) {h h1 h2 : ℝ → ℂ} {L : ℝ} (ht : TestFun h h1 h2 L) :
    ∀ x, L ≤ x → opT α h h1 h2 x = 0 := by
  intro x hx
  obtain ⟨e0, e1, e2⟩ := ht.out x hx
  simp [opT, e0, e1, e2]

/-- **Chebyshev bound for the high levels.** For a test function `h` vanishing at `0` and beyond
`L`, the level coefficients `c_m(h) = ∫₀^L q_m h` satisfy
`Σ_{m ≥ n} |c_m(h)|² ≤ ‖x^{(1-2α)/2} T h‖² / (2n + 2α)²`, where `T` is the conjugated Laguerre
operator: Green's identity gives `⟨v_m, T h⟩ = (2m + 2α) c_m(h)`, then Bessel. -/
theorem tail_levelCoeff_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {h h1 h2 : ℝ → ℂ} {L : ℝ}
    (hL : 0 ≤ L) (ht : TestFun h h1 h2 L) (n : ℕ) :
    Summable (fun k => ‖∫ x in (0:ℝ)..L, (levelQ α (k + n) x : ℂ) * h x‖ ^ 2) ∧
    ∑' k, ‖∫ x in (0:ℝ)..L, (levelQ α (k + n) x : ℂ) * h x‖ ^ 2 ≤
      (∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) * ‖opT α h h1 h2 x‖ ^ 2) / (2 * n + 2 * α) ^ 2 := by
  set c : ℕ → ℂ := fun m => ∫ x in (0:ℝ)..L, (levelQ α m x : ℂ) * h x with hc
  have hmem := memLp_weight_mul hα1 (continuous_opT α ht) (opT_out α ht)
  set W := hmem.toLp _ with hW
  have hWc : ∀ m, (levelBasis hα).repr W m = (2 * m + 2 * α) * c m := by
    intro m
    obtain ⟨e0, e1, -⟩ := ht.out L le_rfl
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe, hW,
      inner_levelVec_weight hα hα1 m (continuous_opT α ht) hL (opT_out α ht),
      intervalIntegral.integral_congr (g := fun x => opT α h h1 h2 x * (levelQ α m x : ℂ))
        (fun x _ => mul_comm _ _),
      integral_opT_mul_levelQ hα m ht.d ht.d1 ht.c2 ht.zero e0 e1, hc]
    exact congrArg _ (intervalIntegral.integral_congr fun x _ => mul_comm _ _)
  have hP := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((levelBasis hα).repr W)
  rw [LinearIsometryEquiv.norm_map] at hP
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hWc] at hP
  have hWn : ‖W‖ ^ 2 = ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) * ‖opT α h h1 h2 x‖ ^ 2 := by
    rw [L2_norm_sq_eq']
    have e1 : ∫ x, ‖W x‖ ^ 2 ∂νpos
        = ∫ x, ‖((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * opT α h h1 h2 x‖ ^ 2 ∂νpos :=
      integral_congr_ae (by filter_upwards [hmem.coeFn_toLp] with x hx; rw [hx])
    rw [e1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), mul_pow,
      sq (x ^ ((1 - 2 * α) / 2)), rpow_half_sq hx0]
  rw [hWn] at hP
  set g : ℕ → ℝ := fun m => ‖(2 * (m : ℂ) + 2 * α) * c m‖ ^ 2 with hg
  have hgs : Summable g := hP.summable
  have hμ : (0:ℝ) < 2 * n + 2 * α := by positivity
  have hpt : ∀ k, ‖c (k + n)‖ ^ 2 ≤ g (k + n) / (2 * n + 2 * α) ^ 2 := by
    intro k
    rw [le_div_iff₀ (by positivity), hg]
    simp only
    rw [norm_mul, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ‖2 * ((k + n : ℕ) : ℂ) + 2 * (α : ℂ)‖ = 2 * ((k + n : ℕ) : ℝ) + 2 * α := by
      rw [show 2 * ((k + n : ℕ) : ℂ) + 2 * (α : ℂ) = ((2 * ((k + n : ℕ) : ℝ) + 2 * α : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this]
    have : (2 * n + 2 * α) ≤ 2 * ((k + n : ℕ) : ℝ) + 2 * α := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    exact pow_le_pow_left₀ hμ.le this 2
  have hgs' : Summable fun k => g (k + n) / (2 * n + 2 * α) ^ 2 :=
    ((summable_nat_add_iff n).mpr hgs).div_const _
  have hcs : Summable fun k => ‖c (k + n)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hgs'
  refine ⟨hcs, ?_⟩
  calc ∑' k, ‖c (k + n)‖ ^ 2 ≤ ∑' k, g (k + n) / (2 * n + 2 * α) ^ 2 :=
        Summable.tsum_le_tsum hpt hcs hgs'
    _ = (∑' k, g (k + n)) / (2 * n + 2 * α) ^ 2 := tsum_div_const
    _ ≤ (∑' m, g m) / (2 * n + 2 * α) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← hgs.sum_add_tsum_nat_add n]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg ‖(2 * (i : ℂ) + 2 * α) * c i‖)
    _ = _ := by rw [hP.tsum_eq]

end RiemannLab
