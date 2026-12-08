import RiemannLab.CutoffLaw

/-!
# The Laguerre tail against the x-tail: `TowerTailComparison`

`CutoffLaw.lean` proved the x-side cutoff law and reduced the tower cutoff law to the named
hypothesis `TowerTailComparison χ`. Here we prove it (`towerTailComparison_of_GRH`), so the tower
cutoff law holds outright (`tower_cutoff_law`). No Plancherel–Rotach asymptotics are used.

The route is a one-sided Chebyshev bound for Majorana's Laguerre operator:

* the level functions `q_m(x) = N_m e^{-x} L_m^{(2α-1)}(2x)` satisfy
  `-x q'' - 2α q' + x q = (2m + 2α) q` (`levelQ_ode`, from the Laguerre equation `lag_ode`);
* Green's identity on `[0, L]` for `h` with `h(0) = 0` and `h = h' = 0` at `L` gives
  `∫ (T h) q_m = (2m + 2α) ∫ h q_m`, `T h = -x h'' - (2 - 2α) h' + x h` (`integral_opT_mul_levelQ`);
  the boundary term at `0` is `x h' q` and `h q`, which vanish since `h(0) = 0`;
* Bessel for `x^{(1-2α)/2} T h` then gives `Σ_{m ≥ n} |c_m(h)|² ≤ ‖T h‖² / (2n + 2α)²`
  (`tail_levelCoeff_le`).

We apply it to `h = f_χ ψ_n`, with a smooth cutoff `ψ_n = 1` on `[0, 2n]` and `0` past `4n`.
`f_χ` is `C²` on `ℝ` with `f_χ(0) = 0` and `|f'| ≲ x^{-7/8}`, `|f''| ≲ x^{-3/2}`, with no hypothesis
on the zeros (`fM_deriv_decay`, termwise from the series of `M̃_χ`). The zero expansion gives
`∫₁^L x^{3-2α} |f|² ≲ L^{7/2-2α}` with no `1/(α - 3/4)` (`integral_x2_fM_le`), so
`‖T h‖² ≲ 1 + n^{2-2h}` (`integral_opT_hcut_le`), and the leak below the cutoff is
`O(n^{-2h})`: invisible after multiplying by `h (2n)^{2h}`, `h = α - 3/4 → 0`. The rest
`f (1 - ψ_n)` lives on `x > 2n` and contributes at most the x-tail by Bessel (`towerGap_sub_le`).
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

/-! ### Derivatives of `M̃_χ` -/

variable {N : ℕ}

/-- The `k`-th derivative of the `n`-th term of `M̃_χ`, `μχ(n)/n · (-b_n)^k e^{-b_n x}`. -/
def mtTerm (χ : DirichletCharacter ℂ N) (k n : ℕ) (x : ℝ) : ℂ :=
  coef χ n * (((-1) ^ k * b n ^ k * Real.exp (-(b n * x)) : ℝ) : ℂ)

/-- `M̃_χ^{(k)}`, as a series. -/
def Mtk (χ : DirichletCharacter ℂ N) (k : ℕ) (x : ℝ) : ℂ := ∑' n, mtTerm χ k n x

lemma hasDerivAt_mtTerm (χ : DirichletCharacter ℂ N) (k n : ℕ) (x : ℝ) :
    HasDerivAt (mtTerm χ k n) (mtTerm χ (k + 1) n x) x := by
  have h : HasDerivAt (fun y : ℝ => (-1) ^ k * b n ^ k * Real.exp (-(b n * y)))
      ((-1) ^ (k + 1) * b n ^ (k + 1) * Real.exp (-(b n * x))) x := by
    have hl : HasDerivAt (fun y : ℝ => -(b n * y)) (-(b n)) x := by
      convert (hasDerivAt_id x).const_mul (-(b n)) using 1 <;> first | (funext y; simp [id]) | simp
    have := hl.exp.const_mul ((-1) ^ k * b n ^ k)
    convert this using 1
    ring
  exact (h.ofReal_comp).const_mul (coef χ n)

lemma hasDerivAt_Mt_term (χ : DirichletCharacter ℂ N) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => coef χ n * g (b n * y)) (mtTerm χ 1 n x) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-(b n * y)) - 1)
      ((-1) ^ 1 * b n ^ 1 * Real.exp (-(b n * x))) x := by
    have hl : HasDerivAt (fun y : ℝ => -(b n * y)) (-(b n)) x := by
      convert (hasDerivAt_id x).const_mul (-(b n)) using 1 <;> first | (funext y; simp [id]) | simp
    have := hl.exp.sub_const 1
    convert this using 1
    ring
  exact (h.ofReal_comp).const_mul (coef χ n)

lemma b_nonneg (n : ℕ) : 0 ≤ b n := by unfold b; positivity

lemma b_le_one (n : ℕ) : b n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [b]
  · unfold b
    have : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    exact inv_le_one_of_one_le₀ this

lemma summable_inv_mul_b : Summable fun n : ℕ => (n : ℝ)⁻¹ * b n := by
  have : (fun n : ℕ => (n : ℝ)⁻¹ * b n) = fun n : ℕ => ((n : ℝ) ^ 3)⁻¹ := by
    funext n; rw [b, ← mul_inv]; ring_nf
  rw [this]; exact Real.summable_nat_pow_inv.mpr (by norm_num)

lemma norm_mtTerm_le_exp (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {R y : ℝ}
    (hR : 0 ≤ R) (hy : -R < y) : ‖mtTerm χ k n y‖ ≤ Real.exp R * ((n : ℝ)⁻¹ * b n) := by
  rw [mtTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg (b_nonneg n) _), Real.abs_exp]
  have hb0 := b_nonneg n
  have hbk : b n ^ k ≤ b n := by
    calc b n ^ k ≤ b n ^ 1 := pow_le_pow_of_le_one hb0 (b_le_one n) hk
      _ = b n := pow_one _
  have he : Real.exp (-(b n * y)) ≤ Real.exp R := by
    apply Real.exp_le_exp.mpr
    have : -(b n * y) ≤ b n * R := by nlinarith
    nlinarith [b_le_one n]
  calc ‖coef χ n‖ * (b n ^ k * Real.exp (-(b n * y))) ≤ (n : ℝ)⁻¹ * (b n * Real.exp R) :=
        mul_le_mul (norm_coef_le χ n) (mul_le_mul hbk he (Real.exp_pos _).le hb0) (by positivity)
          (by positivity)
    _ = _ := by ring

lemma summable_mtTerm (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Summable fun n => mtTerm χ k n y := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => Real.exp (|y| + 1) * ((n : ℝ)⁻¹ * b n))
    (summable_inv_mul_b.mul_left _) fun n => norm_mtTerm_le_exp χ hk n (by positivity) ?_
  linarith [neg_abs_le y]

lemma hasDerivAt_Mtk (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (Mtk χ k) (Mtk χ (k + 1) x) x := by
  set R := |x| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hx : x ∈ Ioi (-R) := by show -R < x; linarith [neg_abs_le x]
  exact hasDerivAt_tsum_of_isPreconnected (summable_inv_mul_b.mul_left (Real.exp R)) isOpen_Ioi
    isPreconnected_Ioi (fun n y _ => hasDerivAt_mtTerm χ k n y)
    (fun n y hy => norm_mtTerm_le_exp χ (by omega) n hR0 hy) hx (summable_mtTerm χ hk x) hx

lemma hasDerivAt_Mt (χ : DirichletCharacter ℂ N) (x : ℝ) : HasDerivAt (Mt χ) (Mtk χ 1 x) x := by
  set R := |x| + 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hx : x ∈ Ioi (-R) := by show -R < x; linarith [neg_abs_le x]
  have h1 : (1:ℝ) ∈ Ioi (-R) := by show -R < 1; linarith [abs_nonneg x]
  exact hasDerivAt_tsum_of_isPreconnected (summable_inv_mul_b.mul_left (Real.exp R)) isOpen_Ioi
    isPreconnected_Ioi (fun n y _ => hasDerivAt_Mt_term χ n y)
    (fun n y hy => norm_mtTerm_le_exp χ le_rfl n hR0 hy) h1
    (summable_term χ one_pos one_pos le_rfl).of_norm hx

lemma continuous_Mtk (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) : Continuous (Mtk χ k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Mtk χ hk x).continuousAt

lemma continuous_Mt (χ : DirichletCharacter ℂ N) : Continuous (Mt χ) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Mt χ x).continuousAt

/-- `e^{-t} ≤ (2p)^p t^{-p}` for `t > 0`, `p > 0`. -/
lemma exp_neg_le_rpow' {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Real.exp (-t) ≤ (2 * p) ^ p * t ^ (-p) := by
  have h := rpow_mul_exp_neg_le hp ht.le
  have h2 : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ htp, mul_comm]
  calc t ^ p * Real.exp (-t) ≤ (2 * p) ^ p * Real.exp (-(t / 2)) := h
    _ ≤ (2 * p) ^ p * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_one _

lemma inv_mul_b_rpow_le (n : ℕ) {q : ℝ} (_hq : 0 < q) :
    (n : ℝ)⁻¹ * b n ^ q ≤ (n : ℝ) ^ (-1 - 2 * q) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul]; exact Real.rpow_nonneg le_rfl _
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbn : b n ^ q = (n : ℝ) ^ (-2 * q) := by
    rw [b, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      ← Real.rpow_neg hn0.le]
    congr 1; norm_num
  rw [hbn, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
  exact le_of_eq (by ring_nf)

/-- **Decay of the derivatives.** `|M̃_χ^{(k)}(x)| ≤ (2p)^p Z(k-p) x^{-p}` for `0 < p < k`. -/
lemma norm_Mtk_le (χ : DirichletCharacter ℂ N) {k : ℕ} (_hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hpk : p < k) {x : ℝ} (hx : 0 < x) :
    ‖Mtk χ k x‖ ≤ (2 * p) ^ p * Z (k - p) * x ^ (-p) := by
  have hq : 0 < (k : ℝ) - p := by linarith
  have hpt : ∀ n, ‖mtTerm χ k n x‖ ≤ (2 * p) ^ p * x ^ (-p) * (n : ℝ) ^ (-1 - 2 * ((k : ℝ) - p)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [mtTerm, coef, Nat.cast_zero, div_zero, zero_mul, norm_zero]
      positivity
    have hb := b_pos hn
    rw [mtTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hb.le _), Real.abs_exp]
    have he := exp_neg_le_rpow' hp (mul_pos hb hx)
    rw [Real.mul_rpow hb.le hx.le] at he
    have hbk : b n ^ k * b n ^ (-p) = b n ^ ((k : ℝ) - p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hb, sub_eq_add_neg]
    calc ‖coef χ n‖ * (b n ^ k * Real.exp (-(b n * x)))
        ≤ (n : ℝ)⁻¹ * (b n ^ k * ((2 * p) ^ p * (b n ^ (-p) * x ^ (-p)))) :=
          mul_le_mul (norm_coef_le χ n) (mul_le_mul_of_nonneg_left he (by positivity))
            (by positivity) (by positivity)
      _ = (2 * p) ^ p * x ^ (-p) * ((n : ℝ)⁻¹ * (b n ^ k * b n ^ (-p))) := by ring
      _ ≤ _ := by
          rw [hbk]
          exact mul_le_mul_of_nonneg_left (inv_mul_b_rpow_le n hq) (by positivity)
  have hs : Summable fun n : ℕ => (2 * p) ^ p * x ^ (-p) * (n : ℝ) ^ (-1 - 2 * ((k : ℝ) - p)) :=
    (summable_Z hq).mul_left _
  calc ‖Mtk χ k x‖ ≤ ∑' n, ‖mtTerm χ k n x‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs)
    _ ≤ ∑' n : ℕ, (2 * p) ^ p * x ^ (-p) * (n : ℝ) ^ (-1 - 2 * ((k : ℝ) - p)) :=
        Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs) hs
    _ = _ := by rw [tsum_mul_left, Z]; ring

/-! ### Derivatives of `f_χ = M̃_χ - C_χ g` -/

variable [NeZero N]

/-- `f_χ'`. -/
def fM1 (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ := Mtk χ 1 x + Cχ χ * (Real.exp (-x) : ℂ)

/-- `f_χ''`. -/
def fM2 (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ := Mtk χ 2 x - Cχ χ * (Real.exp (-x) : ℂ)

lemma hasDerivAt_expC (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.exp (-y) : ℂ)) (-(Real.exp (-x) : ℂ)) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  simpa using h.ofReal_comp

lemma hasDerivAt_fM (χ : DirichletCharacter ℂ N) (x : ℝ) : HasDerivAt (fM χ) (fM1 χ x) x := by
  have hg : HasDerivAt g (-(Real.exp (-x) : ℂ)) x := by
    have : g = fun y : ℝ => (Real.exp (-y) : ℂ) - 1 := by funext y; simp [g]
    rw [this]; exact (hasDerivAt_expC x).sub_const 1
  have := (hasDerivAt_Mt χ x).sub (hg.const_mul (Cχ χ))
  convert this using 1
  all_goals first | (funext y; simp [fM, Pi.sub_apply]) | (unfold fM1; ring)

lemma hasDerivAt_fM1 (χ : DirichletCharacter ℂ N) (x : ℝ) : HasDerivAt (fM1 χ) (fM2 χ x) x := by
  have := (hasDerivAt_Mtk χ le_rfl x).add ((hasDerivAt_expC x).const_mul (Cχ χ))
  convert this using 1
  all_goals first | (unfold fM2; ring) | (funext y; simp [fM1, Pi.add_apply])

lemma continuous_fM (χ : DirichletCharacter ℂ N) : Continuous (fM χ) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fM χ x).continuousAt

lemma continuous_fM1 (χ : DirichletCharacter ℂ N) : Continuous (fM1 χ) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fM1 χ x).continuousAt

lemma continuous_fM2 (χ : DirichletCharacter ℂ N) : Continuous (fM2 χ) := by
  unfold fM2
  have := continuous_Mtk χ (k := 2) (by norm_num)
  fun_prop

lemma fM_zero (χ : DirichletCharacter ℂ N) : fM χ 0 = 0 := by
  simp [fM, Mt, g]

/-- Decay of `f_χ'` and `f_χ''`, no hypothesis on the zeros. -/
lemma fM_deriv_decay (χ : DirichletCharacter ℂ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x →
      ‖fM1 χ x‖ ≤ A * x ^ (-(7 / 8 : ℝ)) ∧ ‖fM2 χ x‖ ≤ A * x ^ (-(3 / 2 : ℝ)) := by
  set A1 := (2 * (7 / 8 : ℝ)) ^ (7 / 8 : ℝ) * Z ((1 : ℕ) - 7 / 8 : ℝ)
  set A2 := (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ) * Z ((2 : ℕ) - 3 / 2 : ℝ)
  set E1 := (2 * (7 / 8 : ℝ)) ^ (7 / 8 : ℝ)
  set E2 := (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ)
  have hA1 : 0 ≤ A1 := mul_nonneg (by positivity) (Z_nonneg _)
  have hA2 : 0 ≤ A2 := mul_nonneg (by positivity) (Z_nonneg _)
  refine ⟨A1 + A2 + ‖Cχ χ‖ * (E1 + E2), by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 := norm_Mtk_le χ (k := 1) le_rfl (p := 7 / 8) (by norm_num) (by norm_num) hx
    have he := exp_neg_le_rpow' (p := 7 / 8) (by norm_num) hx
    have hw : 0 ≤ x ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hx.le _
    calc ‖fM1 χ x‖ ≤ ‖Mtk χ 1 x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ A1 * x ^ (-(7 / 8 : ℝ)) + ‖Cχ χ‖ * (E1 * x ^ (-(7 / 8 : ℝ))) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg hA2 hw, mul_nonneg (mul_nonneg (norm_nonneg (Cχ χ))
            (show (0:ℝ) ≤ E2 by positivity)) hw]
  · have h1 := norm_Mtk_le χ (k := 2) (by norm_num) (p := 3 / 2) (by norm_num) (by norm_num) hx
    have he := exp_neg_le_rpow' (p := 3 / 2) (by norm_num) hx
    have hw : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
    calc ‖fM2 χ x‖ ≤ ‖Mtk χ 2 x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ A2 * x ^ (-(3 / 2 : ℝ)) + ‖Cχ χ‖ * (E2 * x ^ (-(3 / 2 : ℝ))) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      _ ≤ _ := by nlinarith [mul_nonneg hA1 hw, mul_nonneg (mul_nonneg (norm_nonneg (Cχ χ))
            (show (0:ℝ) ≤ E1 by positivity)) hw]

/-! ### The smooth cutoff at scale `ν` -/

/-- `S'` and `S''` for `S = smoothTransition`. -/
def st1 : ℝ → ℝ := deriv Real.smoothTransition
def st2 : ℝ → ℝ := deriv st1

lemma contDiff_st : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff

lemma contDiff_st1 : ContDiff ℝ 2 st1 := contDiff_st.deriv'

lemma hasDerivAt_st (t : ℝ) : HasDerivAt Real.smoothTransition (st1 t) t :=
  ((contDiff_st.differentiable (by norm_num)) t).hasDerivAt

lemma hasDerivAt_st1 (t : ℝ) : HasDerivAt st1 (st2 t) t :=
  ((contDiff_st1.differentiable (by norm_num)) t).hasDerivAt

lemma continuous_st2 : Continuous st2 := contDiff_st1.continuous_deriv (by norm_num)

lemma st1_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) : st1 t = 0 := by
  rcases ht with ht | ht
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [st1, this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [st1, this.deriv_eq, deriv_const]

lemma st2_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) : st2 t = 0 := by
  rcases ht with ht | ht
  · have : st1 =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun y hy => st1_eq_zero (Or.inl hy)
    rw [st2, this.deriv_eq, deriv_const]
  · have : st1 =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy => st1_eq_zero (Or.inr hy)
    rw [st2, this.deriv_eq, deriv_const]

lemma st_deriv_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ t, |st1 t| ≤ c ∧ |st2 t| ≤ c := by
  obtain ⟨c1, hc1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_st1.continuous).continuousOn
  obtain ⟨c2, hc2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_st2.continuousOn
  refine ⟨max (max c1 c2) 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact ⟨(hc1 t ht).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hc2 t ht).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  · have ht' : t < 0 ∨ 1 < t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
    rw [st1_eq_zero ht', st2_eq_zero ht', abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- The cutoff `ψ_ν(x) = S(2 - x/(2ν))`: `1` for `x ≤ 2ν`, `0` for `x ≥ 4ν`. -/
def cut (ν x : ℝ) : ℝ := Real.smoothTransition (2 - x / (2 * ν))
def cut1 (ν x : ℝ) : ℝ := -(st1 (2 - x / (2 * ν)) / (2 * ν))
def cut2 (ν x : ℝ) : ℝ := st2 (2 - x / (2 * ν)) / (2 * ν) ^ 2

lemma hasDerivAt_cut (ν x : ℝ) : HasDerivAt (cut ν) (cut1 ν x) x := by
  have hl : HasDerivAt (fun y : ℝ => 2 - y / (2 * ν)) (-(1 / (2 * ν))) x := by
    simpa using ((hasDerivAt_id x).div_const (2 * ν)).const_sub 2
  have := (hasDerivAt_st _).comp x hl
  convert this using 1
  all_goals first | rfl | (unfold cut1; ring)

lemma hasDerivAt_cut1 (ν x : ℝ) : HasDerivAt (cut1 ν) (cut2 ν x) x := by
  have hl : HasDerivAt (fun y : ℝ => 2 - y / (2 * ν)) (-(1 / (2 * ν))) x := by
    simpa using ((hasDerivAt_id x).div_const (2 * ν)).const_sub 2
  have := (((hasDerivAt_st1 _).comp x hl).div_const (2 * ν)).neg
  convert this using 1
  all_goals first | rfl | (unfold cut2; ring)

lemma continuous_cut2 (ν : ℝ) : Continuous (cut2 ν) := by
  unfold cut2; have := continuous_st2; fun_prop

lemma cut_eq_one {ν x : ℝ} (hν : 0 < ν) (hx : x ≤ 2 * ν) : cut ν x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : x / (2 * ν) ≤ 1 := (div_le_one (by positivity)).mpr hx
  linarith

lemma cut_out {ν x : ℝ} (hν : 0 < ν) (hx : 5 * ν ≤ x) :
    cut ν x = 0 ∧ cut1 ν x = 0 ∧ cut2 ν x = 0 := by
  have h : 2 - x / (2 * ν) < 0 := by
    have : 5 / 2 ≤ x / (2 * ν) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨Real.smoothTransition.zero_of_nonpos h.le, ?_, ?_⟩
  · simp [cut1, st1_eq_zero (Or.inl h)]
  · simp [cut2, st2_eq_zero (Or.inl h)]

lemma cut_deriv_zero_of_le {ν x : ℝ} (hν : 0 < ν) (hx : x < 2 * ν) :
    cut1 ν x = 0 ∧ cut2 ν x = 0 := by
  have h : 1 < 2 - x / (2 * ν) := by
    have : x / (2 * ν) < 1 := (div_lt_one (by positivity)).mpr hx
    linarith
  exact ⟨by simp [cut1, st1_eq_zero (Or.inr h)], by simp [cut2, st2_eq_zero (Or.inr h)]⟩

/-- The truncated `f_χ`: `h = f_χ ψ_ν`, with its two derivatives. -/
def hcut (χ : DirichletCharacter ℂ N) (ν x : ℝ) : ℂ := fM χ x * (cut ν x : ℂ)
def hcut1 (χ : DirichletCharacter ℂ N) (ν x : ℝ) : ℂ :=
  fM1 χ x * (cut ν x : ℂ) + fM χ x * (cut1 ν x : ℂ)
def hcut2 (χ : DirichletCharacter ℂ N) (ν x : ℝ) : ℂ :=
  fM2 χ x * (cut ν x : ℂ) + 2 * (fM1 χ x * (cut1 ν x : ℂ)) + fM χ x * (cut2 ν x : ℂ)

lemma testFun_hcut (χ : DirichletCharacter ℂ N) {ν : ℝ} (hν : 0 < ν) :
    TestFun (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) (5 * ν) where
  d x := (hasDerivAt_fM χ x).mul (hasDerivAt_cut ν x).ofReal_comp
  d1 x := by
    have := ((hasDerivAt_fM1 χ x).mul (hasDerivAt_cut ν x).ofReal_comp).add
      ((hasDerivAt_fM χ x).mul (hasDerivAt_cut1 ν x).ofReal_comp)
    convert this using 1
    all_goals first | rfl | (unfold hcut2; ring)
  c2 := by
    unfold hcut2 cut
    have := continuous_fM χ; have := continuous_fM1 χ; have := continuous_fM2 χ
    have := continuous_cut2 ν
    have : Continuous (cut1 ν) := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_cut1 ν x).continuousAt
    have := Real.smoothTransition.continuous
    fun_prop
  zero := by simp [hcut, fM_zero]
  out x hx := by
    obtain ⟨e0, e1, e2⟩ := cut_out hν hx
    simp [hcut, hcut1, hcut2, e0, e1, e2]

/-! ### The second moment of `f_χ` up to `L` -/

/-- **Second moment.** Under GRH and the zero expansion, `∫₁^L x^{3-2α} |f_χ|² ≤ K L^{7/2-2α}`,
uniformly for `α ∈ [3/4, 1]`, `L ≥ 1`. No `1/(α - 3/4)` appears: the weight `x^{5/2-2α}` of the
main term is not critical. -/
theorem integral_x2_fM_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : ℝ, 3 / 4 ≤ α → α ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∫ x in Ioc 1 L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 ≤ K * L ^ (7 / 2 - 2 * α) := by
  obtain ⟨r, hr, hM⟩ := zeroExpansion_of_GRH χ hprim hχ hGRH hsimple habs
  set c : zeros χ → ℂ := fun ρ => resCoef χ ρ with hcdef
  set s : zeros χ → ℂ := fun ρ => -((1 - (ρ : ℂ)) / 2) with hsdef
  have hc : Summable fun ρ => ‖c ρ‖ := summable_resCoef χ habs
  have hhalf : ∀ ρ : zeros χ, (ρ : ℂ).re = 1 / 2 := fun ρ => hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have hs : ∀ ρ, (s ρ).re = -1 / 4 := by
    intro ρ
    simp only [hsdef, neg_div, neg_re, div_ofNat_re, sub_re, one_re, hhalf ρ]
    norm_num
  set S := ∑' i, ‖c i‖ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  set R := ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) with hR
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  set E := (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set C := ‖Cχ χ‖ with hC
  refine ⟨3 * (S ^ 2 + R + E * C ^ 2), by positivity, fun α hα hα1 L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  set g : ℝ → ℝ := fun x => 3 * (S ^ 2 * L ^ (5 / 2 - 2 * α) +
    L ^ (7 / 2 - 2 * α) * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + E * C ^ 2) with hg
  have hrL : IntegrableOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioc 1 L) :=
    hr.mono_set Ioc_subset_Ioi_self
  have hfin : volume (Ioc (1:ℝ) L) < ⊤ := measure_Ioc_lt_top
  have hgi : IntegrableOn g (Ioc 1 L) := by
    refine ((((integrableOn_const hfin.ne).add (hrL.const_mul _)).add
      (integrableOn_const hfin.ne)).const_mul 3)
  have hpt : ∀ x ∈ Ioc (1:ℝ) L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 ≤ g x := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hx0 : 0 < x := by linarith
    have hfx : fM χ x = Psum c s x + r x - Cχ χ * (Real.exp (-x) : ℂ) := by
      rw [fM_eq_M_sub, hM x hx1]; rfl
    have hP := norm_Psum_le hc hs hx0
    have hn : ‖fM χ x‖ ≤ S * x ^ (-1 / 4 : ℝ) + ‖r x‖ + C * Real.exp (-x) := by
      rw [hfx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := norm_add_le (Psum c s x) (r x)
      linarith
    have h0 : 0 ≤ S * x ^ (-1 / 4 : ℝ) := mul_nonneg hS0 (Real.rpow_nonneg hx0.le _)
    have h1 : 0 ≤ C * Real.exp (-x) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hsq : ‖fM χ x‖ ^ 2 ≤ 3 * ((S * x ^ (-1 / 4 : ℝ)) ^ 2 + ‖r x‖ ^ 2 + (C * Real.exp (-x)) ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (S * x ^ (-1 / 4 : ℝ) - ‖r x‖), sq_nonneg (‖r x‖ - C * Real.exp (-x)),
        sq_nonneg (S * x ^ (-1 / 4 : ℝ) - C * Real.exp (-x)), norm_nonneg (r x)]
    have hw : 0 ≤ x ^ (3 - 2 * α) := Real.rpow_nonneg hx0.le _
    -- the three terms
    have t1 : x ^ (3 - 2 * α) * (S * x ^ (-1 / 4 : ℝ)) ^ 2 ≤ S ^ 2 * L ^ (5 / 2 - 2 * α) := by
      have : x ^ (3 - 2 * α) * (x ^ (-1 / 4 : ℝ)) ^ 2 = x ^ (5 / 2 - 2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; norm_num; ring_nf
      calc x ^ (3 - 2 * α) * (S * x ^ (-1 / 4 : ℝ)) ^ 2 = S ^ 2 * x ^ (5 / 2 - 2 * α) := by
            rw [← this]; ring
        _ ≤ S ^ 2 * L ^ (5 / 2 - 2 * α) := by
            gcongr
            · linarith
            · exact hx.2
    have t2 : x ^ (3 - 2 * α) * ‖r x‖ ^ 2 ≤ L ^ (7 / 2 - 2 * α) * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) := by
      have : x ^ (3 - 2 * α) = x ^ (7 / 2 - 2 * α) * x ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hx0]; ring_nf
      rw [this]
      have : x ^ (7 / 2 - 2 * α) ≤ L ^ (7 / 2 - 2 * α) :=
        Real.rpow_le_rpow hx0.le hx.2 (by linarith)
      have h2 : 0 ≤ ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
      nlinarith
    have t3 : x ^ (3 - 2 * α) * (C * Real.exp (-x)) ^ 2 ≤ E * C ^ 2 := by
      have hxe : x ^ (3 - 2 * α) ≤ x ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      have he := rpow_mul_exp_neg_le (p := 3 / 2) (by norm_num) hx0.le
      have he2 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hee : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [Real.exp_pos (-x)]
      have h32 : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have : x ^ (3 / 2 : ℝ) * Real.exp (-x) ≤ E := by
        calc _ ≤ (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ) * Real.exp (-(x / 2)) := he
          _ ≤ (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left he2 (by positivity)
          _ = E := mul_one _
      calc x ^ (3 - 2 * α) * (C * Real.exp (-x)) ^ 2 = C ^ 2 * (x ^ (3 - 2 * α) * Real.exp (-x) ^ 2) := by ring
        _ ≤ C ^ 2 * (x ^ (3 / 2 : ℝ) * Real.exp (-x)) := by
            gcongr
        _ ≤ C ^ 2 * E := by gcongr
        _ = E * C ^ 2 := by ring
    calc x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2
        ≤ x ^ (3 - 2 * α) * (3 * ((S * x ^ (-1 / 4 : ℝ)) ^ 2 + ‖r x‖ ^ 2 + (C * Real.exp (-x)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hw
      _ = 3 * (x ^ (3 - 2 * α) * (S * x ^ (-1 / 4 : ℝ)) ^ 2 + x ^ (3 - 2 * α) * ‖r x‖ ^ 2 +
            x ^ (3 - 2 * α) * (C * Real.exp (-x)) ^ 2) := by ring
      _ ≤ g x := by rw [hg]; linarith
  have hmono : ∫ x in Ioc 1 L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 ≤ ∫ x in Ioc 1 L, g x := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity))
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hpt)
  have hrint : ∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) ≤ R :=
    setIntegral_mono_set hr ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
      fun x hx => mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hgval : ∫ x in Ioc 1 L, g x = 3 * (S ^ 2 * L ^ (5 / 2 - 2 * α) * (L - 1) +
      L ^ (7 / 2 - 2 * α) * (∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + E * C ^ 2 * (L - 1)) := by
    have : g = fun x => 3 * (S ^ 2 * L ^ (5 / 2 - 2 * α) + E * C ^ 2) +
        3 * L ^ (7 / 2 - 2 * α) * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) := by
      funext x; simp only [hg]; ring
    rw [this, integral_add (integrableOn_const hfin.ne) (hrL.const_mul _), setIntegral_const,
      integral_const_mul, Real.volume_real_Ioc_of_le hL, smul_eq_mul]
    ring
  have hL1 : L ≤ L ^ (7 / 2 - 2 * α) := by
    calc L = L ^ (1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (7 / 2 - 2 * α) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hL52 : L ^ (5 / 2 - 2 * α) * L = L ^ (7 / 2 - 2 * α) := by
    rw [← Real.rpow_add_one hL0.ne']; ring_nf
  have hLp : 0 ≤ L ^ (7 / 2 - 2 * α) := Real.rpow_nonneg hL0.le _
  have hLp' : 0 ≤ L ^ (5 / 2 - 2 * α) := Real.rpow_nonneg hL0.le _
  rw [hgval] at hmono
  refine hmono.trans ?_
  have a1 : S ^ 2 * L ^ (5 / 2 - 2 * α) * (L - 1) ≤ S ^ 2 * L ^ (7 / 2 - 2 * α) := by
    rw [← hL52]; nlinarith [sq_nonneg S]
  have a2 : L ^ (7 / 2 - 2 * α) * (∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ))
      ≤ L ^ (7 / 2 - 2 * α) * R := mul_le_mul_of_nonneg_left hrint hLp
  have a3 : E * C ^ 2 * (L - 1) ≤ E * C ^ 2 * L ^ (7 / 2 - 2 * α) := by
    have : 0 ≤ E * C ^ 2 := by positivity
    nlinarith
  calc 3 * (S ^ 2 * L ^ (5 / 2 - 2 * α) * (L - 1) +
      L ^ (7 / 2 - 2 * α) * (∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + E * C ^ 2 * (L - 1))
      ≤ 3 * (S ^ 2 * L ^ (7 / 2 - 2 * α) + L ^ (7 / 2 - 2 * α) * R +
        E * C ^ 2 * L ^ (7 / 2 - 2 * α)) := by linarith
    _ = _ := by ring

/-! ### The Laguerre operator on the truncated `f_χ` -/

lemma norm_opT_hcut_le (χ : DirichletCharacter ℂ N) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ t, |st1 t| ≤ c ∧ |st2 t| ≤ c) {α ν x : ℝ} (hα : 3 / 4 ≤ α) (hα1 : α ≤ 1)
    (hν : 1 ≤ ν) (hx0 : 0 < x) (hxL : x ≤ 5 * ν) :
    ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ≤
      x * ‖fM2 χ x‖ + (5 * c + 1) * ‖fM1 χ x‖ + (5 * c + 1) * ‖fM χ x‖ + x * ‖fM χ x‖ := by
  have hν0 : 0 < ν := by linarith
  set a0 := ‖fM χ x‖
  set a1 := ‖fM1 χ x‖
  set a2 := ‖fM2 χ x‖
  set u0 := |cut ν x|
  set u1 := |cut1 ν x|
  set u2 := |cut2 ν x|
  have ha0 : 0 ≤ a0 := norm_nonneg _
  have ha1 : 0 ≤ a1 := norm_nonneg _
  have ha2 : 0 ≤ a2 := norm_nonneg _
  have hu0 : u0 ≤ 1 := by
    show |cut ν x| ≤ 1
    rw [cut, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hu00 : 0 ≤ u0 := abs_nonneg _
  have hu10 : 0 ≤ u1 := abs_nonneg _
  have hu20 : 0 ≤ u2 := abs_nonneg _
  have hu1 : u1 = |st1 (2 - x / (2 * ν))| / (2 * ν) := by
    simp only [u1, cut1, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * ν)]
  have hu2 : u2 = |st2 (2 - x / (2 * ν))| / (2 * ν) ^ 2 := by
    simp only [u2, cut2, abs_div, abs_of_pos (by positivity : (0:ℝ) < (2 * ν) ^ 2)]
  have hxu1 : x * u1 ≤ 5 * c / 2 := by
    rw [hu1, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    have := (hc (2 - x / (2 * ν))).1
    nlinarith [abs_nonneg (st1 (2 - x / (2 * ν)))]
  have hu1c : u1 ≤ c / 2 := by
    rw [hu1, div_le_iff₀ (by positivity)]
    have := (hc (2 - x / (2 * ν))).1
    nlinarith [abs_nonneg (st1 (2 - x / (2 * ν)))]
  have hxu2 : x * u2 ≤ 5 * c / 4 := by
    rw [hu2, mul_div_assoc', div_le_iff₀ (by positivity)]
    have := (hc (2 - x / (2 * ν))).2
    have h5 : x * |st2 (2 - x / (2 * ν))| ≤ 5 * ν * c :=
      mul_le_mul hxL this (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hν (by positivity : (0:ℝ) ≤ 5 * c * ν)]
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hcn : ∀ y : ℝ, ‖(y : ℂ)‖ = |y| := fun y => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hh : ‖hcut χ ν x‖ ≤ a0 * u0 := by rw [hcut, norm_mul, hcn]
  have hh1 : ‖hcut1 χ ν x‖ ≤ a1 * u0 + a0 * u1 := by
    rw [hcut1]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, hcn, hcn]
  have hh2 : ‖hcut2 χ ν x‖ ≤ a2 * u0 + 2 * (a1 * u1) + a0 * u2 := by
    rw [hcut2]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_
    · rw [norm_mul, norm_mul, norm_mul, hcn, hcn]; norm_num; exact le_rfl
    · rw [norm_mul, hcn]
  have hα2 : ‖(2 - 2 * (α : ℂ))‖ = 2 - 2 * α := by
    rw [show (2 - 2 * (α : ℂ)) = ((2 - 2 * α : ℝ) : ℂ) by push_cast; ring, hcn,
      abs_of_nonneg (by linarith)]
  have hstep : ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ≤
      x * ‖hcut2 χ ν x‖ + (2 - 2 * α) * ‖hcut1 χ ν x‖ + x * ‖hcut χ ν x‖ := by
    rw [opT]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg, norm_mul, hnx]
    · rw [norm_mul, hα2]
    · rw [norm_mul, hnx]
  refine hstep.trans ?_
  have e1 : x * ‖hcut2 χ ν x‖ ≤ x * a2 + 5 * c * a1 + 5 * c / 4 * a0 := by
    have := mul_le_mul_of_nonneg_left hh2 hx0.le
    nlinarith [mul_le_mul_of_nonneg_left hu0 (mul_nonneg hx0.le ha2),
      mul_le_mul_of_nonneg_left hxu1 ha1, mul_le_mul_of_nonneg_left hxu2 ha0]
  have e2 : (2 - 2 * α) * ‖hcut1 χ ν x‖ ≤ a1 / 2 + c / 4 * a0 := by
    have h22 : 0 ≤ 2 - 2 * α := by linarith
    have := mul_le_mul_of_nonneg_left hh1 h22
    have q1 : a1 * u0 + a0 * u1 ≤ a1 + a0 * (c / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hu0 ha1, mul_le_mul_of_nonneg_left hu1c ha0]
    have q2 : (2 - 2 * α) * (a1 + a0 * (c / 2)) ≤ (1 / 2) * (a1 + a0 * (c / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left q1 h22]
  have e3 : x * ‖hcut χ ν x‖ ≤ x * a0 := by
    have := mul_le_mul_of_nonneg_left hh hx0.le
    nlinarith [mul_le_mul_of_nonneg_left hu0 (mul_nonneg hx0.le ha0)]
  nlinarith

lemma integral_Ioc_rpow_neg_three_quarters :
    ∫ x in Ioc (0:ℝ) 1, x ^ (-(3 / 4) : ℝ) = 4 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
  rw [Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- **The Chebyshev numerator from a second-moment bound.** If
`∫₁^L x^{3-2α} |f_χ|² ≤ Φ(L) L^{7/2-2α}` for `α ∈ [3/4, 1]`, `L ≥ 1`, then
`‖x^{(1-2α)/2} T(f_χ ψ_ν)‖² ≤ K₀ + (K₁ + K₂ Φ(5ν)) (5ν)^{7/2-2α}`, uniformly for `α ∈ (3/4, 7/8]`
and `ν ≥ 1`. -/
theorem integral_opT_hcut_le_of_moment (χ : DirichletCharacter ℂ N) (Φ : ℝ → ℝ)
    (hK : ∀ α : ℝ, 3 / 4 ≤ α → α ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∫ x in Ioc 1 L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 ≤ Φ L * L ^ (7 / 2 - 2 * α)) :
    ∃ K0 K1 K2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      ∀ α : ℝ, 3 / 4 < α → α ≤ 7 / 8 → ∀ ν : ℝ, 1 ≤ ν →
      ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) * ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ^ 2
        ≤ K0 + (K1 + K2 * Φ (5 * ν)) * (5 * ν) ^ (7 / 2 - 2 * α) := by
  obtain ⟨c, hc0, hc⟩ := st_deriv_bound
  obtain ⟨A, hA0, hA⟩ := fM_deriv_decay χ
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fM χ).norm.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fM1 χ).norm.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_fM2 χ).norm.continuousOn
  set k := 5 * c + 1 with hk
  have hk0 : 0 ≤ k := by positivity
  set B := M2 + k * M1 + k * M0 + M0 with hB
  refine ⟨4 * B ^ 2, 4 * A ^ 2 * (1 + k ^ 2), 4 * (k ^ 2 + 1), by positivity, by positivity,
    by positivity, fun α hα hα78 ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hα1 : α < 1 := by linarith
  set L := 5 * ν with hL
  have hL1 : 1 ≤ L := by linarith
  have ht := testFun_hcut χ hν0
  set F : ℝ → ℝ := fun x => x ^ (1 - 2 * α) * ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ^ 2
    with hF
  -- integrability of `F` on `(0, ∞)`
  have hFi : IntegrableOn F (Ioi 0) := by
    have hmem := memLp_weight_mul hα1 (continuous_opT α ht) (opT_out α ht)
    have := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    refine IntegrableOn.congr_fun this (fun x hx => ?_) measurableSet_Ioi
    have hx0 : (0:ℝ) < x := hx
    simp only [hF]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), mul_pow,
      sq (x ^ ((1 - 2 * α) / 2)), rpow_half_sq hx0]
  have hF0 : ∀ x, 0 < x → 0 ≤ F x := fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.le _) (by positivity)
  have hpt := fun x (hx0 : 0 < x) (hxL : x ≤ L) =>
    norm_opT_hcut_le χ hc0 hc (α := α) (ν := ν) (x := x) (by linarith) hα1.le hν hx0 hxL
  -- split `(0, ∞) = (0, 1] ∪ (1, L] ∪ (L, ∞)`
  have hsplit1 : Set.Ioi (0:ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hsplit2 : Set.Ioi (1:ℝ) = Set.Ioc 1 L ∪ Set.Ioi L := (Set.Ioc_union_Ioi_eq_Ioi hL1).symm
  have hFi1 : IntegrableOn F (Ioi 1) := hFi.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [hsplit1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hFi.mono_set Set.Ioc_subset_Ioi_self) hFi1, hsplit2,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hFi1.mono_set Set.Ioc_subset_Ioi_self) (hFi1.mono_set (Ioi_subset_Ioi hL1))]
  -- beyond `L` the integrand vanishes
  have hI3 : ∫ x in Ioi L, F x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [hF, opT_out α ht x (le_of_lt hx), norm_zero]; ring
  -- on `(0, 1]`
  have hI1 : ∫ x in Ioc 0 1, F x ≤ 4 * B ^ 2 := by
    have hint : IntegrableOn (fun x : ℝ => B ^ 2 * x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4)) (a := 0) (b := 1)
        (by norm_num)).1.const_mul _
    calc ∫ x in Ioc 0 1, F x ≤ ∫ x in Ioc 0 1, B ^ 2 * x ^ (-(3 / 4) : ℝ) := by
          refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun x hx => hF0 x hx.1)) hint
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
          have hx0 : 0 < x := hx.1
          have hx1 : x ≤ 1 := hx.2
          have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx0.le, hx1⟩
          have b0 := hM0 x hxI; have b1 := hM1 x hxI; have b2 := hM2 x hxI
          rw [Real.norm_of_nonneg (norm_nonneg _)] at b0 b1 b2
          have hn := hpt x hx0 (by linarith)
          have hnB : ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ≤ B := by
            refine hn.trans ?_
            have := mul_le_mul hx1 b2 (norm_nonneg _) zero_le_one
            have := mul_le_mul hx1 b0 (norm_nonneg _) zero_le_one
            nlinarith [mul_le_mul_of_nonneg_left b1 hk0, mul_le_mul_of_nonneg_left b0 hk0]
          have hw : x ^ (1 - 2 * α) ≤ x ^ (-(3 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
          have hsq : ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnB 2
          calc F x ≤ x ^ (-(3 / 4) : ℝ) * B ^ 2 :=
                mul_le_mul hw hsq (by positivity) (Real.rpow_nonneg hx0.le _)
            _ = _ := mul_comm _ _
      _ = 4 * B ^ 2 := by rw [integral_const_mul, integral_Ioc_rpow_neg_three_quarters]; ring
  -- on `(1, L]`
  have hI2 : ∫ x in Ioc 1 L, F x ≤ (4 * A ^ 2 * (1 + k ^ 2) + 4 * (k ^ 2 + 1) * Φ L) *
      L ^ (7 / 2 - 2 * α) := by
    set G : ℝ → ℝ := fun x => 4 * A ^ 2 * (1 + k ^ 2) + 4 * (k ^ 2 + 1) *
      (x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2) with hG
    have hfin : volume (Ioc (1:ℝ) L) < ⊤ := measure_Ioc_lt_top
    have hmi : IntegrableOn (fun x : ℝ => x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2) (Ioc 1 L) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      refine ContinuousOn.mul ?_ ((continuous_fM χ).norm.pow 2).continuousOn
      exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hx.1))
    have hGi : IntegrableOn G (Ioc 1 L) := (integrableOn_const hfin.ne).add (hmi.const_mul _)
    calc ∫ x in Ioc 1 L, F x ≤ ∫ x in Ioc 1 L, G x := by
          refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun x hx => hF0 x (lt_trans one_pos hx.1))) hGi
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
          have hx1 : 1 < x := hx.1
          have hx0 : 0 < x := by linarith
          have hn := hpt x hx0 hx.2
          obtain ⟨d1, d2⟩ := hA x hx0
          set a0 := ‖fM χ x‖
          set a1 := ‖fM1 χ x‖
          set a2 := ‖fM2 χ x‖
          have ha0 : 0 ≤ a0 := norm_nonneg _
          have ha1 : 0 ≤ a1 := norm_nonneg _
          have ha2 : 0 ≤ a2 := norm_nonneg _
          have hsq : ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ^ 2 ≤
              4 * ((x * a2) ^ 2 + (k * a1) ^ 2 + (k * a0) ^ 2 + (x * a0) ^ 2) := by
            have := pow_le_pow_left₀ (norm_nonneg _) hn 2
            nlinarith [sq_nonneg (x * a2 - k * a1), sq_nonneg (x * a2 - k * a0),
              sq_nonneg (x * a2 - x * a0), sq_nonneg (k * a1 - k * a0), sq_nonneg (k * a1 - x * a0),
              sq_nonneg (k * a0 - x * a0)]
          -- decay pieces
          have hxa2 : (x * a2) ^ 2 ≤ A ^ 2 * x ^ (-1 : ℝ) := by
            have h1 : x * a2 ≤ A * x ^ (-(1 / 2) : ℝ) := by
              have := mul_le_mul_of_nonneg_left d2 hx0.le
              calc x * a2 ≤ x * (A * x ^ (-(3 / 2) : ℝ)) := this
                _ = A * (x ^ (1:ℝ) * x ^ (-(3 / 2) : ℝ)) := by rw [Real.rpow_one]; ring
                _ = A * x ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
            have h0 : 0 ≤ x * a2 := by positivity
            calc (x * a2) ^ 2 ≤ (A * x ^ (-(1 / 2) : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
              _ = A ^ 2 * (x ^ (-(1 / 2) : ℝ)) ^ 2 := by ring
              _ = A ^ 2 * x ^ (-1 : ℝ) := by
                  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
          have ha1s : a1 ^ 2 ≤ A ^ 2 * x ^ (-(7 / 4) : ℝ) := by
            calc a1 ^ 2 ≤ (A * x ^ (-(7 / 8) : ℝ)) ^ 2 := pow_le_pow_left₀ ha1 d1 2
              _ = A ^ 2 * (x ^ (-(7 / 8) : ℝ)) ^ 2 := by ring
              _ = A ^ 2 * x ^ (-(7 / 4) : ℝ) := by
                  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
          have hw : x ^ (1 - 2 * α) ≤ x ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hw0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
          have e1 : x ^ (1 - 2 * α) * (x * a2) ^ 2 ≤ A ^ 2 := by
            have : x ^ (-(1 / 2) : ℝ) * x ^ (-1 : ℝ) ≤ 1 := by
              rw [← Real.rpow_add hx0]
              exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
            calc x ^ (1 - 2 * α) * (x * a2) ^ 2 ≤ x ^ (-(1 / 2) : ℝ) * (A ^ 2 * x ^ (-1 : ℝ)) :=
                  mul_le_mul hw hxa2 (by positivity) (Real.rpow_nonneg hx0.le _)
              _ = A ^ 2 * (x ^ (-(1 / 2) : ℝ) * x ^ (-1 : ℝ)) := by ring
              _ ≤ A ^ 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
              _ = A ^ 2 := mul_one _
          have e2 : x ^ (1 - 2 * α) * (k * a1) ^ 2 ≤ k ^ 2 * A ^ 2 := by
            have : x ^ (-(1 / 2) : ℝ) * x ^ (-(7 / 4) : ℝ) ≤ 1 := by
              rw [← Real.rpow_add hx0]
              exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
            calc x ^ (1 - 2 * α) * (k * a1) ^ 2 = k ^ 2 * (x ^ (1 - 2 * α) * a1 ^ 2) := by ring
              _ ≤ k ^ 2 * (x ^ (-(1 / 2) : ℝ) * (A ^ 2 * x ^ (-(7 / 4) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hw ha1s (by positivity)
                    (Real.rpow_nonneg hx0.le _)) (by positivity)
              _ = k ^ 2 * A ^ 2 * (x ^ (-(1 / 2) : ℝ) * x ^ (-(7 / 4) : ℝ)) := by ring
              _ ≤ k ^ 2 * A ^ 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
              _ = _ := mul_one _
          have e3 : x ^ (1 - 2 * α) * ((k * a0) ^ 2 + (x * a0) ^ 2) ≤
              (k ^ 2 + 1) * (x ^ (3 - 2 * α) * a0 ^ 2) := by
            have hx2 : x ^ (3 - 2 * α) = x ^ (1 - 2 * α) * x ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num; ring_nf
            rw [hx2]
            have : 1 ≤ x ^ 2 := one_le_pow₀ hx1.le
            have hp : 0 ≤ x ^ (1 - 2 * α) * k ^ 2 * a0 ^ 2 := by positivity
            calc x ^ (1 - 2 * α) * ((k * a0) ^ 2 + (x * a0) ^ 2)
                = x ^ (1 - 2 * α) * k ^ 2 * a0 ^ 2 * 1 + x ^ (1 - 2 * α) * x ^ 2 * a0 ^ 2 := by ring
              _ ≤ x ^ (1 - 2 * α) * k ^ 2 * a0 ^ 2 * x ^ 2 + x ^ (1 - 2 * α) * x ^ 2 * a0 ^ 2 := by
                  have h := mul_le_mul_of_nonneg_left this hp
                  linarith
              _ = _ := by ring
          have : F x ≤ 4 * (x ^ (1 - 2 * α) * (x * a2) ^ 2 + x ^ (1 - 2 * α) * (k * a1) ^ 2 +
              x ^ (1 - 2 * α) * ((k * a0) ^ 2 + (x * a0) ^ 2)) := by
            calc F x ≤ x ^ (1 - 2 * α) *
                  (4 * ((x * a2) ^ 2 + (k * a1) ^ 2 + (k * a0) ^ 2 + (x * a0) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hsq hw0
              _ = _ := by ring
          simp only [hG]
          linarith
      _ = 4 * A ^ 2 * (1 + k ^ 2) * (L - 1) + 4 * (k ^ 2 + 1) *
            ∫ x in Ioc 1 L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 := by
          rw [integral_add (integrableOn_const hfin.ne) (hmi.const_mul _), setIntegral_const,
            integral_const_mul, Real.volume_real_Ioc_of_le hL1, smul_eq_mul]
          ring
      _ ≤ 4 * A ^ 2 * (1 + k ^ 2) * L ^ (7 / 2 - 2 * α) +
            4 * (k ^ 2 + 1) * (Φ L * L ^ (7 / 2 - 2 * α)) := by
          have hLL : L - 1 ≤ L ^ (7 / 2 - 2 * α) := by
            calc L - 1 ≤ L ^ (1:ℝ) := by rw [Real.rpow_one]; linarith
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          gcongr
          exact hK α (by linarith) hα1.le L hL1
      _ = _ := by ring
  linarith

/-- **The Chebyshev numerator.** `‖x^{(1-2α)/2} T(f_χ ψ_ν)‖² ≤ K₀ + K₁ (5ν)^{7/2-2α}`, uniformly
for `α ∈ (3/4, 7/8]` and `ν ≥ 1`. -/
theorem integral_opT_hcut_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    ∃ K0 K1 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ ∀ α : ℝ, 3 / 4 < α → α ≤ 7 / 8 → ∀ ν : ℝ, 1 ≤ ν →
      ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) * ‖opT α (hcut χ ν) (hcut1 χ ν) (hcut2 χ ν) x‖ ^ 2
        ≤ K0 + K1 * (5 * ν) ^ (7 / 2 - 2 * α) := by
  obtain ⟨K, hK0, hK⟩ := integral_x2_fM_le χ hprim hχ hGRH hsimple habs
  obtain ⟨K0, K1, K2, h0, h1, h2, hW⟩ := integral_opT_hcut_le_of_moment χ (fun _ => K) hK
  exact ⟨K0, K1 + K2 * K, h0, by positivity, hW⟩

/-! ### The tower tail against the x-tail -/

lemma norm_add_sq_le {a b : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖b‖ ^ 2 + (1 + 1 / δ) * ‖a‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  have key : 2 * ‖a‖ * ‖b‖ ≤ δ * ‖b‖ ^ 2 + 1 / δ * ‖a‖ ^ 2 := by
    have : 0 ≤ (δ * ‖b‖ - ‖a‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    have e : (δ * ‖b‖ - ‖a‖) ^ 2 / δ = δ * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + 1 / δ * ‖a‖ ^ 2 := by
      field_simp; ring
    linarith
  nlinarith

/-- **The comparison at fixed `α` and `n`.** For `α ∈ (3/4, 1)`, `n ≥ 1` and `δ > 0`,
`(C - Σ_{m<n} |c_m|²) - X_{2n} ≤ δ X_{2n} + (1 + 1/δ) ‖x^{(1-2α)/2} T(f ψ_n)‖² / (2n + 2α)²`,
where `X_{2n} = ∫_{2n}^∞ |f|² x^{1-2α}`. -/
theorem towerGap_sub_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    towerGap χ α n - ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      δ * (∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
      (1 + 1 / δ) * ((∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) *
        ‖opT α (hcut χ n) (hcut1 χ n) (hcut2 χ n) x‖ ^ 2) / (2 * n + 2 * α) ^ 2) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hα1 : α < 1 := hα.2
  have hν : (0:ℝ) < n := by exact_mod_cast hn
  have ht := testFun_hcut χ hν
  set X := ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hX
  set Wn := ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) * ‖opT α (hcut χ (n:ℝ)) (hcut1 χ (n:ℝ)) (hcut2 χ (n:ℝ)) x‖ ^ 2
  -- the vectors
  have hF := memLp_fVecFun χ hχ hGRH hα
  set Fv := hF.toLp (fVecFun χ α) with hFv
  have hG := memLp_weight_mul hα1 ht.cont (fun x hx => (ht.out x hx).1)
  set Gv := hG.toLp _ with hGv
  set U := Fv - Gv with hU
  set e := (levelBasis hα0).repr
  have hc : ∀ m, e Fv m = towerCoeff χ α m := by
    intro m
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe, inner_levelVec, towerCoeff_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  have ha : ∀ m, e Gv m = ∫ x in (0:ℝ)..(5 * (n:ℝ)), (levelQ α m x : ℂ) * hcut χ (n:ℝ) x := by
    intro m
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe]
    exact inner_levelVec_weight hα0 hα1 m ht.cont (by positivity) (fun x hx => (ht.out x hx).1)
  have hcab : ∀ m, towerCoeff χ α m = e Gv m + e U m := by
    intro m
    rw [← hc, hU, map_sub]
    simp
  -- the gap as a tail sum
  have hsum := tower_hasSum_counterterm χ hχ hGRH hα
  have hgap : towerGap χ α n = ∑' k, ‖towerCoeff χ α (k + n)‖ ^ 2 := by
    rw [towerGap, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add n]
    ring
  -- Chebyshev for the `G` part
  obtain ⟨hAs, hAt⟩ := tail_levelCoeff_le hα0 hα1 (by positivity : (0:ℝ) ≤ 5 * (n:ℝ)) ht n
  simp_rw [← ha] at hAs hAt
  -- Bessel for the `U` part
  have hP := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e U)
  rw [LinearIsometryEquiv.norm_map] at hP
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hP
  have hBs : Summable fun k => ‖e U (k + n)‖ ^ 2 := (summable_nat_add_iff n).mpr hP.summable
  have hBt : ∑' k, ‖e U (k + n)‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [← hP.tsum_eq, ← hP.summable.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg ‖e U i‖)
  -- `‖U‖² ≤ X`
  have hUX : ‖U‖ ^ 2 ≤ X := by
    rw [L2_norm_sq_eq']
    have hUc : (U : ℝ → ℂ) =ᵐ[νpos] fun x => fVecFun χ α x -
        ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * hcut χ (n:ℝ) x := by
      filter_upwards [Lp.coeFn_sub Fv Gv, hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2 h3
      rw [hU, h1, Pi.sub_apply, h2, h3]
    rw [integral_congr_ae (g := fun x => ‖fVecFun χ α x - ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) *
      hcut χ (n:ℝ) x‖ ^ 2) (by filter_upwards [hUc] with x hx; rw [hx])]
    have hpt : ∀ x ∈ Ioi (0:ℝ), ‖fVecFun χ α x - ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * hcut χ (n:ℝ) x‖ ^ 2
        = ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) * (1 - cut (n:ℝ) x) ^ 2 := by
      intro x hx
      have hx0 : (0:ℝ) < x := hx
      have : fVecFun χ α x - ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * hcut χ (n:ℝ) x
          = ((x ^ ((1 - 2 * α) / 2) * (1 - cut (n:ℝ) x) : ℝ) : ℂ) * fM χ x := by
        rw [fVecFun, hcut]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        sq (x ^ ((1 - 2 * α) / 2)), rpow_half_sq hx0]
      ring
    rw [show (∫ x, ‖fVecFun χ α x - ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * hcut χ (n:ℝ) x‖ ^ 2 ∂νpos)
        = ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) * (1 - cut (n:ℝ) x) ^ 2 from
      setIntegral_congr_fun measurableSet_Ioi hpt]
    have hfi : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) :=
      IntegrableOn.congr_fun ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF)
        (fun x hx => norm_fVecFun_sq χ α hx) measurableSet_Ioi
    have hcut01 : ∀ x, 0 ≤ (1 - cut (n:ℝ) x) ^ 2 ∧ (1 - cut (n:ℝ) x) ^ 2 ≤ 1 := by
      intro x
      have h0 := Real.smoothTransition.nonneg (2 - x / (2 * (n:ℝ)))
      have h1 := Real.smoothTransition.le_one (2 - x / (2 * (n:ℝ)))
      refine ⟨sq_nonneg _, ?_⟩
      rw [cut]; nlinarith
    have hgi : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) * (1 - cut (n:ℝ) x) ^ 2) (Ioi 0) := by
      refine hfi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
      · refine (hfi.aestronglyMeasurable.mul ?_)
        have hcc : Continuous fun x => (1 - cut (n:ℝ) x) ^ 2 := by
          unfold cut; have := Real.smoothTransition.continuous; fun_prop
        exact hcc.aestronglyMeasurable
      · have hx0 : (0:ℝ) < x := hx
        have hw : 0 ≤ ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
        rw [Real.norm_of_nonneg (mul_nonneg hw (hcut01 x).1)]
        nlinarith [(hcut01 x).2]
    have h2n : (0:ℝ) ≤ 2 * n := by positivity
    rw [← Set.Ioc_union_Ioi_eq_Ioi h2n, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgi.mono_set Set.Ioc_subset_Ioi_self) (hgi.mono_set (Ioi_subset_Ioi h2n))]
    have hz : ∫ x in Ioc 0 (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) * (1 - cut (n:ℝ) x) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [cut_eq_one hν hx.2]; ring
    rw [hz, zero_add, hX]
    refine setIntegral_mono_on (hgi.mono_set (Ioi_subset_Ioi h2n)) (hfi.mono_set (Ioi_subset_Ioi h2n))
      measurableSet_Ioi fun x hx => ?_
    have hx0 : (0:ℝ) < x := lt_of_le_of_lt h2n hx
    have hw : 0 ≤ ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
    nlinarith [(hcut01 x).2]
  -- combine
  have hpt : ∀ k, ‖towerCoeff χ α (k + n)‖ ^ 2 ≤
      (1 + δ) * ‖e U (k + n)‖ ^ 2 + (1 + 1 / δ) * ‖e Gv (k + n)‖ ^ 2 := fun k => by
    rw [hcab]; exact norm_add_sq_le hδ
  have hRs : Summable fun k => (1 + δ) * ‖e U (k + n)‖ ^ 2 + (1 + 1 / δ) * ‖e Gv (k + n)‖ ^ 2 :=
    (hBs.mul_left _).add (hAs.mul_left _)
  have hgap_le : towerGap χ α n ≤ (1 + δ) * X + (1 + 1 / δ) * (Wn / (2 * n + 2 * α) ^ 2) := by
    rw [hgap]
    calc ∑' k, ‖towerCoeff χ α (k + n)‖ ^ 2
        ≤ ∑' k, ((1 + δ) * ‖e U (k + n)‖ ^ 2 + (1 + 1 / δ) * ‖e Gv (k + n)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => by positivity) hpt hRs) hRs
      _ = (1 + δ) * ∑' k, ‖e U (k + n)‖ ^ 2 + (1 + 1 / δ) * ∑' k, ‖e Gv (k + n)‖ ^ 2 := by
          rw [Summable.tsum_add (hBs.mul_left _) (hAs.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ (1 + δ) * X + (1 + 1 / δ) * (Wn / (2 * n + 2 * α) ^ 2) := by
          gcongr
          exact hBt.trans hUX
  linarith

lemma chebyshev_ratio_le {α K0 K1 W : ℝ} (hα : 3 / 4 < α) (hα78 : α ≤ 7 / 8) (hK0 : 0 ≤ K0)
    (hK1 : 0 ≤ K1) {n : ℕ} (hn : 1 ≤ n)
    (hW : W ≤ K0 + K1 * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α)) :
    (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (W / (2 * n + 2 * α) ^ 2) ≤ K0 + 7 * K1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (1:ℝ) ≤ 2 * n := by linarith
  have h5n : (1:ℝ) ≤ 5 * n := by linarith
  have hp : (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) ≤ 2 * n := by
    calc (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) ≤ (2 * (n : ℝ)) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2n (by linarith)
      _ = 2 * n := Real.rpow_one _
  have hp0 : 0 ≤ (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) := Real.rpow_nonneg (by linarith) _
  have hq : (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α) ≤ 25 * n ^ 2 := by
    calc (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α)
        ≤ (5 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α) := by
          gcongr
          linarith
      _ = (5 * (n : ℝ)) ^ (2:ℝ) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ = 25 * n ^ 2 := by rw [Real.rpow_two]; ring
  have hden : 4 * (n : ℝ) ^ 2 ≤ (2 * n + 2 * α) ^ 2 := by nlinarith
  have hden0 : 0 < (2 * (n : ℝ) + 2 * α) ^ 2 := by positivity
  have hnum : (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * W ≤ 4 * (n : ℝ) ^ 2 * (K0 + 7 * K1) := by
    have hr0 : 0 ≤ (5 * (n : ℝ)) ^ (7 / 2 - 2 * α) := Real.rpow_nonneg (by linarith) _
    calc (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * W
        ≤ (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (K0 + K1 * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α)) :=
          mul_le_mul_of_nonneg_left hW hp0
      _ = (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * K0 +
          K1 * ((2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * (5 * (n : ℝ)) ^ (7 / 2 - 2 * α)) := by ring
      _ ≤ 2 * n * K0 + K1 * (25 * n ^ 2) := by
          gcongr
      _ ≤ 4 * (n : ℝ) ^ 2 * (K0 + 7 * K1) := by
          have h24 : 2 * (n : ℝ) ≤ 4 * n ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h24 hK0, mul_nonneg (sq_nonneg (n : ℝ)) hK1]
  rw [mul_div_assoc', div_le_iff₀ hden0]
  calc (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) * W ≤ 4 * (n : ℝ) ^ 2 * (K0 + 7 * K1) := hnum
    _ ≤ (K0 + 7 * K1) * (2 * n + 2 * α) ^ 2 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hden (by positivity)

/-- **`TowerTailComparison` holds.** Under GRH, simple zeros and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ)| < ∞`, the
Laguerre tail `C - Σ_{m<n} |c_m|²` exceeds the x-tail `∫_{2n}^∞ |f|² x^{1-2α}` by `o((α - 3/4)^{-1}
(2n)^{-2(α-3/4)})`, uniformly in the cutoff `n ≥ 1`, as `α ↓ 3/4`. -/
theorem towerTailComparison_of_GRH (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    TowerTailComparison χ := by
  intro ε hε
  set Bx := (1 / 8) * ∑' ρ : zeros χ,
    ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 with hBx
  have hBx0 : 0 ≤ Bx := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  obtain ⟨K0, K1, hK0, hK1, hW⟩ := integral_opT_hcut_le χ hprim hχ hGRH hsimple habs
  set δ := ε / (2 * (Bx + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set D := (1 + 1 / δ) * (K0 + 7 * K1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hx := Metric.tendstoUniformlyOn_iff.mp (xcutoff_law χ hprim hχ hGRH hsimple habs) 1 one_pos
  have hsmall : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α - 3 / 4 < ε / (2 * (D + 1)) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
      have h0 : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
        tendsto_id.sub_const _
      rw [sub_self] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hx, hsmall, Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 7 / 8)]
    with α h1 h2 hαI n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh0 : 0 < α - 3 / 4 := by linarith [hαI.1]
  set X := ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hX
  set Wn := ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) *
    ‖opT α (hcut χ n) (hcut1 χ n) (hcut2 χ n) x‖ ^ 2 with hWn
  have key := towerGap_sub_le χ hχ hGRH (α := α) ⟨hαI.1, by linarith [hαI.2]⟩ hn hδ0
  have hXb : (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X) ≤ Bx + 1 := by
    have := h1 (2 * n) (show (1:ℝ) ≤ 2 * n by linarith)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hWb := chebyshev_ratio_le hαI.1 hαI.2.le hK0 hK1 hn
    (hW α hαI.1 hαI.2.le n hn1)
  have hp0 : 0 ≤ (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) := Real.rpow_nonneg (by linarith) _
  have hstep : (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * (towerGap χ α n - X)) ≤
      δ * ((α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X)) +
      (α - 3 / 4) * ((1 + 1 / δ) * ((2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) *
        (Wn / (2 * n + 2 * α) ^ 2))) := by
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hh0.le hp0)
    nlinarith
  have hA : δ * ((α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X)) ≤ ε / 2 := by
    calc δ * ((α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X)) ≤ δ * (Bx + 1) :=
          mul_le_mul_of_nonneg_left hXb hδ0.le
      _ = ε / 2 := by rw [hδ]; field_simp
  have hB : (α - 3 / 4) * ((1 + 1 / δ) * ((2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) *
      (Wn / (2 * n + 2 * α) ^ 2))) ≤ ε / 2 := by
    have h1δ : 0 ≤ 1 + 1 / δ := by positivity
    calc (α - 3 / 4) * ((1 + 1 / δ) * ((2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) *
          (Wn / (2 * n + 2 * α) ^ 2)))
        ≤ (α - 3 / 4) * D := by
          rw [hD]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWb h1δ) hh0.le
      _ ≤ (α - 3 / 4) * (D + 1) := by nlinarith
      _ ≤ ε / (2 * (D + 1)) * (D + 1) := mul_le_mul_of_nonneg_right h2.le (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- **The tower cutoff law, unconditional in the comparison.** Under GRH, simple zeros and
`Σ_ρ |Γ((1-ρ)/2)/L'(ρ)| < ∞`: for every `ε > 0`, for `α` close enough to `3/4` and every cutoff
`n ≥ 1`, `(α - 3/4) (2n)^{2(α-3/4)} (C(α) - Σ_{m<n} |c_m(α)|²) ≤ (1/8) Σ_ρ |Γ((1-ρ)/2)/L'(ρ)|² + ε`. -/
theorem tower_cutoff_law (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * towerGap χ α n)
        ≤ (1 / 8) * ∑' ρ : zeros χ,
          ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 + ε :=
  tower_cutoff_law_of_comparison χ hprim hχ hGRH hsimple habs
    (towerTailComparison_of_GRH χ hprim hχ hGRH hsimple habs)

end RiemannLab
