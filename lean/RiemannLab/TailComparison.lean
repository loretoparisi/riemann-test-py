import RiemannLab.CutoffLaw

/-!
# The Laguerre tail against the x-tail: `TowerTailComparison`

Work in progress. The route: a one-sided Chebyshev bound for Majorana's Laguerre operator.
-/

open Complex Filter Topology MeasureTheory Set Finset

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

end RiemannLab
