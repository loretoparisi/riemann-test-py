import RiemannLab.Counterterm
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Majorana's tower as a concrete orthonormal basis

The level `n` of Majorana's tower `D⁺_α`, realised on `L²((0, ∞), x^{1-2α} dx)`, is

    ψ_n(x) = K_n x^{2α-1} e^{-x} λ_n(2x),      K_n = √(2^{2α} Γ(n + 2α) / n!),
    λ_n(y) = Σ_{j ≤ n} (-1)^j C(n, j) y^j / Γ(a + j + 1),   a = 2α - 1,

i.e. `λ_n = n!/Γ(n+a+1) · L_n^{(a)}`, the generalised Laguerre polynomial. This is the basis whose
coefficients `c_m = ∫ ψ_m f x^{1-2α} dx` the Python module `majorana_counterterm` computes from the
generating function `(1-r)^{-2α} 𝓛f((1+r)/(1-r))`.

**Proved here (no `sorry`).** Mathlib has no Laguerre polynomials, so orthogonality is proved from
scratch:

* `lag_orthogonal`: `∫₀^∞ y^a e^{-y} λ_m λ_n dy = δ_{mn} n!/Γ(n+a+1)` for `a > -1`. The inner sum
  `Σ_j (-1)^j C(n,j) Γ(a+i+j+1)/Γ(a+j+1)` is an `n`-th forward difference of the Pochhammer
  polynomial `(a+1+·)_i` of degree `i` (`Γ_add_nat_eq`), so it vanishes for `i < n` and equals
  `(-1)^n n!` for `i = n` (Mathlib's `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`,
  `Polynomial.fwdDiff_iter_degree_eq_factorial`).
* `levelFun_orthonormal`: `∫₀^∞ ψ_m ψ_n x^{1-2α} dx = δ_{mn}` for `α > 0`.
* `levelVec_orthonormal`: the vectors `x^{(1-2α)/2} ψ_n` are orthonormal in `L²((0, ∞))`.
* `tower_sum_le_counterterm`: under GRH, for `α ∈ (3/4, 1)` and every level `n`,
  `Σ_{m<n} |c_m|² ≤ C(α)` with `c_m = ∫₀^∞ ψ_m f_χ x^{1-2α} dx`. No identification hypothesis.

**Not proved.** Completeness of the Laguerre system (so that the tower sums tend to the full norm);
with it the tower bound would be an equivalence with GRH. As it stands the tower gives the one-sided
statement, like `Δ_T`.
-/

open MeasureTheory Set Filter Finset Polynomial
open scoped InnerProductSpace ComplexConjugate Nat

noncomputable section

namespace RiemannLab

/-! ### Unnormalised Laguerre polynomials -/

/-- Coefficient `(-1)^j C(n, j) / Γ(a + j + 1)`. -/
def lagC (a : ℝ) (n j : ℕ) : ℝ := (-1) ^ j * (n.choose j : ℝ) / Real.Gamma (a + j + 1)

/-- `λ_n(y) = Σ_{j ≤ n} (-1)^j C(n, j) y^j / Γ(a + j + 1) = n!/Γ(n+a+1) · L_n^{(a)}(y)`. -/
def lag (a : ℝ) (n : ℕ) (y : ℝ) : ℝ := ∑ j ∈ range (n + 1), lagC a n j * y ^ j

/-- `Γ(x + i) = (x)_i Γ(x)` for `x > 0`. -/
lemma Gamma_add_nat_eq {x : ℝ} (hx : 0 < x) (i : ℕ) :
    Real.Gamma (x + i) = (ascPochhammer ℝ i).eval x * Real.Gamma x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hxi : 0 < x + i := by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxi.ne', ih, ascPochhammer_succ_eval]
    ring

open fwdDiff in
/-- An alternating binomial sum is an `n`-th forward difference. -/
lemma alt_sum_eq_fwdDiff (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * f (y + k)
      = (-1) ^ n * Δ_[1]^[n] f y := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  have hs : (-1 : ℝ) ^ k = (-1) ^ (k + d) * (-1) ^ d := by
    rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left, hs]
  push_cast
  ring

/-- `Σ_k (-1)^k C(n,k) (y+k)_i = 0` for `i < n`. -/
lemma poch_alt_sum_lt {i n : ℕ} (h : i < n) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ i).eval (y + k) = 0 := by
  have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (R := ℝ) (P := ascPochhammer ℝ i)
    (n := n) (by rw [ascPochhammer_natDegree]; exact h)
  rw [alt_sum_eq_fwdDiff (ascPochhammer ℝ i).eval n y, hz, Pi.zero_apply, mul_zero]

/-- `Σ_k (-1)^k C(n,k) (y+k)_n = (-1)^n n!`. -/
lemma poch_alt_sum_self (n : ℕ) (y : ℝ) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ n).eval (y + k)
      = (-1) ^ n * (n ! : ℝ) := by
  have h := Polynomial.fwdDiff_iter_degree_eq_factorial (ascPochhammer ℝ n)
  rw [ascPochhammer_natDegree, (monic_ascPochhammer ℝ n).leadingCoeff, one_smul] at h
  rw [alt_sum_eq_fwdDiff (ascPochhammer ℝ n).eval n y, h]
  simp

/-- The inner sum of the Gram matrix as an alternating Pochhammer sum. -/
lemma inner_sum_eq (a : ℝ) (ha : -1 < a) (n i : ℕ) :
    ∑ j ∈ range (n + 1), lagC a n j * Real.Gamma (a + i + j + 1)
      = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ i).eval (a + 1 + k) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hx : 0 < a + 1 + j := by linarith
  have hG := Gamma_add_nat_eq hx i
  have hG0 : Real.Gamma (a + 1 + j) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [show a + (i : ℝ) + j + 1 = (a + 1 + j) + i by ring, hG, lagC,
    show a + (j : ℝ) + 1 = a + 1 + j by ring]
  have hinv : (Real.Gamma (a + 1 + j))⁻¹ * Real.Gamma (a + 1 + j) = 1 := inv_mul_cancel₀ hG0
  linear_combination ((-1 : ℝ) ^ j * (n.choose j : ℝ) * (ascPochhammer ℝ i).eval (a + 1 + j)) * hinv

/-! ### The Gram matrix with weight `y^a e^{-y}` -/

lemma lag_prod_expand (a : ℝ) (m n : ℕ) {y : ℝ} (hy : 0 < y) :
    y ^ a * Real.exp (-y) * (lag a m y * lag a n y)
      = ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
          lagC a m i * lagC a n j * (Real.exp (-y) * y ^ ((a + i + j + 1) - 1)) := by
  rw [lag, lag, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (a + i + j + 1) - 1 = a + (i : ℝ) + (j : ℝ) by ring, Real.rpow_add hy,
    Real.rpow_add hy, Real.rpow_natCast, Real.rpow_natCast]
  ring

lemma lag_term_integrable (a : ℝ) (ha : -1 < a) (m n i j : ℕ) :
    IntegrableOn (fun y : ℝ => lagC a m i * lagC a n j * (Real.exp (-y) * y ^ ((a + i + j + 1) - 1)))
      (Ioi 0) := by
  have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  have hj := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  exact (Real.GammaIntegral_convergent (by linarith : 0 < a + i + j + 1)).const_mul _

lemma integrableOn_lag_prod (a : ℝ) (ha : -1 < a) (m n : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ a * Real.exp (-y) * (lag a m y * lag a n y)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ?_ (fun y hy => (lag_prod_expand a m n hy).symm) measurableSet_Ioi
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    lag_term_integrable a ha m n i j

lemma gram_eq (a : ℝ) (ha : -1 < a) (m n : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ a * Real.exp (-y) * (lag a m y * lag a n y)
      = ∑ i ∈ range (m + 1), lagC a m i *
          ∑ j ∈ range (n + 1), lagC a n j * Real.Gamma (a + i + j + 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => lag_prod_expand a m n hy),
    integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
      lag_term_integrable a ha m n i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => lag_term_integrable a ha m n i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  have hj := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  rw [integral_const_mul, ← Real.Gamma_eq_integral (by linarith : 0 < a + i + j + 1)]
  ring

lemma gram_lt (a : ℝ) (ha : -1 < a) {m n : ℕ} (hmn : m < n) :
    ∫ y in Ioi (0 : ℝ), y ^ a * Real.exp (-y) * (lag a m y * lag a n y) = 0 := by
  rw [gram_eq a ha]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hin : i < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hmn
  rw [inner_sum_eq a ha, poch_alt_sum_lt hin, mul_zero]

/-- **Orthogonality of the Laguerre polynomials**, from scratch:
`∫₀^∞ y^a e^{-y} λ_m(y) λ_n(y) dy = δ_{mn} n!/Γ(n + a + 1)` for `a > -1`. -/
theorem lag_orthogonal (a : ℝ) (ha : -1 < a) (m n : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ a * Real.exp (-y) * (lag a m y * lag a n y)
      = if m = n then (n ! : ℝ) / Real.Gamma (a + n + 1) else 0 := by
  rcases lt_trichotomy m n with h | h | h
  · rw [if_neg h.ne, gram_lt a ha h]
  · rw [if_pos h, h]
    have hz : ∑ i ∈ range n, lagC a n i *
        ∑ j ∈ range (n + 1), lagC a n j * Real.Gamma (a + i + j + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [inner_sum_eq a ha, poch_alt_sum_lt (mem_range.mp hi), mul_zero]
    rw [gram_eq a ha, Finset.sum_range_succ, hz, zero_add, inner_sum_eq a ha, poch_alt_sum_self,
      lagC, Nat.choose_self, Nat.cast_one]
    have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((n ! : ℝ) / Real.Gamma (a + n + 1)) * h1
  · rw [if_neg h.ne']
    exact (setIntegral_congr_fun measurableSet_Ioi (fun y _ => by ring)).trans (gram_lt a ha h)

/-! ### Majorana's level functions -/

/-- `K_n = √(2^{2α} Γ(n + 2α) / n!)`. -/
def levelNorm (α : ℝ) (n : ℕ) : ℝ := Real.sqrt (2 ^ (2 * α) * Real.Gamma (n + 2 * α) / n !)

/-- Level `n` of Majorana's tower in `L²((0,∞), x^{1-2α} dx)`:
`ψ_n(x) = K_n x^{2α-1} e^{-x} λ_n(2x)` (`= N_n x^{2α-1} e^{-x} L_n^{(2α-1)}(2x)`). -/
def levelFun (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  levelNorm α n * x ^ (2 * α - 1) * Real.exp (-x) * lag (2 * α - 1) n (2 * x)

lemma levelFun_prod_eq (α : ℝ) (m n : ℕ) {x : ℝ} (hx : 0 < x) :
    levelFun α m x * levelFun α n x * x ^ (1 - 2 * α)
      = (levelNorm α m * levelNorm α n * (2 : ℝ) ^ (-(2 * α - 1))) *
        ((2 * x) ^ (2 * α - 1) * Real.exp (-(2 * x)) *
          (lag (2 * α - 1) m (2 * x) * lag (2 * α - 1) n (2 * x))) := by
  have hx2 : (2 * x) ^ (2 * α - 1) = (2 : ℝ) ^ (2 * α - 1) * x ^ (2 * α - 1) :=
    Real.mul_rpow (by norm_num) hx.le
  have hxx : x ^ (2 * α - 1) * x ^ (2 * α - 1) * x ^ (1 - 2 * α) = x ^ (2 * α - 1) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have he : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have h22 : (2 : ℝ) ^ (-(2 * α - 1)) * (2 : ℝ) ^ (2 * α - 1) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  rw [hx2, he]
  unfold levelFun
  set A := levelNorm α m
  set B := levelNorm α n
  set E := Real.exp (-x)
  set P := lag (2 * α - 1) m (2 * x)
  set Q := lag (2 * α - 1) n (2 * x)
  linear_combination (A * B * E * E * P * Q) * hxx
    - (A * B * E * E * P * Q * x ^ (2 * α - 1)) * h22

lemma integrableOn_levelFun_prod {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    IntegrableOn (fun x : ℝ => levelFun α m x * levelFun α n x * x ^ (1 - 2 * α)) (Ioi 0) := by
  have ha : -1 < 2 * α - 1 := by linarith
  have hg := integrableOn_lag_prod (2 * α - 1) ha m n
  rw [← zero_mul (2 : ℝ), ← integrableOn_Ioi_comp_mul_left_iff _ _ two_pos] at hg
  refine IntegrableOn.congr_fun ((hg.const_mul (levelNorm α m * levelNorm α n *
    (2 : ℝ) ^ (-(2 * α - 1))))) (fun x hx => ?_) measurableSet_Ioi
  rw [levelFun_prod_eq α m n hx, mul_comm x 2]

/-- **Majorana's level functions are orthonormal** in `L²((0,∞), x^{1-2α} dx)`, `α > 0`. -/
theorem levelFun_orthonormal {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), levelFun α m x * levelFun α n x * x ^ (1 - 2 * α)
      = if m = n then 1 else 0 := by
  have ha : -1 < 2 * α - 1 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => levelFun_prod_eq α m n hx),
    integral_const_mul,
    integral_comp_mul_left_Ioi (fun y => y ^ (2 * α - 1) * Real.exp (-y) *
      (lag (2 * α - 1) m y * lag (2 * α - 1) n y)) 0 two_pos, mul_zero,
    lag_orthogonal _ ha, smul_eq_mul]
  split_ifs with h
  · subst h
    have hn := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have hG : 0 < Real.Gamma (m + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    have hK : levelNorm α m * levelNorm α m = 2 ^ (2 * α) * Real.Gamma (m + 2 * α) / m ! :=
      Real.mul_self_sqrt (by positivity)
    have h2 : (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α - 1)) = 2 := by
      rw [← Real.rpow_add two_pos, show 2 * α + -(2 * α - 1) = (1 : ℝ) by ring, Real.rpow_one]
    rw [show 2 * α - 1 + (m : ℝ) + 1 = m + 2 * α by ring, hK]
    have hΓ : Real.Gamma (m + 2 * α) * (Real.Gamma (m + 2 * α))⁻¹ = 1 := mul_inv_cancel₀ hG.ne'
    have hF : (m ! : ℝ) * (m ! : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hf.ne'
    linear_combination (2⁻¹ * (Real.Gamma (m + 2 * α) * (Real.Gamma (m + 2 * α))⁻¹) *
      ((m ! : ℝ) * (m ! : ℝ)⁻¹)) * h2 + ((m ! : ℝ) * (m ! : ℝ)⁻¹) * hΓ + hF
  · simp

/-! ### The tower in `L²((0, ∞))` -/

/-- The measure `dx` on `(0, ∞)`; the weight `x^{1-2α}` is put into the vectors. -/
abbrev νpos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

lemma L2_norm_sq_eq' (F : Lp ℂ 2 νpos) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂νpos := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) F, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (F a)

/-- The level vector `x^{(1-2α)/2} ψ_n(x)` (complex-valued). -/
def levelVecFun (α : ℝ) (n : ℕ) (x : ℝ) : ℂ := ((levelFun α n x * x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ)

lemma rpow_half_sq {x : ℝ} (hx : 0 < x) (b : ℝ) : x ^ (b / 2) * x ^ (b / 2) = x ^ b := by
  rw [← Real.rpow_add hx]
  congr 1
  ring

lemma levelVecFun_mul (α : ℝ) (m n : ℕ) {x : ℝ} (hx : 0 < x) :
    conj (levelVecFun α m x) * levelVecFun α n x
      = ((levelFun α m x * levelFun α n x * x ^ (1 - 2 * α) : ℝ) : ℂ) := by
  simp only [levelVecFun, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul]
  congr 1
  have h := rpow_half_sq hx (1 - 2 * α)
  linear_combination (levelFun α m x * levelFun α n x) * h

lemma continuousOn_lag (a : ℝ) (n : ℕ) : Continuous (lag a n) := by
  unfold lag
  fun_prop

lemma continuousOn_levelVecFun (α : ℝ) (n : ℕ) : ContinuousOn (levelVecFun α n) (Ioi 0) := by
  have hl : Continuous fun x : ℝ => lag (2 * α - 1) n (2 * x) :=
    (continuousOn_lag _ n).comp (continuous_const.mul continuous_id)
  have h1 : ContinuousOn (fun x : ℝ => x ^ (2 * α - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * α) / 2)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have he : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
  have h : ContinuousOn (fun x : ℝ => levelFun α n x * x ^ ((1 - 2 * α) / 2)) (Ioi 0) := by
    unfold levelFun
    exact (((continuousOn_const.mul h1).mul he.continuousOn).mul hl.continuousOn).mul h2
  exact Complex.continuous_ofReal.comp_continuousOn h

lemma memLp_levelVecFun {α : ℝ} (hα : 0 < α) (n : ℕ) : MemLp (levelVecFun α n) 2 νpos := by
  have hm : AEStronglyMeasurable (levelVecFun α n) νpos :=
    (continuousOn_levelVecFun α n).aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine IntegrableOn.congr_fun (integrableOn_levelFun_prod hα n n) (fun x hx => ?_)
    measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  have h := levelVecFun_mul α n n hx0
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, h]

/-- The level vectors as elements of `L²((0, ∞))`. -/
def levelVec {α : ℝ} (hα : 0 < α) (n : ℕ) : Lp ℂ 2 νpos := (memLp_levelVecFun hα n).toLp _

/-- **The concrete tower is an orthonormal family** in `L²((0, ∞))`. -/
theorem levelVec_orthonormal {α : ℝ} (hα : 0 < α) : Orthonormal ℂ (levelVec hα) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hm := (memLp_levelVecFun hα m).coeFn_toLp
  have hn := (memLp_levelVecFun hα n).coeFn_toLp
  have hpos : ∀ᵐ x ∂νpos, 0 < x := ae_restrict_mem measurableSet_Ioi
  calc ∫ x, ⟪(levelVec hα m : ℝ → ℂ) x, (levelVec hα n : ℝ → ℂ) x⟫_ℂ ∂νpos
      = ∫ x, ((levelFun α m x * levelFun α n x * x ^ (1 - 2 * α) : ℝ) : ℂ) ∂νpos := by
        refine integral_congr_ae ?_
        filter_upwards [hm, hn, hpos] with x h1 h2 hx
        rw [levelVec, levelVec, h1, h2, RCLike.inner_apply', levelVecFun_mul α m n hx]
    _ = ((∫ x in Ioi (0 : ℝ), levelFun α m x * levelFun α n x * x ^ (1 - 2 * α) : ℝ) : ℂ) :=
        integral_ofReal
    _ = if m = n then 1 else 0 := by
        rw [levelFun_orthonormal hα m n]
        split_ifs <;> simp

/-! ### The tower bound with no identification hypothesis -/

/-- The weighted vector `x^{(1-2α)/2} f_χ(x)`. -/
def fVecFun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (α : ℝ) (x : ℝ) : ℂ :=
  ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * fM χ x

lemma norm_fVecFun_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (α : ℝ) {x : ℝ}
    (hx : 0 < x) : ‖fVecFun χ α x‖ ^ 2 = ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
  rw [fVecFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), mul_pow,
    sq (x ^ ((1 - 2 * α) / 2)), rpow_half_sq hx]
  ring

lemma memLp_fVecFun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) : MemLp (fVecFun χ α) 2 νpos := by
  have hc : ContinuousOn (fVecFun χ α) (Ioi 0) := by
    have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * α) / 2)) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    exact (Complex.continuous_ofReal.comp_continuousOn h2).mul (continuousOn_fM χ)
  have hm : AEStronglyMeasurable (fVecFun χ α) νpos := hc.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact IntegrableOn.congr_fun (integrableOn_fM_of_GRH χ hχ hGRH hα)
    (fun x hx => (norm_fVecFun_sq χ α hx).symm) measurableSet_Ioi

/-- The tower coefficient `c_m = ∫₀^∞ ψ_m(x) f_χ(x) x^{1-2α} dx`. -/
def towerCoeff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (levelFun α m x : ℂ) * fM χ x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

/-- **Majorana's tower bounds the counterterm, with no identification hypothesis.** Under GRH, for
`α ∈ (3/4, 1)` and every finite level `n`, `Σ_{m<n} |c_m|² ≤ C(α)`, where `c_m` are the
coefficients of `f_χ = M_χ - e^{-x}/L(1, χ)` in Majorana's concrete Laguerre basis. -/
theorem tower_sum_le_counterterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ counterterm χ α := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hF := memLp_fVecFun χ hχ hGRH hα
  set v : Lp ℂ 2 νpos := hF.toLp _ with hv
  have hnorm : ‖v‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
    rw [L2_norm_sq_eq']
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [hv, h1, norm_fVecFun_sq χ α hx]
  have hB := tower_bessel_le_counterterm χ hχ hGRH hα (levelVec_orthonormal hα0) v hnorm n
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hB
  congr 2
  rw [L2.inner_def, towerCoeff]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levelVecFun hα0 m).coeFn_toLp, hF.coeFn_toLp,
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
  have hx0 : (0 : ℝ) < x := hx
  have h : ((x ^ (1 - 2 * α) : ℝ) : ℂ)
      = ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) * ((x ^ ((1 - 2 * α) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, rpow_half_sq hx0]
  rw [levelVec, h1, hv, h2, RCLike.inner_apply', levelVecFun, fVecFun, Complex.conj_ofReal, h,
    Complex.ofReal_mul]
  ring

end RiemannLab
