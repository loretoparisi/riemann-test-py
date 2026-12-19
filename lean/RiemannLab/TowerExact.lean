import RiemannLab.MajoranaBasis

/-!
# Exact Laplace coefficients of Majorana's tower

With `a = 2α - 1` and the unnormalised Laguerre polynomials `λ_m = lag a m` of `MajoranaBasis.lean`,
the Laplace transform of `λ_m(2x)` is a finite Γ-binomial sum:

    ∫₀^∞ e^{-sx} λ_m(2x) dx = m!/Γ(m+a+1) · (1/s) · Σ_{i ≤ m} b_i (-q)^{m-i},   q = 2/s - 1,

where `b_i = Γ(a+i)/(Γ(a) i!) = (a)_i / i!` (`bb`). With `D_m(q) = (1+q) Σ_{i ≤ m} b_i (-q)^{m-i}`
(`Dm`) and `d_k = b_{m-k} - b_{m-k+1}` (`dd`), summation by parts gives

    D_m(q) - D_m(1) = Σ_{k=1}^m d_k (-1)^k (q^k - 1) + (-1)^m (q^{m+1} - 1).

This is step L1/L3/L4/L7 of the tail-rate route (Step 3): the tower coefficient of `e^{-λx}` is
`(N_m/2) D_m(q)` with `q = (1-λ)/(1+λ)`.

**Proved here (no `sorry`).**

* `integral_pow_mul_exp_neg_mul`: `∫₀^∞ x^j e^{-sx} dx = j!/s^{j+1}` for `s > 0`.
* `bb_pascal`: the Pascal rule `b^{(x+1)}_{k+1} = b^{(x+1)}_k + b^{(x)}_{k+1}` for Γ-binomials.
* `sum_neg_pow_bb_eq`: the polynomial identity
  `Σ_{j ≤ m} (-t)^j b^{(a+j+1)}_{m-j} = Σ_{i ≤ m} b^{(a)}_i (1-t)^{m-i}`, by induction on `m`
  (generalising `a`).
* `lag_exp_integral` (L1): the Laplace transform formula above, for `a > 0`, `s > 0`.
* `Dm_eq`, `Dm_sub_eq` (L3): the summation-by-parts form of `D_m`.
* `bb_pos`, `bb_succ`, `bb_le_one`, `bb_succ_le`, `dd_nonneg`, `sum_dd_eq`, `sum_dd_le_one` (L4):
  for `0 < a ≤ 1` the `b_i` are in `(0, 1]` and decreasing, so `d_k ≥ 0` and `Σ_k d_k = 1 - b_m ≤ 1`.
* `factorial_div_Gamma_le`, `levelNorm_sq_le` (L7): `m!/Γ(m+a+1) ≤ (m+a)^{-a}` for `0 < a ≤ 1`
  (log-convexity of Γ), hence `N_m² = 2^{2α} m!/Γ(m+2α) ≤ 2^{2α} (m+a)^{-a}` for `α ∈ (1/2, 1]`.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

/-! ### Γ-binomials -/

/-- The Γ-binomial `b^{(a)}_i = Γ(a + i)/(Γ(a) i!) = (a)_i / i!`. -/
def bb (a : ℝ) (i : ℕ) : ℝ := Real.Gamma (a + i) / (Real.Gamma a * i !)

/-- `D_m(q) = (1 + q) Σ_{i ≤ m} b_i (-q)^{m-i}`. -/
def Dm (a : ℝ) (m : ℕ) (q : ℝ) : ℝ := (1 + q) * ∑ i ∈ range (m + 1), bb a i * (-q) ^ (m - i)

/-- `d_k = b_{m-k} - b_{m-k+1}`. -/
def dd (a : ℝ) (m k : ℕ) : ℝ := bb a (m - k) - bb a (m - k + 1)

/-- The polynomial `P^{(a)}_m(u) = Σ_{i ≤ m} b^{(a)}_i u^{m-i}`. -/
def bbPoly (a : ℝ) (m : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range (m + 1), bb a i * u ^ (m - i)

lemma bb_zero {a : ℝ} (ha : 0 < a) : bb a 0 = 1 := by
  have := (Real.Gamma_pos_of_pos ha).ne'
  simp [bb, this]

lemma bb_one {a : ℝ} (ha : 0 < a) : bb a 1 = a := by
  have := (Real.Gamma_pos_of_pos ha).ne'
  simp only [bb, Nat.cast_one, Nat.factorial_one, mul_one, Real.Gamma_add_one ha.ne']
  field_simp

lemma bb_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < bb a i := by
  have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos ha) (by exact_mod_cast Nat.factorial_pos i))

/-- `b_{i+1} = b_i (a + i)/(i + 1)`. -/
lemma bb_succ {a : ℝ} (ha : 0 < a) (i : ℕ) : bb a (i + 1) = bb a i * (a + i) / (i + 1) := by
  have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  have hG : Real.Gamma (a + ↑(i + 1)) = (a + i) * Real.Gamma (a + i) := by
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by linarith)]
  have h0 := (Real.Gamma_pos_of_pos ha).ne'
  have hf : ((i + 1)! : ℝ) = (i + 1) * i ! := by push_cast [Nat.factorial_succ]; ring
  have hf0 : (i ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  rw [bb, bb, hG, hf]
  field_simp

/-- **Pascal's rule** for Γ-binomials: `b^{(x+1)}_{k+1} = b^{(x+1)}_k + b^{(x)}_{k+1}`, `x > 0`. -/
lemma bb_pascal {x : ℝ} (hx : 0 < x) (k : ℕ) :
    bb (x + 1) (k + 1) = bb (x + 1) k + bb x (k + 1) := by
  have hk := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hG0 := (Real.Gamma_pos_of_pos hx).ne'
  have h1 : Real.Gamma (x + 1 + ↑(k + 1)) = (x + k + 1) * Real.Gamma (x + k + 1) := by
    rw [show x + 1 + ((k + 1 : ℕ) : ℝ) = (x + k + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have h2 : Real.Gamma (x + 1 + k) = Real.Gamma (x + k + 1) := by ring_nf
  have h3 : Real.Gamma (x + ↑(k + 1)) = Real.Gamma (x + k + 1) := by push_cast; ring_nf
  have hf : ((k + 1)! : ℝ) = (k + 1) * k ! := by push_cast [Nat.factorial_succ]; ring
  have hf0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [bb, bb, bb, h1, h2, h3, hf, Real.Gamma_add_one hx.ne']
  field_simp
  ring

lemma bbPoly_zero {a : ℝ} (ha : 0 < a) (u : ℝ) : bbPoly a 0 u = 1 := by
  simp [bbPoly, bb_zero ha]

lemma bbPoly_succ (a : ℝ) (m : ℕ) (u : ℝ) :
    bbPoly a (m + 1) u = u * bbPoly a m u + bb a (m + 1) := by
  rw [bbPoly, bbPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
  ring

/-- `P^{(a)}_{m+1}(u) = b^{(a+1)}_{m+1} + (u - 1) P^{(a+1)}_m(u)`. -/
lemma bbPoly_succ_shift {a : ℝ} (ha : 0 < a) (m : ℕ) (u : ℝ) :
    bbPoly a (m + 1) u = bb (a + 1) (m + 1) + (u - 1) * bbPoly (a + 1) m u := by
  have ha1 : 0 < a + 1 := by linarith
  induction m with
  | zero =>
    rw [bbPoly_succ, bbPoly_zero ha, bbPoly_zero ha1, zero_add, bb_one ha, bb_one ha1]
    ring
  | succ m ih =>
    rw [bbPoly_succ a (m + 1), ih, bbPoly_succ (a + 1) m, bb_pascal ha (m + 1)]
    ring

/-- The polynomial identity behind `lag_exp_integral`:
`Σ_{j ≤ m} (-t)^j b^{(a+j+1)}_{m-j} = Σ_{i ≤ m} b^{(a)}_i (1-t)^{m-i}`. -/
lemma sum_neg_pow_bb_eq (m : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∑ j ∈ range (m + 1), (-t) ^ j * bb (a + j + 1) (m - j) = bbPoly a m (1 - t) := by
  induction m generalizing a with
  | zero => simp [bbPoly_zero ha, bb_zero (by linarith : 0 < a + 1)]
  | succ m ih =>
    have ha1 : 0 < a + 1 := by linarith
    rw [Finset.sum_range_succ', bbPoly_succ_shift ha, ← ih ha1, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show a + ((j + 1 : ℕ) : ℝ) + 1 = a + 1 + j + 1 by push_cast; ring,
      show m + 1 - (j + 1) = m - j by omega, pow_succ]
    ring

/-! ### L1: the Laplace transform of `λ_m(2x)` -/

lemma integral_pow_mul_exp_neg_mul (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ j * Real.exp (-(s * x)) = j ! / s ^ (j + 1) := by
  have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hs
  rw [add_sub_cancel_right, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Nat.cast_succ, Real.Gamma_nat_eq_factorial] at key
  simp_rw [Real.rpow_natCast] at key
  rw [key, one_div_pow]
  ring

lemma integrableOn_pow_mul_exp_neg_mul (j : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ j * Real.exp (-(s * x))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp_neg_mul j hs]
  positivity

lemma exp_mul_lag_eq (a s : ℝ) (m : ℕ) (x : ℝ) :
    Real.exp (-(s * x)) * lag a m (2 * x)
      = ∑ j ∈ range (m + 1), lagC a m j * 2 ^ j * (x ^ j * Real.exp (-(s * x))) := by
  rw [lag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

/-- **L1.** For `a > 0`, `s > 0`:
`∫₀^∞ e^{-sx} λ_m(2x) dx = m!/Γ(m+a+1) · (1/s) · Σ_{i ≤ m} b_i (-q)^{m-i}`, `q = 2/s - 1`. -/
theorem lag_exp_integral {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * lag a m (2 * x)
      = (m ! / Real.Gamma (m + a + 1)) * (1 / s) *
          ∑ i ∈ range (m + 1), bb a i * (-(2 / s - 1)) ^ (m - i) := by
  simp_rw [exp_mul_lag_eq]
  rw [integral_finsetSum _ fun j _ => (integrableOn_pow_mul_exp_neg_mul j hs).const_mul _]
  simp_rw [integral_const_mul, integral_pow_mul_exp_neg_mul _ hs]
  have hP := sum_neg_pow_bb_eq m ha (2 / s)
  rw [bbPoly, show 1 - 2 / s = -(2 / s - 1) by ring] at hP
  rw [← hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by have := mem_range.mp hj; omega⟩
  have hj0 := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hk0 := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hGj := (Real.Gamma_pos_of_pos (by linarith : 0 < a + j + 1)).ne'
  have hGm := (Real.Gamma_pos_of_pos (by linarith : 0 < ((j + k : ℕ) : ℝ) + a + 1)).ne'
  have hfj : (j ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hfk : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hfac : ((j + k)! : ℝ) = ((j + k).choose j : ℝ) * j ! * k ! := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  have hG : Real.Gamma (a + j + 1 + ↑(j + k - j)) = Real.Gamma (((j + k : ℕ) : ℝ) + a + 1) := by
    rw [Nat.add_sub_cancel_left]; push_cast; ring_nf
  rw [bb, hG, lagC, hfac, Nat.add_sub_cancel_left, neg_pow (2 / s), div_pow (2 : ℝ) s]
  field_simp
  ring

/-! ### L3: summation by parts -/

/-- Abel summation for `(1 + q) Σ_k e_k (-q)^k`. -/
lemma one_add_mul_sum_neg_pow (e : ℕ → ℝ) (q : ℝ) (m : ℕ) :
    (1 + q) * ∑ k ∈ range (m + 1), e k * (-q) ^ k
      = e 0 + ∑ k ∈ Icc 1 m, (e k - e (k - 1)) * (-q) ^ k - e m * (-q) ^ (m + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Icc_succ_top (by omega),
      Nat.add_sub_cancel, pow_succ (-q) (m + 1)]
    ring

lemma sum_range_reflect' (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), f (m - i) = ∑ k ∈ range (m + 1), f k := by
  simpa using Finset.sum_range_reflect f (m + 1)

/-- `D_m(q) = b_m + Σ_{k=1}^m d_k (-q)^k + (-1)^m q^{m+1}`. -/
lemma Dm_eq {a : ℝ} (ha : 0 < a) (m : ℕ) (q : ℝ) :
    Dm a m q = bb a m + ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k * q ^ k + (-1) ^ m * q ^ (m + 1) := by
  have h := one_add_mul_sum_neg_pow (fun k => bb a (m - k)) q m
  rw [Dm]
  have hr' : ∑ i ∈ range (m + 1), bb a i * (-q) ^ (m - i)
      = ∑ k ∈ range (m + 1), bb a (m - k) * (-q) ^ k := by
    rw [← sum_range_reflect' (fun k => bb a (m - k) * (-q) ^ k) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [hr', h, Nat.sub_zero, Nat.sub_self, bb_zero ha]
  have hs : ∑ k ∈ Icc 1 m, (bb a (m - k) - bb a (m - (k - 1))) * (-q) ^ k
      = ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k * q ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [dd, show m - (k - 1) = m - k + 1 by omega, neg_pow]
    ring
  rw [hs, neg_pow q (m + 1), pow_succ (-1 : ℝ) m]
  ring

/-- **L3.** `D_m(q) - D_m(1) = Σ_{k=1}^m d_k (-1)^k (q^k - 1) + (-1)^m (q^{m+1} - 1)`. -/
theorem Dm_sub_eq {a : ℝ} (ha : 0 < a) (m : ℕ) (q : ℝ) :
    Dm a m q - Dm a m 1
      = ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k * (q ^ k - 1) + (-1) ^ m * (q ^ (m + 1) - 1) := by
  rw [Dm_eq ha, Dm_eq ha]
  simp only [one_pow, mul_one, mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### L4: the Γ-binomials for `0 < a ≤ 1` -/

lemma bb_succ_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (i : ℕ) : bb a (i + 1) ≤ bb a i := by
  have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  rw [bb_succ ha, mul_div_assoc]
  refine mul_le_of_le_one_right (bb_pos ha i).le ?_
  rw [div_le_one (by linarith)]
  linarith

lemma bb_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (i : ℕ) : bb a i ≤ 1 := by
  induction i with
  | zero => rw [bb_zero ha]
  | succ i ih => exact (bb_succ_le ha ha1 i).trans ih

lemma dd_nonneg {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (m k : ℕ) : 0 ≤ dd a m k :=
  sub_nonneg.mpr (bb_succ_le ha ha1 (m - k))

lemma sum_Icc_one_reflect (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Icc 1 m, f (m - k) = ∑ j ∈ range m, f j := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, Finset.sum_range_succ', ← ih]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have := (Finset.mem_Icc.mp hk).2
    rw [show m + 1 - k = m - k + 1 by omega]

/-- Telescoping: `Σ_{k=1}^m d_k = 1 - b_m`. -/
lemma sum_dd_eq {a : ℝ} (ha : 0 < a) (m : ℕ) : ∑ k ∈ Icc 1 m, dd a m k = 1 - bb a m := by
  rw [← bb_zero ha, ← Finset.sum_range_sub' (fun j => bb a j) m]
  exact sum_Icc_one_reflect (fun j => bb a j - bb a (j + 1)) m

lemma sum_dd_le_one {a : ℝ} (ha : 0 < a) (m : ℕ) : ∑ k ∈ Icc 1 m, dd a m k ≤ 1 := by
  rw [sum_dd_eq ha]
  linarith [bb_pos ha m]

/-! ### L7: the level norms -/

/-- `m!/Γ(m + a + 1) ≤ (m + a)^{-a}` for `0 < a ≤ 1`, by log-convexity of `Γ`. -/
lemma factorial_div_Gamma_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    (m ! : ℝ) / Real.Gamma (m + a + 1) ≤ ((m : ℝ) + a) ^ (-a) := by
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hma : 0 < (m : ℝ) + a := by linarith
  have hG : Real.Gamma (m + a + 1) = ((m : ℝ) + a) * Real.Gamma (m + a) :=
    Real.Gamma_add_one hma.ne'
  have hGpos : 0 < Real.Gamma (m + a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG'pos : 0 < Real.Gamma (m + a) := Real.Gamma_pos_of_pos hma
  rw [div_le_iff₀ hGpos]
  rcases ha1.lt_or_eq with ha1 | rfl
  · have hlc := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := m + a + 1) (t := m + a)
      (a := 1 - a) (b := a) (by linarith) hma (by linarith) ha (by ring)
    rw [show (1 - a) * ((m : ℝ) + a + 1) + a * (m + a) = (m : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial] at hlc
    refine hlc.trans (le_of_eq ?_)
    have hG' : Real.Gamma (m + a) = Real.Gamma (m + a + 1) / ((m : ℝ) + a) := by
      rw [hG]; field_simp
    rw [hG', Real.div_rpow hGpos.le hma.le, Real.rpow_neg hma.le, mul_div_assoc', ←
      Real.rpow_add hGpos, show 1 - a + a = 1 by ring, Real.rpow_one]
    field_simp
  · rw [Real.rpow_neg hma.le, Real.rpow_one, hG, show (m : ℝ) + 1 = (m + 0 : ℕ) + 1 by simp,
      Real.Gamma_nat_eq_factorial]
    have hm1 : (0 : ℝ) < m + 1 := by linarith
    field_simp
    simp

/-- **L7.** For `α ∈ (1/2, 1]`, `a = 2α - 1`, the normalising constant `N_m = K_m m!/Γ(m+2α)`
satisfies `N_m² = 2^{2α} m!/Γ(m+2α) ≤ 2^{2α} (m + a)^{-a}`. -/
theorem levelNorm_sq_le {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (m : ℕ) :
    (levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))) ^ 2
      ≤ 2 ^ (2 * α) * ((m : ℝ) + (2 * α - 1)) ^ (-(2 * α - 1)) := by
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hGpos : 0 < Real.Gamma (m + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have h2 : (0 : ℝ) < 2 ^ (2 * α) := by positivity
  have hK : levelNorm α m ^ 2 = 2 ^ (2 * α) * Real.Gamma (m + 2 * α) / m ! := by
    rw [levelNorm, Real.sq_sqrt (by positivity)]
  have hN : (levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))) ^ 2
      = 2 ^ (2 * α) * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) := by
    rw [mul_pow, hK]
    field_simp
  have hb := factorial_div_Gamma_le (a := 2 * α - 1) (by linarith) (by linarith) m
  rw [show (m : ℝ) + (2 * α - 1) + 1 = m + 2 * α by ring] at hb
  rw [hN]
  exact mul_le_mul_of_nonneg_left hb h2.le

end RiemannLab
