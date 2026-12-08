import RiemannLab.TowerBlowupMult
import RiemannLab.TailComparison

/-!
# The cutoff laws for zeros of any multiplicity

`CutoffLaw.lean` and `TailComparison.lean` prove the x-side and tower cutoff laws for simple zeros,
with the normalisation `h X^{2h}`, `h = α − 3/4`. If the zeros of `L(s, χ)` have multiplicity at
most `K`, the zero terms carry powers `(log x)^j`, `j < K`, and the tail
`∫_X^∞ (log x)^{2K-2} x^{-1-2h} dx = X^{-2h} ((2K-2)!/(2h)^{2K-1}) e_{2K-2}(2h log X)` brings the
truncated exponential `e_m(u) = Σ_{j ≤ m} u^j/j!` (`expTrunc`). The laws become

    h^{2K-1} X^{2h} ∫_X^∞ |f_χ|² x^{1-2α} dx / e_{2K-2}(2h log X) → blowupConst χ K

uniformly in `X ≥ 1` (`xcutoff_law_mult`), and for the Majorana tower, uniformly in `n ≥ 1`,

    h^{2K-1} (2n)^{2h} (C(α) − Σ_{m<n} |c_m(α)|²) ≤ (blowupConst χ K + ε) e_{2K-2}(2h log 2n)

(`tower_cutoff_law_mult`). For `K = 1`, `e_0 = 1` and these are `xcutoff_law` and `tower_cutoff_law`.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Nat

noncomputable section

namespace RiemannLab

/-! ### The truncated exponential -/

/-- `e_m(u) = Σ_{j ≤ m} u^j / j!`. -/
def expTrunc (m : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range (m + 1), u ^ j / (j ! : ℝ)

lemma pow_div_le_expTrunc {m k : ℕ} (hk : k ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k / (k ! : ℝ) ≤ expTrunc m u :=
  Finset.single_le_sum (f := fun j => u ^ j / (j ! : ℝ)) (fun j _ => by positivity)
    (Finset.mem_range.mpr (by omega))

lemma one_le_expTrunc (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ expTrunc m u := by
  have := pow_div_le_expTrunc (m := m) (k := 0) (Nat.zero_le _) hu
  simpa using this

lemma expTrunc_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < expTrunc m u :=
  lt_of_lt_of_le one_pos (one_le_expTrunc m hu)

lemma choose_mul_factorial_eq {m j : ℕ} (hj : j ≤ m) :
    ((m.choose j : ℝ) * (j ! : ℝ)) * ((m - j) ! : ℝ) = (m ! : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hj
  exact_mod_cast h

/-- `(1 + u)^m ≤ m! e_m(u)` for `u ≥ 0`. -/
lemma one_add_pow_le_expTrunc (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ m ≤ (m ! : ℝ) * expTrunc m u := by
  rw [add_comm, add_pow, expTrunc, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [one_pow, mul_one]
  have hc := choose_mul_factorial_eq hj'
  have hjf : (0:ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have hkf : (1:ℝ) ≤ (m - j) ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcm : (m.choose j : ℝ) * (j ! : ℝ) ≤ (m ! : ℝ) := by
    rw [← hc]
    exact le_mul_of_one_le_right (by positivity) hkf
  rw [mul_div_assoc', le_div_iff₀ hjf]
  calc u ^ j * (m.choose j : ℝ) * (j ! : ℝ) = u ^ j * ((m.choose j : ℝ) * (j ! : ℝ)) := by ring
    _ ≤ u ^ j * (m ! : ℝ) := mul_le_mul_of_nonneg_left hcm (by positivity)
    _ = _ := by ring

/-- `Σ_{j ≤ m} C(m,j) j! L^{m-j} / (2h)^{j+1} = (m!/(2h)^{m+1}) e_m(2hL)`. -/
lemma sum_choose_div_eq_expTrunc (m : ℕ) (L : ℝ) {h : ℝ} (hh : 0 < h) :
    ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℝ) * (j ! : ℝ)) * L ^ (m - j) / (2 * h) ^ (j + 1)
      = (m ! : ℝ) / (2 * h) ^ (m + 1) * expTrunc m (2 * h * L) := by
  rw [expTrunc, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by omega⟩
  have e1 : j + k + 1 - 1 - j = k := by omega
  have e2 : j + k - j = k := by omega
  rw [e1]
  have hc := choose_mul_factorial_eq (m := j + k) (j := j) (by omega)
  rw [e2] at hc
  have hkf : (0:ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0:ℝ) < 2 * h := by linarith
  rw [e2, ← hc]
  field_simp
  ring

/-! ### The tail of `(log x)^m x^w` -/

/-- `∫_X^∞ (log x)^m x^w dx = X^{w+1} Σ_{j ≤ m} C(m,j) j! (log X)^{m-j} / (-(w+1))^{j+1}` for
`Re w < -1`, `X ≥ 1`. -/
lemma integral_Ioi_log_pow_cpow (m : ℕ) {w : ℂ} (hw : w.re < -1) {X : ℝ} (hX : 1 ≤ X) :
    ∫ x in Ioi X, (Real.log x : ℂ) ^ m * (x : ℂ) ^ w =
      (X : ℂ) ^ (w + 1) * ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℂ) * (j ! : ℂ)) * (Real.log X : ℂ) ^ (m - j) / (-(w + 1)) ^ (j + 1) := by
  have hX0 : 0 < X := by linarith
  have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX0.ne'
  have h : X • ∫ y in Ioi (1:ℝ), (Real.log (X * y) : ℂ) ^ m * ((X * y : ℝ) : ℂ) ^ w =
      ∫ x in Ioi X, (Real.log x : ℂ) ^ m * (x : ℂ) ^ w := by
    simpa only [mul_one] using
      integral_comp_mul_left_Ioi' (fun x : ℝ => (Real.log x : ℂ) ^ m * (x : ℂ) ^ w) 1 hX0
  rw [← h]
  have hpt : ∀ y ∈ Ioi (1:ℝ), (Real.log (X * y) : ℂ) ^ m * ((X * y : ℝ) : ℂ) ^ w =
      ∑ j ∈ Finset.range (m + 1), ((X : ℂ) ^ w * ((m.choose j : ℂ) * (Real.log X : ℂ) ^ (m - j))) *
        ((Real.log y : ℂ) ^ j * (y : ℂ) ^ w) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_trans one_pos hy
    rw [Real.log_mul hX0.ne' hy0.ne', ofReal_add, add_comm, add_pow, ofReal_mul,
      mul_cpow_ofReal_nonneg hX0.le hy0.le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_finsetSum _ (fun j _ => (integrableOn_log_pow_cpow j hw).const_mul _)]
  have hint : ∀ j ∈ Finset.range (m + 1),
      ∫ y in Ioi (1:ℝ), ((X : ℂ) ^ w * ((m.choose j : ℂ) * (Real.log X : ℂ) ^ (m - j))) *
        ((Real.log y : ℂ) ^ j * (y : ℂ) ^ w) =
      ((X : ℂ) ^ w * ((m.choose j : ℂ) * (Real.log X : ℂ) ^ (m - j))) *
        ((j ! : ℂ) / (-(w + 1)) ^ (j + 1)) := fun j _ => by
    rw [integral_const_mul, integral_log_pow_cpow j hw]
  rw [Finset.sum_congr rfl hint, Complex.real_smul, cpow_add _ _ hXc, cpow_one, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The phase-uniform relative mean value -/

section UniformL

open scoped Classical

set_option linter.unusedSectionVars false

variable {κ : Type*} {c s : κ → ℂ} {n : κ → ℕ}

/-- The denominator `-(s_a + conj s_b + 2 - 2α)`, with real part `2(α − 3/4)`. -/
def denL (s : κ → ℂ) (α : ℝ) (p : κ × κ) : ℂ :=
  -(s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1)

/-- The normalised tail of the `(a, b)` term:
`h^{2K-1} X^{2h} ∫_X^∞ (log x)^{n_a+n_b} x^{s_a + conj s_b + 1 - 2α} dx / e_{2K-2}(2h log X)`. -/
def TermX (K : ℕ) (s : κ → ℂ) (n : κ → ℕ) (α X : ℝ) (p : κ × κ) : ℂ :=
  (((α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
      expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) : ℝ) : ℂ) *
    ((X : ℂ) ^ (s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1) *
      ∑ j ∈ Finset.range (n p.1 + n p.2 + 1),
        (((n p.1 + n p.2).choose j : ℂ) * (j ! : ℂ)) * (Real.log X : ℂ) ^ (n p.1 + n p.2 - j) /
          (denL s α p) ^ (j + 1))

/-- An `X`-free bound for `TermX`. -/
def Ebd (K : ℕ) (s : κ → ℂ) (n : κ → ℕ) (α : ℝ) (p : κ × κ) : ℝ :=
  ∑ j ∈ Finset.range (n p.1 + n p.2 + 1), ((n p.1 + n p.2) ! : ℝ) * (α - 3 / 4) ^ (2 * K - 1) /
    ((2 * (α - 3 / 4)) ^ (n p.1 + n p.2 - j) * ‖denL s α p‖ ^ (j + 1))

lemma two_mul_le_norm_denL (hs : ∀ a, (s a).re = -1 / 4) (α : ℝ) (p : κ × κ) :
    2 * (α - 3 / 4) ≤ ‖denL s α p‖ := by
  have h1 := Complex.re_le_norm (denL s α p)
  rw [denL, re_den hs] at h1
  exact h1

lemma Ebd_nonneg (hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : κ × κ) :
    0 ≤ Ebd (K := K) s n α p := by
  have h0 : 0 < α - 3 / 4 := by linarith
  exact Finset.sum_nonneg fun j _ => by positivity

lemma norm_TermX_le {K : ℕ} (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K) {α : ℝ}
    (hα : 3 / 4 < α) {X : ℝ} (hX : 1 ≤ X) (p : κ × κ) :
    ‖TermX K s n α X p‖ ≤ Ebd K s n α p := by
  have hX0 : 0 < X := by linarith
  set h := α - 3 / 4 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  set L := Real.log X with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hX
  set m := n p.1 + n p.2 with hm
  have hmK : m ≤ 2 * K - 2 := by have := hn p.1; have := hn p.2; omega
  set e := expTrunc (2 * K - 2) (2 * h * L) with he
  have he0 : 0 < e := expTrunc_pos _ (by positivity)
  set d := denL s α p with hd
  have hdn : 2 * h ≤ ‖d‖ := two_mul_le_norm_denL hs α p
  have hd0 : 0 < ‖d‖ := lt_of_lt_of_le (by linarith) hdn
  -- the modulus of `X^{w+1}`
  have hXw : ‖(X : ℂ) ^ (s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1)‖ =
      X ^ (-(2 * h)) := by
    rw [norm_cpow_eq_rpow_re_of_pos hX0]
    congr 1
    have := re_den hs α p
    rw [neg_re] at this
    linarith
  have hXX : X ^ (2 * h) * X ^ (-(2 * h)) = 1 := by
    rw [← Real.rpow_add hX0, add_neg_cancel, Real.rpow_zero]
  have hpre : ‖(((h ^ (2 * K - 1) * X ^ (2 * h) / e : ℝ)) : ℂ)‖ = h ^ (2 * K - 1) * X ^ (2 * h) / e := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- termwise
  have hterm : ∀ j ∈ Finset.range (m + 1),
      h ^ (2 * K - 1) / e * ‖((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ ≤
        (m ! : ℝ) * h ^ (2 * K - 1) / ((2 * h) ^ (m - j) * ‖d‖ ^ (j + 1)) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc := choose_mul_factorial_eq hj'
    have hkf : (0:ℝ) < ((m - j) ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hu := pow_div_le_expTrunc (m := 2 * K - 2) (k := m - j) (by omega)
      (show 0 ≤ 2 * h * L by positivity)
    rw [← he] at hu
    have key : ((m.choose j : ℝ) * (j ! : ℝ)) * L ^ (m - j) * (2 * h) ^ (m - j) ≤ (m ! : ℝ) * e := by
      rw [← hc]
      have : (2 * h * L) ^ (m - j) ≤ e * ((m - j) ! : ℝ) := by
        rwa [div_le_iff₀ hkf] at hu
      calc (m.choose j : ℝ) * (j ! : ℝ) * L ^ (m - j) * (2 * h) ^ (m - j)
          = (m.choose j : ℝ) * (j ! : ℝ) * (2 * h * L) ^ (m - j) := by ring
        _ ≤ (m.choose j : ℝ) * (j ! : ℝ) * (e * ((m - j) ! : ℝ)) := by gcongr
        _ = _ := by ring
    have hnorm : ‖((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ =
        ((m.choose j : ℝ) * (j ! : ℝ)) * L ^ (m - j) / ‖d‖ ^ (j + 1) := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hL0, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnorm]
    have hp0 : 0 < (2 * h) ^ (m - j) := by positivity
    have hq0 : 0 < ‖d‖ ^ (j + 1) := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos he0 hq0) (mul_pos hp0 hq0)]
    have hH : 0 ≤ h ^ (2 * K - 1) := by positivity
    calc h ^ (2 * K - 1) * ((m.choose j : ℝ) * (j ! : ℝ) * L ^ (m - j)) *
          ((2 * h) ^ (m - j) * ‖d‖ ^ (j + 1))
        = h ^ (2 * K - 1) * ‖d‖ ^ (j + 1) *
          ((m.choose j : ℝ) * (j ! : ℝ) * L ^ (m - j) * (2 * h) ^ (m - j)) := by ring
      _ ≤ h ^ (2 * K - 1) * ‖d‖ ^ (j + 1) * ((m ! : ℝ) * e) := by gcongr
      _ = (m ! : ℝ) * h ^ (2 * K - 1) * (e * ‖d‖ ^ (j + 1)) := by ring
  rw [TermX, ← hh, ← hL, ← he, ← hd, ← hm, norm_mul, norm_mul, hpre, hXw]
  calc h ^ (2 * K - 1) * X ^ (2 * h) / e * (X ^ (-(2 * h)) *
        ‖∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖)
      = h ^ (2 * K - 1) / e *
        ‖∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ := by
        rw [← hXX]; field_simp
    _ ≤ h ^ (2 * K - 1) / e *
        ∑ j ∈ Finset.range (m + 1), ‖((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ j ∈ Finset.range (m + 1),
        h ^ (2 * K - 1) / e * ‖((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ :=
        Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum hterm

/-- On the top diagonal (`a = b`, `n_a = K - 1`) the normalised tail is exactly `topConst K`. -/
lemma TermX_top {K : ℕ} (hK : 1 ≤ K) (hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α)
    {X : ℝ} (hX : 1 ≤ X) {p : κ × κ} (hp : p.1 = p.2) (hnK : n p.1 = K - 1) :
    TermX K s n α X p = ((topConst K : ℝ) : ℂ) := by
  have hX0 : 0 < X := by linarith
  set h := α - 3 / 4 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  set L := Real.log X with hL
  have hm : n p.1 + n p.2 = 2 * K - 2 := by rw [← hp]; omega
  have hcs : s p.1 + (starRingEnd ℂ) (s p.2) = ((-1 / 2 : ℝ) : ℂ) := by
    rw [← hp, Complex.add_conj, hs]; norm_num
  have hw : s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ) + 1 = ((-(2 * h) : ℝ) : ℂ) := by
    rw [hcs, hh]; push_cast; ring
  have hden : denL s α p = ((2 * h : ℝ) : ℂ) := by
    rw [denL, hw]; push_cast; ring
  have hXc : (X : ℂ) ^ (((-(2 * h) : ℝ)) : ℂ) = ((X ^ (-(2 * h)) : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hX0.le _).symm
  have hsum := sum_choose_div_eq_expTrunc (2 * K - 2) L h0
  have hsumC : ∑ j ∈ Finset.range (2 * K - 2 + 1),
      (((2 * K - 2).choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (2 * K - 2 - j) / ((2 * h : ℝ) : ℂ) ^ (j + 1)
      = ((((2 * K - 2) ! : ℝ) / (2 * h) ^ (2 * K - 2 + 1) * expTrunc (2 * K - 2) (2 * h * L) : ℝ) : ℂ) := by
    rw [← hsum]; push_cast; rfl
  set e := expTrunc (2 * K - 2) (2 * h * L) with he
  have he0 : 0 < e := expTrunc_pos _ (by positivity)
  have hXX : X ^ (2 * h) * X ^ (-(2 * h)) = 1 := by
    rw [← Real.rpow_add hX0, add_neg_cancel, Real.rpow_zero]
  have hK2 : 2 * K - 2 + 1 = 2 * K - 1 := by omega
  rw [TermX, ← hh, ← hL, ← he, hm, hw, hden, hXc, hsumC, hK2]
  rw [← ofReal_mul, ← ofReal_mul]
  congr 1
  rw [topConst]
  have hp2 : (2 * h) ^ (2 * K - 1) = 2 ^ (2 * K - 1) * h ^ (2 * K - 1) := mul_pow _ _ _
  rw [hp2]
  have hh0 : h ^ (2 * K - 1) ≠ 0 := pow_ne_zero _ h0.ne'
  calc h ^ (2 * K - 1) * X ^ (2 * h) / e *
        (X ^ (-(2 * h)) * (((2 * K - 2) ! : ℝ) / (2 ^ (2 * K - 1) * h ^ (2 * K - 1)) * e))
      = (X ^ (2 * h) * X ^ (-(2 * h))) * (((2 * K - 2) ! : ℝ) / 2 ^ (2 * K - 1)) := by
        field_simp
    _ = ((2 * K - 2) ! : ℝ) / 2 ^ (2 * K - 1) := by rw [hXX, one_mul]

/-- The `X`-free error: `Ebd` off the top diagonal, `0` on it. -/
def EbdT (K : ℕ) (s : κ → ℂ) (n : κ → ℕ) (α : ℝ) (p : κ × κ) : ℝ :=
  if p.1 = p.2 ∧ n p.1 = K - 1 then 0 else Ebd K s n α p

lemma norm_TermX_sub_le {K : ℕ} (hK : 1 ≤ K) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    {α : ℝ} (hα : 3 / 4 < α) {X : ℝ} (hX : 1 ≤ X) (p : κ × κ) :
    ‖TermX K s n α X p - (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)‖ ≤
      EbdT K s n α p := by
  rw [EbdT]
  split_ifs with hA
  · rw [TermX_top hK hs hα hX hA.1 hA.2, sub_self, norm_zero]
  · rw [sub_zero]; exact norm_TermX_le hs hn hα hX p

lemma EbdT_le {K : ℕ} (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K) {α : ℝ}
    (hα : 3 / 4 < α) (hα1 : α ≤ 5 / 4) (p : κ × κ) :
    EbdT K s n α p ≤ ((2 * K) ! : ℝ) := by
  have hfac0 : (0:ℝ) ≤ ((2 * K) ! : ℝ) := by positivity
  rw [EbdT]
  split_ifs
  · exact hfac0
  set h := α - 3 / 4 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  have h1 : h ≤ 1 := by rw [hh]; linarith
  set m := n p.1 + n p.2 with hm
  have hmK : m + 1 + (2 * K - 2 - m) = 2 * K - 1 := by
    have := hn p.1; have := hn p.2; omega
  have hdn : 2 * h ≤ ‖denL s α p‖ := two_mul_le_norm_denL hs α p
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m ! : ℝ) * h ^ (2 * K - 1) / ((2 * h) ^ (m - j) * ‖denL s α p‖ ^ (j + 1)) ≤ (m ! : ℝ) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hden : h ^ (m + 1) ≤ (2 * h) ^ (m - j) * ‖denL s α p‖ ^ (j + 1) := by
      calc h ^ (m + 1) = h ^ (m - j) * h ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 * h) ^ (m - j) * (2 * h) ^ (j + 1) := by gcongr <;> linarith
        _ ≤ (2 * h) ^ (m - j) * ‖denL s α p‖ ^ (j + 1) := by gcongr
    have hp0 : 0 < h ^ (m + 1) := by positivity
    rw [div_le_iff₀ (lt_of_lt_of_le hp0 hden)]
    calc (m ! : ℝ) * h ^ (2 * K - 1) = (m ! : ℝ) * h ^ (2 * K - 2 - m) * h ^ (m + 1) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ (m ! : ℝ) * 1 * h ^ (m + 1) := by
          gcongr
          exact pow_le_one₀ h0.le h1
      _ ≤ (m ! : ℝ) * ((2 * h) ^ (m - j) * ‖denL s α p‖ ^ (j + 1)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hden (by positivity)
  calc Ebd K s n α p ≤ ∑ j ∈ Finset.range (m + 1), (m ! : ℝ) := Finset.sum_le_sum hterm
    _ = ((m + 1) ! : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]; push_cast; ring
    _ ≤ ((2 * K) ! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by have := hn p.1; have := hn p.2; omega)

/-- `EbdT → 0` for each pair, as `α ↓ 3/4`. -/
lemma tendsto_EbdT {K : ℕ} (hK : 1 ≤ K) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) (p : κ × κ) :
    Tendsto (fun α => EbdT K s n α p) (𝓝[>] (3 / 4)) (𝓝 0) := by
  by_cases hA : p.1 = p.2 ∧ n p.1 = K - 1
  · simp only [EbdT, hA, and_self, ite_true]
    exact tendsto_const_nhds
  simp only [EbdT, hA, ite_false]
  set m := n p.1 + n p.2 with hm
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      tendsto_id.sub_const _
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  rw [show (0:ℝ) = ∑ j ∈ Finset.range (m + 1), (0:ℝ) by simp]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hsp : s p.1 = s p.2
  · -- equal exponents: `‖denL‖ = 2h` and the log power is lower
    have hmK : m + 1 + (2 * K - 2 - m) = 2 * K - 1 ∧ 1 ≤ 2 * K - 2 - m := by
      have h1 := hn p.1
      have h2 := hn p.2
      by_cases hp : p.1 = p.2
      · have : n p.1 ≠ K - 1 := fun h => hA ⟨hp, h⟩
        rw [hm, ← hp]; omega
      · have : n p.1 ≠ n p.2 := fun h => hp (hinj (Prod.ext hsp h))
        omega
    have hlim : Tendsto (fun α : ℝ => (m ! : ℝ) / 2 ^ (m + 1) * (α - 3 / 4) ^ (2 * K - 2 - m))
        (𝓝[>] (3 / 4)) (𝓝 0) := by
      have := (hε.pow (2 * K - 2 - m)).const_mul ((m ! : ℝ) / 2 ^ (m + 1))
      rwa [zero_pow (by omega), mul_zero] at this
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : (3:ℝ) / 4 < α := hα
    have h0 : 0 < α - 3 / 4 := by linarith
    have hd : ‖denL s α p‖ = 2 * (α - 3 / 4) := by
      have hcs : s p.1 + (starRingEnd ℂ) (s p.2) = ((-1 / 2 : ℝ) : ℂ) := by
        rw [hsp, Complex.add_conj, hs]; norm_num
      rw [denL, hcs]
      rw [show -(((-1 / 2 : ℝ) : ℂ) + ((1 - 2 * α : ℝ) : ℂ) + 1) = ((2 * (α - 3 / 4) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hd, ← pow_add, show m - j + (j + 1) = m + 1 by omega, mul_pow, ← hmK.1, pow_add]
    field_simp
  · -- distinct ordinates: the denominator stays away from `0`
    obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun α => ‖denL s α p‖ := ⟨_, rfl⟩
    have hDc : Continuous D := by
      rw [hD]
      unfold denL
      fun_prop
    have hD0 : D (3 / 4) ≠ 0 := by
      rw [hD]
      intro h0
      rw [norm_eq_zero, denL, neg_eq_zero] at h0
      have him := congrArg Complex.im h0
      simp only [add_im, conj_im, ofReal_im, one_im, zero_im, add_zero] at him
      apply hsp
      apply Complex.ext
      · rw [hs, hs]
      · linarith
    have hk : 1 ≤ 2 * K - 1 - (m - j) := by have := hn p.1; have := hn p.2; omega
    have hlim : Tendsto (fun α : ℝ => (m ! : ℝ) / 2 ^ (m - j) * (α - 3 / 4) ^ (2 * K - 1 - (m - j)) /
        D α ^ (j + 1)) (𝓝[>] (3 / 4)) (𝓝 0) := by
      have hc : ContinuousAt (fun α : ℝ => (m ! : ℝ) / 2 ^ (m - j) *
          (α - 3 / 4) ^ (2 * K - 1 - (m - j)) / D α ^ (j + 1)) (3 / 4) :=
        ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow _)).div
          (hDc.continuousAt.pow _) (pow_ne_zero _ hD0))
      have h3 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 4)))
      have hv : (m ! : ℝ) / 2 ^ (m - j) * ((3 / 4 : ℝ) - 3 / 4) ^ (2 * K - 1 - (m - j)) /
          D (3 / 4) ^ (j + 1) = 0 := by
        rw [sub_self, zero_pow (by omega), mul_zero, zero_div]
      exact h3.mono_right (le_of_eq (congrArg nhds hv))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : (3:ℝ) / 4 < α := hα
    have h0 : 0 < α - 3 / 4 := by linarith
    rw [hD]
    have hsplit : (α - 3 / 4) ^ (2 * K - 1) = (α - 3 / 4) ^ (2 * K - 1 - (m - j)) * (α - 3 / 4) ^ (m - j) := by
      rw [← pow_add]; congr 1; have := hn p.1; have := hn p.2; omega
    rw [hsplit, mul_pow]
    have hp : (0:ℝ) < (α - 3 / 4) ^ (m - j) := by positivity
    field_simp

/-- The phase-uniform error of the relative cutoff law. -/
def meanErrL (K : ℕ) (c s : κ → ℂ) (n : κ → ℕ) (α : ℝ) : ℝ :=
  ∑' p : κ × κ, ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p

lemma tendsto_meanErrL {K : ℕ} (hK : 1 ≤ K) (hc : Summable fun a => ‖c a‖)
    (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) :
    Tendsto (meanErrL K c s n) (𝓝[>] (3 / 4)) (𝓝 0) := by
  have hcc : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ :=
    summable_mul_of_summable_norm (f := fun a => ‖c a‖) (g := fun a => ‖c a‖)
      (by simpa only [norm_norm] using hc) (by simpa only [norm_norm] using hc)
  have h := tendsto_tsum_of_dominated_convergence (bound := fun p => ‖c p.1‖ * ‖c p.2‖ * ((2 * K) ! : ℝ))
    (hcc.mul_right _) (f := fun α p => ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p)
    (fun p => by
      have := (tendsto_EbdT hK hs hn hinj p).const_mul (‖c p.1‖ * ‖c p.2‖)
      rwa [mul_zero] at this) ?_
  · rw [tsum_zero] at h
    exact h
  filter_upwards [Ioc_mem_nhdsGT (show (3 / 4 : ℝ) < 5 / 4 by norm_num)] with α hα p
  have hE0 : 0 ≤ EbdT K s n α p := by
    rw [EbdT]; split_ifs
    · exact le_rfl
    · exact Ebd_nonneg hs hα.1 p
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (EbdT_le hs hn hα.1 hα.2 p) (by positivity)

end UniformL

end RiemannLab
