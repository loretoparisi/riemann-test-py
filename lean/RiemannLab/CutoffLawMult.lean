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

lemma Ebd_nonneg {K : ℕ} (_hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : κ × κ) :
    0 ≤ Ebd K s n α p := by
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
        rw [show h ^ (2 * K - 1) * X ^ (2 * h) / e * (X ^ (-(2 * h)) *
          ‖∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖)
          = h ^ (2 * K - 1) / e *
          ‖∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) * (j ! : ℂ)) * (L : ℂ) ^ (m - j) / d ^ (j + 1)‖ *
          (X ^ (2 * h) * X ^ (-(2 * h))) by ring, hXX, mul_one]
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
  have he0 : 0 < e := expTrunc_pos _ (mul_nonneg (by positivity) (Real.log_nonneg hX))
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

lemma EbdT_nonneg {K : ℕ} (hs : ∀ a, (s a).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : κ × κ) :
    0 ≤ EbdT K s n α p := by
  rw [EbdT]
  split_ifs
  · exact le_rfl
  · exact Ebd_nonneg hs hα p

/-- `EbdT → 0` for each pair, as `α ↓ 3/4`. -/
lemma tendsto_EbdT {K : ℕ} (hK : 1 ≤ K) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    (hinj : Function.Injective fun a => (s a, n a)) (p : κ × κ) :
    Tendsto (fun α => EbdT K s n α p) (𝓝[>] (3 / 4)) (𝓝 0) := by
  by_cases hA : p.1 = p.2 ∧ n p.1 = K - 1
  · have h0 : ∀ α, EbdT K s n α p = 0 := fun α => by simp only [EbdT, eq_true hA, ite_true]
    simp only [h0]
    exact tendsto_const_nhds
  simp only [EbdT, eq_false hA, ite_false, Ebd]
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
    have e1 : (2 * (α - 3 / 4)) ^ (m - j) * (2 * (α - 3 / 4)) ^ (j + 1) =
        2 ^ (m + 1) * (α - 3 / 4) ^ (m + 1) := by
      rw [← pow_add, show m - j + (j + 1) = m + 1 by omega, mul_pow]
    have e2 : (α - 3 / 4) ^ (2 * K - 1) = (α - 3 / 4) ^ (2 * K - 2 - m) * (α - 3 / 4) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hd, e1, e2]
    generalize α - 3 / 4 = h at h0 ⊢
    have hne : h ≠ 0 := h0.ne'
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
      have hnum : ContinuousAt (fun α : ℝ => (m ! : ℝ) / 2 ^ (m - j) *
          (α - 3 / 4) ^ (2 * K - 1 - (m - j))) (3 / 4) :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow _)
      have hden : ContinuousAt (fun α : ℝ => D α ^ (j + 1)) (3 / 4) := hDc.continuousAt.pow _
      have hden0 : D (3 / 4) ^ (j + 1) ≠ 0 := pow_ne_zero _ hD0
      have hc : ContinuousAt (fun α : ℝ => (m ! : ℝ) / 2 ^ (m - j) *
          (α - 3 / 4) ^ (2 * K - 1 - (m - j)) / D α ^ (j + 1)) (3 / 4) :=
        ContinuousAt.div (f := fun α : ℝ => (m ! : ℝ) / 2 ^ (m - j) *
          (α - 3 / 4) ^ (2 * K - 1 - (m - j))) (g := fun α : ℝ => D α ^ (j + 1)) hnum hden hden0
      have h3 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (3 / 4)))
      have hv : (m ! : ℝ) / 2 ^ (m - j) * ((3 / 4 : ℝ) - 3 / 4) ^ (2 * K - 1 - (m - j)) /
          D (3 / 4) ^ (j + 1) = 0 := by
        rw [sub_self, zero_pow (by omega), mul_zero, zero_div]
      exact h3.mono_right (le_of_eq (congrArg nhds hv))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα' : (3:ℝ) / 4 < α := hα
    have h0 : 0 < α - 3 / 4 := by linarith
    simp only [hD]
    have hsplit : (α - 3 / 4) ^ (2 * K - 1) = (α - 3 / 4) ^ (2 * K - 1 - (m - j)) * (α - 3 / 4) ^ (m - j) := by
      rw [← pow_add]; congr 1; have := hn p.1; have := hn p.2; omega
    have hdp : 0 < ‖denL s α p‖ := lt_of_lt_of_le (by linarith) (two_mul_le_norm_denL hs α p)
    rw [hsplit, mul_pow]
    generalize ‖denL s α p‖ = d at hdp ⊢
    generalize α - 3 / 4 = h at h0 ⊢
    have hne : h ≠ 0 := h0.ne'
    have hdne : d ≠ 0 := hdp.ne'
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
  have hE0 : 0 ≤ EbdT K s n α p := EbdT_nonneg hs hα.1 p
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (EbdT_le hs hn hα.1 hα.2 p) (by positivity)

end UniformL


section UniformTail

open scoped Classical

set_option linter.unusedSectionVars false

variable {κ : Type*} [Countable κ] {c s : κ → ℂ} {n : κ → ℕ}

/-- **Phase-uniform relative cutoff law for a log-weighted almost periodic sum.** For
`α ∈ (3/4, 5/4]` and `X ≥ 1`,
`|h^{2K-1} X^{2h} ∫_X^∞ |P|² x^{1-2α} / e_{2K-2}(2h log X) − topConst K Σ_{n_a = K-1} |c_a|²|
  ≤ meanErrL K c s n α`. -/
theorem abs_tailL_sub_le {K : ℕ} (hK : 1 ≤ K) (hc : Summable fun a => ‖c a‖)
    (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K) {α : ℝ} (hα : 3 / 4 < α) (hα1 : α ≤ 5 / 4)
    {X : ℝ} (hX : 1 ≤ X) :
    |(α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
        expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) *
        (∫ x in Ioi X, ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α))
      - topConst K * ∑' a, (if n a = K - 1 then ‖c a‖ ^ 2 else 0)| ≤ meanErrL K c s n α := by
  set A := (α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
    expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) with hA
  have hcc : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ :=
    summable_mul_of_summable_norm (f := fun a => ‖c a‖) (g := fun a => ‖c a‖)
      (by simpa only [norm_norm] using hc) (by simpa only [norm_norm] using hc)
  have hsub : Ioi X ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi hX
  -- the tail as a double series
  have hstep : ((A * ∫ x in Ioi X, ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α) : ℝ) : ℂ)
      = ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) * TermX K s n α X p := by
    rw [ofReal_mul, ← integral_complex_ofReal,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => sq_norm_PsumL_eq hc hs hn α (lt_of_le_of_lt hX hx)),
      ← integral_tsum_of_summable_integral_norm
        (fun p => (integrableOn_FtermL hs hα p).mono_set hsub) ?_]
    · rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      have hw : (s p.1 + (starRingEnd ℂ) (s p.2) + ((1 - 2 * α : ℝ) : ℂ)).re < -1 := by
        rw [re_exponent hs]; linarith
      simp only [FtermL]
      rw [integral_const_mul, integral_Ioi_log_pow_cpow _ hw hX]
      simp only [TermX, denL]
      rw [hA]
      ring
    · refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _)
        (fun p => ?_) (hcc.mul_right (∑ m ∈ Finset.range (2 * K), Jlog m α))
      calc ∫ x in Ioi X, ‖FtermL c s n α p x‖ ≤ ∫ x in Ioi (1:ℝ), ‖FtermL c s n α p x‖ :=
            setIntegral_mono_set (integrableOn_FtermL hs hα p).norm
              (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)
        _ = ‖c p.1‖ * ‖c p.2‖ * Jlog (n p.1 + n p.2) α := integral_norm_FtermL hs α p
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun m => Jlog m α)
              (fun m _ => Jlog_nonneg m α)
              (Finset.mem_range.mpr (by have := hn p.1; have := hn p.2; omega)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- the diagonal
  have hT0 : 0 ≤ topConst K := by unfold topConst; positivity
  have hsumd : Summable fun p : κ × κ => c p.1 * (starRingEnd ℂ) (c p.2) *
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0) := by
    refine Summable.of_norm_bounded (hcc.mul_right (topConst K)) fun p => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    · rw [norm_zero]; exact hT0
  have hdiag : ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) *
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)
      = ((topConst K * ∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [hsumd.tsum_prod]
    have hin : ∀ i, ∑' j, c (i, j).1 * (starRingEnd ℂ) (c (i, j).2) *
        (if (i, j).1 = (i, j).2 ∧ n (i, j).1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0) =
        ((topConst K * (if n i = K - 1 then ‖c i‖ ^ 2 else 0) : ℝ) : ℂ) := by
      intro i
      rw [tsum_eq_single i (fun j hj => by simp [Ne.symm hj])]
      simp only [true_and]
      split_ifs
      · rw [Complex.mul_conj']
        push_cast
        ring
      · simp
    rw [tsum_congr hin, ← Complex.ofReal_tsum, tsum_mul_left]
  -- the error terms
  have hE0 : ∀ p, 0 ≤ EbdT K s n α p := fun p => EbdT_nonneg hs hα p
  have hsumE : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hE0 p))
      (fun p => mul_le_mul_of_nonneg_left (EbdT_le hs hn hα hα1 p)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (hcc.mul_right _)
  have hterm : ∀ p : κ × κ, ‖c p.1 * (starRingEnd ℂ) (c p.2) * (TermX K s n α X p -
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0))‖ ≤
      ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p := fun p => by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_TermX_sub_le hK hs hn hα hX p)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsumS : Summable fun p : κ × κ => c p.1 * (starRingEnd ℂ) (c p.2) * (TermX K s n α X p -
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)) :=
    Summable.of_norm_bounded hsumE hterm
  have hsumT : Summable fun p : κ × κ => c p.1 * (starRingEnd ℂ) (c p.2) * TermX K s n α X p :=
    (hsumS.add hsumd).congr fun p => by ring
  have hC : ((A * (∫ x in Ioi X, ‖PsumL c s n x‖ ^ 2 * x ^ (1 - 2 * α))
      - topConst K * ∑' a, (if n a = K - 1 then ‖c a‖ ^ 2 else 0) : ℝ) : ℂ)
      = ∑' p : κ × κ, c p.1 * (starRingEnd ℂ) (c p.2) * (TermX K s n α X p -
        (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0)) := by
    rw [ofReal_sub, hstep, ← hdiag, ← hsumT.tsum_sub hsumd]
    exact tsum_congr fun p => by ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hC, meanErrL]
  have hnS : Summable fun p : κ × κ => ‖c p.1 * (starRingEnd ℂ) (c p.2) * (TermX K s n α X p -
      (if p.1 = p.2 ∧ n p.1 = K - 1 then ((topConst K : ℝ) : ℂ) else 0))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumE
  exact (norm_tsum_le_tsum_norm hnS).trans (Summable.tsum_le_tsum hterm hnS hsumE)

end UniformTail

section LawMult

variable {N : ℕ} [NeZero N]

lemma countable_zeros (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : (zeros χ).Countable := by
  have h : zeros χ = ⋃ k : ℕ, {ρ : ℂ | ρ ∈ zeros χ ∧ -(k : ℝ) ≤ ρ.im ∧ ρ.im ≤ k} := by
    ext ρ
    simp only [mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hρ
      obtain ⟨k, hk⟩ := exists_nat_ge |ρ.im|
      exact ⟨k, hρ, by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩
    · rintro ⟨k, hρ, -⟩
      exact hρ
  rw [h]
  exact countable_iUnion fun k => (finite_zeros_band χ hχ _ _).countable

/-- The zero expansion with multiplicities as a log-weighted sum over `zeros χ × Fin K`. -/
lemma exists_PsumL_expansion (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    ∃ (c s : zeros χ × Fin K → ℂ) (n : zeros χ × Fin K → ℕ) (r : ℝ → ℂ),
      (Summable fun a => ‖c a‖) ∧ (∀ a, (s a).re = -1 / 4) ∧ (∀ a, n a < K) ∧
      Function.Injective (fun a => (s a, n a)) ∧
      IntegrableOn (fun x : ℝ => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) ∧
      (∀ x : ℝ, 1 < x → M χ x = PsumL c s n x + r x) ∧
      topConst K * (∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0) = blowupConst χ K := by
  classical
  obtain ⟨r, hr, hM⟩ := zeroExpansionMult_of_GRH χ hprim hχ hGRH hK habsM
  set c : zeros χ × Fin K → ℂ := fun a =>
    if (a.2 : ℕ) < mult χ a.1 then zeroCoef χ a.1 a.2 else 0 with hcdef
  set s : zeros χ × Fin K → ℂ := fun a => -((1 - (a.1 : ℂ)) / 2) with hsdef
  set n : zeros χ × Fin K → ℕ := fun a => (a.2 : ℕ) with hndef
  have hn : ∀ a, n a < K := fun a => a.2.isLt
  have hs : ∀ a, (s a).re = -1 / 4 := by
    intro a
    have h := hGRH (a.1 : ℂ) a.1.2.1 a.1.2.2.1 a.1.2.2.2
    simp [hsdef, h]
    norm_num
  have hinj : Function.Injective fun a => (s a, n a) := by
    intro a b h
    simp only [hsdef, hndef, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (by linear_combination 2 * h.1)) (Fin.ext h.2)
  have hnorm : ∀ ρ : zeros χ, ∑' y : Fin K, ‖c (ρ, y)‖ =
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
    intro ρ
    rw [tsum_fintype, ← sum_fin_ite (hK _ ρ.2) (fun j => ‖zeroCoef χ ρ j‖)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hcdef]
    split_ifs <;> simp
  have hc : Summable fun a => ‖c a‖ := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun ρ => Summable.of_finite, ?_⟩
    simp_rw [hnorm]
    exact habsM
  have hP : ∀ x : ℝ, 1 < x → (∑' ρ : zeros χ, zeroTerm χ ρ x) = PsumL c s n x := by
    intro x hx
    have hsum := (summable_PsumL_norm hc hs hn hx).of_norm
    rw [PsumL, hsum.tsum_prod]
    refine tsum_congr fun ρ => ?_
    rw [tsum_fintype, zeroTerm, Finset.sum_mul,
      ← sum_fin_ite (hK _ ρ.2) (fun j => zeroCoef χ ρ j * (Real.log x : ℂ) ^ j *
        (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hcdef, hsdef, hndef]
    split_ifs <;> ring
  have hconst : topConst K * (∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0) = blowupConst χ K := by
    rw [blowupConst]
    congr 1
    have hsq : Summable fun a => if n a = K - 1 then ‖c a‖ ^ 2 else 0 := by
      refine Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
        (hc.mul_left (∑' a, ‖c a‖))
      split_ifs
      · rw [sq]
        exact mul_le_mul_of_nonneg_right (hc.le_tsum a (fun _ _ => norm_nonneg _)) (norm_nonneg _)
      · exact mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
    rw [hsq.tsum_prod]
    refine tsum_congr fun ρ => ?_
    rw [tsum_fintype, Fintype.sum_eq_single (⟨K - 1, by omega⟩ : Fin K)]
    · simp only [hndef, hcdef, ite_true]
      have hiff : K - 1 < mult χ ρ ↔ mult χ ρ = K := by
        have := hK _ ρ.2; omega
      by_cases hm : mult χ ρ = K
      · simp only [eq_true (hiff.mpr hm), eq_true hm, ite_true]
      · simp only [eq_false fun h => hm (hiff.mp h), eq_false hm, ite_false, norm_zero]
        norm_num
    · intro y hy
      have : (y : ℕ) ≠ K - 1 := fun h => hy (Fin.ext h)
      simp only [hndef, this, ite_false]
  exact ⟨c, s, n, r, hc, hs, hn, hinj, hr, fun x hx => by rw [hM x hx, hP x hx], hconst⟩

lemma blowupConst_nonneg (χ : DirichletCharacter ℂ N) (K : ℕ) : 0 ≤ blowupConst χ K :=
  mul_nonneg (by unfold topConst; positivity) (tsum_nonneg fun _ => by split_ifs <;> positivity)

/-- **The x-side cutoff law with multiplicities.** Under GRH, multiplicities `≤ K` and
`Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`,
`(α − 3/4)^{2K-1} X^{2h} ∫_{x > X} |f_χ|² x^{1-2α} dx / e_{2K-2}(2h log X) → blowupConst χ K`
as `α ↓ 3/4`, uniformly in `X ≥ 1` (`h = α − 3/4`). -/
theorem xcutoff_law_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    TendstoUniformlyOn
      (fun α X : ℝ => (α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
        expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) *
        ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (fun _ => blowupConst χ K) (𝓝[>] (3 / 4)) (Ici 1) := by
  obtain ⟨c, s, n, r, hc, hs, hn, hinj, hr, hM, hconst⟩ :=
    exists_PsumL_expansion χ hprim hχ hGRH hK1 hK habsM
  have : Countable (zeros χ) := (countable_zeros χ hχ).to_subtype
  set Bc := blowupConst χ K with hBc
  have hBc0 : 0 ≤ Bc := blowupConst_nonneg χ K
  set P := PsumL c s n with hPdef
  set r' : ℝ → ℂ := fun x => fM χ x - P x with hr'
  have hfPr : ∀ x, fM χ x = P x + r' x := fun x => by rw [hr']; ring
  have hPc : ContinuousOn P (Ioi 1) := continuousOn_PsumL hc hs hn
  have hrc : ContinuousOn r' (Ioi 1) :=
    ((continuousOn_fM χ).mono (Ioi_subset_Ioi zero_le_one)).sub hPc
  have hrr : ∀ x : ℝ, 1 < x → r' x = r x - Cχ χ * (Real.exp (-x) : ℂ) := by
    intro x hx
    show fM χ x - P x = _
    rw [fM_eq_M_sub, hM x hx]; ring
  have hr'i : IntegrableOn (fun x : ℝ => ‖r' x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
    have he : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi 1) := exp_neg_integrableOn_Ioi 1 one_pos
    refine ((hr.const_mul 2).add (he.const_mul (2 * ‖Cχ χ‖ ^ 2))).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (hrc.norm.pow 2).mul fun x hx =>
        (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
    · have hx1 : (1:ℝ) < x := hx
      have hx0 : (0:ℝ) < x := lt_trans one_pos hx1
      have hw0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
      have hw1 : x ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
      rw [Real.norm_of_nonneg (by positivity), hrr x hx1]
      have hE0 : 0 < Real.exp (-x) := Real.exp_pos _
      have hsq : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2
          ≤ 2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
        have hn' : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖r x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
        have h0 := norm_nonneg (r x - Cχ χ * (Real.exp (-x) : ℂ))
        nlinarith [sq_nonneg (‖r x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (r x),
          norm_nonneg (Cχ χ)]
      have hee : Real.exp (-x) ^ 2 ≤ Real.exp (-1 * x) := by
        rw [neg_one_mul]
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
      calc ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2 * x ^ (-(1 / 2) : ℝ)
          ≤ (2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hw0
        _ ≤ 2 * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
            have : 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
              calc 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                  ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * 1 := by gcongr
                _ ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by rw [mul_one]; gcongr
            nlinarith
  set R := ∫ x in Ioi (1:ℝ), ‖r' x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) with hR
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  set E := meanErrL K c s n with hEdef
  set δ : ℝ → ℝ := fun α => E α + Real.sqrt (α - 3 / 4) * (Bc + E α)
      + ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 2) * Real.sqrt (α - 3 / 4)) * R with hδ
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      tendsto_id.sub_const _
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hsq : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    rw [Real.sqrt_zero] at this
    exact this
  have hEt : Tendsto E (𝓝[>] (3 / 4)) (𝓝 0) := tendsto_meanErrL hK1 hc hs hn hinj
  have hp1 : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := hε.pow (2 * K - 1)
    rwa [zero_pow (by omega)] at this
  have hp2 : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 2) * Real.sqrt (α - 3 / 4))
      (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hε.pow (2 * K - 2)).mul hsq
    rwa [mul_zero] at this
  have hδt : Tendsto δ (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hEt.add (hsq.mul (hEt.const_add Bc))).add ((hp1.add hp2).mul_const R)
    simpa [hδ] using this
  have hbound : ∀ α : ℝ, 3 / 4 < α → α ≤ 5 / 4 → ∀ X : ℝ, 1 ≤ X →
      |(α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
        expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) *
        (∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) - Bc| ≤ δ α := by
    intro α hα hα1 X hX
    have hh : 0 < α - 3 / 4 := by linarith
    have ht : 0 < Real.sqrt (α - 3 / 4) := Real.sqrt_pos.mpr hh
    have hss : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) = α - 3 / 4 :=
      Real.mul_self_sqrt hh.le
    have hP := integrableOn_PsumL_sq hc hs hn hα
    have hpert := abs_tail_add_sub_le hX hα ht hPc hrc hP hr'i
    have hmean := abs_tailL_sub_le hK1 hc hs hn hα hα1 hX
    rw [hconst] at hmean
    have hEn : 0 ≤ E α := tsum_nonneg fun p =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (EbdT_nonneg hs hα p)
    simp_rw [← hfPr] at hpert
    rw [← hPdef] at hmean
    set e := expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) with he
    have he1 : 1 ≤ e := one_le_expTrunc _ (by have := Real.log_nonneg hX; positivity)
    have he0 : 0 < e := by linarith
    set a := (α - 3 / 4) ^ (2 * K - 1) / e with ha
    have ha0 : 0 ≤ a := by positivity
    have hale : a ≤ (α - 3 / 4) ^ (2 * K - 1) := div_le_self (by positivity) he1
    set Kx := X ^ (2 * (α - 3 / 4))
    set TF := ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
    set TP := ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α)
    set t := Real.sqrt (α - 3 / 4)
    have hform : ∀ T : ℝ, (α - 3 / 4) ^ (2 * K - 1) * Kx / e * T = a * (Kx * T) := fun T => by
      rw [ha]; ring
    rw [hform] at hmean ⊢
    have hAP : a * (Kx * TP) ≤ Bc + E α := by
      have := (abs_le.mp hmean).2; linarith
    have hcoef : (1 + 1 / t) * (α - 3 / 4) ^ (2 * K - 1) =
        (α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 2) * t := by
      have hpow : (α - 3 / 4) ^ (2 * K - 1) = (α - 3 / 4) ^ (2 * K - 2) * (t * t) := by
        rw [hss, ← pow_succ]; congr 1; omega
      rw [hpow]
      field_simp
    have h1 : |a * (Kx * TF) - a * (Kx * TP)| ≤
        t * (a * (Kx * TP)) + ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 2) * t) * R := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
      have h1t : 0 ≤ 1 + 1 / t := by positivity
      calc a * |Kx * TF - Kx * TP| ≤ a * (t * (Kx * TP) + (1 + 1 / t) * R) :=
            mul_le_mul_of_nonneg_left hpert ha0
        _ = t * (a * (Kx * TP)) + (1 + 1 / t) * (a * R) := by ring
        _ ≤ t * (a * (Kx * TP)) + (1 + 1 / t) * ((α - 3 / 4) ^ (2 * K - 1) * R) := by
            gcongr
        _ = _ := by
            rw [show (1 + 1 / t) * ((α - 3 / 4) ^ (2 * K - 1) * R) =
              ((1 + 1 / t) * (α - 3 / 4) ^ (2 * K - 1)) * R by ring, hcoef]
    calc |a * (Kx * TF) - Bc|
        ≤ |a * (Kx * TF) - a * (Kx * TP)| + |a * (Kx * TP) - Bc| := abs_sub_le _ _ _
      _ ≤ (t * (a * (Kx * TP)) + ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 2) * t) * R)
            + E α := add_le_add h1 hmean
      _ ≤ (t * (Bc + E α) + ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 2) * t) * R)
            + E α := by gcongr
      _ = δ α := by rw [hδ]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε0
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (3 / 4 : ℝ) < 5 / 4 by norm_num),
    (hδt.eventually (gt_mem_nhds hε0))] with α hα hα1 hδα X hX
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbound α hα hα1.2 X hX) hδα

end LawMult


section TowerMult

variable {N : ℕ} [NeZero N]

lemma norm_PsumL_le_log {κ : Type*} {c s : κ → ℂ} {n : κ → ℕ} {K : ℕ}
    (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    {x : ℝ} (hx : 1 < x) :
    ‖PsumL c s n x‖ ≤ (∑' a, ‖c a‖) * ((1 + Real.log x) ^ (K - 1) * x ^ (-1 / 4 : ℝ)) := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hterm : ∀ a, ‖c a * ((Real.log x : ℂ) ^ n a * (x : ℂ) ^ s a)‖ ≤
      ‖c a‖ * ((1 + Real.log x) ^ (K - 1) * x ^ (-1 / 4 : ℝ)) := by
    intro a
    rw [norm_mul, norm_log_pow_cpow _ _ hx, hs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
    calc Real.log x ^ n a ≤ (1 + Real.log x) ^ n a := pow_le_pow_left₀ hl (by linarith) _
      _ ≤ (1 + Real.log x) ^ (K - 1) :=
          pow_le_pow_right₀ (by linarith) (by have := hn a; omega)
  rw [PsumL, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (summable_PsumL_norm hc hs hn hx)).trans
    (Summable.tsum_le_tsum hterm (summable_PsumL_norm hc hs hn hx) (hc.mul_right _))

set_option maxHeartbeats 800000 in
/-- **Second moment with multiplicities.** `∫₁^L x^{3-2α} |f_χ|² ≤ K_c (1 + log L)^{2K-2} L^{7/2-2α}`,
uniformly for `α ∈ [3/4, 1]`, `L ≥ 1`. -/
theorem integral_x2_fM_le_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ α : ℝ, 3 / 4 ≤ α → α ≤ 1 → ∀ L : ℝ, 1 ≤ L →
      ∫ x in Ioc 1 L, x ^ (3 - 2 * α) * ‖fM χ x‖ ^ 2 ≤
        (Kc * (1 + Real.log L) ^ (2 * K - 2)) * L ^ (7 / 2 - 2 * α) := by
  obtain ⟨c, s, n, r, hc, hs, hn, -, hr, hM, -⟩ :=
    exists_PsumL_expansion χ hprim hχ hGRH hK1 hK habsM
  set S0 := ∑' i, ‖c i‖ with hS0def
  have hS00 : 0 ≤ S0 := tsum_nonneg fun _ => norm_nonneg _
  set R := ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) with hR
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  set E := (2 * (3 / 2 : ℝ)) ^ (3 / 2 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  set C := ‖Cχ χ‖ with hC
  refine ⟨3 * (S0 ^ 2 + R + E * C ^ 2), by positivity, fun α hα hα1 L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  set Λ := (1 + Real.log L) ^ (K - 1) with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by linarith)
  set S := S0 * Λ with hSdef
  have hS0 : 0 ≤ S := by positivity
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
    have hfx : fM χ x = PsumL c s n x + r x - Cχ χ * (Real.exp (-x) : ℂ) := by
      rw [fM_eq_M_sub, hM x hx1]
    have hP : ‖PsumL c s n x‖ ≤ S * x ^ (-1 / 4 : ℝ) := by
      have h1 := norm_PsumL_le_log hc hs hn hx1
      have hlx : (1 + Real.log x) ^ (K - 1) ≤ Λ :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1.le])
          (by linarith [Real.log_le_log hx0 hx.2]) _
      calc ‖PsumL c s n x‖ ≤ S0 * ((1 + Real.log x) ^ (K - 1) * x ^ (-1 / 4 : ℝ)) := h1
        _ ≤ S0 * (Λ * x ^ (-1 / 4 : ℝ)) := by
            gcongr
        _ = S * x ^ (-1 / 4 : ℝ) := by rw [hSdef]; ring
    have hn' : ‖fM χ x‖ ≤ S * x ^ (-1 / 4 : ℝ) + ‖r x‖ + C * Real.exp (-x) := by
      rw [hfx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := norm_add_le (PsumL c s n x) (r x)
      linarith
    have h0 : 0 ≤ S * x ^ (-1 / 4 : ℝ) := mul_nonneg hS0 (Real.rpow_nonneg hx0.le _)
    have h1 : 0 ≤ C * Real.exp (-x) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hsq : ‖fM χ x‖ ^ 2 ≤ 3 * ((S * x ^ (-1 / 4 : ℝ)) ^ 2 + ‖r x‖ ^ 2 + (C * Real.exp (-x)) ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn' 2
      nlinarith [sq_nonneg (S * x ^ (-1 / 4 : ℝ) - ‖r x‖), sq_nonneg (‖r x‖ - C * Real.exp (-x)),
        sq_nonneg (S * x ^ (-1 / 4 : ℝ) - C * Real.exp (-x)), norm_nonneg (r x)]
    have hw : 0 ≤ x ^ (3 - 2 * α) := Real.rpow_nonneg hx0.le _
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
  have hL52 : L ^ (5 / 2 - 2 * α) * L = L ^ (7 / 2 - 2 * α) := by
    rw [← Real.rpow_add_one hL0.ne']; ring_nf
  have hLp : 0 ≤ L ^ (7 / 2 - 2 * α) := Real.rpow_nonneg hL0.le _
  have hL1 : L - 1 ≤ L ^ (7 / 2 - 2 * α) := by
    calc L - 1 ≤ L ^ (1:ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ L ^ (7 / 2 - 2 * α) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  rw [hgval] at hmono
  refine hmono.trans ?_
  have a1 : S ^ 2 * L ^ (5 / 2 - 2 * α) * (L - 1) ≤ S ^ 2 * L ^ (7 / 2 - 2 * α) := by
    rw [← hL52, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : L ^ (7 / 2 - 2 * α) * (∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ))
      ≤ L ^ (7 / 2 - 2 * α) * R := mul_le_mul_of_nonneg_left hrint hLp
  have a3 : E * C ^ 2 * (L - 1) ≤ E * C ^ 2 * L ^ (7 / 2 - 2 * α) := by
    have : 0 ≤ E * C ^ 2 := by positivity
    nlinarith
  have hΛ2 : Λ ^ 2 = (1 + Real.log L) ^ (2 * K - 2) := by
    rw [hΛ, ← pow_mul]; congr 1; omega
  have hΛ21 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
  rw [← hΛ2]
  have hS2 : S ^ 2 = S0 ^ 2 * Λ ^ 2 := by rw [hSdef]; ring
  calc 3 * (S ^ 2 * L ^ (5 / 2 - 2 * α) * (L - 1) +
      L ^ (7 / 2 - 2 * α) * (∫ x in Ioc 1 L, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + E * C ^ 2 * (L - 1))
      ≤ 3 * (S ^ 2 * L ^ (7 / 2 - 2 * α) + L ^ (7 / 2 - 2 * α) * R +
        E * C ^ 2 * L ^ (7 / 2 - 2 * α)) := by linarith
    _ = 3 * (S0 ^ 2 * Λ ^ 2 + R + E * C ^ 2) * L ^ (7 / 2 - 2 * α) := by rw [hS2]; ring
    _ ≤ 3 * (S0 ^ 2 * Λ ^ 2 + R * Λ ^ 2 + E * C ^ 2 * Λ ^ 2) * L ^ (7 / 2 - 2 * α) := by
        have h1 : R ≤ R * Λ ^ 2 := le_mul_of_one_le_right hR0 hΛ21
        have h2 : E * C ^ 2 ≤ E * C ^ 2 * Λ ^ 2 := le_mul_of_one_le_right (by positivity) hΛ21
        exact mul_le_mul_of_nonneg_right (by linarith) hLp
    _ = _ := by ring

/-- `1 + log(5n) ≤ 3 (1 + log(2n))` for `n ≥ 1`. -/
lemma one_add_log_five_le {n : ℝ} (hn : 1 ≤ n) :
    1 + Real.log (5 * n) ≤ 3 * (1 + Real.log (2 * n)) := by
  have h2n : 0 < 2 * n := by linarith
  have h5 : Real.log (5 * n) = Real.log (5 / 2) + Real.log (2 * n) := by
    rw [← Real.log_mul (by norm_num) h2n.ne']; ring_nf
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 2 by norm_num)
  have hl2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  rw [h5]
  linarith

/-- `h^{2K-1} (1 + log 2n)^{2K-2} ≤ (2K-2)! h e_{2K-2}(2h log 2n)` for `0 < h ≤ 1/2`. -/
lemma pow_mul_one_add_log_le {K : ℕ} (hK : 1 ≤ K) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    {n : ℝ} (hn : 1 ≤ n) :
    h ^ (2 * K - 1) * (1 + Real.log (2 * n)) ^ (2 * K - 2) ≤
      ((2 * K - 2) ! : ℝ) * h * expTrunc (2 * K - 2) (2 * h * Real.log (2 * n)) := by
  have hl : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  set m := 2 * K - 2 with hm
  have hu := one_add_pow_le_expTrunc m (show 0 ≤ 2 * h * Real.log (2 * n) by positivity)
  have hb : h * (1 + Real.log (2 * n)) ≤ 1 + 2 * h * Real.log (2 * n) := by nlinarith
  have hb' : (h * (1 + Real.log (2 * n))) ^ m ≤ (1 + 2 * h * Real.log (2 * n)) ^ m :=
    pow_le_pow_left₀ (by positivity) hb m
  have hK2 : 2 * K - 1 = m + 1 := by omega
  rw [hK2, pow_succ]
  calc h ^ m * h * (1 + Real.log (2 * n)) ^ m = h * (h * (1 + Real.log (2 * n))) ^ m := by
        rw [mul_pow]; ring
    _ ≤ h * ((m ! : ℝ) * expTrunc m (2 * h * Real.log (2 * n))) :=
        mul_le_mul_of_nonneg_left (hb'.trans hu) h0.le
    _ = _ := by ring

/-- **Named hypothesis, multiplicity version: the Laguerre tail against the x-tail.** -/
def TowerTailComparisonMult (χ : DirichletCharacter ℂ N) (K : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ n : ℕ, 1 ≤ n →
    (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) *
      (towerGap χ α n - ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)))
      ≤ ε * expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log (2 * n))

/-- **`TowerTailComparisonMult` holds** under GRH, multiplicities `≤ K` and
`Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`. -/
theorem towerTailComparisonMult_of_GRH (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    TowerTailComparisonMult χ K := by
  intro ε hε
  set Bx := blowupConst χ K with hBx
  have hBx0 : 0 ≤ Bx := blowupConst_nonneg χ K
  obtain ⟨Kc, hKc0, hKc⟩ := integral_x2_fM_le_mult χ hprim hχ hGRH hK1 hK habsM
  obtain ⟨K0, K1, K2, hK0, hK1', hK2, hW⟩ := integral_opT_hcut_le_of_moment χ
    (fun L => Kc * (1 + Real.log L) ^ (2 * K - 2)) hKc
  set G := K0 + 7 * K1 + 7 * K2 * Kc * 3 ^ (2 * K - 2) with hG
  have hG0 : 0 ≤ G := by positivity
  set δ := ε / (2 * (Bx + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set D := (1 + 1 / δ) * G * ((2 * K - 2) ! : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hx := Metric.tendstoUniformlyOn_iff.mp (xcutoff_law_mult χ hprim hχ hGRH hK1 hK habsM)
    1 one_pos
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
  have h2n : (1:ℝ) ≤ 2 * n := by linarith
  have hh0 : 0 < α - 3 / 4 := by linarith [hαI.1]
  have hh1 : α - 3 / 4 ≤ 1 / 2 := by linarith [hαI.2]
  set h := α - 3 / 4 with hh
  set e := expTrunc (2 * K - 2) (2 * h * Real.log (2 * n)) with he
  have he1 : 1 ≤ e := one_le_expTrunc _ (by have := Real.log_nonneg h2n; positivity)
  have he0 : 0 < e := by linarith
  set X := ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hX
  set Wn := ∫ x in Ioi (0:ℝ), x ^ (1 - 2 * α) *
    ‖opT α (hcut χ n) (hcut1 χ n) (hcut2 χ n) x‖ ^ 2 with hWn
  have key := towerGap_sub_le χ hχ hGRH (α := α) ⟨hαI.1, by linarith [hαI.2]⟩ hn hδ0
  have hp0 : 0 ≤ (2 * (n : ℝ)) ^ (2 * h) := Real.rpow_nonneg (by linarith) _
  have hH0 : 0 ≤ h ^ (2 * K - 1) := by positivity
  -- the x-tail is at most `(B + 1) e`
  have hXb : h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * X) ≤ (Bx + 1) * e := by
    have := h1 (2 * n) h2n
    rw [Real.dist_eq] at this
    have h3 := (abs_lt.mp this).1
    have h4 : h ^ (2 * K - 1) * (2 * (n : ℝ)) ^ (2 * h) / e * X < Bx + 1 := by
      linarith
    have h5 : h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * X) =
        (h ^ (2 * K - 1) * (2 * (n : ℝ)) ^ (2 * h) / e * X) * e := by
      field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4.le he0.le
  -- the Chebyshev term
  have hlog5 := one_add_log_five_le hn1
  have hl2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg h2n
  have hl5 : 0 ≤ Real.log (5 * n) := Real.log_nonneg (by linarith)
  have hWb0 := chebyshev_ratio_le hαI.1 hαI.2.le hK0 (add_nonneg hK1' (mul_nonneg hK2
    (mul_nonneg hKc0 (pow_nonneg (by linarith) _))) : 0 ≤ K1 + K2 *
    (Kc * (1 + Real.log (5 * (n : ℝ))) ^ (2 * K - 2))) hn (hW α hαI.1 hαI.2.le n hn1)
  have hP1 : 1 ≤ (1 + Real.log (2 * n)) ^ (2 * K - 2) := one_le_pow₀ (by linarith)
  have hP5 : (1 + Real.log (5 * n)) ^ (2 * K - 2) ≤ 3 ^ (2 * K - 2) * (1 + Real.log (2 * n)) ^ (2 * K - 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hlog5 _
  have hWb : (2 * (n : ℝ)) ^ (2 * h) * (Wn / (2 * n + 2 * α) ^ 2) ≤
      G * (1 + Real.log (2 * n)) ^ (2 * K - 2) := by
    refine hWb0.trans ?_
    rw [hG]
    have hK2c : 0 ≤ K2 * Kc := mul_nonneg hK2 hKc0
    nlinarith [mul_le_mul_of_nonneg_left hP5 (by positivity : (0:ℝ) ≤ 7 * K2 * Kc)]
  have hlog := pow_mul_one_add_log_le hK1 hh0 hh1 hn1
  rw [← he] at hlog
  have hstep : h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * (towerGap χ α n - X)) ≤
      δ * (h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * X)) +
      (1 + 1 / δ) * (h ^ (2 * K - 1) * ((2 * (n : ℝ)) ^ (2 * h) *
        (Wn / (2 * n + 2 * α) ^ 2))) := by
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hH0 hp0)
    nlinarith
  have hA : δ * (h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * X)) ≤ ε / 2 * e := by
    calc δ * (h ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * h) * X)) ≤ δ * ((Bx + 1) * e) :=
          mul_le_mul_of_nonneg_left hXb hδ0.le
      _ = ε / 2 * e := by rw [hδ]; field_simp
  have hB : (1 + 1 / δ) * (h ^ (2 * K - 1) * ((2 * (n : ℝ)) ^ (2 * h) *
      (Wn / (2 * n + 2 * α) ^ 2))) ≤ ε / 2 * e := by
    have h1δ : 0 ≤ 1 + 1 / δ := by positivity
    calc (1 + 1 / δ) * (h ^ (2 * K - 1) * ((2 * (n : ℝ)) ^ (2 * h) * (Wn / (2 * n + 2 * α) ^ 2)))
        ≤ (1 + 1 / δ) * (h ^ (2 * K - 1) * (G * (1 + Real.log (2 * n)) ^ (2 * K - 2))) := by
          gcongr
      _ = (1 + 1 / δ) * G * (h ^ (2 * K - 1) * (1 + Real.log (2 * n)) ^ (2 * K - 2)) := by ring
      _ ≤ (1 + 1 / δ) * G * (((2 * K - 2) ! : ℝ) * h * e) := by gcongr
      _ = D * h * e := by rw [hD]; ring
      _ ≤ (D + 1) * (ε / (2 * (D + 1))) * e := by
          gcongr
          · linarith
      _ = ε / 2 * e := by field_simp
  have : ε * e = ε / 2 * e + ε / 2 * e := by ring
  rw [this]
  linarith

/-- **The tower cutoff law with multiplicities.** Under GRH, multiplicities `≤ K` and
`Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`: for every `ε > 0`, for `α` close enough to `3/4` and every cutoff
`n ≥ 1`, `(α − 3/4)^{2K-1} (2n)^{2h} (C(α) − Σ_{m<n} |c_m(α)|²) ≤
(blowupConst χ K + ε) e_{2K-2}(2h log 2n)`. -/
theorem tower_cutoff_law_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * towerGap χ α n)
        ≤ (blowupConst χ K + ε) * expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log (2 * n)) := by
  intro ε hε
  have hx := Metric.tendstoUniformlyOn_iff.mp (xcutoff_law_mult χ hprim hχ hGRH hK1 hK habsM)
    (ε / 2) (by positivity)
  filter_upwards [hx, towerTailComparisonMult_of_GRH χ hprim hχ hGRH hK1 hK habsM (ε / 2)
    (by positivity), self_mem_nhdsWithin] with α h1 h2 hα n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (1:ℝ) ≤ 2 * n := by linarith
  set e := expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log (2 * n)) with he
  have he0 : 0 < e := expTrunc_pos _ (by
    have : (0:ℝ) < α - 3 / 4 := by have : (3:ℝ) / 4 < α := hα; linarith
    have := Real.log_nonneg h2n; positivity)
  set X := ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hX
  have h1' := h1 (2 * n) h2n
  rw [Real.dist_eq] at h1'
  have h3 := (abs_lt.mp h1').1
  have h4 : (α - 3 / 4) ^ (2 * K - 1) * (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) / e * X <
      blowupConst χ K + ε / 2 := by
    linarith
  have h5 : (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X) ≤
      (blowupConst χ K + ε / 2) * e := by
    have : (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X) =
        ((α - 3 / 4) ^ (2 * K - 1) * (2 * (n : ℝ)) ^ (2 * (α - 3 / 4)) / e * X) * e := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h4.le he0.le
  have h2' := h2 n hn
  have : (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * towerGap χ α n)
      = (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * (towerGap χ α n - X))
        + (α - 3 / 4) ^ (2 * K - 1) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * X) := by ring
  rw [this]
  nlinarith

end TowerMult

/-! ### The case `K = 1`

For simple zeros, `mult χ ρ = 1`, `zeroCoef χ ρ 0` is the residue coefficient `resCoef χ ρ` and
`blowupConst χ 1 = (1/8) Σ_ρ |Γ((1-ρ)/2)/L'(ρ)|²`; `blowup_limit_mult` at `K = 1` recovers
`blowup_limit`. -/

section KOne

variable {N : ℕ} [NeZero N]

lemma hasDerivAt_LFunction_of_one_le_mult (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ)
    (hk : 1 ≤ mult χ ρ) :
    HasDerivAt (DirichletCharacter.LFunction χ)
      ((mult χ ρ : ℂ) * 0 ^ (mult χ ρ - 1) * Lfac χ ρ ρ) ρ := by
  obtain ⟨hg, -, hev⟩ := Lfac_spec χ hχ ρ
  have h1 : HasDerivAt (fun w : ℂ => (w - ρ) ^ mult χ ρ)
      ((mult χ ρ : ℂ) * (ρ - ρ) ^ (mult χ ρ - 1) * 1) ρ :=
    ((hasDerivAt_id' ρ).sub_const ρ).pow (mult χ ρ)
  have h3 := (h1.mul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev
  rw [sub_self, zero_pow (by omega : mult χ ρ ≠ 0), zero_mul, add_zero, mul_one] at h3
  exact h3

lemma mult_eq_one_of_deriv_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) (hd : deriv (DirichletCharacter.LFunction χ) ρ ≠ 0) : mult χ ρ = 1 := by
  have hk := one_le_mult χ hχ hρ.2.2
  have h := (hasDerivAt_LFunction_of_one_le_mult χ hχ ρ hk).deriv
  by_contra hne
  rw [zero_pow (by omega : mult χ ρ - 1 ≠ 0), mul_zero, zero_mul] at h
  exact hd h

lemma deriv_LFunction_eq_Lfac (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hmult : mult χ ρ = 1) : deriv (DirichletCharacter.LFunction χ) ρ = Lfac χ ρ ρ := by
  rw [(hasDerivAt_LFunction_of_one_le_mult χ hχ ρ hmult.ge).deriv, hmult]
  simp

/-- At a simple zero the top coefficient is the residue coefficient `Γ((1-ρ)/2)/(2L'(ρ))`. -/
lemma zeroCoef_zero_of_mult_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hmult : mult χ ρ = 1) : zeroCoef χ ρ 0 = resCoef χ ρ := by
  have hd := deriv_LFunction_eq_Lfac χ hχ hmult
  simp only [zeroCoef, resCoef, psiZ, hmult, Nat.sub_self, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, pow_zero, pow_one, div_one]
  rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring, hd]
  ring

/-- **The constant at `K = 1`.** With simple zeros, `blowupConst χ 1 = (1/8) Σ |Γ/L'|²`, the
constant of `blowup_limit`, `xcutoff_law` and `tower_cutoff_law`. -/
theorem blowupConst_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0) :
    blowupConst χ 1 = (1 / 8) * ∑' ρ : zeros χ,
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 := by
  have h : ∀ ρ : zeros χ, (if mult χ ρ = 1 then ‖zeroCoef χ ρ (1 - 1)‖ ^ 2 else 0) =
      (1 / 4) * ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 := by
    intro ρ
    have hm := mult_eq_one_of_deriv_ne_zero χ hχ ρ.2 (hsimple ρ ρ.2)
    simp only [eq_true hm, ite_true, Nat.sub_self]
    rw [zeroCoef_zero_of_mult_one χ hχ hm, norm_resCoef]
    ring
  rw [blowupConst, tsum_congr h, tsum_mul_left]
  norm_num [topConst] <;> ring

/-- **`blowup_limit` from `blowup_limit_mult`.** The multiplicity-`K` blow-up at `K = 1` gives the
simple-zero blow-up back, an independent route to `blowup_limit`. -/
theorem blowup_limit_of_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) * normSq χ α) (𝓝[>] (3 / 4))
      (𝓝 ((1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)) := by
  have hm : ∀ ρ ∈ zeros χ, mult χ ρ = 1 := fun ρ hρ =>
    mult_eq_one_of_deriv_ne_zero χ hχ hρ (hsimple ρ hρ)
  have habsM : Summable fun ρ : zeros χ =>
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
    refine (habs.mul_left (1 / 2)).congr fun ρ => ?_
    rw [hm ρ ρ.2, Finset.sum_range_one, zeroCoef_zero_of_mult_one χ hχ (hm ρ ρ.2), norm_resCoef]
    ring
  have h := blowup_limit_mult χ hprim hχ hGRH le_rfl (fun ρ hρ => (hm ρ hρ).le) habsM
  rw [blowupConst_one χ hχ hsimple] at h
  simpa using h

end KOne

end RiemannLab
