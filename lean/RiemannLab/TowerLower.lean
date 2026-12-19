import RiemannLab.TowerTail

/-!
# Lower pointwise bound and the integral from Majorana's tower

Let `a = 2α - 1 ∈ (0, 1]` and let `c_m = towerCoeff χ α m`. `TowerTail.lean` bounds `|c_m|` above by
the sample `|f_χ(2m+2)|`. This file proves the reverse: the samples, and then the weighted `L²`
tail of `f_χ`, are controlled by the tower coefficients. It is the input for the converse
direction (a tower tail rate forces GRH).

**Proved here (no `sorry`).**

* `levelN_lower`: `N_m = K_m m!/Γ(m+2α)` satisfies `|N_m| ≥ (m+1)^{-a/2}`. Indeed
  `N_m² = 2^{2α} m!/Γ(m+a+1)`, and log-convexity of `Γ` between `m+1` and `m+2` gives
  `Γ(m+1+a) ≤ m! (m+1)^a` (`Gamma_add_le_factorial_mul`).
* `fM_le_towerCoeff` (unconditional):
  `|f_χ(2m+2)| ≤ C (m+1)^{a/2} |c_m| + C (m+1)^{-1/2}(1 + log(m+1))` for `m ≥ 1`. In
  `towerCoeff_eq_alt` split `Σ d_k (-1)^k G(k) = Σ d_k (-1)^k (G(k) - G(m+1)) + r G(m+1)` with
  `r = Σ d_k (-1)^k`. By `alt_partial_sum_bounds`, `(-1)^m r ≥ 0`, so the boundary factor satisfies
  `|r + (-1)^m| = 1 + (-1)^m r ≥ 1`. The Abel part is `≪ (1 + log m) m^{-1/2}` (`abel_alt_bound`),
  `|G(m+1) - f_χ(2m+2)| ≪ m^{-1/2}`, and `1/|N_m| ≤ (m+1)^{a/2}`.
* `integral_tail_le_of_tower` (unconditional):
  `∫_{2n}^{2M} |f_χ|² x^{1-2α} dx ≤ C Σ_{n ≤ m < M} |c_m|² + C n^{-a/2}` for `n ≥ 1`.
  On `(2m, 2m+2]` the Lipschitz bound `norm_fM_sub_le` and `x^{-a} ≤ (m+1)^{-a}` give
  `|f_χ(x)|² x^{1-2α} ≤ (m+1)^{-a}(2|f_χ(2m+2)|² + 4K²/m)` (`tail_pointwise_le`,
  `tail_setIntegral_le`). The squared lower bound turns `(m+1)^{-a}|f_χ(2m+2)|²` into
  `2C²|c_m|² + 2C²(m+1)^{-1-a}(1 + log(m+1))²`, and `(1 + log t)² ≤ (1 + 4/a)² t^{a/2}`
  (`one_add_log_sq_le_rpow`) leaves the error `Σ_{m ≥ n} (m+1)^{-1-a/2} ≤ (2/a) n^{-a/2}`
  (`sum_Ico_rpow_le`). The interval `(2n, 2M]` is split into the unit-2 pieces by induction on
  `M`. No integrability hypothesis is needed: if the integrand is not integrable on `(2n, 2M]`,
  the integral is `0`.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `Γ(m + 1 + a) ≤ m! (m+1)^a` for `0 < a ≤ 1`, by log-convexity of `Γ`. -/
lemma Gamma_add_le_factorial_mul {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    Real.Gamma (m + a + 1) ≤ (m ! : ℝ) * ((m : ℝ) + 1) ^ a := by
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rcases ha1.lt_or_eq with ha1 | rfl
  · have hlc := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (m : ℝ) + 1)
      (t := (m : ℝ) + 2) (a := 1 - a) (b := a) (by linarith) (by linarith) (by linarith) ha
      (by ring)
    rw [show (1 - a) * ((m : ℝ) + 1) + a * ((m : ℝ) + 2) = m + a + 1 by ring,
      show (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ] at hlc
    refine hlc.trans (le_of_eq ?_)
    push_cast
    rw [Real.mul_rpow (by positivity) hf.le, ← mul_assoc, mul_comm ((m ! : ℝ) ^ (1 - a)),
      mul_assoc, ← Real.rpow_add hf, show 1 - a + a = 1 by ring, Real.rpow_one, mul_comm]
  · rw [Real.rpow_one, show (m : ℝ) + 1 + 1 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
    exact le_of_eq (by push_cast; ring)

/-- Lower bound for the level normalisation `N_m = levelNorm·m!/Γ(m+2α)`. -/
theorem levelN_lower {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) ≤ |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| := by
  have hm := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hGpos : 0 < Real.Gamma (m + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have hK : levelNorm α m ^ 2 = 2 ^ (2 * α) * Real.Gamma (m + 2 * α) / m ! := by
    rw [levelNorm, Real.sq_sqrt (by positivity)]
  have hN : (levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))) ^ 2
      = 2 ^ (2 * α) * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) := by
    rw [mul_pow, hK]
    field_simp
  have hG := Gamma_add_le_factorial_mul (a := 2 * α - 1) (by linarith) (by linarith) m
  rw [show (m : ℝ) + (2 * α - 1) + 1 = m + 2 * α by ring] at hG
  have hz : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ((m : ℝ) + 1) ^ (2 * α - 1) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hlow : ((m : ℝ) + 1) ^ (-(2 * α - 1)) ≤ (m ! : ℝ) / Real.Gamma (m + 2 * α) := by
    rw [le_div_iff₀ hGpos]
    calc _ ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ((m ! : ℝ) * ((m : ℝ) + 1) ^ (2 * α - 1)) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by rw [mul_comm (m ! : ℝ), ← mul_assoc, hz, one_mul]
  have h2 : (1 : ℝ) ≤ 2 ^ (2 * α) := Real.one_le_rpow (by norm_num) (by linarith)
  have hsq : (((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ^ 2
      ≤ (levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))) ^ 2 := by
    rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, show -(2 * α - 1) / 2 * ((2 : ℕ) : ℝ)
      = -(2 * α - 1) by push_cast; ring]
    have h0 : (0 : ℝ) ≤ (m ! : ℝ) / Real.Gamma (m + 2 * α) := by positivity
    nlinarith
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity)] at this

/-- **Lower pointwise bound (unconditional).** `|f_χ(2m+2)|` is controlled by `|c_m(α)|`. -/
theorem fM_le_towerCoeff (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∃ C, ∀ m : ℕ, 1 ≤ m →
      ‖fM χ (2 * m + 2)‖ ≤ C * ((m : ℝ) + 1) ^ ((2 * α - 1) / 2) * ‖towerCoeff χ α m‖
        + C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1)) := by
  obtain ⟨C1, hC1⟩ := norm_Gt_succ_sub_le χ
  obtain ⟨C2, hC2⟩ := norm_Gt_sub_fM_le χ
  set B1 := |C1|
  set B2 := |C2|
  have hB1 : 0 ≤ B1 := abs_nonneg _
  have hB2 : 0 ≤ B2 := abs_nonneg _
  refine ⟨2 + 4 * B1 + B2, fun m hm => ?_⟩
  have ha : 0 < 2 * α - 1 := by linarith
  have ha1 : 2 * α - 1 ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hNlow := levelN_lower hα hα1 m
  set a := 2 * α - 1 with ha_def
  set y := ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := 1 + Real.log ((m : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1); linarith
  set F := ‖fM χ (2 * m + 2)‖ with hF
  set P := ((m : ℝ) + 1) ^ (a / 2) with hP
  set Q := ((m : ℝ) + 1) ^ (-a / 2) with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, ← Real.rpow_add hx, show a / 2 + -a / 2 = 0 by ring, Real.rpow_zero]
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 < Q := by positivity
  set v : ℕ → ℂ := fun k => Gt χ k - Gt χ (m + 1) with hv
  set r : ℝ := ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k with hr
  set S : ℂ := ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * Gt χ k + (-1) ^ m * Gt χ (m + 1)
    with hS
  set A : ℂ := ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k with hA
  have hsplit : S = A + ((r : ℂ) + (-1) ^ m) * Gt χ (m + 1) := by
    have hrc : (r : ℂ) = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k := by
      rw [hr]; push_cast; rfl
    rw [hS, hA, hrc, add_mul, ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hv]; ring
  -- the Abel part
  have habel : ‖A‖ ≤ 2 * B1 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    refine abel_alt_bound hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk) (fun k _ hk => dd_le_inv ha ha1 hk) (fun k hk _ => ?_)
      (by simp [hv])
    have e : v k - v (k + 1) = -(Gt χ (k + 1) - Gt χ k) := by simp only [hv]; ring
    rw [e, norm_neg]
    exact (hC1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have habel' : ‖A‖ ≤ 4 * B1 * L * y := by
    have h1 := rpow_le_two_mul_succ hm (p := -1 / 2) (by norm_num) (by norm_num)
    have h2 : Real.log m ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : 0 ≤ 1 + Real.log m := by have := Real.log_nonneg hm1; linarith
    have h4 : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    calc _ ≤ _ := habel
      _ ≤ 2 * B1 * L * (2 * y) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h1 h4
            (by positivity)
      _ = 4 * B1 * L * y := by ring
  -- the boundary factor has modulus at least `1`
  have hr0 : 0 ≤ (-1 : ℝ) ^ m * r :=
    (alt_partial_sum_bounds (dd a m) hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk)).1
  have hone : 1 ≤ ‖(r : ℂ) + (-1) ^ m‖ := by
    have hsq : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have e : (r : ℂ) + (-1) ^ m = ((((-1 : ℝ) ^ m * r + 1 : ℝ)) : ℂ) * (-1) ^ m := by
      push_cast
      linear_combination (-(r : ℂ)) * hsq
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow,
      mul_one, abs_of_nonneg (by linarith)]
    linarith
  have hGt : ‖Gt χ (m + 1)‖ ≤ ‖S‖ + ‖A‖ := by
    have h1 : ‖Gt χ (m + 1)‖ ≤ ‖((r : ℂ) + (-1) ^ m) * Gt χ (m + 1)‖ := by
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hone
    have h2 : ((r : ℂ) + (-1) ^ m) * Gt χ (m + 1) = S - A := by rw [hsplit]; ring
    rw [h2] at h1
    exact h1.trans ((norm_sub_le _ _).trans (le_of_eq rfl))
  -- `f_χ(2m+2)` against `G(m+1)`
  have hfG : F ≤ ‖Gt χ (m + 1)‖ + B2 * y := by
    have h := hC2 (m + 1) (by omega)
    push_cast at h
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * m + 2 by ring] at h
    have h' : F ≤ ‖Gt χ (m + 1)‖ + ‖Gt χ (m + 1) - fM χ (2 * m + 2)‖ := by
      have := norm_sub_le (Gt χ (m + 1)) (Gt χ (m + 1) - fM χ (2 * m + 2))
      simpa using this
    have h'' : C2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ B2 * y :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith
  -- `‖S‖ ≤ 2 (m+1)^{a/2} ‖c_m‖`
  have hSc : ‖S‖ ≤ 2 * P * ‖towerCoeff χ α m‖ := by
    have hc : ‖towerCoeff χ α m‖
        = |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| / 2 * ‖S‖ := by
      rw [towerCoeff_eq_alt χ hα m, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_two]
    rw [hc]
    have hS0 := norm_nonneg S
    have h1 : Q * ‖S‖ ≤ |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| * ‖S‖ :=
      mul_le_mul_of_nonneg_right hNlow hS0
    have h2 : P * (Q * ‖S‖) ≤ P * (|levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| * ‖S‖) :=
      mul_le_mul_of_nonneg_left h1 hP0
    rw [← mul_assoc, hPQ, one_mul] at h2
    linarith
  have hyL : B2 * y ≤ B2 * y * L := le_mul_of_one_le_right (by positivity) hL1
  have hc0 : 0 ≤ P * ‖towerCoeff χ α m‖ := by positivity
  have hyL0 : 0 ≤ y * L := by positivity
  calc F ≤ 2 * P * ‖towerCoeff χ α m‖ + 4 * B1 * L * y + B2 * y * L := by linarith
    _ ≤ (2 + 4 * B1 + B2) * P * ‖towerCoeff χ α m‖ + (2 + 4 * B1 + B2) * y * L := by
        have e1 : (2 + 4 * B1 + B2) * P * ‖towerCoeff χ α m‖
            = 2 * P * ‖towerCoeff χ α m‖ + (4 * B1 + B2) * (P * ‖towerCoeff χ α m‖) := by ring
        have e2 : (2 + 4 * B1 + B2) * y * L = 4 * B1 * L * y + B2 * y * L + 2 * (y * L) := by ring
        have h3 : 0 ≤ (4 * B1 + B2) * (P * ‖towerCoeff χ α m‖) := by positivity
        rw [e1, e2]
        linarith

/-- `(1 + log y)² ≤ (1 + 2/ε)² y^ε` for `y ≥ 1` and `ε > 0`. -/
lemma one_add_log_sq_le_rpow {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 1 ≤ y) :
    (1 + Real.log y) ^ 2 ≤ (1 + 2 / ε) ^ 2 * y ^ ε := by
  have hy0 : 0 < y := by linarith
  have hl := Real.log_le_rpow_div hy0.le (by positivity : (0 : ℝ) < ε / 2)
  have hl0 := Real.log_nonneg hy
  have h1 : (1 : ℝ) ≤ y ^ (ε / 2) := Real.one_le_rpow hy (by positivity)
  have h2 : 1 + Real.log y ≤ (1 + 2 / ε) * y ^ (ε / 2) := by
    have e : y ^ (ε / 2) / (ε / 2) = 2 / ε * y ^ (ε / 2) := by field_simp
    rw [e] at hl
    nlinarith
  have h3 : y ^ ε = y ^ (ε / 2) * y ^ (ε / 2) := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [h3]
  have h4 : 0 ≤ 1 + Real.log y := by linarith
  calc (1 + Real.log y) ^ 2 ≤ ((1 + 2 / ε) * y ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ h4 h2 2
    _ = _ := by ring

/-- Pointwise bound on `(2m, 2m+2]`:
`|f(x)|² x^{1-2α} ≤ (m+1)^{-a} (2 |f(2m+2)|² + 4K²/m)`. -/
lemma tail_pointwise_le (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) :
    ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖fM χ (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have hd := hK x (2 * m + 2) (by linarith) hx2 (by linarith)
  have he0 : 0 ≤ x ^ (-1 / 2 : ℝ) := by positivity
  have he2 : (x ^ (-1 / 2 : ℝ)) ^ 2 = 1 / x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num [Real.rpow_neg_one]
  set e := x ^ (-1 / 2 : ℝ) with he
  set A := ‖fM χ (2 * m + 2)‖
  have hKe : |K| * e * (2 * m + 2 - x) ≤ 2 * (|K| * e) := by
    have : 0 ≤ |K| * e := by positivity
    nlinarith
  have hD : ‖fM χ x - fM χ (2 * m + 2)‖ ≤ 2 * (|K| * e) := by
    refine hd.trans (le_trans ?_ hKe)
    have h0 : 0 ≤ (2 * m + 2 - x) * e := mul_nonneg (by linarith) he0
    calc K * (2 * m + 2 - x) * e = K * ((2 * m + 2 - x) * e) := by ring
      _ ≤ |K| * ((2 * m + 2 - x) * e) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have htri : ‖fM χ x‖ ≤ A + 2 * (|K| * e) := by
    have := norm_sub_norm_le (fM χ x) (fM χ (2 * m + 2))
    linarith
  have hsq : ‖fM χ x‖ ^ 2 ≤ 2 * A ^ 2 + 4 * K ^ 2 / m := by
    have h2 : ‖fM χ x‖ ^ 2 ≤ (A + 2 * (|K| * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h3 : (A + 2 * (|K| * e)) ^ 2 ≤ 2 * A ^ 2 + 8 * K ^ 2 * e ^ 2 := by
      have : |K| ^ 2 = K ^ 2 := sq_abs K
      nlinarith [sq_nonneg (A - 2 * (|K| * e))]
    have h4 : 8 * K ^ 2 * e ^ 2 ≤ 4 * K ^ 2 / m := by
      rw [he2, show 8 * K ^ 2 * (1 / x) = 4 * K ^ 2 * (2 / x) by ring,
        show 4 * K ^ 2 / (m : ℝ) = 4 * K ^ 2 * (1 / m) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hx0 (by linarith)]
      linarith
    linarith
  have hw : x ^ (1 - 2 * α) ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by
    rw [show 1 - 2 * α = -(2 * α - 1) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hw0 : 0 ≤ x ^ (1 - 2 * α) := by positivity
  calc ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤ (2 * A ^ 2 + 4 * K ^ 2 / m) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hw0
    _ ≤ (2 * A ^ 2 + 4 * K ^ 2 / m) * ((m : ℝ) + 1) ^ (-(2 * α - 1)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Integrated form of `tail_pointwise_le` over `(2m, 2m+2]` (no integrability needed). -/
lemma tail_setIntegral_le (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      ≤ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖fM χ (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hvol : volume.real (Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) = 2 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hfin : volume (Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) ≠ ⊤ := measure_Ioc_lt_top.ne
  calc _ ≤ ∫ _ in Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2),
        ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖fM χ (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m) := by
        refine integral_mono_of_nonneg ?_ (integrableOn_const hfin) ?_
        · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
            fun x hx => by
              have : 0 < x := by linarith [hx.1]
              show (0 : ℝ) ≤ _
              positivity)
        · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
            fun x hx => tail_pointwise_le χ hα hK hm hx)
    _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul]

/-- **Integral from the tower (unconditional).** -/
theorem integral_tail_le_of_tower (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) :
    ∃ C, ∀ n M : ℕ, 1 ≤ n →
      (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
        ≤ C * (∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2) + C * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
  obtain ⟨C0, hC0⟩ := fM_le_towerCoeff χ hα hα1
  obtain ⟨K0, hK0⟩ := norm_fM_sub_le χ
  set B := |C0| with hBdef
  set K := |K0| with hKdef
  have hB0 : 0 ≤ B := abs_nonneg _
  have hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ) := by
    intro x y hx hxy hy
    refine (hK0 x y hx hxy hy).trans ?_
    have h0 : 0 ≤ (y - x) * x ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    calc K0 * (y - x) * x ^ (-1 / 2 : ℝ) = K0 * ((y - x) * x ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ K * ((y - x) * x ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have ha : 0 < 2 * α - 1 := by linarith
  set a := 2 * α - 1 with ha_def
  have ha2 : 0 < a / 2 := by positivity
  set Ka := (1 + 2 / (a / 2)) ^ 2 with hKa
  have hKa0 : 0 ≤ Ka := sq_nonneg _
  set D := 8 * B ^ 2 * Ka + 16 * K ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨8 * B ^ 2 + D * (a / 2)⁻¹, fun n M hn => ?_⟩
  set g : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hg
  set bd : ℕ → ℝ := fun m =>
    2 * (((m : ℝ) + 1) ^ (-a) * (2 * ‖fM χ (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m)) with hbd
  have hbd0 : ∀ m, 0 ≤ bd m := fun m => by simp only [hbd]; positivity
  -- step 1: the integral is at most `Σ bd m`
  have hstep : ∀ M', n ≤ M' → IntegrableOn g (Ioc (2 * (n : ℝ)) (2 * (M' : ℝ))) →
      (∫ x in Ioc (2 * (n : ℝ)) (2 * (M' : ℝ)), g x) ≤ ∑ m ∈ Ico n M', bd m := by
    intro M' hM'
    induction M', hM' using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hI
      have hj1 : 1 ≤ j := le_trans hn hj
      have hnj : 2 * (n : ℝ) ≤ 2 * (j : ℝ) := by
        have : (n : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      have hsplit : Ioc (2 * (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ))
          = Ioc (2 * (n : ℝ)) (2 * (j : ℝ)) ∪ Ioc (2 * (j : ℝ)) (2 * (j : ℝ) + 2) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hnj (by linarith)]; push_cast; ring_nf
      rw [hsplit] at hI ⊢
      rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hI.mono_set subset_union_left) (hI.mono_set subset_union_right), sum_Ico_succ_top hj]
      exact add_le_add (ih (hI.mono_set subset_union_left)) (tail_setIntegral_le χ hα hK hj1)
  have hint : (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), g x) ≤ ∑ m ∈ Ico n M, bd m := by
    by_cases hI : IntegrableOn g (Ioc (2 * (n : ℝ)) (2 * (M : ℝ)))
    · rcases le_or_gt n M with hnM | hnM
      · exact hstep M hnM hI
      · have hM : (M : ℝ) < n := by exact_mod_cast hnM
        rw [Set.Ioc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
        exact sum_nonneg fun m _ => hbd0 m
    · rw [integral_undef hI]
      exact sum_nonneg fun m _ => hbd0 m
  -- step 2: termwise bound `bd m ≤ 8 B² |c_m|² + D (m+1)^{-1-a/2}`
  have hterm : ∀ m ∈ Finset.Ico n M,
      bd m ≤ 8 * B ^ 2 * ‖towerCoeff χ α m‖ ^ 2 + D * ((m : ℝ) + 1) ^ (-1 - a / 2) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    set t : ℝ := (m : ℝ) + 1 with ht
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    set c := ‖towerCoeff χ α m‖ with hc
    set F := ‖fM χ (2 * m + 2)‖ with hF
    set z := t ^ (-a) with hz
    set P := t ^ (a / 2) with hP
    set y := t ^ (-1 / 2 : ℝ) with hy
    set L := 1 + Real.log t with hL
    set E := t ^ (-1 - a / 2) with hE
    set w := t ^ (-a - 1) with hw
    have hc0 : 0 ≤ c := norm_nonneg _
    have hF0 : 0 ≤ F := norm_nonneg _
    have hz0 : 0 ≤ z := by positivity
    have hP0 : 0 ≤ P := by positivity
    have hy0 : 0 ≤ y := by positivity
    have hL0 : 0 ≤ L := by have := Real.log_nonneg ht1; linarith
    have hzP : z * P ^ 2 = 1 := by
      rw [hz, hP, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      norm_num
    have hzy : z * y ^ 2 = w := by
      rw [hz, hy, hw, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    have hwE : w ≤ E := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hwL : w * L ^ 2 ≤ Ka * E := by
      have h1 := one_add_log_sq_le_rpow ha2 ht1
      have h2 : w * t ^ (a / 2) = E := by
        rw [hw, hE, ← Real.rpow_add ht0]; ring_nf
      calc w * L ^ 2 ≤ w * (Ka * t ^ (a / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Ka * E := by rw [← h2]; ring
    have hzm : z / m ≤ 2 * w := by
      have hw' : w = z / t := by rw [hw, hz]; exact Real.rpow_sub_one ht0.ne' (-a)
      rw [hw', div_le_iff₀ (by linarith), show 2 * (z / t) * m = z * (2 * m / t) by ring]
      exact le_mul_of_one_le_right hz0 (by rw [le_div_iff₀ ht0]; linarith)
    -- the pointwise lower bound, with `|C₀|`
    have hFb : F ≤ B * P * c + B * y * L := by
      have h : F ≤ C0 * P * c + C0 * y * L := hC0 m hm1
      have e1 : C0 * P * c ≤ B * P * c := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C0) (mul_nonneg hP0 hc0)
        calc C0 * P * c = C0 * (P * c) := by ring
          _ ≤ B * (P * c) := this
          _ = _ := by ring
      have e2 : C0 * y * L ≤ B * y * L := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C0) (mul_nonneg hy0 hL0)
        calc C0 * y * L = C0 * (y * L) := by ring
          _ ≤ B * (y * L) := this
          _ = _ := by ring
      linarith
    have hF2 : F ^ 2 ≤ 2 * B ^ 2 * P ^ 2 * c ^ 2 + 2 * B ^ 2 * y ^ 2 * L ^ 2 := by
      have h1 : F ^ 2 ≤ (B * P * c + B * y * L) ^ 2 := pow_le_pow_left₀ hF0 hFb 2
      nlinarith [sq_nonneg (B * P * c - B * y * L)]
    have hzF : z * F ^ 2 ≤ 2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E) := by
      have h1 := mul_le_mul_of_nonneg_left hF2 hz0
      have e : z * (2 * B ^ 2 * P ^ 2 * c ^ 2 + 2 * B ^ 2 * y ^ 2 * L ^ 2)
          = 2 * B ^ 2 * c ^ 2 * (z * P ^ 2) + 2 * B ^ 2 * ((z * y ^ 2) * L ^ 2) := by ring
      rw [e, hzP, hzy] at h1
      have h2 := mul_le_mul_of_nonneg_left hwL (by positivity : (0 : ℝ) ≤ 2 * B ^ 2)
      linarith
    have hbdm : bd m = 4 * (z * F ^ 2) + 8 * K ^ 2 * (z / m) := by
      simp only [hbd]; ring
    rw [hbdm]
    have h3 := mul_le_mul_of_nonneg_left hzm (by positivity : (0 : ℝ) ≤ 8 * K ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hwE (by positivity : (0 : ℝ) ≤ 16 * K ^ 2)
    calc 4 * (z * F ^ 2) + 8 * K ^ 2 * (z / m)
        ≤ 4 * (2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E)) + 8 * K ^ 2 * (2 * w) :=
          add_le_add (by linarith) h3
      _ ≤ 4 * (2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E)) + 16 * K ^ 2 * E := by
          have e : 8 * K ^ 2 * (2 * w) = 16 * K ^ 2 * w := by ring
          linarith
      _ = _ := by rw [hD]; ring
  -- step 3: sum the error terms
  have hsum : ∑ m ∈ Ico n M, bd m ≤ 8 * B ^ 2 * ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2
      + D * ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - a / 2) := by
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_add_distrib, mul_sum, mul_sum]
  have hE := sum_Ico_rpow_le ha2 hn M
  have hc2 : 0 ≤ ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : 0 ≤ (n : ℝ) ^ (-(a / 2)) := by positivity
  have hDa : 0 ≤ D * (a / 2)⁻¹ := by positivity
  rw [show -(2 * α - 1) / 2 = -(a / 2) by rw [ha_def]; ring]
  calc (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), g x) ≤ _ := hint
    _ ≤ _ := hsum
    _ ≤ 8 * B ^ 2 * ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 + D * ((a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hD0)
    _ ≤ _ := by
        have e : D * ((a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2))) = D * (a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2)) := by
          ring
        rw [e]
        have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDa : 8 * B ^ 2 ≤ _) hc2
        have h2 := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity) : D * (a / 2)⁻¹ ≤ 8 * B ^ 2 + _) hn0
        linarith

end RiemannLab
