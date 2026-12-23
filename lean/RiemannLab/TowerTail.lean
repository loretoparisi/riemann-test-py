import RiemannLab.TowerCoeff
import RiemannLab.TowerSum
import RiemannLab.TowerAbel
import RiemannLab.Counterterm

/-!
# Pointwise bound and the GRH tail rate of Majorana's tower

Let `a = 2α - 1` and let `c_m = towerCoeff χ α m` be the tower coefficients of `f_χ`. The exact
alternating formula `towerCoeff_eq_alt`,

  `c_m = (N_m/2) (Σ_{k=1}^m d_k (-1)^k G(k) + (-1)^m G(m+1))`,

with `N_m = K_m m!/Γ(m+2α)` and `d_k = b_{m-k} - b_{m-k+1}`, comes from the Laplace structure of
`f_χ`: `f_χ` is an absolutely convergent combination of `e^{-λx} - 1`, and each exponential has
explicit Laguerre coefficients. Together with the regularity of the discrete twin `G(k) ≈ f_χ(2k)`
(`TowerG.lean`) it localises `c_m` at the turning point `x = 2m` of the `m`-th basis function.

**Proved here (no `sorry`).**

* `dd_le_inv`, `dd_mono`: for `0 < a ≤ 1` the weights satisfy `d_k ≤ 1/(m-k+1)` and
  `d_k ≤ d_{k+1}`, because `d_k = b_{m-k}(1-a)/(m-k+1)` and `b_j/(j+1)` decreases.
* `towerCoeff_pointwise` (unconditional):
  `|c_m| ≤ C (m+1)^{-a/2} (|f_χ(2m+2)| + (m+1)^{-1/2}(1 + log(m+1)))` for `m ≥ 1`. The proof applies
  `abel_alt_bound` to `v_k = G(k) - G(m+1)`, bounds the boundary term by `|Σ d_k (-1)^k| ≤ d_m ≤ 1`
  and `|G(m+1) - f_χ(2m+2)| ≪ m^{-1/2}`, and uses `N_m² ≤ 2^{2α}(m+a)^{-a}` (`levelNorm_sq_le`).
* `tower_tail_grh_partial`, `tower_tail_grh` (under GRH, `3/4 < α' < α ≤ 1`):
  `Σ_{m ≥ n} |c_m(α)|² ≤ C n^{2α'-2α}`. Squaring the pointwise bound splits the tail into the
  sampled part, which `sum_fM_sq_le_integral` and `tail_weight_shift` (with `X = 2n`) bound by
  `C ∫_{2n}^∞ |f_χ|² x^{1-2α} dx + C n^{-a} ≤ C n^{2α'-2α} ‖f_χ‖²_{α'}`, and the error
  `Σ_{m ≥ n} (m+1)^{-1-a}(1 + log(m+1))² ≤ 81 Σ_{m ≥ n} (m+1)^{-1-δ} ≤ 81 δ⁻¹ n^{-δ}` with
  `δ = 2α - 5/4` (`one_add_log_sq_le`, `sum_Ico_rpow_le`); `δ ≥ 2α - 2α'` since `α' > 5/8`.
  GRH enters only through `integrableOn_fM_of_GRH` at `α' < 1`, so `α = 1` is covered.

The structure of `f_χ` is essential. The tempting general statement "`f ∈ H_{α'}` for some
`α' < α` implies tail decay of the `α`-tower coefficients" is false. Laguerre coefficients also
see smoothness, and a weight alone gives no decay. A counterexample is
`f = |x - 1|^{-0.45} · 1_{[0.5, 1.5]}`: it lies in every `H_β`, but its coefficients satisfy
`|c_m|² ~ m^{-1.05}`, so `Σ_{m ≤ n} m^{2(α-α')} |c_m|²` diverges for `α = 0.9`, `α' = 0.8`.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `d_k = b_{m-k} (1-a)/(m-k+1)`. -/
lemma dd_eq {a : ℝ} (ha : 0 < a) (m k : ℕ) :
    dd a m k = bb a (m - k) * (1 - a) / (((m - k : ℕ) : ℝ) + 1) := by
  have hj : (0 : ℝ) < ((m - k : ℕ) : ℝ) + 1 := by positivity
  rw [dd, bb_succ ha]
  field_simp
  ring

lemma dd_le_inv {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {m k : ℕ} (hk : k ≤ m) :
    dd a m k ≤ 1 / ((m : ℝ) - k + 1) := by
  have hc : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hk]
  have hj : (0 : ℝ) < ((m - k : ℕ) : ℝ) + 1 := by positivity
  rw [dd_eq ha, ← hc]
  refine div_le_div_of_nonneg_right ?_ hj.le
  have h1 := bb_le_one ha ha1 (m - k)
  have h0 := (bb_pos ha (m - k)).le
  nlinarith

lemma dd_mono {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {m k : ℕ} (hk : k < m) :
    dd a m k ≤ dd a m (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - (k + 1), by omega⟩
  rw [dd_eq ha, dd_eq ha, show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega,
    bb_succ ha]
  have hb := bb_pos ha j
  have hj := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have h1a : 0 ≤ 1 - a := by linarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : bb a j * (a + j) / (j + 1) ≤ bb a j := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : bb a j * (a + j) / (j + 1) * (1 - a) ≤ bb a j * (1 - a) :=
    mul_le_mul_of_nonneg_right this h1a
  have h3 : 0 ≤ bb a j * (1 - a) := mul_nonneg hb.le h1a
  nlinarith

/-- Telescoping step: `δ (m+1)^{-1-δ} ≤ m^{-δ} - (m+1)^{-δ}` for `m > 0`. -/
lemma rpow_tel_step {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 < m) :
    δ * (m + 1) ^ (-1 - δ) ≤ m ^ (-δ) - (m + 1) ^ (-δ) := by
  have hm1 : 0 < m + 1 := by linarith
  have hlog : 1 / (m + 1) ≤ Real.log ((m + 1) / m) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hm1 hm)
    rw [inv_div] at this
    have e : 1 - m / (m + 1) = 1 / (m + 1) := by field_simp; ring
    linarith
  have hratio : 1 + δ / (m + 1) ≤ ((m + 1) / m) ^ δ := by
    rw [Real.rpow_def_of_pos (div_pos hm1 hm)]
    have := Real.add_one_le_exp (Real.log ((m + 1) / m) * δ)
    have h2 : δ / (m + 1) ≤ Real.log ((m + 1) / m) * δ := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hlog hδ.le
    linarith
  rw [Real.div_rpow hm1.le hm.le] at hratio
  set u := (m + 1) ^ δ with hu
  set v := m ^ δ with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos hm1 _
  have hv0 : 0 < v := Real.rpow_pos_of_pos hm _
  rw [show -1 - δ = -δ - 1 by ring, Real.rpow_sub_one hm1.ne', Real.rpow_neg hm1.le,
    Real.rpow_neg hm.le, ← hu, ← hv]
  rw [le_div_iff₀ hv0] at hratio
  have key : v * (m + 1) + δ * v ≤ u * (m + 1) := by
    have h := mul_le_mul_of_nonneg_right hratio hm1.le
    have e : (1 + δ / (m + 1)) * v * (m + 1) = v * (m + 1) + δ * v := by field_simp
    linarith
  rw [show δ * (u⁻¹ / (m + 1)) = δ / (u * (m + 1)) by field_simp, sub_eq_add_neg,
    ← sub_eq_add_neg, inv_sub_inv hv0.ne' hu0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hu0 hv0]

/-- `Σ_{m ∈ [n, M)} (m+1)^{-1-δ} ≤ δ⁻¹ n^{-δ}` for `n ≥ 1`. -/
lemma sum_Ico_rpow_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - δ) ≤ δ⁻¹ * (n : ℝ) ^ (-δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge M n with hM | hM
  · rw [Finset.Ico_eq_empty_of_le hM.le, sum_empty]; positivity
  have key : ∀ M, n ≤ M →
      ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - δ) ≤ δ⁻¹ * ((n : ℝ) ^ (-δ) - (M : ℝ) ^ (-δ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ K hK ih =>
      rw [sum_Ico_succ_top hK]
      have hK0 : (0 : ℝ) < K := lt_of_lt_of_le hn0 (by exact_mod_cast hK)
      have h := rpow_tel_step hδ hK0
      have h' : ((K : ℝ) + 1) ^ (-1 - δ) ≤ δ⁻¹ * ((K : ℝ) ^ (-δ) - ((K : ℝ) + 1) ^ (-δ)) := by
        rw [le_inv_mul_iff₀ hδ]; exact h
      push_cast
      have e : δ⁻¹ * ((n : ℝ) ^ (-δ) - ((K : ℝ) + 1) ^ (-δ)) =
          δ⁻¹ * ((n : ℝ) ^ (-δ) - (K : ℝ) ^ (-δ)) + δ⁻¹ * ((K : ℝ) ^ (-δ) - ((K : ℝ) + 1) ^ (-δ)) := by
        ring
      rw [e]; exact add_le_add ih h'
  refine (key M hM).trans ?_
  have : 0 ≤ (M : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have : 0 < δ⁻¹ := inv_pos.mpr hδ
  nlinarith


/-- For `m ≥ 1` and `p ≤ 0`: `m^p ≤ 2 (m+1)^p` when `-1 ≤ p`. -/
lemma rpow_le_two_mul_succ {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : p ≤ 0) (hp1 : -1 ≤ p) :
    (m : ℝ) ^ p ≤ 2 * ((m : ℝ) + 1) ^ p := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ p ≤ (((m : ℝ) + 1) / 2) ^ p :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
  rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    at h1
  have h2 : (2 : ℝ) ^ (-p) ≤ 2 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at h2
  have h3 : 0 ≤ ((m : ℝ) + 1) ^ p := by positivity
  nlinarith

/-- The normalising constant `N_m = K_m m!/Γ(m+2α)` is at most `3 (m+1)^{-a/2}` for `m ≥ 1`. -/
lemma abs_levelN_le {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| ≤
      3 * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set y := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by
    rw [sq, hy, ← Real.rpow_add hx]; congr 1; ring
  have hL := levelNorm_sq_le hα hα1 m
  have h1 : ((m : ℝ) + (2 * α - 1)) ^ (-(2 * α - 1)) ≤ (((m : ℝ) + 1) / 2) ^ (-(2 * α - 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow hx.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg]
    at h1
  have h2 : (2 : ℝ) ^ (2 * α - 1) ≤ 2 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ (2 * α) ≤ 2 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at h2
  rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h3
  have h4 : 0 ≤ ((m : ℝ) + (2 * α - 1)) ^ (-(2 * α - 1)) :=
    Real.rpow_nonneg (by linarith) _
  have h5 : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by positivity
  have h6 : (0 : ℝ) ≤ 2 ^ (2 * α) := by positivity
  have hsq : (levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))) ^ 2 ≤ (3 * y) ^ 2 := by
    rw [mul_pow (3 : ℝ), hy2]
    calc _ ≤ 2 ^ (2 * α) * ((m : ℝ) + (2 * α - 1)) ^ (-(2 * α - 1)) := hL
      _ ≤ 4 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * 2) := by
          refine mul_le_mul h3 (h1.trans ?_) h4 (by norm_num)
          exact mul_le_mul_of_nonneg_left h2 h5
      _ ≤ _ := by nlinarith
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * y)] at this


/-- **Pointwise bound (unconditional).** -/
theorem towerCoeff_pointwise_of (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {C1 C2 : ℝ} (hC1 : ∀ k : ℕ, 1 ≤ k → ‖Gt χ (k + 1) - Gt χ k‖ ≤ C1 * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hC2 : ∀ k : ℕ, 1 ≤ k → ‖Gt χ k - fM χ (2 * k)‖ ≤ C2 * (k : ℝ) ^ (-1 / 2 : ℝ)) :
    ∀ m : ℕ, 1 ≤ m →
      ‖towerCoeff χ α m‖ ≤ 3 / 2 * (2 + 4 * |C1| + 2 * |C2|) * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
        (‖fM χ (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  set B1 := |C1|
  set B2 := |C2|
  have hB1 : 0 ≤ B1 := abs_nonneg _
  have hB2 : 0 ≤ B2 := abs_nonneg _
  set K := 2 + 4 * B1 + 2 * B2 with hK
  intro m hm
  have ha : 0 < 2 * α - 1 := by linarith
  have ha1 : 2 * α - 1 ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a := 2 * α - 1 with ha_def
  set y := ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := 1 + Real.log ((m : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1); linarith
  set F := ‖fM χ (2 * m + 2)‖ with hF
  have hF0 : 0 ≤ F := norm_nonneg _
  set v : ℕ → ℂ := fun k => Gt χ k - Gt χ (m + 1) with hv
  set r : ℝ := ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k with hr
  have hsplit : ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * Gt χ k + (-1) ^ m * Gt χ (m + 1)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k + ((r : ℂ) + (-1) ^ m) * Gt χ (m + 1) := by
    have hrc : (r : ℂ) = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k := by
      rw [hr]; push_cast; rfl
    rw [hrc, add_mul, ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hv]; ring
  -- the Abel part
  have habel : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤
      2 * B1 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    refine abel_alt_bound hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk) (fun k _ hk => dd_le_inv ha ha1 hk) (fun k hk _ => ?_)
      (by simp [hv])
    have e : v k - v (k + 1) = -(Gt χ (k + 1) - Gt χ k) := by simp only [hv]; ring
    rw [e, norm_neg]
    exact (hC1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have habel' : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤ 4 * B1 * L * y := by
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
  -- the boundary part
  have hrabs : |r| ≤ 1 := by
    have h := abs_alt_partial_sum_le (dd a m) hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk)
    have h' := dd_le_inv ha ha1 (le_refl m)
    simp only [sub_self, zero_add, div_one] at h'
    exact h.trans h'
  have hGt : ‖Gt χ (m + 1)‖ ≤ F + B2 * y := by
    have h := hC2 (m + 1) (by omega)
    push_cast at h
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * m + 2 by ring] at h
    have h' : ‖Gt χ (m + 1)‖ ≤ ‖fM χ (2 * m + 2)‖ + ‖Gt χ (m + 1) - fM χ (2 * m + 2)‖ := by
      have := norm_add_le (fM χ (2 * m + 2)) (Gt χ (m + 1) - fM χ (2 * m + 2))
      simpa using this
    have h'' : C2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ B2 * y :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith
  have hbd : ‖((r : ℂ) + (-1) ^ m) * Gt χ (m + 1)‖ ≤ 2 * (F + B2 * y) := by
    rw [norm_mul]
    have : ‖(r : ℂ) + (-1) ^ m‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow]
      linarith
    exact mul_le_mul this hGt (norm_nonneg _) (by norm_num)
  have hS : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * Gt χ k + (-1) ^ m * Gt χ (m + 1)‖
      ≤ K * (F + y * L) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e1 : B2 * y ≤ B2 * y * L := le_mul_of_one_le_right (by positivity) hL1
    have e2 : 0 ≤ B1 * L * y := by positivity
    rw [hK]
    nlinarith
  rw [towerCoeff_eq_alt χ hα m, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two]
  have hN := abs_levelN_le hα hα1 hm
  have hz : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) := by positivity
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ (3 * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) / 2 * (K * (F + y * L)) :=
        mul_le_mul (div_le_div_of_nonneg_right hN (by norm_num)) hS (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Pointwise bound (existential form of `towerCoeff_pointwise_of`). -/
theorem towerCoeff_pointwise (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∃ C, ∀ m : ℕ, 1 ≤ m →
      ‖towerCoeff χ α m‖ ≤ C * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
        (‖fM χ (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  obtain ⟨C1, hC1⟩ := norm_Gt_succ_sub_le χ
  obtain ⟨C2, hC2⟩ := norm_Gt_sub_fM_le χ
  exact ⟨_, towerCoeff_pointwise_of χ hα hα1 hC1 hC2⟩

/-- `(1 + log y)² ≤ 81 y^{1/4}` for `y ≥ 1`. -/
lemma one_add_log_sq_le {y : ℝ} (hy : 1 ≤ y) : (1 + Real.log y) ^ 2 ≤ 81 * y ^ (1 / 4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hl := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 8)
  have hl0 := Real.log_nonneg hy
  have h1 : (1 : ℝ) ≤ y ^ (1 / 8 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have h2 : 1 + Real.log y ≤ 9 * y ^ (1 / 8 : ℝ) := by
    rw [div_eq_mul_inv, show ((1 : ℝ) / 8)⁻¹ = 8 by norm_num] at hl; linarith
  have h3 : y ^ (1 / 4 : ℝ) = y ^ (1 / 8 : ℝ) * y ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hy0]; norm_num
  rw [h3]
  nlinarith

/-- Squared pointwise bound, split into the sampled part and a summable error. -/
lemma sq_pointwise_split {C z F y L u δ : ℝ} (hz2 : z ^ 2 = u) (hu : 0 ≤ u)
    (hyL : u * (y ^ 2 * L ^ 2) ≤ 81 * δ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ C * z * (F + y * L)) :
    c ^ 2 ≤ 2 * C ^ 2 * (u * F ^ 2 + 81 * δ) := by
  have h1 : c ^ 2 ≤ (C * z * (F + y * L)) ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have h2 : (F + y * L) ^ 2 ≤ 2 * (F ^ 2 + y ^ 2 * L ^ 2) := by nlinarith [sq_nonneg (F - y * L)]
  have h3 : (C * z * (F + y * L)) ^ 2 = C ^ 2 * u * (F + y * L) ^ 2 := by rw [← hz2]; ring
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg _
  calc c ^ 2 ≤ C ^ 2 * u * (F + y * L) ^ 2 := h3 ▸ h1
    _ ≤ C ^ 2 * u * (2 * (F ^ 2 + y ^ 2 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC2 hu)
    _ = 2 * C ^ 2 * (u * F ^ 2 + u * (y ^ 2 * L ^ 2)) := by ring
    _ ≤ 2 * C ^ 2 * (u * F ^ 2 + 81 * δ) := by gcongr

/-- The explicit constant of `tower_tail_grh_partial_explicit`: with `S = Σ' b = ζ(2)`,
`C_p = 3/2 (2 + 4|2S| + 2|3S + ‖C_χ‖|)` and `C₃ = 6 + |S + ‖C_χ‖|²/(2α - 1)`,
`towerConst χ α I = 2 C_p² (|C₃| I + |C₃| + 81/(2α - 5/4))`; see `towerConst_eq` for the closed form. -/
noncomputable def towerConst (χ : DirichletCharacter ℂ N) (α I : ℝ) : ℝ :=
  2 * (3 / 2 * (2 + 4 * |2 * ∑' n, b n| + 2 * |3 * ∑' n, b n + ‖Cχ χ‖|)) ^ 2 *
    (|6 + |∑' n, b n + ‖Cχ χ‖| ^ 2 / (2 * α - 1)| * I + |6 + |∑' n, b n + ‖Cχ χ‖| ^ 2 / (2 * α - 1)| +
      81 * (2 * α - 5 / 4)⁻¹)

/-- **Tail rate of Majorana's tower under GRH**, partial sums, explicit constant
`towerConst χ α I'` with `I' = ∫_0^∞ |f_χ|² x^{1-2α'}`. -/
theorem tower_tail_grh_partial_explicit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α α' : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) :
    ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
        towerConst χ α (∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α')) *
          (n : ℝ) ^ (2 * α' - 2 * α) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hα'0, hα'α⟩ := hα'
  have hC := towerCoeff_pointwise_of χ (α := α) (by linarith) hα1 (norm_Gt_succ_sub_le_explicit χ)
    (norm_Gt_sub_fM_le_explicit χ)
  set C := 3 / 2 * (2 + 4 * |2 * ∑' n, b n| + 2 * |3 * ∑' n, b n + ‖Cχ χ‖|) with hCdef
  have hf' := integrableOn_fM_of_GRH χ hχ hGRH (α := α') ⟨hα'0, by linarith⟩
  have hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    (tail_weight_shift (f := fM χ) hα'α.le le_rfl hf').1
  have hC3 := sum_fM_sq_le_integral_of χ (α := α) (by linarith) hα1 hint (norm_fM_sub_le_explicit χ)
  set C3 := 6 + |∑' n, b n + ‖Cχ χ‖| ^ 2 / (2 * α - 1) with hC3def
  set I' := ∫ x in Ioi (0 : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α') with hI'
  have hI'0 : 0 ≤ I' := setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => by positivity
  set δ := 2 * α - 5 / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  set p := 2 * α' - 2 * α with hp
  have hconst : towerConst χ α I' = 2 * C ^ 2 * (|C3| * I' + |C3| + 81 * δ⁻¹) := rfl
  rw [hconst]
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnp : 0 ≤ (n : ℝ) ^ p := by positivity
  -- termwise bound
  have hterm : ∀ m ∈ Finset.Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 +
        81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ?_ (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · rw [sq, ← Real.rpow_add hx]; congr 1; ring
    · have hy2 : (((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2]
      have hL := one_add_log_sq_le hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-1 : ℝ) *
          (81 * ((m : ℝ) + 1) ^ (1 / 4 : ℝ))) = 81 * ((m : ℝ) + 1) ^ (-1 - δ) := by
        rw [show ∀ A B D : ℝ, A * (B * (81 * D)) = 81 * (A * B * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        congr 2; ring
      rw [← e]
      gcongr
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hB := sum_Ico_rpow_le hδ0 hn M
  -- the integral tail
  have hT := (tail_weight_shift (f := fM χ) (X := 2 * n) hα'α.le (by linarith) hf').2
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have h2n : (2 * (n : ℝ)) ^ p ≤ (n : ℝ) ^ p :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith)
  -- `sum_fM_sq_le_integral`, in the form `Σ ≤ |C₃| ∫_{2n}^∞ |f|² x^{1-2α} + |C₃| n^{-a}`.
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    have hc3 : 0 ≤ |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by positivity
    linarith
  have hint1 : |C3| * ∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      |C3| * I' * (n : ℝ) ^ p := by
    calc _ ≤ |C3| * ((2 * (n : ℝ)) ^ p * I') := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ ≤ |C3| * ((n : ℝ) ^ p * I') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2n hI'0) (abs_nonneg _)
      _ = _ := by ring
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤ |C3| * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (abs_nonneg _)
  have hint3 : δ⁻¹ * (n : ℝ) ^ (-δ) ≤ δ⁻¹ * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (inv_nonneg.mpr hδ0.le)
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * I' * (n : ℝ) ^ p + |C3| * (n : ℝ) ^ p) + 81 * (δ⁻¹ * (n : ℝ) ^ p)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add hint1 hint2)) ?_) hC2
        exact mul_le_mul_of_nonneg_left (hB.trans hint3) (by norm_num)
    _ = _ := by ring

/-- **Tail rate of Majorana's tower under GRH**, partial sums. -/
theorem tower_tail_grh_partial (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) :
    ∃ C, ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α) :=
  ⟨_, tower_tail_grh_partial_explicit χ hχ hGRH hα hα'⟩

/-- **Tail rate of Majorana's tower under GRH**: `Σ_{m≥n} |c_m(α)|² ≪ n^{2α'-2α}` for `3/4 < α' < α ≤ 1`. -/
theorem tower_tail_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α α' : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) :
    Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α) := by
  obtain ⟨C, hC⟩ := tower_tail_grh_partial χ hχ hGRH hα hα'
  refine ⟨summable_of_sum_range_le (c := ‖towerCoeff χ α 0‖ ^ 2 + C * (1 : ℝ) ^ (2 * α' - 2 * α))
    (fun _ => sq_nonneg _) fun K => ?_, C, fun n hn => ?_⟩
  · have hsub : range K ⊆ insert 0 (Ico 1 K) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    calc _ ≤ ∑ m ∈ insert 0 (Ico 1 K), ‖towerCoeff χ α m‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = _ := by
          rw [sum_insert (by simp)]
      _ ≤ _ := by
          have := hC 1 le_rfl K
          push_cast at this ⊢
          linarith
  · refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun K => ?_
    have h := hC n hn (n + K)
    rw [sum_Ico_eq_sum_range, show n + K - n = K by omega] at h
    simpa only [add_comm n] using h

end RiemannLab
