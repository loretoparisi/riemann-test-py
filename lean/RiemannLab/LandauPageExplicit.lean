import RiemannLab.ZFRExplicitDirichlet
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

/-!
# Effective zero-free region for Dirichlet `L`-functions below height `1/2` (Landau–Page type)

CLASSICAL results, newly formalised in this repo, unconditional, uniform in the modulus `N`.
They complete `LFunction_zeroFree_explicit` (`ZFRExplicitDirichlet.lean`, zeros with
`|Im ρ| ≥ 1/2`) at low height. With `D_N = dvpD N = 400 (log(11 N + 1) + 10)`:

* **Non-real characters** (`χ² ≠ 1`): every zero `ρ` of `L(s, χ)` with `|Im ρ| < 1/2` has
  `Re ρ ≤ 1 - 13 / (87 D_N)` (`LFunction_zeroFree_low_of_sq_ne_one`). Combined with the region at
  height `≥ 1/2`: every zero has `Re ρ ≤ 1 - 13 / (87 D_N) / log(|Im ρ| + 3)`
  (`LFunction_zeroFree_explicit_of_sq_ne_one`).
* **Real non-principal characters** (`χ ≠ 1`, `χ² = 1`), Landau–Page box form: a finite set of
  zeros in the box `1 - 1/(4 D_N) ≤ Re u`, `|Im u| ≤ 1/(4 D_N)` has at most one element
  (`LFunction_real_lowBox_card_le_one`), every zero in that box is real
  (`LFunction_real_lowBox_zero_real`) and simple, `L'(u, χ) ≠ 0`
  (`LFunction_real_lowBox_deriv_ne_zero`). So the box holds at most one zero counted with
  multiplicity, and it is real.
* **Real non-principal characters, `1/(4 D_N) ≤ |Im ρ| < 1/2`**: `Re ρ ≤ 1 - 3 / (68 D_N)`
  (`LFunction_real_midHeight_zeroFree`). Combined (`LFunction_real_lowHeight_zeroFree`): the zeros
  with `|Im u| < 1/2` and `Re u ≥ 1 - 1/(25 D_N)` are real and simple, and there is at most one.

**Proof.** Landau's lemma at the centre (`landau_logDeriv_center`) on the ball of radius `1/4`
around `1 + d + i t` with `|t| ≤ 1`, `d = 1 / D_N`. For a non-principal `ψ` this ball needs no
height restriction (`L(·, ψ)` is entire) and `‖L(z, ψ)‖ ≤ N ‖z‖ / Re z ≤ 4 N`
(`norm_LFunction_le`). For (a): the 3-4-1 inequality `logDeriv_341` at `σ = 1 + d`, `t = Im ρ`,
with `χ²` non-principal. For (b): `logDeriv_341` at `t = 0` with `χ² = 1` gives
`0 ≤ -Re(L'/L(σ, 1) + L'/L(σ, χ))`; each box zero contributes `Re 1/(σ - u) ≥ (8/13) D_N`,
while the total is `≤ (1 + 1/10) D_N`. For simplicity, Landau's lemma is applied to
`dslope L u = L(z)/(z - u)` (maximum modulus on the sphere gives the ball bound), so a double zero
would contribute `2 Re 1/(σ - u)` (`lpx_landau_double`). For the mid range: `logDeriv_341` with
`χ² = 1_N` at `σ = 1 + d`, `d = 1/(4 D_N)`; the principal term at `σ + 2iγ` is handled by Landau's
lemma for the entire function `F_N(s) = (∏_{p|N}(1 - p^{-s})) ζ₁(s) = (s - 1) L(s, 1_N)`
(`lpx_trivial_logDeriv_upper`), so it is `≤ Re 1/(σ - 1 + 2iγ) + O(log D_N) ≤ (4/5) D_N + O(log)`
when `|γ| ≥ d`.

**Honesty label.** Classical (Landau 1918, Page 1935; Davenport ch. 14). The constants are explicit
and far from optimal. Together the results cover all of `|Im ρ| < 1/2` for every non-principal
`χ` mod `N`.
No exceptional-zero bound (Siegel) is claimed. This is **not** progress toward `ZeroFreeRe`,
`PickHypF` or GRH: no zero-free half-plane `Re s > θ`, `θ < 1`.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `log(1 + D_N) ≤ 10 + log(11 N + 1) / 10` (copy of the private lemma of
`ZFRExplicitDirichlet.lean`). -/
private lemma lpx_log_one_add_D_le :
    Real.log (1 + dvpD N) ≤ 10 + Real.log (11 * N + 1) / 10 := by
  set L := Real.log (11 * N + 1) with hL
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have he1 := Real.exp_one_gt_d9
  have h401 : Real.log 401 ≤ 7 := by
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_le_iff_le_exp (by norm_num), h7]
    have : (2.7182818283 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he1.le 7
    norm_num at this ⊢; linarith
  have hLy : Real.log ((L + 10) / 10) ≤ (L + 10) / 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h10 : Real.log 10 ≤ 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_le_iff_le_exp (by norm_num), h3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1.le 3
    norm_num at this ⊢; linarith
  rw [Real.log_div (by positivity) (by norm_num)] at hLy
  have hD : 1 + dvpD N ≤ 401 * (L + 10) := by
    unfold dvpD; rw [← hL]; nlinarith
  calc Real.log (1 + dvpD N) ≤ Real.log (401 * (L + 10)) :=
        Real.log_le_log (by unfold dvpD; rw [← hL]; positivity) hD
    _ = Real.log 401 + Real.log (L + 10) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 10 + L / 10 := by linarith

omit [NeZero N] in
lemma dvpD_ge : 4000 ≤ dvpD N := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
  unfold dvpD; linarith

/-- The exponent `M_N = log(11 N + 1) + log 2 + 1 + log(1 + D_N)` of the low-height ball bound. -/
def lpxM (N : ℕ) : ℝ := Real.log (11 * N + 1) + Real.log 2 + 1 + Real.log (1 + dvpD N)

omit [NeZero N] in
lemma lpxM_nonneg : 0 ≤ lpxM N := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h3 := Real.log_nonneg (show (1:ℝ) ≤ 1 + dvpD N by linarith [dvpD_ge (N := N)])
  unfold lpxM; linarith

omit [NeZero N] in
/-- The key numerical inequality: `3 + 5 (128/7) (M_N + 1) ≤ (12/25) D_N`. -/
lemma lpx_W : 3 + 5 * (128 / 7) * (lpxM N + 1) ≤ dvpD N * (12 / 25) := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlD := lpx_log_one_add_D_le (N := N)
  unfold lpxM dvpD at *
  linarith

/-- **Low-height ball bound, non-principal `ψ`.** On `closedBall (1 + d + i t) (1/4)` with
`d = 1 / D_N`, `|t| ≤ 1`: `‖L(z, ψ)‖ ≤ exp(M_N) ‖L(1 + d + i t, ψ)‖`. -/
theorem lpx_ball_bound (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) {t : ℝ} (ht : |t| ≤ 1) :
    ∀ z ∈ Metric.closedBall ((((1 + 1 / dvpD N : ℝ)) : ℂ) + (t : ℂ) * I) (1 / 4),
      ‖LFunction ψ z‖ ≤ Real.exp (lpxM N) *
        ‖LFunction ψ ((((1 + 1 / dvpD N : ℝ)) : ℂ) + (t : ℂ) * I)‖ := by
  set D := dvpD N with hDv
  set z₀ : ℂ := (((1 + 1 / D : ℝ)) : ℂ) + (t : ℂ) * I with hz₀
  have hD := dvpD_ge (N := N)
  rw [← hDv] at hD
  have hre : z₀.re = 1 + 1 / D := by simp [hz₀]
  have him : z₀.im = t := by simp [hz₀]
  have hd0 : 0 < 1 / D := by positivity
  have hd1 : 1 / D ≤ 1 / 9 := by
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := abs_re_le_norm (z - z₀)
  have h2 := abs_im_le_norm (z - z₀)
  rw [sub_re, hre] at h1
  rw [sub_im, him] at h2
  have hzre1 : 3 / 4 ≤ z.re := by have := neg_abs_le (z.re - (1 + 1 / D)); linarith
  have hzre2 : z.re ≤ 3 / 2 := by have := le_abs_self (z.re - (1 + 1 / D)); linarith
  have hzim : |z.im| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub z.im t
    linarith
  have hzpos : 0 < z.re := by linarith
  have hnz : ‖z‖ ≤ 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos hzpos]; linarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hLz : ‖LFunction ψ z‖ ≤ 4 * N := by
    refine (norm_LFunction_le ψ hψ hzpos).trans ?_
    rw [div_le_iff₀ hzpos]
    nlinarith [mul_le_mul_of_nonneg_left hnz hN0]
  have hinv := norm_inv_LFunction_le_of_one_lt ψ (s := z₀) (by rw [hre]; linarith)
  have hval : 1 / (z₀.re - 1) = D := by rw [hre, add_sub_cancel_left, one_div_one_div]
  rw [hval, norm_inv] at hinv
  have hLpos : 0 < ‖LFunction ψ z₀‖ := norm_pos_iff.mpr hinv.1
  have hQ : 1 ≤ ‖LFunction ψ z₀‖ * (1 + D) :=
    calc (1 : ℝ) = ‖LFunction ψ z₀‖ * ‖LFunction ψ z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
  have hexp : Real.exp (lpxM N) = (11 * N + 1) * 2 * Real.exp 1 * (1 + D) := by
    unfold lpxM
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by norm_num), Real.exp_log (by rw [← hDv]; linarith)]
  have he := Real.exp_one_gt_d9
  have hC : 4 * (N : ℝ) ≤ (11 * N + 1) * 2 * Real.exp 1 := by nlinarith
  rw [hexp]
  calc ‖LFunction ψ z‖ ≤ (11 * N + 1) * 2 * Real.exp 1 := hLz.trans hC
    _ ≤ (11 * N + 1) * 2 * Real.exp 1 * (‖LFunction ψ z₀‖ * (1 + D)) :=
        le_mul_of_one_le_right (by positivity) hQ
    _ = _ := by ring

/-- **Landau's lemma at a centre, non-principal `ψ`, finite sets of zeros.** If `Re z₀ > 1` and
`‖L(z, ψ)‖ ≤ exp M ‖L(z₀, ψ)‖` on `closedBall z₀ (1/4)`, then for every finite set `s` of zeros of
`L(·, ψ)` within `1/8` of `z₀`,
`-Re L'/L(z₀, ψ) + Σ_{u ∈ s} Re 1/(z₀ - u) ≤ (128/7)(M + 1)`. -/
theorem lpx_landau_set (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (z₀ : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hre : 1 < z₀.re)
    (hb : ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤ Real.exp M * ‖LFunction ψ z₀‖)
    (s : Finset ℂ) (hs : ∀ u ∈ s, LFunction ψ u = 0 ∧ ‖u - z₀‖ ≤ 1 / 8) :
    -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re + ∑ u ∈ s, (1 / (z₀ - u)).re ≤
      128 / 7 * (M + 1) := by
  have hz0 : LFunction ψ z₀ ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hre.le
  have han : AnalyticOnNhd ℂ (LFunction ψ) (Metric.closedBall z₀ (1 / 4)) := fun z _ =>
    (differentiable_LFunction hψ).analyticAt z
  obtain ⟨S, m, hS, hS2, key⟩ :=
    landau_logDeriv_center (LFunction ψ) z₀ (1 / 4) M (by norm_num) hM han hz0 hb
  have hmain : -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re +
      (∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re ≤ 128 / 7 * (M + 1) := by
    have h1 := Complex.abs_re_le_norm
      (deriv (LFunction ψ) z₀ / LFunction ψ z₀ - ∑ u ∈ S, (m u : ℂ) / (z₀ - u))
    have h2 := neg_abs_le (deriv (LFunction ψ) z₀ / LFunction ψ z₀ -
      ∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re
    rw [sub_re] at h1 h2
    have h3 : 32 / 7 * (M + 1) / (1 / 4) = 128 / 7 * (M + 1) := by ring
    linarith
  have hpos : ∀ u, LFunction ψ u = 0 → 0 ≤ (1 / (z₀ - u)).re := by
    intro u h0
    have hu : u.re < 1 := by
      by_contra h
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp h) h0
    rw [one_div, inv_re]
    exact div_nonneg (by rw [sub_re]; linarith) (normSq_nonneg _)
  have hterm : ∀ u, ((m u : ℂ) / (z₀ - u)).re = (m u : ℝ) * (1 / (z₀ - u)).re := by
    intro u
    rw [show ((m u : ℂ) / (z₀ - u)) = ((m u : ℝ) : ℂ) * (1 / (z₀ - u)) by push_cast; ring,
      re_ofReal_mul]
  have hnn : ∀ u ∈ S, 0 ≤ ((m u : ℂ) / (z₀ - u)).re := by
    intro u hu
    rw [hterm]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos u (hS u hu).1)
  have hsub : s ⊆ S := fun u hu =>
    hS2 u (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [(hs u hu).2]) (hs u hu).1
  have hle : ∀ u ∈ s, (1 / (z₀ - u)).re ≤ ((m u : ℂ) / (z₀ - u)).re := by
    intro u hu
    have hm : (1 : ℝ) ≤ m u := by exact_mod_cast (hS u (hsub hu)).2.2
    rw [hterm]
    have := hpos u (hs u hu).1
    nlinarith
  have hsum1 : ∑ u ∈ s, (1 / (z₀ - u)).re ≤ ∑ u ∈ s, ((m u : ℂ) / (z₀ - u)).re :=
    Finset.sum_le_sum hle
  have hsum2 : ∑ u ∈ s, ((m u : ℂ) / (z₀ - u)).re ≤ ∑ u ∈ S, ((m u : ℂ) / (z₀ - u)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
  rw [re_sum] at hmain
  linarith

/-- `-Re L'/L(σ, 1) ≤ 1/(σ - 1) + 1` for `1 < σ ≤ 3`. -/
private lemma lpx_principal (σ : ℝ) (hσ : 1 < σ) (hσ3 : σ ≤ 3) :
    -(deriv (LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
      LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have h1 := norm_logDeriv_LFunction_le (1 : DirichletCharacter ℂ N)
    (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ)
  rw [Complex.ofReal_re] at h1
  have h2 := vonMangoldt_sum_le_explicit σ hσ hσ3
  have h3 := neg_abs_le (deriv (LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
    LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re
  have h4 := Complex.abs_re_le_norm (deriv (LFunction (1 : DirichletCharacter ℂ N))
    (σ : ℂ) / LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ))
  linarith

/-- **(a) Non-real characters below height `1/2`.** If `χ² ≠ 1`, every zero `ρ` of `L(s, χ)` with
`|Im ρ| < 1/2` has `Re ρ ≤ 1 - 13 / (87 D_N)`. -/
theorem LFunction_zeroFree_low_of_sq_ne_one (χ : DirichletCharacter ℂ N) (hχ2 : χ ^ 2 ≠ 1) :
    ∀ ρ : ℂ, LFunction χ ρ = 0 → |ρ.im| < 1 / 2 → ρ.re ≤ 1 - 13 / (87 * dvpD N) := by
  have hχ : χ ≠ 1 := by rintro rfl; exact hχ2 (one_pow 2)
  set D := dvpD N with hDv
  have hD := dvpD_ge (N := N)
  rw [← hDv] at hD
  set d : ℝ := 1 / D with hd
  have hd0 : 0 < d := by positivity
  have hd9 : d ≤ 1 / 9 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  have hcd : 13 / (87 * D) = 13 * d / 87 := by rw [hd]; field_simp
  have hd100 : d ≤ 1 / 100 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  intro ρ hρ hγ
  rw [hcd]
  by_contra hcon
  push Not at hcon
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h) hρ
  have hM := lpxM_nonneg (N := N)
  have hγ1 : |ρ.im| ≤ 1 := by linarith
  have hγ2 : |2 * ρ.im| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have hb1 := lpx_ball_bound χ hχ hγ1
  have hb2 := lpx_ball_bound (χ ^ 2) hχ2 (t := 2 * ρ.im) hγ2
  rw [← hDv] at hb1 hb2
  rw [← hd] at hb1 hb2
  have hre1 : 1 < ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).re := by simp; exact hd0
  have hre2 : 1 < ((((1 + d : ℝ)) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I).re := by simp; exact hd0
  have hzr : (((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I - ρ = ((1 + d - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hdist : ‖ρ - ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I)‖ ≤ 1 / 8 := by
    rw [← norm_neg, neg_sub, hzr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hA := lpx_landau_set χ hχ _ _ hM hre1 hb1 {ρ}
    (fun u hu => by rw [Finset.mem_singleton] at hu; subst hu; exact ⟨hρ, hdist⟩)
  have hB := lpx_landau_set (χ ^ 2) hχ2 _ _ hM hre2 hb2 ∅ (by simp)
  rw [Finset.sum_singleton, hzr, ← Complex.ofReal_one, ← Complex.ofReal_div,
    Complex.ofReal_re] at hA
  rw [Finset.sum_empty, add_zero] at hB
  have hZ := lpx_principal (N := N) (1 + d) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hZ
  have h341 := logDeriv_341 χ (σ := 1 + d) (by linarith) ρ.im
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h341
  have hcast : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I) =
      ((((1 + d : ℝ)) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I) := by push_cast; ring
  rw [hcast] at h341
  obtain ⟨e, he⟩ : ∃ e, e = 1 + d - ρ.re := ⟨_, rfl⟩
  rw [← he] at hA
  have he0 : 0 < e := by linarith
  have hinvd : 1 / d = D := by rw [hd, one_div_one_div]
  have hW := lpx_W (N := N)
  rw [← hDv] at hW
  have hfin : 4 / e ≤ 87 / 25 * (1 / d) := by
    rw [hinvd] at hZ ⊢
    have : 4 / e = 4 * (1 / e) := by ring
    linarith
  have hed : 100 * d ≤ 87 * e := by
    rw [div_le_iff₀ he0] at hfin
    have : 87 / 25 * (1 / d) * e = 87 * e / (25 * d) := by field_simp
    rw [this, le_div_iff₀ (by positivity)] at hfin
    linarith
  linarith

/-- **Non-real characters, every height.** If `χ² ≠ 1`, every zero `ρ` of `L(s, χ)` has
`Re ρ ≤ 1 - 13 / (87 D_N) / log(|Im ρ| + 3)`. -/
theorem LFunction_zeroFree_explicit_of_sq_ne_one (χ : DirichletCharacter ℂ N)
    (hχ2 : χ ^ 2 ≠ 1) :
    ∀ ρ : ℂ, LFunction χ ρ = 0 →
      ρ.re ≤ 1 - 13 / (87 * dvpD N) / Real.log (|ρ.im| + 3) := by
  intro ρ hρ
  rcases lt_or_ge |ρ.im| (1 / 2) with h | h
  · have h1 := LFunction_zeroFree_low_of_sq_ne_one χ hχ2 ρ hρ h
    have hD := dvpD_ge (N := N)
    have hℓ1 : 1 ≤ Real.log (|ρ.im| + 3) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg ρ.im]
    have hc : 0 < 13 / (87 * dvpD N) := by positivity
    have : 13 / (87 * dvpD N) / Real.log (|ρ.im| + 3) ≤ 13 / (87 * dvpD N) :=
      div_le_self hc.le hℓ1
    linarith
  · exact LFunction_zeroFree_explicit χ ρ hρ h

/-- For `χ² = 1`: `0 ≤ -Re(L'/L(σ, 1) + L'/L(σ, χ))` at real `σ > 1` (`logDeriv_341` at `t = 0`). -/
private lemma lpx_11 (χ : DirichletCharacter ℂ N) (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(deriv (LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
        LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re -
      (deriv (LFunction χ) (σ : ℂ) / LFunction χ (σ : ℂ)).re := by
  have h := logDeriv_341 χ hσ 0
  rw [hχ2] at h
  simp only [ofReal_zero, zero_mul, mul_zero, add_zero] at h
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h
  linarith

/-- **(b) Landau–Page box, real non-principal characters.** If `χ ≠ 1` and `χ² = 1`, a finite set
of zeros `u` of `L(s, χ)` with `1 - 1/(4 D_N) ≤ Re u` and `|Im u| ≤ 1/(4 D_N)` has at most one
element. -/
theorem LFunction_real_lowBox_card_le_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) (s : Finset ℂ)
    (hs : ∀ u ∈ s, LFunction χ u = 0 ∧ 1 - 1 / (4 * dvpD N) ≤ u.re ∧
      |u.im| ≤ 1 / (4 * dvpD N)) :
    s.card ≤ 1 := by
  set D := dvpD N with hDv
  have hD := dvpD_ge (N := N)
  rw [← hDv] at hD
  set d : ℝ := 1 / D with hd
  have hd0 : 0 < d := by positivity
  have hd9 : d ≤ 1 / 9 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  have h4d : 1 / (4 * D) = d / 4 := by rw [hd]; field_simp
  rw [h4d] at hs
  have hM := lpxM_nonneg (N := N)
  have hb := lpx_ball_bound χ hχ (t := 0) (by simp)
  rw [← hDv, ← hd] at hb
  have hz : ((((1 + d : ℝ)) : ℂ) + ((0 : ℝ) : ℂ) * I) = (((1 + d : ℝ)) : ℂ) := by simp
  rw [hz] at hb
  have hre : 1 < ((((1 + d : ℝ)) : ℂ)).re := by simp; exact hd0
  -- each box zero
  have hbox : ∀ u ∈ s, ‖u - (((1 + d : ℝ)) : ℂ)‖ ≤ 1 / 8 ∧
      8 / 13 * D ≤ (1 / ((((1 + d : ℝ)) : ℂ) - u)).re := by
    intro u hu
    obtain ⟨h0, hβ, hγ⟩ := hs u hu
    have hu1 : u.re < 1 := by
      by_contra h
      exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h) h0
    set a : ℝ := 1 + d - u.re with ha
    set b : ℝ := -u.im with hb'
    have ha1 : d ≤ a := by rw [ha]; linarith
    have ha2 : a ≤ 5 / 4 * d := by rw [ha]; linarith
    have hb2 : b ^ 2 ≤ (d / 4) ^ 2 := by
      rw [hb', neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
    have hw : (((1 + d : ℝ)) : ℂ) - u = (a : ℂ) + (b : ℂ) * I := by
      apply Complex.ext <;> simp [ha, hb']
    have hnsq : Complex.normSq ((((1 + d : ℝ)) : ℂ) - u) = a ^ 2 + b ^ 2 := by
      rw [hw, Complex.normSq_apply]; simp; ring
    have hnorm2 : ‖u - (((1 + d : ℝ)) : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← norm_neg, neg_sub, Complex.sq_norm, hnsq]
    refine ⟨?_, ?_⟩
    · have hn0 := norm_nonneg (u - (((1 + d : ℝ)) : ℂ))
      have hd100 : d ≤ 1 / 100 := by
        rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
        linarith
      have ha0 : 0 ≤ a := by linarith
      have hsq : a ^ 2 + b ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
      rw [← hnorm2] at hsq
      exact (pow_le_pow_iff_left₀ hn0 (by norm_num) (by norm_num)).mp hsq
    · have hre1 : (1 / ((((1 + d : ℝ)) : ℂ) - u)).re = a / (a ^ 2 + b ^ 2) := by
        rw [one_div, inv_re, hnsq, hw]; simp
      have hab0 : 0 < a ^ 2 + b ^ 2 := by nlinarith
      rw [hre1, le_div_iff₀ hab0]
      have hDd : D * d = 1 := by rw [hd]; field_simp
      have hq : a ^ 2 + b ^ 2 ≤ 21 / 16 * d * a := by nlinarith
      have hD0 : 0 ≤ 8 / 13 * D := by positivity
      calc 8 / 13 * D * (a ^ 2 + b ^ 2) ≤ 8 / 13 * D * (21 / 16 * d * a) :=
            mul_le_mul_of_nonneg_left hq hD0
        _ = 21 / 26 * (D * d) * a := by ring
        _ ≤ a := by rw [hDd]; linarith
  have hA := lpx_landau_set χ hχ _ _ hM hre hb s (fun u hu => ⟨(hs u hu).1, (hbox u hu).1⟩)
  have hZ := lpx_principal (N := N) (1 + d) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hZ
  have h11 := lpx_11 χ hχ2 (σ := 1 + d) (by linarith)
  have hinvd : 1 / d = D := by rw [hd, one_div_one_div]
  rw [hinvd] at hZ
  have hW := lpx_W (N := N)
  rw [← hDv] at hW
  have hsum : (s.card : ℝ) * (8 / 13 * D) ≤
      ∑ u ∈ s, (1 / ((((1 + d : ℝ)) : ℂ) - u)).re := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu => (hbox u hu).2
  have htot : (s.card : ℝ) * (8 / 13 * D) ≤ 11 / 10 * D := by linarith
  have hc : (s.card : ℝ) < 2 := by
    by_contra hc2
    push Not at hc2
    have : 2 * (8 / 13 * D) ≤ (s.card : ℝ) * (8 / 13 * D) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith
  have : s.card < 2 := by exact_mod_cast hc
  omega

/-- **Real non-principal characters: box zeros are real.** If `χ ≠ 1`, `χ² = 1` and `u` is a zero
of `L(s, χ)` with `1 - 1/(4 D_N) ≤ Re u`, `|Im u| ≤ 1/(4 D_N)`, then `Im u = 0`. -/
theorem LFunction_real_lowBox_zero_real (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) (u : ℂ) (hu : LFunction χ u = 0)
    (hre : 1 - 1 / (4 * dvpD N) ≤ u.re) (him : |u.im| ≤ 1 / (4 * dvpD N)) : u.im = 0 := by
  have hinv : χ⁻¹ = χ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← sq]; exact hχ2
  have hconj : LFunction χ ((starRingEnd ℂ) u) = 0 := by
    have h := LFunction_inv_conj χ hχ ((starRingEnd ℂ) u)
    rw [hinv, Complex.conj_conj, hu, map_zero] at h
    exact h
  by_contra hne
  have hne' : u ≠ (starRingEnd ℂ) u := by
    intro h
    apply hne
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    linarith
  have hc := LFunction_real_lowBox_card_le_one χ hχ hχ2 {u, (starRingEnd ℂ) u} (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨hu, hre, him⟩
    · rw [Finset.mem_singleton.mp hv]
      refine ⟨hconj, by rw [Complex.conj_re]; exact hre, ?_⟩
      rw [Complex.conj_im, abs_neg]; exact him)
  rw [Finset.card_pair hne'] at hc
  omega

/-- **Landau's lemma at a centre, double zero.** If `ψ ≠ 1`, `Re z₀ > 1`, the ball bound holds with
`M`, and `u` is a zero of `L(·, ψ)` within `1/8` of `z₀` with `L'(u, ψ) = 0`, then
`-Re L'/L(z₀, ψ) + 2 Re 1/(z₀ - u) ≤ (128/7)(M + 1)`. -/
theorem lpx_landau_double (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (z₀ : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hre : 1 < z₀.re)
    (hb : ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤ Real.exp M * ‖LFunction ψ z₀‖)
    (u : ℂ) (hu : LFunction ψ u = 0) (hu' : deriv (LFunction ψ) u = 0) (hud : ‖u - z₀‖ ≤ 1 / 8) :
    -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re + 2 * (1 / (z₀ - u)).re ≤
      128 / 7 * (M + 1) := by
  set h : ℂ → ℂ := dslope (LFunction ψ) u with hh
  have hLd : Differentiable ℂ (LFunction ψ) := differentiable_LFunction hψ
  have hdiff : Differentiable ℂ h := by
    have := (differentiableOn_dslope (s := univ) (c := u) Filter.univ_mem).mpr hLd.differentiableOn
    exact differentiableOn_univ.mp this
  have hfac : ∀ z, LFunction ψ z = (z - u) * h z := by
    intro z
    have := sub_smul_dslope (LFunction ψ) u z
    rw [hu, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hhu : h u = 0 := by rw [hh, dslope_same]; exact hu'
  have hz0 : LFunction ψ z₀ ≠ 0 := LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hre.le
  have hhz0 : h z₀ ≠ 0 := by
    intro h0; apply hz0; rw [hfac, h0, mul_zero]
  have hzu0 : z₀ - u ≠ 0 := by
    intro h0; apply hz0; rw [hfac, h0, zero_mul]
  have hzun : ‖z₀ - u‖ ≤ 1 / 8 := by rw [← norm_neg, neg_sub]; exact hud
  -- ball bound for `h` by the maximum modulus principle
  have hbh : ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖h z‖ ≤ Real.exp M * ‖h z₀‖ := by
    intro z hz
    have hU : Bornology.IsBounded (Metric.ball z₀ (1 / 4)) := Metric.isBounded_ball
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hU hdiff.diffContOnCl ?_
      (by rw [closure_ball z₀ (by norm_num)]; exact hz)
    intro w hw
    rw [frontier_ball z₀ (by norm_num), mem_sphere_iff_norm] at hw
    have hwu : 1 / 8 ≤ ‖w - u‖ := by
      have := norm_sub_norm_le (w - z₀) (u - z₀)
      rw [show w - z₀ - (u - z₀) = w - u by ring] at this
      linarith
    have hwu0 : 0 < ‖w - u‖ := by linarith
    have hLw := hb w (by rw [Metric.mem_closedBall, dist_eq_norm, hw])
    rw [hfac w, hfac z₀, norm_mul, norm_mul] at hLw
    have hE : 0 ≤ Real.exp M := (Real.exp_pos M).le
    have hh0 : 0 ≤ ‖h z₀‖ := norm_nonneg _
    have h1 : ‖w - u‖ * ‖h w‖ ≤ Real.exp M * (1 / 8 * ‖h z₀‖) := by
      refine hLw.trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzun hh0) hE
    by_contra hc
    push Not at hc
    have h2 : 1 / 8 * (Real.exp M * ‖h z₀‖) < ‖w - u‖ * ‖h w‖ := by
      calc 1 / 8 * (Real.exp M * ‖h z₀‖) ≤ ‖w - u‖ * (Real.exp M * ‖h z₀‖) :=
            mul_le_mul_of_nonneg_right hwu (mul_nonneg hE hh0)
        _ < ‖w - u‖ * ‖h w‖ := mul_lt_mul_of_pos_left hc hwu0
    nlinarith
  have han : AnalyticOnNhd ℂ h (Metric.closedBall z₀ (1 / 4)) := fun z _ => hdiff.analyticAt z
  obtain ⟨S, m, hS, hS2, key⟩ :=
    landau_logDeriv_center h z₀ (1 / 4) M (by norm_num) hM han hhz0 hbh
  have hmain : -(deriv h z₀ / h z₀).re + (∑ v ∈ S, (m v : ℂ) / (z₀ - v)).re ≤
      128 / 7 * (M + 1) := by
    have h1 := Complex.abs_re_le_norm (deriv h z₀ / h z₀ - ∑ v ∈ S, (m v : ℂ) / (z₀ - v))
    have h2 := neg_abs_le (deriv h z₀ / h z₀ - ∑ v ∈ S, (m v : ℂ) / (z₀ - v)).re
    rw [sub_re] at h1 h2
    have h3 : 32 / 7 * (M + 1) / (1 / 4) = 128 / 7 * (M + 1) := by ring
    linarith
  have hpos : ∀ v, h v = 0 → 0 ≤ (1 / (z₀ - v)).re := by
    intro v h0
    have hL0 : LFunction ψ v = 0 := by rw [hfac, h0, mul_zero]
    have hv : v.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hc) hL0
    rw [one_div, inv_re]
    exact div_nonneg (by rw [sub_re]; linarith) (normSq_nonneg _)
  have hterm : ∀ v, ((m v : ℂ) / (z₀ - v)).re = (m v : ℝ) * (1 / (z₀ - v)).re := by
    intro v
    rw [show ((m v : ℂ) / (z₀ - v)) = ((m v : ℝ) : ℂ) * (1 / (z₀ - v)) by push_cast; ring,
      re_ofReal_mul]
  have hnn : ∀ v ∈ S, 0 ≤ ((m v : ℂ) / (z₀ - v)).re := by
    intro v hv
    rw [hterm]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos v (hS v hv).1)
  have huS : u ∈ S := hS2 u (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) hhu
  have hsu : (1 / (z₀ - u)).re ≤ (∑ v ∈ S, (m v : ℂ) / (z₀ - v)).re := by
    rw [re_sum]
    refine le_trans ?_ (Finset.single_le_sum hnn huS)
    have hm : (1 : ℝ) ≤ m u := by exact_mod_cast (hS u huS).2.2
    rw [hterm]
    have := hpos u hhu
    nlinarith
  -- `L'/L(z₀) = 1/(z₀ - u) + h'/h(z₀)`
  have hLfun : LFunction ψ = fun z => (z - u) * h z := funext hfac
  have hder : HasDerivAt (fun z => (z - u) * h z) (1 * h z₀ + (z₀ - u) * deriv h z₀) z₀ :=
    ((hasDerivAt_id z₀).sub_const u).mul (hdiff z₀).hasDerivAt
  have hdL : deriv (LFunction ψ) z₀ = 1 * h z₀ + (z₀ - u) * deriv h z₀ := by
    rw [hLfun]; exact hder.deriv
  have hlog : deriv (LFunction ψ) z₀ / LFunction ψ z₀ = 1 / (z₀ - u) + deriv h z₀ / h z₀ := by
    rw [hdL, hfac z₀]
    field_simp
  rw [hlog, add_re]
  linarith

/-- **(b′) Real non-principal characters: box zeros are simple.** If `χ ≠ 1`, `χ² = 1` and `u` is
a zero of `L(s, χ)` with `1 - 1/(4 D_N) ≤ Re u`, `|Im u| ≤ 1/(4 D_N)`, then `L'(u, χ) ≠ 0`.
Together with `LFunction_real_lowBox_card_le_one`: the box contains at most one zero counted with
multiplicity, and it is real (`LFunction_real_lowBox_zero_real`). -/
theorem LFunction_real_lowBox_deriv_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) (u : ℂ) (hu : LFunction χ u = 0)
    (hre : 1 - 1 / (4 * dvpD N) ≤ u.re) (him : |u.im| ≤ 1 / (4 * dvpD N)) :
    deriv (LFunction χ) u ≠ 0 := by
  intro hu'
  set D := dvpD N with hDv
  have hD := dvpD_ge (N := N)
  rw [← hDv] at hD
  set d : ℝ := 1 / D with hd
  have hd0 : 0 < d := by positivity
  have hd100 : d ≤ 1 / 100 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  have h4d : 1 / (4 * D) = d / 4 := by rw [hd]; field_simp
  rw [h4d] at hre him
  have hM := lpxM_nonneg (N := N)
  have hb := lpx_ball_bound χ hχ (t := 0) (by simp)
  rw [← hDv, ← hd] at hb
  have hz : ((((1 + d : ℝ)) : ℂ) + ((0 : ℝ) : ℂ) * I) = (((1 + d : ℝ)) : ℂ) := by simp
  rw [hz] at hb
  have hre1 : 1 < ((((1 + d : ℝ)) : ℂ)).re := by simp; exact hd0
  have hu1 : u.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h) hu
  set a : ℝ := 1 + d - u.re with ha
  set b : ℝ := -u.im with hb'
  have ha1 : d ≤ a := by rw [ha]; linarith
  have ha2 : a ≤ 5 / 4 * d := by rw [ha]; linarith
  have hb2 : b ^ 2 ≤ (d / 4) ^ 2 := by
    rw [hb', neg_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hw : (((1 + d : ℝ)) : ℂ) - u = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [ha, hb']
  have hnsq : Complex.normSq ((((1 + d : ℝ)) : ℂ) - u) = a ^ 2 + b ^ 2 := by
    rw [hw, Complex.normSq_apply]; simp; ring
  have hnorm2 : ‖u - (((1 + d : ℝ)) : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← norm_neg, neg_sub, Complex.sq_norm, hnsq]
  have hdist : ‖u - (((1 + d : ℝ)) : ℂ)‖ ≤ 1 / 8 := by
    have hn0 := norm_nonneg (u - (((1 + d : ℝ)) : ℂ))
    have ha0 : 0 ≤ a := by linarith
    have hsq : a ^ 2 + b ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
    rw [← hnorm2] at hsq
    exact (pow_le_pow_iff_left₀ hn0 (by norm_num) (by norm_num)).mp hsq
  have hlow : 8 / 13 * D ≤ (1 / ((((1 + d : ℝ)) : ℂ) - u)).re := by
    have hre2 : (1 / ((((1 + d : ℝ)) : ℂ) - u)).re = a / (a ^ 2 + b ^ 2) := by
      rw [one_div, inv_re, hnsq, hw]; simp
    have hab0 : 0 < a ^ 2 + b ^ 2 := by nlinarith
    rw [hre2, le_div_iff₀ hab0]
    have hDd : D * d = 1 := by rw [hd]; field_simp
    have hq : a ^ 2 + b ^ 2 ≤ 21 / 16 * d * a := by nlinarith
    have hD0 : 0 ≤ 8 / 13 * D := by positivity
    calc 8 / 13 * D * (a ^ 2 + b ^ 2) ≤ 8 / 13 * D * (21 / 16 * d * a) :=
          mul_le_mul_of_nonneg_left hq hD0
      _ = 21 / 26 * (D * d) * a := by ring
      _ ≤ a := by rw [hDd]; linarith
  have hA := lpx_landau_double χ hχ _ _ hM hre1 hb u hu hu' hdist
  have hZ := lpx_principal (N := N) (1 + d) (by linarith) (by linarith)
  rw [add_sub_cancel_left] at hZ
  have h11 := lpx_11 χ hχ2 (σ := 1 + d) (by linarith)
  have hinvd : 1 / d = D := by rw [hd, one_div_one_div]
  rw [hinvd] at hZ
  have hW := lpx_W (N := N)
  rw [← hDv] at hW
  linarith

/-! ### The real-character range `1/(4 D_N) ≤ |Im ρ| < 1/2` -/

/-- Low-height ball bound with a free shift `d`: on `closedBall (1 + d + i t) (1/4)`, `0 < d ≤ 1/9`,
`|t| ≤ 1`, `‖L(z, ψ)‖ ≤ exp(log(11N+1) + log 2 + 1 + log(1 + 1/d)) ‖L(1 + d + i t, ψ)‖`. -/
theorem lpx_ball_bound_d (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) {d t : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1 / 9) (ht : |t| ≤ 1) :
    ∀ z ∈ Metric.closedBall ((((1 + d : ℝ)) : ℂ) + (t : ℂ) * I) (1 / 4),
      ‖LFunction ψ z‖ ≤ Real.exp (Real.log (11 * N + 1) + Real.log 2 + 1 + Real.log (1 + 1 / d)) *
        ‖LFunction ψ ((((1 + d : ℝ)) : ℂ) + (t : ℂ) * I)‖ := by
  set z₀ : ℂ := (((1 + d : ℝ)) : ℂ) + (t : ℂ) * I with hz₀
  have hre : z₀.re = 1 + d := by simp [hz₀]
  have him : z₀.im = t := by simp [hz₀]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := abs_re_le_norm (z - z₀)
  have h2 := abs_im_le_norm (z - z₀)
  rw [sub_re, hre] at h1
  rw [sub_im, him] at h2
  have hzre1 : 3 / 4 ≤ z.re := by have := neg_abs_le (z.re - (1 + d)); linarith
  have hzre2 : z.re ≤ 3 / 2 := by have := le_abs_self (z.re - (1 + d)); linarith
  have hzim : |z.im| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub z.im t
    linarith
  have hzpos : 0 < z.re := by linarith
  have hnz : ‖z‖ ≤ 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos hzpos]; linarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hLz : ‖LFunction ψ z‖ ≤ 4 * N := by
    refine (norm_LFunction_le ψ hψ hzpos).trans ?_
    rw [div_le_iff₀ hzpos]
    nlinarith [mul_le_mul_of_nonneg_left hnz hN0]
  have hinv := norm_inv_LFunction_le_of_one_lt ψ (s := z₀) (by rw [hre]; linarith)
  have hval : 1 / (z₀.re - 1) = 1 / d := by rw [hre, add_sub_cancel_left]
  rw [hval, norm_inv] at hinv
  have hLpos : 0 < ‖LFunction ψ z₀‖ := norm_pos_iff.mpr hinv.1
  have hQ : 1 ≤ ‖LFunction ψ z₀‖ * (1 + 1 / d) :=
    calc (1 : ℝ) = ‖LFunction ψ z₀‖ * ‖LFunction ψ z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
  have hpd : 0 < 1 + 1 / d := by positivity
  have hexp : Real.exp (Real.log (11 * N + 1) + Real.log 2 + 1 + Real.log (1 + 1 / d)) =
      (11 * N + 1) * 2 * Real.exp 1 * (1 + 1 / d) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by norm_num), Real.exp_log hpd]
  have he := Real.exp_one_gt_d9
  have hC : 4 * (N : ℝ) ≤ (11 * N + 1) * 2 * Real.exp 1 := by nlinarith
  rw [hexp]
  calc ‖LFunction ψ z‖ ≤ (11 * N + 1) * 2 * Real.exp 1 := hLz.trans hC
    _ ≤ (11 * N + 1) * 2 * Real.exp 1 * (‖LFunction ψ z₀‖ * (1 + 1 / d)) :=
        le_mul_of_one_le_right (by positivity) hQ
    _ = _ := by ring

/-- The entire function `F_N(s) = (∏_{p | N} (1 - p^{-s})) ζ₁(s) = (s - 1) L(s, 1_N)`. -/
def lpxF (N : ℕ) (s : ℂ) : ℂ := (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta₁ s

omit [NeZero N] in
lemma differentiable_lpxF : Differentiable ℂ (lpxF N) := by
  intro s
  refine DifferentiableAt.mul ?_ (differentiable_riemannZeta₁ s)
  refine DifferentiableAt.fun_finsetProd (fun p hp => ?_)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl hp0))

lemma lpxF_eq {s : ℂ} (hs : s ≠ 1) :
    lpxF N s = (s - 1) * LFunction (1 : DirichletCharacter ℂ N) s := by
  show _ = (s - 1) * LFunctionTrivChar N s
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [LFunctionTrivChar_eq_mul_riemannZeta hs, riemannZeta_eq_inv_sub_mul hs, lpxF]
  field_simp

omit [NeZero N] in
lemma lpxF_one_ne_zero : lpxF N 1 ≠ 0 := by
  rw [lpxF, riemannZeta₁_one, mul_one, Finset.prod_ne_zero_iff]
  intro p hp
  rw [cpow_neg_one, sub_ne_zero]
  intro h
  have hp1 : (p : ℂ) ≠ 1 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
  exact hp1 (inv_eq_one.mp h.symm)

/-- `‖F_N(z)‖ ≤ 11 N` for `3/4 ≤ Re z ≤ 3/2`, `|Im z| ≤ 5/4`. -/
lemma norm_lpxF_le {z : ℂ} (h1 : 3 / 4 ≤ z.re) (h2 : z.re ≤ 3 / 2) (h3 : |z.im| ≤ 5 / 4) :
    ‖lpxF N z‖ ≤ 11 * N := by
  have hzpos : 0 < z.re := by linarith
  have hE : ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ N :=
    (norm_eulerFactor_prod_le hzpos).trans (by exact_mod_cast two_pow_card_primeFactors_le (NeZero.ne N))
  have hz : ‖z‖ ≤ 11 / 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos hzpos]; linarith
  have hz1 : ‖z - 1‖ ≤ 7 / 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im (z - 1)).trans ?_
    rw [sub_re, one_re, sub_im, one_im, sub_zero]
    have : |z.re - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hR := norm_zetaFracIntegral_le hzpos
  have hR' : ‖zetaFracIntegral z‖ ≤ 4 / 3 := by
    refine hR.trans ?_
    rw [div_le_div_iff₀ hzpos (by norm_num)]; linarith
  have hζ : ‖riemannZeta₁ z‖ ≤ 11 := by
    rw [riemannZeta₁_eq_zetaFracIntegral hzpos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h0 := norm_nonneg z
    have h0' := norm_nonneg (z - 1)
    have h0'' := norm_nonneg (zetaFracIntegral z)
    have : ‖z‖ * ‖z - 1‖ * ‖zetaFracIntegral z‖ ≤ 11 / 4 * (7 / 4) * (4 / 3) := by
      gcongr
    linarith
  rw [lpxF, norm_mul]
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  calc _ ≤ (N : ℝ) * 11 := mul_le_mul hE hζ (norm_nonneg _) hN0
    _ = 11 * N := by ring

/-- **The trivial character near its pole.** For `0 < d ≤ 1/9`, `|t| ≤ 1`, `z = 1 + d + i t`:
`-Re L'/L(z, 1_N) ≤ (128/7)(log(11N+1) + 2 log(1 + 1/d) + 1) + Re 1/(z - 1)`. -/
theorem lpx_trivial_logDeriv_upper {d t : ℝ} (hd0 : 0 < d) (hd9 : d ≤ 1 / 9) (ht : |t| ≤ 1) :
    -(deriv (LFunction (1 : DirichletCharacter ℂ N)) ((((1 + d : ℝ)) : ℂ) + (t : ℂ) * I) /
        LFunction (1 : DirichletCharacter ℂ N) ((((1 + d : ℝ)) : ℂ) + (t : ℂ) * I)).re ≤
      128 / 7 * (Real.log (11 * N + 1) + 2 * Real.log (1 + 1 / d) + 1) +
        (1 / ((((1 + d : ℝ)) : ℂ) + (t : ℂ) * I - 1)).re := by
  set z₀ : ℂ := (((1 + d : ℝ)) : ℂ) + (t : ℂ) * I with hz₀
  set L1 := LFunction (1 : DirichletCharacter ℂ N) with hL1
  set M : ℝ := Real.log (11 * N + 1) + 2 * Real.log (1 + 1 / d) with hMdef
  have hre : z₀.re = 1 + d := by simp [hz₀]
  have him : z₀.im = t := by simp [hz₀]
  have hz1 : z₀ ≠ 1 := by intro h; rw [h, one_re] at hre; linarith
  have hz1' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hpd : 1 ≤ 1 + 1 / d := by have : 0 < 1 / d := by positivity
                                 linarith
  have hM : 0 ≤ M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
    have := Real.log_nonneg hpd
    rw [hMdef]; linarith
  have hinv := norm_inv_LFunction_le_of_one_lt (1 : DirichletCharacter ℂ N) (s := z₀)
    (by rw [hre]; linarith)
  have hval : 1 / (z₀.re - 1) = 1 / d := by rw [hre, add_sub_cancel_left]
  rw [hval, norm_inv] at hinv
  have hL0 : L1 z₀ ≠ 0 := hinv.1
  have hLpos : 0 < ‖L1 z₀‖ := norm_pos_iff.mpr hL0
  have hF0 : lpxF N z₀ = (z₀ - 1) * L1 z₀ := lpxF_eq hz1
  have hFz0 : lpxF N z₀ ≠ 0 := by rw [hF0]; exact mul_ne_zero hz1' hL0
  -- lower bound for `‖F(z₀)‖`
  have hzn : d ≤ ‖z₀ - 1‖ := by
    have := Complex.abs_re_le_norm (z₀ - 1)
    rw [sub_re, one_re, hre, add_sub_cancel_left, abs_of_pos hd0] at this
    exact this
  have hQ : 1 ≤ ‖lpxF N z₀‖ * (1 + 1 / d) ^ 2 := by
    have hQ1 : 1 ≤ ‖L1 z₀‖ * (1 + 1 / d) :=
      calc (1 : ℝ) = ‖L1 z₀‖ * ‖L1 z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
    have hdd : 1 ≤ d * (1 + 1 / d) := by
      rw [mul_add, mul_one, mul_one_div_cancel hd0.ne']; linarith
    rw [hF0, norm_mul]
    calc (1 : ℝ) ≤ (d * (1 + 1 / d)) * (‖L1 z₀‖ * (1 + 1 / d)) := by nlinarith
      _ = d * ‖L1 z₀‖ * (1 + 1 / d) ^ 2 := by ring
      _ ≤ ‖z₀ - 1‖ * ‖L1 z₀‖ * (1 + 1 / d) ^ 2 := by gcongr
  have hexp : Real.exp M = (11 * N + 1) * (1 + 1 / d) ^ 2 := by
    rw [hMdef, Real.exp_add, Real.exp_log (by linarith), ← Real.log_rpow (by linarith),
      Real.exp_log (by positivity)]
    norm_cast
  have hb : ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖lpxF N z‖ ≤ Real.exp M * ‖lpxF N z₀‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_re_le_norm (z - z₀)
    have h2 := abs_im_le_norm (z - z₀)
    rw [sub_re, hre] at h1
    rw [sub_im, him] at h2
    have hzre1 : 3 / 4 ≤ z.re := by have := neg_abs_le (z.re - (1 + d)); linarith
    have hzre2 : z.re ≤ 3 / 2 := by have := le_abs_self (z.re - (1 + d)); linarith
    have hzim : |z.im| ≤ 5 / 4 := by
      have := abs_sub_abs_le_abs_sub z.im t
      linarith
    have hFz := norm_lpxF_le (N := N) hzre1 hzre2 hzim
    rw [hexp]
    calc ‖lpxF N z‖ ≤ 11 * N + 1 := by linarith
      _ ≤ (11 * N + 1) * (‖lpxF N z₀‖ * (1 + 1 / d) ^ 2) :=
          le_mul_of_one_le_right (by positivity) hQ
      _ = _ := by ring
  have han : AnalyticOnNhd ℂ (lpxF N) (Metric.closedBall z₀ (1 / 4)) := fun z _ =>
    differentiable_lpxF.analyticAt z
  obtain ⟨S, m, hS, hS2, key⟩ :=
    landau_logDeriv_center (lpxF N) z₀ (1 / 4) M (by norm_num) hM han hFz0 hb
  have hmain : -(deriv (lpxF N) z₀ / lpxF N z₀).re +
      (∑ v ∈ S, (m v : ℂ) / (z₀ - v)).re ≤ 128 / 7 * (M + 1) := by
    have h1 := Complex.abs_re_le_norm
      (deriv (lpxF N) z₀ / lpxF N z₀ - ∑ v ∈ S, (m v : ℂ) / (z₀ - v))
    have h2 := neg_abs_le (deriv (lpxF N) z₀ / lpxF N z₀ - ∑ v ∈ S, (m v : ℂ) / (z₀ - v)).re
    rw [sub_re] at h1 h2
    have h3 : 32 / 7 * (M + 1) / (1 / 4) = 128 / 7 * (M + 1) := by ring
    linarith
  have hpos : ∀ v, lpxF N v = 0 → 0 ≤ (1 / (z₀ - v)).re := by
    intro v h0
    have hv1 : v ≠ 1 := by rintro rfl; exact lpxF_one_ne_zero h0
    have hLv : L1 v = 0 := by
      rw [lpxF_eq hv1] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hv1)
    have hv : v.re < 1 := by
      by_contra hc
      exact LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N) (Or.inr hv1)
        (not_lt.mp hc) hLv
    rw [one_div, inv_re]
    exact div_nonneg (by rw [sub_re, hre]; linarith) (normSq_nonneg _)
  have hterm : ∀ v, ((m v : ℂ) / (z₀ - v)).re = (m v : ℝ) * (1 / (z₀ - v)).re := by
    intro v
    rw [show ((m v : ℂ) / (z₀ - v)) = ((m v : ℝ) : ℂ) * (1 / (z₀ - v)) by push_cast; ring,
      re_ofReal_mul]
  have hnn : ∀ v ∈ S, 0 ≤ ((m v : ℂ) / (z₀ - v)).re := by
    intro v hv
    rw [hterm]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos v (hS v hv).1)
  rw [re_sum] at hmain
  have hF' : -(deriv (lpxF N) z₀ / lpxF N z₀).re ≤ 128 / 7 * (M + 1) := by
    linarith [Finset.sum_nonneg hnn]
  -- `F'/F = 1/(z₀ - 1) + L'/L`
  have hev : lpxF N =ᶠ[𝓝 z₀] fun s => (s - 1) * L1 s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with s hs
    exact lpxF_eq hs
  have hLd : DifferentiableAt ℂ L1 z₀ :=
    differentiableAt_LFunction (1 : DirichletCharacter ℂ N) z₀ (Or.inl hz1)
  have hder : HasDerivAt (fun s => (s - 1) * L1 s) (1 * L1 z₀ + (z₀ - 1) * deriv L1 z₀) z₀ :=
    ((hasDerivAt_id z₀).sub_const 1).mul hLd.hasDerivAt
  have hdF : deriv (lpxF N) z₀ = 1 * L1 z₀ + (z₀ - 1) * deriv L1 z₀ := by
    rw [hev.deriv_eq]; exact hder.deriv
  have hlog : deriv (lpxF N) z₀ / lpxF N z₀ = 1 / (z₀ - 1) + deriv L1 z₀ / L1 z₀ := by
    rw [hdF, hF0]
    field_simp
  rw [hlog, add_re] at hF'
  linarith

omit [NeZero N] in
/-- `3 + 4 X + Y ≤ (4/5) D_N` for the two Landau constants of the mid-height argument. -/
lemma lpx_W2 :
    3 + 4 * (128 / 7 * (Real.log (11 * N + 1) + Real.log 2 + 1 + Real.log (1 + 4 * dvpD N) + 1)) +
      128 / 7 * (Real.log (11 * N + 1) + 2 * Real.log (1 + 4 * dvpD N) + 1) ≤
      4 * dvpD N / 5 := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hD := dvpD_ge (N := N)
  have hlD := lpx_log_one_add_D_le (N := N)
  have h4 : Real.log (1 + 4 * dvpD N) ≤ Real.log 4 + Real.log (1 + dvpD N) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  unfold dvpD at *
  linarith

/-- **(c) Real non-principal characters, `1/(4 D_N) ≤ |Im ρ| < 1/2`.** If `χ ≠ 1`, `χ² = 1`,
every zero `ρ` of `L(s, χ)` with `1/(4 D_N) ≤ |Im ρ| < 1/2` has `Re ρ ≤ 1 - 3 / (68 D_N)`. -/
theorem LFunction_real_midHeight_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) :
    ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 / (4 * dvpD N) ≤ |ρ.im| → |ρ.im| < 1 / 2 →
      ρ.re ≤ 1 - 3 / (68 * dvpD N) := by
  set D := dvpD N with hDv
  have hD := dvpD_ge (N := N)
  rw [← hDv] at hD
  set d : ℝ := 1 / (4 * D) with hd
  have hd0 : 0 < d := by positivity
  have hd100 : d ≤ 1 / 100 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith
  have hd9 : d ≤ 1 / 9 := by linarith
  have hinvd : 1 / d = 4 * D := by rw [hd, one_div_one_div]
  have hc : 3 / (68 * D) = 3 * d / 17 := by rw [hd]; field_simp; ring
  intro ρ hρ hγ1 hγ2
  rw [hc]
  by_contra hcon
  push Not at hcon
  have hβ1 : ρ.re < 1 := by
    by_contra h
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h) hρ
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  set M1 : ℝ := Real.log (11 * N + 1) + Real.log 2 + 1 + Real.log (1 + 1 / d) with hM1d
  have hM1 : 0 ≤ M1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 11 * N + 1 by linarith)
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + 1 / d by rw [hinvd]; linarith)
    rw [hM1d]; linarith
  have hγ1' : |ρ.im| ≤ 1 := by linarith
  have hγ2' : |2 * ρ.im| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have hb1 := lpx_ball_bound_d χ hχ hd0 hd9 hγ1'
  rw [← hM1d] at hb1
  have hre1 : 1 < ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).re := by simp; exact hd0
  have hzr : (((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I - ρ = ((1 + d - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hdist : ‖ρ - ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I)‖ ≤ 1 / 8 := by
    rw [← norm_neg, neg_sub, hzr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hA := lpx_landau_set χ hχ _ _ hM1 hre1 hb1 {ρ}
    (fun u hu => by rw [Finset.mem_singleton] at hu; subst hu; exact ⟨hρ, hdist⟩)
  rw [Finset.sum_singleton, hzr, ← Complex.ofReal_one, ← Complex.ofReal_div,
    Complex.ofReal_re] at hA
  have hC := lpx_trivial_logDeriv_upper (N := N) hd0 hd9 hγ2'
  have hpole : (1 / ((((1 + d : ℝ)) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I - 1)).re ≤ 4 * D / 5 := by
    have hw : (((1 + d : ℝ)) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I - 1 =
        (d : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I := by push_cast; ring
    have hns : Complex.normSq ((d : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I) = d ^ 2 + (2 * ρ.im) ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hw, one_div, inv_re, hns]
    have hre' : ((d : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I).re = d := by simp
    rw [hre']
    have hg2 : d ^ 2 ≤ ρ.im ^ 2 := by
      rw [← sq_abs ρ.im]; exact pow_le_pow_left₀ hd0.le hγ1 2
    have hpos : 0 < d ^ 2 + (2 * ρ.im) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have hDd : 4 * D * d = 1 := by rw [hd]; field_simp
    nlinarith
  have hZ := lpx_principal (N := N) (1 + d) (by linarith) (by linarith)
  rw [add_sub_cancel_left, hinvd] at hZ
  have h341 := logDeriv_341 χ (σ := 1 + d) (by linarith) ρ.im
  rw [hχ2] at h341
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h341
  have hcast : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I) =
      ((((1 + d : ℝ)) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I) := by push_cast; ring
  rw [hcast] at h341
  rw [hinvd] at hC hM1d
  have hW := lpx_W2 (N := N)
  rw [← hDv] at hW
  obtain ⟨e, he⟩ : ∃ e, e = 1 + d - ρ.re := ⟨_, rfl⟩
  rw [← he] at hA
  have he0 : 0 < e := by linarith
  have hfin : 4 / e ≤ 17 / 5 * (4 * D) := by
    have : 4 / e = 4 * (1 / e) := by ring
    rw [hM1d] at hA
    linarith
  have hed : 20 * d ≤ 17 * e := by
    rw [div_le_iff₀ he0] at hfin
    have hDd : 4 * D * d = 1 := by rw [hd]; field_simp
    nlinarith
  linarith

/-- **Real non-principal characters below height `1/2`, combined (Landau–Page form).** If
`χ ≠ 1`, `χ² = 1`, then the zeros `u` of `L(s, χ)` with `|Im u| < 1/2` and
`1 - 1/(25 D_N) ≤ Re u` are real and simple, and there is at most one of them. -/
theorem LFunction_real_lowHeight_zeroFree (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) :
    (∀ u : ℂ, LFunction χ u = 0 → |u.im| < 1 / 2 → 1 - 1 / (25 * dvpD N) ≤ u.re →
      u.im = 0 ∧ deriv (LFunction χ) u ≠ 0) ∧
    ∀ s : Finset ℂ, (∀ u ∈ s, LFunction χ u = 0 ∧ |u.im| < 1 / 2 ∧
      1 - 1 / (25 * dvpD N) ≤ u.re) → s.card ≤ 1 := by
  have hD := dvpD_ge (N := N)
  have hD0 : 0 < dvpD N := by linarith
  have h1 : 1 / (4 * dvpD N) ≥ 1 / (25 * dvpD N) := by
    rw [ge_iff_le, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
    linarith
  have h2 : 3 / (68 * dvpD N) > 1 / (25 * dvpD N) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- every such zero lies in the box
  have hbox : ∀ u : ℂ, LFunction χ u = 0 → |u.im| < 1 / 2 → 1 - 1 / (25 * dvpD N) ≤ u.re →
      1 - 1 / (4 * dvpD N) ≤ u.re ∧ |u.im| ≤ 1 / (4 * dvpD N) := by
    intro u hu him hre
    refine ⟨by linarith, ?_⟩
    by_contra hc
    push Not at hc
    have := LFunction_real_midHeight_zeroFree χ hχ hχ2 u hu hc.le him
    linarith
  refine ⟨fun u hu him hre => ?_, fun s hs => ?_⟩
  · obtain ⟨hb1, hb2⟩ := hbox u hu him hre
    exact ⟨LFunction_real_lowBox_zero_real χ hχ hχ2 u hu hb1 hb2,
      LFunction_real_lowBox_deriv_ne_zero χ hχ hχ2 u hu hb1 hb2⟩
  · refine LFunction_real_lowBox_card_le_one χ hχ hχ2 s fun u hu => ?_
    obtain ⟨h0, him, hre⟩ := hs u hu
    exact ⟨h0, hbox u h0 him hre⟩

end RiemannLab
