import RiemannLab.ZFRExplicitDirichlet

/-!
# Short boxes at the edge of the critical strip contain few zeros

CLASSICAL result, newly formalised in this repo, unconditional. It says nothing toward
`ZeroFreeRe`, `PickHypF`, RH or GRH.

For every Dirichlet character `χ` mod `N` (trivial or not), every height `T` with `1/2 ≤ |T|`
and every `0 < r ≤ 1/18`, any finite set `s` of zeros `u` of `L(·, χ)` in the box
`1 - r ≤ Re u`, `|Im u - T| ≤ r` satisfies (`LFunction_edgeBox_card_le`)

`#s ≤ 5 + 5 r + (640/7) r (log(11 N + 1) + log 2 + log(|T| + 3) + log(1 + 1/r) + 1)`.

The same bound with `N = 1` holds for `ζ` (`riemannZeta_edgeBox_card_le`).

**Proof.** Centre `z₀ = 1 + r + iT`, radius `1/4`. On the ball, `‖L(z, χ)‖ ≤ (11N+1) · 2(|T|+3)`
(`norm_LFunction_strip_le_explicit`) and `‖L(z₀, χ)⁻¹‖ ≤ 1 + 1/r`, so Landau's lemma at the centre
(`landau_logDeriv_center`) applies with `M = log(11N+1) + log 2 + log(|T|+3) + log(1+1/r)`:
`‖L'/L(z₀) - Σ_{u∈S} m_u/(z₀-u)‖ ≤ (128/7)(M+1)`. All zeros have `Re u < 1`, so every term has
nonnegative real part; a box zero has `Re 1/(z₀-u) ≥ 1/(5r)`; and
`Re L'/L(z₀) ≤ Σ Λ(n) n^{-1-r} ≤ 1/r + 1`. Hence `#s / (5r) ≤ 1/r + 1 + (128/7)(M+1)`.
Constants are not optimised.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- Growth of `L(·, χ)` on the ball of radius `1/4` around `1 + r + iT`, relative to the centre. -/
private theorem edgeBox_ball_bound (χ : DirichletCharacter ℂ N) {T r : ℝ} (hT : 1 / 2 ≤ |T|)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ z ∈ Metric.closedBall ((((1 + r : ℝ)) : ℂ) + (T : ℂ) * I) (1 / 4), ‖LFunction χ z‖ ≤
      Real.exp (Real.log (11 * N + 1) + Real.log 2 + Real.log (|T| + 3) + Real.log (1 + 1 / r)) *
        ‖LFunction χ ((((1 + r : ℝ)) : ℂ) + (T : ℂ) * I)‖ := by
  set z₀ : ℂ := (((1 + r : ℝ)) : ℂ) + (T : ℂ) * I with hz₀
  have hre : z₀.re = 1 + r := by simp [hz₀]
  have him : z₀.im = T := by simp [hz₀]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := abs_re_le_norm (z - z₀)
  have h2 := abs_im_le_norm (z - z₀)
  rw [sub_re] at h1
  rw [sub_im, him] at h2
  have hzre1 : 1 / 4 ≤ z.re := by have := neg_abs_le (z.re - z₀.re); linarith
  have hzre2 : z.re ≤ 4 := by have := le_abs_self (z.re - z₀.re); linarith
  have hzim : 1 / 4 ≤ |z.im| := by
    have := abs_sub_abs_le_abs_sub z₀.im z.im
    rw [abs_sub_comm z₀.im] at this
    rw [him] at this
    linarith
  have hzim2 : |z.im| ≤ |T| + 1 / 4 := by
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    rw [him] at this
    linarith
  have hLz := norm_LFunction_strip_le_explicit χ z hzre1 hzre2 hzim
  have hinv := norm_inv_LFunction_le_of_one_lt χ (s := z₀) (by rw [hre]; linarith)
  have hval : 1 / (z₀.re - 1) = 1 / r := by rw [hre, add_sub_cancel_left]
  rw [hval, norm_inv] at hinv
  have hLpos : 0 < ‖LFunction χ z₀‖ := norm_pos_iff.mpr hinv.1
  have hQ : 1 ≤ ‖LFunction χ z₀‖ * (1 + 1 / r) :=
    calc (1 : ℝ) = ‖LFunction χ z₀‖ * ‖LFunction χ z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
  have hr' : 0 < 1 + 1 / r := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCm : (0 : ℝ) < 11 * N + 1 := by linarith
  have hexp : Real.exp (Real.log (11 * N + 1) + Real.log 2 + Real.log (|T| + 3) +
      Real.log (1 + 1 / r)) = (11 * N + 1) * 2 * (|T| + 3) * (1 + 1 / r) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hCm,
      Real.exp_log (by norm_num), Real.exp_log (by positivity), Real.exp_log hr']
  have hCm0 : 0 ≤ (11 * N + 1 : ℝ) * (2 * (|T| + 3)) := by positivity
  calc ‖LFunction χ z‖ ≤ (11 * N + 1) * (|z.im| + 3) := hLz
    _ ≤ (11 * N + 1) * (2 * (|T| + 3)) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg T]) hCm.le
    _ ≤ (11 * N + 1) * (2 * (|T| + 3)) * (‖LFunction χ z₀‖ * (1 + 1 / r)) :=
        le_mul_of_one_le_right hCm0 hQ
    _ = _ := by rw [hexp]; ring

/-- **Zeros in a short box at the edge of the strip.** For every Dirichlet character `χ` mod `N`,
`1/2 ≤ |T|`, `0 < r ≤ 1/18`, a finite set `s` of zeros of `L(·, χ)` with `1 - r ≤ Re u` and
`|Im u - T| ≤ r` has
`#s ≤ 5 + 5 r + (640/7) r (log(11 N + 1) + log 2 + log(|T| + 3) + log(1 + 1/r) + 1)`. -/
theorem LFunction_edgeBox_card_le (χ : DirichletCharacter ℂ N) {T r : ℝ} (hT : 1 / 2 ≤ |T|)
    (hr : 0 < r) (hr18 : r ≤ 1 / 18) (s : Finset ℂ)
    (hs : ∀ u ∈ s, LFunction χ u = 0 ∧ 1 - r ≤ u.re ∧ |u.im - T| ≤ r) :
    (s.card : ℝ) ≤ 5 + 5 * r + 640 / 7 * r * (Real.log (11 * N + 1) + Real.log 2 +
      Real.log (|T| + 3) + Real.log (1 + 1 / r) + 1) := by
  set M : ℝ := Real.log (11 * N + 1) + Real.log 2 + Real.log (|T| + 3) + Real.log (1 + 1 / r)
    with hMdef
  set z₀ : ℂ := (((1 + r : ℝ)) : ℂ) + (T : ℂ) * I with hz₀
  have hre : z₀.re = 1 + r := by simp [hz₀]
  have him : z₀.im = T := by simp [hz₀]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM : 0 ≤ M := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 11 * N + 1 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ |T| + 3 by linarith [abs_nonneg T])
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 / r by have : 0 < 1 / r := by positivity
                                                         linarith)
    linarith
  have hb := edgeBox_ball_bound χ hT hr (by linarith)
  rw [← hMdef, ← hz₀] at hb
  have hz0 : LFunction χ z₀ ≠ 0 := by
    refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) (by rw [hre]; linarith)
    intro h
    rw [h, one_re] at hre
    linarith
  have hne1 : ∀ z ∈ Metric.closedBall z₀ (1 / 4), z ≠ 1 := by
    intro z hz h
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := abs_im_le_norm (z - z₀)
    subst h
    simp only [sub_im, one_im, zero_sub, abs_neg] at this
    rw [him] at this
    linarith
  have han : AnalyticOnNhd ℂ (LFunction χ) (Metric.closedBall z₀ (1 / 4)) := by
    intro z hz
    have hd : DifferentiableOn ℂ (LFunction χ) {1}ᶜ := fun w hw =>
      (differentiableAt_LFunction χ w (Or.inl hw)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hne1 z hz))
  obtain ⟨S, m, hS, hS2, key⟩ :=
    landau_logDeriv_center (LFunction χ) z₀ (1 / 4) M (by norm_num) hM han hz0 hb
  -- real part of the logarithmic derivative at the centre
  have hZ : (deriv (LFunction χ) z₀ / LFunction χ z₀).re ≤ 1 / r + 1 := by
    have h1 := norm_logDeriv_LFunction_le χ (s := z₀) (by rw [hre]; linarith)
    rw [hre] at h1
    have h2 := vonMangoldt_sum_le_explicit (1 + r) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h2
    have h4 := Complex.re_le_norm (deriv (LFunction χ) z₀ / LFunction χ z₀)
    linarith
  have hmain : (∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re ≤ 1 / r + 1 + 128 / 7 * (M + 1) := by
    have h1 := Complex.abs_re_le_norm
      (deriv (LFunction χ) z₀ / LFunction χ z₀ - ∑ u ∈ S, (m u : ℂ) / (z₀ - u))
    have h2 := neg_abs_le (deriv (LFunction χ) z₀ / LFunction χ z₀ -
      ∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re
    rw [sub_re] at h1 h2
    have h3 : 32 / 7 * (M + 1) / (1 / 4) = 128 / 7 * (M + 1) := by ring
    linarith
  have hpos : ∀ u, LFunction χ u = 0 → ‖u - z₀‖ ≤ 1 / 8 → 0 ≤ (1 / (z₀ - u)).re := by
    intro u h0 hd
    have hu1 : u ≠ 1 := hne1 u (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
    have hu : u.re < 1 := by
      by_contra h
      exact LFunction_ne_zero_of_one_le_re χ (Or.inr hu1) (not_lt.mp h) h0
    rw [one_div, inv_re]
    exact div_nonneg (by rw [sub_re, hre]; linarith) (normSq_nonneg _)
  have hterm : ∀ u, ((m u : ℂ) / (z₀ - u)).re = (m u : ℝ) * (1 / (z₀ - u)).re := by
    intro u
    rw [show ((m u : ℂ) / (z₀ - u)) = ((m u : ℝ) : ℂ) * (1 / (z₀ - u)) by push_cast; ring,
      re_ofReal_mul]
  have hnn : ∀ u ∈ S, 0 ≤ ((m u : ℂ) / (z₀ - u)).re := by
    intro u hu
    obtain ⟨h0, hd, _⟩ := hS u hu
    rw [hterm]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos u h0 (by linarith))
  -- box zeros: in the ball and with a large contribution
  have hbox : ∀ u ∈ s, u ∈ S ∧ 1 / (5 * r) ≤ ((m u : ℂ) / (z₀ - u)).re := by
    intro u hu
    obtain ⟨h0, hβ, hγ⟩ := hs u hu
    have hu1 : u.re < 1 := by
      by_contra h
      refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) (not_lt.mp h) h0
      rintro rfl
      simp only [one_im, zero_sub, abs_neg] at hγ
      linarith
    set a : ℝ := 1 + r - u.re with ha
    set b : ℝ := T - u.im with hb'
    have ha1 : r ≤ a := by rw [ha]; linarith
    have ha2 : a ≤ 2 * r := by rw [ha]; linarith
    have hb2 : b ^ 2 ≤ r ^ 2 := by
      rw [hb', ← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
    have hw : z₀ - u = (a : ℂ) + (b : ℂ) * I := by
      apply Complex.ext <;> simp [hz₀, ha, hb']
    have hnsq : Complex.normSq (z₀ - u) = a ^ 2 + b ^ 2 := by
      rw [hw, Complex.normSq_apply]; simp; ring
    have hnorm2 : ‖u - z₀‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← norm_neg, neg_sub, Complex.sq_norm, hnsq]
    have hd8 : ‖u - z₀‖ ≤ 1 / 8 := by
      have hn0 := norm_nonneg (u - z₀)
      nlinarith
    have huS : u ∈ S := hS2 u (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) h0
    refine ⟨huS, ?_⟩
    have hm : (1 : ℝ) ≤ m u := by exact_mod_cast (hS u huS).2.2
    have hre1 : (1 / (z₀ - u)).re = a / (a ^ 2 + b ^ 2) := by
      rw [one_div, inv_re, hnsq, hw]; simp
    have hab0 : 0 < a ^ 2 + b ^ 2 := by nlinarith
    have hlow : 1 / (5 * r) ≤ a / (a ^ 2 + b ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hab0]
      nlinarith
    rw [hterm, hre1]
    have : 0 ≤ a / (a ^ 2 + b ^ 2) := div_nonneg (by linarith) hab0.le
    nlinarith
  have hsub : s ⊆ S := fun u hu => (hbox u hu).1
  have hsum1 : ∑ u ∈ s, ((m u : ℂ) / (z₀ - u)).re ≤ ∑ u ∈ S, ((m u : ℂ) / (z₀ - u)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
  have hsum2 : (s.card : ℝ) * (1 / (5 * r)) ≤ ∑ u ∈ s, ((m u : ℂ) / (z₀ - u)).re := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu => (hbox u hu).2
  rw [re_sum] at hmain
  have htot : (s.card : ℝ) * (1 / (5 * r)) ≤ 1 / r + 1 + 128 / 7 * (M + 1) := by linarith
  have h5r : (s.card : ℝ) * (1 / (5 * r)) * (5 * r) = s.card := by field_simp
  have h1r : (1 / r) * (5 * r) = 5 := by field_simp
  have hfin := mul_le_mul_of_nonneg_right htot (show (0 : ℝ) ≤ 5 * r by positivity)
  rw [h5r, add_mul, add_mul, h1r] at hfin
  linarith

/-- **`ζ` version.** For `1/2 ≤ |T|`, `0 < r ≤ 1/18`, a finite set `s` of zeros of `ζ` with
`1 - r ≤ Re u`, `|Im u - T| ≤ r` has
`#s ≤ 5 + 5 r + (640/7) r (log 12 + log 2 + log(|T| + 3) + log(1 + 1/r) + 1)`. -/
theorem riemannZeta_edgeBox_card_le {T r : ℝ} (hT : 1 / 2 ≤ |T|) (hr : 0 < r)
    (hr18 : r ≤ 1 / 18) (s : Finset ℂ)
    (hs : ∀ u ∈ s, riemannZeta u = 0 ∧ 1 - r ≤ u.re ∧ |u.im - T| ≤ r) :
    (s.card : ℝ) ≤ 5 + 5 * r + 640 / 7 * r * (Real.log 12 + Real.log 2 +
      Real.log (|T| + 3) + Real.log (1 + 1 / r) + 1) := by
  have h := LFunction_edgeBox_card_le (N := 1) (1 : DirichletCharacter ℂ 1) hT hr hr18 s
    (fun u hu => by
      obtain ⟨h0, h1, h2⟩ := hs u hu
      exact ⟨by rw [LFunction_modOne_eq]; exact h0, h1, h2⟩)
  norm_num at h ⊢
  linarith

end RiemannLab
