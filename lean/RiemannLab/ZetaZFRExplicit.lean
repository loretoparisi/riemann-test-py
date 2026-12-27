import RiemannLab.ZetaExplicit

/-!
# An effective zero-free region for `ζ`

With the explicit inputs of `ZetaExplicit.lean`, the 3-4-1 argument of `ZFRNonvanish.lean` gives a
numeric constant `cZetaZFR`: every zero with `|Im ρ| ≥ 1/2` has
`Re ρ ≤ 1 - cZetaZFR / log(|Im ρ| + 3)`. Together with `riemannZeta₁_ne_zero_low`
(`Re ρ ≥ 9/10`, `|Im ρ| ≤ 1/2`) this excludes every zero with `Re ρ > 1 - cZetaZFR / log(|Im ρ| + 3)`. The constant is not optimized.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

/-- The explicit zero-free-region constant for `ζ`. -/
def cZetaZFR : ℝ := 5 / 10 ^ 5

variable {N : ℕ} [NeZero N]

/-- Landau's lemma specialised to `L(·, ψ)` on `closedBall z₀ (1/4)`, `Re z₀ > 1`, `|Im z₀| ≥ 1/2`. -/
private theorem zzfrx_landau : ∀ (ψ : DirichletCharacter ℂ N) (z₀ : ℂ) (M : ℝ),
    0 ≤ M → 1 < z₀.re → 1 / 2 ≤ |z₀.im| →
    (∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤ Real.exp M * ‖LFunction ψ z₀‖) →
    (-(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re ≤ 128 / 7 * (M + 1)) ∧
    ∀ ρ : ℂ, LFunction ψ ρ = 0 → ‖ρ - z₀‖ ≤ 1 / 8 →
      -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re + (1 / (z₀ - ρ)).re ≤ 128 / 7 * (M + 1) := by
  intro ψ z₀ M hM hre him hb
  have hz0 : LFunction ψ z₀ ≠ 0 := by
    refine LFunction_ne_zero_of_one_le_re ψ (Or.inr ?_) hre.le
    rintro rfl
    simp at hre
  have hne1 : ∀ z ∈ Metric.closedBall z₀ (1 / 4), z ≠ 1 := by
    intro z hz h
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := abs_im_le_norm (z - z₀)
    subst h
    simp only [sub_im, one_im, zero_sub, abs_neg] at this
    linarith
  have han : AnalyticOnNhd ℂ (LFunction ψ) (Metric.closedBall z₀ (1 / 4)) := by
    intro z hz
    have hd : DifferentiableOn ℂ (LFunction ψ) {1}ᶜ := fun w hw =>
      (differentiableAt_LFunction ψ w (Or.inl hw)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hne1 z hz))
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
  have hpos : ∀ u, LFunction ψ u = 0 → ‖u - z₀‖ ≤ 1 / 8 → 0 ≤ (1 / (z₀ - u)).re := by
    intro u h0 hd
    have hu1 : u ≠ 1 := hne1 u (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
    have hu : u.re < 1 := by
      by_contra h
      exact LFunction_ne_zero_of_one_le_re ψ (Or.inr hu1) (not_lt.mp h) h0
    rw [one_div, inv_re]
    exact div_nonneg (by rw [sub_re]; linarith) (normSq_nonneg _)
  have hterm : ∀ u, ((m u : ℂ) / (z₀ - u)).re = (m u : ℝ) * (1 / (z₀ - u)).re := by
    intro u
    rw [show ((m u : ℂ) / (z₀ - u)) = ((m u : ℝ) : ℂ) * (1 / (z₀ - u)) by push_cast; ring,
      re_ofReal_mul]
  have hnn : ∀ u ∈ S, 0 ≤ ((m u : ℂ) / (z₀ - u)).re := by
    intro u hu
    obtain ⟨h0, hd, _⟩ := hS u hu
    rw [hterm]
    exact mul_nonneg (Nat.cast_nonneg _) (hpos u h0 (by linarith))
  rw [re_sum] at hmain
  refine ⟨by linarith [Finset.sum_nonneg hnn], fun ρ hρ hd => ?_⟩
  have hρS := hS2 ρ (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) hρ
  have hm : (1 : ℝ) ≤ m ρ := by exact_mod_cast (hS ρ hρS).2.2
  have h1 := Finset.single_le_sum hnn hρS
  have h2 : (1 / (z₀ - ρ)).re ≤ ((m ρ : ℂ) / (z₀ - ρ)).re := by
    rw [hterm]
    have := hpos ρ hρ hd
    nlinarith
  linarith

/-- On `closedBall z₀ (1/4)` (with `Re z₀ = 1 + d`, `d = 1/(Dℓ)`, `1/2 ≤ |Im z₀| ≤ 2g`),
`‖L(z, ψ)‖` is at most `exp M · ‖L(z₀, ψ)‖` with `M = log Cm + log 2 + ℓ + log(1 + Dℓ)`. -/
private theorem zzfrx_ball_bound (ψ : DirichletCharacter ℂ N) {Cψ Cm d ℓ D g : ℝ}
    (hC : 1 ≤ Cψ) (hCm : Cψ ≤ Cm)
    (hstrip : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
      ‖LFunction ψ s‖ ≤ Cψ * (|s.im| + 3))
    (hD : 1 ≤ D) (hℓ1 : 1 ≤ ℓ) (hg : Real.exp ℓ = g + 3) (hg0 : 0 ≤ g)
    (hd : d = 1 / (D * ℓ)) (hd9 : d ≤ 1 / 9) {z₀ : ℂ} (hre : z₀.re = 1 + d)
    (him1 : 1 / 2 ≤ |z₀.im|) (him2 : |z₀.im| ≤ 2 * g) :
    ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤
      Real.exp (Real.log Cm + Real.log 2 + ℓ + Real.log (1 + D * ℓ)) * ‖LFunction ψ z₀‖ := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 := abs_re_le_norm (z - z₀)
  have h2 := abs_im_le_norm (z - z₀)
  rw [sub_re] at h1
  rw [sub_im] at h2
  have hd0 : 0 < d := by rw [hd]; positivity
  have hzre1 : 1 / 4 ≤ z.re := by have := neg_abs_le (z.re - z₀.re); linarith
  have hzre2 : z.re ≤ 4 := by have := le_abs_self (z.re - z₀.re); linarith
  have hzim : 1 / 4 ≤ |z.im| := by
    have := abs_sub_abs_le_abs_sub z₀.im z.im
    rw [abs_sub_comm z₀.im] at this
    linarith
  have hzim2 : |z.im| ≤ 2 * g + 1 / 4 := by
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    linarith
  have hLz := hstrip z hzre1 hzre2 hzim
  have hinv := norm_inv_LFunction_le_of_one_lt ψ (s := z₀) (by rw [hre]; linarith)
  have hval : 1 / (z₀.re - 1) = D * ℓ := by rw [hre, hd, add_sub_cancel_left, one_div_one_div]
  rw [hval, norm_inv] at hinv
  have hLpos : 0 < ‖LFunction ψ z₀‖ := norm_pos_iff.mpr hinv.1
  have hQ : 1 ≤ ‖LFunction ψ z₀‖ * (1 + D * ℓ) :=
    calc (1 : ℝ) = ‖LFunction ψ z₀‖ * ‖LFunction ψ z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
  have hDℓ : 0 < 1 + D * ℓ := by nlinarith
  have hexp : Real.exp (Real.log Cm + Real.log 2 + ℓ + Real.log (1 + D * ℓ)) =
      Cm * 2 * (g + 3) * (1 + D * ℓ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by norm_num), hg, Real.exp_log hDℓ]
  have hCm0 : 0 ≤ Cm * (2 * (g + 3)) := by
    have : 0 ≤ Cm := by linarith
    positivity
  calc ‖LFunction ψ z‖ ≤ Cψ * (|z.im| + 3) := hLz
    _ ≤ Cm * (2 * (g + 3)) := mul_le_mul hCm (by linarith) (by positivity) (by linarith)
    _ ≤ Cm * (2 * (g + 3)) * (‖LFunction ψ z₀‖ * (1 + D * ℓ)) :=
        le_mul_of_one_le_right hCm0 hQ
    _ = _ := by rw [hexp]; ring

private theorem zzfrx_strip (ψ : DirichletCharacter ℂ 1) : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 →
    1 / 4 ≤ |s.im| → ‖LFunction ψ s‖ ≤ 11 * (|s.im| + 3) := by
  intro s h1 h2 h3
  rw [LFunction_modOne_eq]
  exact norm_riemannZeta_strip_le_explicit s h1 h2 h3

/-- The zero-free region for `ζ` with the explicit constant `13 / (87 · 2700)`. -/
private theorem zzfrx_main : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ |ρ.im| →
    ρ.re ≤ 1 - 13 / (87 * (2700 : ℝ)) / Real.log (|ρ.im| + 3) := by
  set χ : DirichletCharacter ℂ 1 := 1 with hχ
  obtain ⟨D, hDv⟩ : ∃ D : ℝ, D = 2700 := ⟨_, rfl⟩
  rw [← hDv]
  have hD1 : 1 ≤ D := by rw [hDv]; norm_num
  intro ρ hρz hγ
  have hρ : LFunction χ ρ = 0 := by rw [LFunction_modOne_eq]; exact hρz
  obtain ⟨g, hg⟩ : ∃ g, g = |ρ.im| := ⟨_, rfl⟩
  rw [← hg] at hγ ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (g + 3) := ⟨_, rfl⟩
  rw [← hℓ]
  have hg0 : 0 ≤ g := hg ▸ abs_nonneg _
  have hexpℓ : Real.exp ℓ = g + 3 := by rw [hℓ, Real.exp_log (by linarith)]
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (D * ℓ) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd9 : d ≤ 1 / 9 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    rw [hDv]; nlinarith
  have hd10 : d ≤ 1 / 10 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    rw [hDv]; nlinarith
  have hcd : 13 / (87 * D) / ℓ = 13 * d / 87 := by rw [hd]; field_simp
  rw [hcd]
  by_contra hcon
  push Not at hcon
  have hβ1 : ρ.re < 1 := by
    by_contra h
    refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) (not_lt.mp h) hρ
    rintro rfl
    simp only [one_im, abs_zero] at hg
    linarith
  have hDℓ1 : 1 ≤ 1 + D * ℓ := by nlinarith
  have hM : 0 ≤ Real.log 11 + Real.log 2 + ℓ + Real.log (1 + D * ℓ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 11 by norm_num)
    have := Real.log_nonneg hDℓ1
    linarith
  -- the two centres
  have hz1re : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz1im : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  have hz2re : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz2im : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
  have hab2 : |2 * ρ.im| = 2 * g := by rw [abs_mul, abs_two, hg]
  have hb1 := zzfrx_ball_bound χ (by norm_num) le_rfl (zzfrx_strip χ) hD1 hℓ1 hexpℓ
    hg0 hd hd9 hz1re (by rw [hz1im, ← hg]; exact hγ) (by rw [hz1im, ← hg]; linarith)
  have hb2 := zzfrx_ball_bound (χ ^ 2) (by norm_num) le_rfl (zzfrx_strip (χ ^ 2)) hD1
    hℓ1 hexpℓ hg0 hd hd9 hz2re (by rw [hz2im, hab2]; linarith) (by rw [hz2im, hab2])
  obtain ⟨-, hA⟩ := zzfrx_landau χ _ _ hM (by rw [hz1re]; linarith)
    (by rw [hz1im, ← hg]; exact hγ) hb1
  obtain ⟨hB, -⟩ := zzfrx_landau (χ ^ 2) _ _ hM (by rw [hz2re]; linarith)
    (by rw [hz2im, hab2]; linarith) hb2
  -- the zero ρ
  have hzr : (((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I - ρ = ((1 + d - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hdist : ‖ρ - ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I)‖ ≤ 1 / 8 := by
    rw [← norm_neg, neg_sub, hzr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hA' := hA ρ hρ hdist
  rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re] at hA'
  -- the trivial character at σ = 1 + d
  have hZ : -(deriv (LFunction (1 : DirichletCharacter ℂ 1)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ 1) ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + 1 := by
    have h1 := norm_logDeriv_LFunction_le (1 : DirichletCharacter ℂ 1)
      (s := ((1 + d : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
    rw [Complex.ofReal_re] at h1
    have h2 := vonMangoldt_sum_le_explicit (1 + d) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h2
    have h3 := neg_abs_le (deriv (LFunction (1 : DirichletCharacter ℂ 1)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ 1) ((1 + d : ℝ) : ℂ)).re
    have h4 := Complex.abs_re_le_norm (deriv (LFunction (1 : DirichletCharacter ℂ 1))
      ((1 + d : ℝ) : ℂ) / LFunction (1 : DirichletCharacter ℂ 1) ((1 + d : ℝ) : ℂ))
    linarith
  have h341 := logDeriv_341 χ (σ := 1 + d) (by linarith) ρ.im
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h341
  -- arithmetic
  obtain ⟨e, he⟩ : ∃ e, e = 1 + d - ρ.re := ⟨_, rfl⟩
  rw [← he] at hA'
  have he0 : 0 < e := by linarith
  have hinvd : 1 / d = D * ℓ := by rw [hd, one_div_one_div]
  have hW : 3 * 1 + 5 * (128 / 7) * (Real.log 11 + Real.log 2 + ℓ + Real.log (1 + D * ℓ) + 1) ≤
      D * ℓ * (12 / 25) := by
    have he1 := Real.exp_one_gt_d9
    have h22 : Real.log 11 + Real.log 2 ≤ 4 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num), h4]
      have : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1.le 4
      norm_num at this ⊢; linarith
    have hlD : Real.log (1 + D) ≤ 8 := by
      have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.log_le_iff_le_exp (by linarith), h8, hDv]
      have : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he1.le 8
      norm_num at this ⊢; linarith
    have hlℓ : Real.log ℓ ≤ ℓ - 1 := Real.log_le_sub_one_of_pos hℓ0
    have hsplit : Real.log (1 + D * ℓ) ≤ Real.log (1 + D) + Real.log ℓ := by
      rw [← Real.log_mul (by linarith) hℓ0.ne']
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hDℓ : D * ℓ * (12 / 25) = 1296 * ℓ := by rw [hDv]; ring
    rw [hDℓ]
    linarith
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

theorem riemannZeta_zeroFree_explicit : ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 ≤ |ρ.im| →
    ρ.re ≤ 1 - cZetaZFR / Real.log (|ρ.im| + 3) := by
  intro ρ hρ hγ
  have h := zzfrx_main ρ hρ hγ
  have hℓ : 0 < Real.log (|ρ.im| + 3) :=
    Real.log_pos (by have := abs_nonneg ρ.im; linarith)
  have hc : cZetaZFR ≤ 13 / (87 * (2700 : ℝ)) := by unfold cZetaZFR; norm_num
  have := div_le_div_of_nonneg_right hc hℓ.le
  linarith

end RiemannLab
