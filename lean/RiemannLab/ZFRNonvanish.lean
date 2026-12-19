import RiemannLab.ZFRLandau
import RiemannLab.ZFRDirichlet

/-!
# The de la Vallée Poussin zero-free region for `L(s, χ)`, `χ ≠ 1`

Away from the real axis (`|Im ρ| ≥ 1/2`, so Siegel zeros play no role), every zero satisfies
`Re ρ ≤ 1 - c / log(|Im ρ| + 3)`. Proof: the 3-4-1 inequality for logarithmic derivatives at
`σ = 1 + δ / log(|γ| + 3)`, with Landau's lemma bounding `-Re L'/L` at `σ + iγ` (keeping the term of
the zero `ρ`) and at `σ + 2iγ` (dropping all zero terms, which have nonnegative real part).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- Landau's lemma specialised to `L(·, ψ)` on `closedBall z₀ (1/4)`, `Re z₀ > 1`, `|Im z₀| ≥ 1/2`. -/
private theorem zfrnv_landau : ∃ K : ℝ, 0 < K ∧ ∀ (ψ : DirichletCharacter ℂ N) (z₀ : ℂ) (M : ℝ),
    0 ≤ M → 1 < z₀.re → 1 / 2 ≤ |z₀.im| →
    (∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤ Real.exp M * ‖LFunction ψ z₀‖) →
    (-(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re ≤ 4 * K * (M + 1)) ∧
    ∀ ρ : ℂ, LFunction ψ ρ = 0 → ‖ρ - z₀‖ ≤ 1 / 8 →
      -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re + (1 / (z₀ - ρ)).re ≤ 4 * K * (M + 1) := by
  obtain ⟨K, hK, hL⟩ := landau_logDeriv
  refine ⟨K, hK, fun ψ z₀ M hM hre him hb => ?_⟩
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
  obtain ⟨S, m, hS, hS2, hS3⟩ := hL (LFunction ψ) z₀ (1 / 4) M (by norm_num) hM han hz0 hb
  have key := hS3 z₀ (Metric.mem_closedBall_self (by norm_num)) hz0
  have hmain : -(deriv (LFunction ψ) z₀ / LFunction ψ z₀).re +
      (∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re ≤ 4 * K * (M + 1) := by
    have h1 := Complex.abs_re_le_norm
      (deriv (LFunction ψ) z₀ / LFunction ψ z₀ - ∑ u ∈ S, (m u : ℂ) / (z₀ - u))
    have h2 := neg_abs_le (deriv (LFunction ψ) z₀ / LFunction ψ z₀ -
      ∑ u ∈ S, (m u : ℂ) / (z₀ - u)).re
    rw [sub_re] at h1 h2
    have h3 : K * (M + 1) / (1 / 4) = 4 * K * (M + 1) := by ring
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

/-- On `closedBall z₀ (1/4)` (with `Re z₀ = 1 + d`, `1/2 ≤ |Im z₀| ≤ 2g`), `‖L(z, ψ)‖` is at most
`exp M · ‖L(z₀, ψ)‖` with `M = log Cm + log 2 + 2ℓ + 2T`. -/
private theorem zfrnv_ball_bound (ψ : DirichletCharacter ℂ N) {Cψ Cm d ℓ T g : ℝ}
    (hC : 1 ≤ Cψ) (hCm : Cψ ≤ Cm)
    (hstrip : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
      ‖LFunction ψ s‖ ≤ Cψ * (|s.im| + 3))
    (hT : 1 ≤ T) (hℓ1 : 1 ≤ ℓ) (hg : Real.exp ℓ = g + 3) (hg0 : 0 ≤ g)
    (hd : d = 1 / (T ^ 2 * ℓ)) (hd9 : d ≤ 1 / 9) {z₀ : ℂ} (hre : z₀.re = 1 + d)
    (him1 : 1 / 2 ≤ |z₀.im|) (him2 : |z₀.im| ≤ 2 * g) :
    ∀ z ∈ Metric.closedBall z₀ (1 / 4), ‖LFunction ψ z‖ ≤
      Real.exp (Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T) * ‖LFunction ψ z₀‖ := by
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
  have hval : 1 / (z₀.re - 1) = T ^ 2 * ℓ := by rw [hre, hd, add_sub_cancel_left, one_div_one_div]
  rw [hval, norm_inv] at hinv
  have hLpos : 0 < ‖LFunction ψ z₀‖ := norm_pos_iff.mpr hinv.1
  have hQ : 1 ≤ ‖LFunction ψ z₀‖ * (1 + T ^ 2 * ℓ) :=
    calc (1 : ℝ) = ‖LFunction ψ z₀‖ * ‖LFunction ψ z₀‖⁻¹ := (mul_inv_cancel₀ hLpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv.2 hLpos.le
  have hexp : Real.exp (Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T) =
      Cm * 2 * (g + 3) * (g + 3) * Real.exp (2 * T) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
      Real.exp_log (by norm_num), hg]
  have hE2 : 2 * T ^ 2 ≤ Real.exp (2 * T) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 2 * T) (by linarith)
    nlinarith
  have hgl : ℓ ≤ g + 3 := by have := Real.add_one_le_exp ℓ; linarith
  have h3 : ℓ * (2 * T ^ 2) ≤ (g + 3) * Real.exp (2 * T) :=
    mul_le_mul hgl hE2 (by positivity) (by linarith)
  have h4 : 1 ≤ T ^ 2 * ℓ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) hℓ1
  have h5 : 1 + T ^ 2 * ℓ ≤ (g + 3) * Real.exp (2 * T) := by nlinarith
  have hCm0 : 0 ≤ Cm * (2 * (g + 3)) := by
    have : 0 ≤ Cm := by linarith
    positivity
  calc ‖LFunction ψ z‖ ≤ Cψ * (|z.im| + 3) := hLz
    _ ≤ Cm * (2 * (g + 3)) := mul_le_mul hCm (by linarith) (by positivity) (by linarith)
    _ ≤ Cm * (2 * (g + 3)) * (‖LFunction ψ z₀‖ * (1 + T ^ 2 * ℓ)) :=
        le_mul_of_one_le_right hCm0 hQ
    _ ≤ Cm * (2 * (g + 3)) * (‖LFunction ψ z₀‖ * ((g + 3) * Real.exp (2 * T))) := by gcongr
    _ = _ := by rw [hexp]; ring

/-- The zero-free region away from the real axis, for every `χ` (including `χ = 1`: the discs
used never meet `s = 1`). -/
theorem exists_zeroFree_LFunction_gen (χ : DirichletCharacter ℂ N) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨K, hK, hL⟩ := zfrnv_landau (N := N)
  obtain ⟨CV, hCV0, hCV⟩ := exists_vonMangoldt_sum_le
  obtain ⟨C1, hC1, hs1⟩ := exists_norm_LFunction_strip_le χ
  obtain ⟨C2, hC2, hs2⟩ := exists_norm_LFunction_strip_le (χ ^ 2)
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = max C1 C2 := ⟨_, rfl⟩
  have hCm1 : C1 ≤ Cm := hCm ▸ le_max_left _ _
  have hCm2 : C2 ≤ Cm := hCm ▸ le_max_right _ _
  have hlogCm : 0 ≤ Real.log Cm := Real.log_nonneg (by linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.log Cm + 4 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 3 * CV + 20 * K * E + 40 * K := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP, hE]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * P + 3 := ⟨_, rfl⟩
  have hT3 : 3 ≤ T := by linarith
  refine ⟨1 / (8 * T ^ 2), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    nlinarith
  intro ρ hρ hγ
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
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (T ^ 2 * ℓ) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd9 : d ≤ 1 / 9 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    have : (9 : ℝ) ≤ T ^ 2 := by nlinarith
    nlinarith
  have hcd : 1 / (8 * T ^ 2) / ℓ = d / 8 := by rw [hd]; field_simp
  rw [hcd]
  by_contra hcon
  push Not at hcon
  have hβ1 : ρ.re < 1 := by
    by_contra h
    refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) (not_lt.mp h) hρ
    rintro rfl
    simp only [one_im, abs_zero] at hg
    linarith
  have hM : 0 ≤ Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  -- the two centres
  have hz1re : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz1im : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  have hz2re : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz2im : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
  have hab2 : |2 * ρ.im| = 2 * g := by rw [abs_mul, abs_two, hg]
  have hb1 := zfrnv_ball_bound χ hC1 hCm1 hs1 (by linarith) hℓ1 hexpℓ hg0 hd hd9 hz1re
    (by rw [hz1im, ← hg]; exact hγ) (by rw [hz1im, ← hg]; linarith)
  have hb2 := zfrnv_ball_bound (χ ^ 2) hC2 hCm2 hs2 (by linarith) hℓ1 hexpℓ hg0 hd hd9 hz2re
    (by rw [hz2im, hab2]; linarith) (by rw [hz2im, hab2])
  obtain ⟨-, hA⟩ := hL χ _ _ hM (by rw [hz1re]; linarith) (by rw [hz1im, ← hg]; exact hγ) hb1
  obtain ⟨hB, -⟩ := hL (χ ^ 2) _ _ hM (by rw [hz2re]; linarith)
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
  have hZ : -(deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + CV := by
    have h1 := norm_logDeriv_LFunction_le (1 : DirichletCharacter ℂ N)
      (s := ((1 + d : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
    rw [Complex.ofReal_re] at h1
    have h2 := hCV (1 + d) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h2
    have h3 := neg_abs_le (deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ)).re
    have h4 := Complex.abs_re_le_norm (deriv (LFunction (1 : DirichletCharacter ℂ N))
      ((1 + d : ℝ) : ℂ) / LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ))
    linarith
  have h341 := logDeriv_341 χ (σ := 1 + d) (by linarith) ρ.im
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h341
  -- arithmetic
  obtain ⟨e, he⟩ : ∃ e, e = 1 + d - ρ.re := ⟨_, rfl⟩
  rw [← he] at hA'
  have he0 : 0 < e := by linarith
  have hinvd : 1 / d = T ^ 2 * ℓ := by rw [hd, one_div_one_div]
  have hW : 3 * CV + 20 * K * (Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T + 1) ≤
      T ^ 2 * ℓ / 2 := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hM1 : Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T + 1 ≤ ℓ * (E + 2 * T) := by
      have := le_mul_of_one_le_left hlogCm hℓ1
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * T by linarith) hℓ1
      rw [hE]; nlinarith
    have hCVl : CV ≤ CV * ℓ := le_mul_of_one_le_right hCV0 hℓ1
    have h1 : 3 * CV + 20 * K * (Real.log Cm + Real.log 2 + ℓ + ℓ + 2 * T + 1) ≤
        ℓ * (3 * CV + 20 * K * E + 40 * K * T) := by
      have := mul_le_mul_of_nonneg_left hM1 (show (0 : ℝ) ≤ 20 * K by linarith)
      linarith
    have hE0 : 0 ≤ 3 * CV + 20 * K * E := by rw [hE]; positivity
    have h2 : 3 * CV + 20 * K * E + 40 * K * T ≤ P * T := by
      have := le_mul_of_one_le_right hE0 (show (1 : ℝ) ≤ T by linarith)
      rw [hP]; linarith
    have h3 : P * T ≤ T ^ 2 / 2 := by
      have : T ^ 2 / 2 - P * T = T * (3 / 2) := by rw [hT]; ring
      linarith
    have h4 : ℓ * (3 * CV + 20 * K * E + 40 * K * T) ≤ ℓ * (T ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hℓ0.le
    linarith
  have hfin : 4 / e ≤ 7 / 2 * (1 / d) := by
    rw [hinvd] at hZ ⊢
    have : 4 / e = 4 * (1 / e) := by ring
    linarith
  have hed : 8 * d ≤ 7 * e := by
    rw [div_le_iff₀ he0] at hfin
    have : 7 / 2 * (1 / d) * e = 7 * e / (2 * d) := by field_simp
    rw [this, le_div_iff₀ (by positivity)] at hfin
    linarith
  linarith

theorem exists_zeroFree_LFunction (χ : DirichletCharacter ℂ N) (_hχ : χ ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) :=
  exists_zeroFree_LFunction_gen χ

end RiemannLab
