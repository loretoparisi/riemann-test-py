import RiemannLab.HardyChi4.Defs

/-!
# Hardy's theorem for `L(s, χ₋₄)`: the one-sided (Landau) moment argument

`hardyChi4_of_inputs`: from the analytic inputs (decay of `Ξ` on the critical line, the identity
`hardyChi4Phi 0 = hardyChi4G` on the strip, the derivative formula
`iteratedDeriv m (hardyChi4Phi 0) = hardyChi4Phi m`, the vanishing of all derivatives of
`hardyChi4G` at the cusp `φ ↑ π/4`, and reality / evenness / continuity of `Ξ` on the critical line
together with `Ξ = 0 ↔ L = 0` there) we get infinitely many zeros of `L(s, χ₋₄)` on the critical
line.

Proof (port of `RiemannLab/Hardy/Main.lean`). If `L(1/2+it, χ₋₄) ≠ 0` for `t > T` (`T ≥ 1`), then
`Ξ(1/2+it)` (real, even, continuous) has a constant sign `σ` for `|t| > T`. For `0 < φ < π/4` the
real moment `∫ σΞ(1/2+it) t^{2k} e^{φt} dt` is at least `c (T+1)^{2k} - K T^{2k}`, while
`2π ‖hardyChi4Phi (2k) φ‖ ≤ 2π` for `φ` close to `π/4`, since there
`hardyChi4Phi (2k) = hardyChi4G^{(2k)}` and `hardyChi4G^{(2k)}(φ) → 0` (no pole term, unlike `ζ`).
Taking `k` large gives a contradiction.
-/

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- `Ξ(1/2+it)` as a real number (it is real on the critical line). -/
@[irreducible] private def hchi4M_L (t : ℝ) : ℝ := (chi4Xi (1 / 2 + t * I)).re

private lemma hchi4M_L_def (t : ℝ) : hchi4M_L t = (chi4Xi (1 / 2 + t * I)).re := by
  unfold hchi4M_L; rfl

private lemma hchi4M_ofReal
    (hreal : ∀ t : ℝ, conj (chi4Xi (1 / 2 + t * I)) = chi4Xi (1 / 2 + t * I)) (t : ℝ) :
    ((hchi4M_L t : ℝ) : ℂ) = chi4Xi (1 / 2 + t * I) := by
  rw [hchi4M_L_def]; exact conj_eq_iff_re.mp (hreal t)

private lemma hchi4M_L_neg
    (heven : ∀ t : ℝ, chi4Xi (1 / 2 + ((-t : ℝ) : ℂ) * I) = chi4Xi (1 / 2 + t * I)) (t : ℝ) :
    hchi4M_L (-t) = hchi4M_L t := by
  rw [hchi4M_L_def, hchi4M_L_def, heven]

private lemma hchi4M_continuous_L (hcont : Continuous (fun t : ℝ => chi4Xi (1 / 2 + t * I))) :
    Continuous hchi4M_L := by
  have h : hchi4M_L = fun t : ℝ => (chi4Xi (1 / 2 + t * I)).re := funext hchi4M_L_def
  rw [h]; exact Complex.continuous_re.comp hcont

private lemma hchi4M_L_ne_zero
    (hreal : ∀ t : ℝ, conj (chi4Xi (1 / 2 + t * I)) = chi4Xi (1 / 2 + t * I))
    (hzero : ∀ t : ℝ, chi4Xi (1 / 2 + t * I) = 0 ↔
      DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0) {t : ℝ}
    (h : DirichletCharacter.LFunction chi4 (1 / 2 + t * I) ≠ 0) :
    hchi4M_L t ≠ 0 := by
  intro hL
  apply h
  apply (hzero t).mp
  rw [← hchi4M_ofReal hreal, hL]; simp

private lemma hchi4M_bound (hdec : HardyChi4Decay) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    |hchi4M_L t| ≤ C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) := by
  obtain ⟨C, hC⟩ := hdec
  refine ⟨C, ?_, fun t => by
    rw [hchi4M_L_def]; exact (Complex.abs_re_le_norm _).trans (hC t)⟩
  have := (norm_nonneg _).trans (hC 0)
  simpa using this

/-- Elementary bound `u^{n+2} e^{-a|t|} ≤ K (1+t²)⁻¹` with `u = 1+|t|`. -/
private lemma hchi4M_poly_exp (n : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (1 + |t|) ^ (n + 2) * Real.exp (-a * |t|) ≤
      ((n + 4).factorial * Real.exp a / a ^ (n + 4)) * (1 + t ^ 2)⁻¹ := by
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by simp [hu]
  have hu0 : 0 < u := by linarith
  have hfac : (0 : ℝ) < (n + 4).factorial := by exact_mod_cast Nat.factorial_pos _
  have hkey : (a * u) ^ (n + 4) / (n + 4).factorial ≤ Real.exp (a * u) :=
    Real.pow_div_factorial_le_exp (a * u) (by positivity) _
  rw [div_le_iff₀ hfac] at hkey
  have hexp : Real.exp (a * u) = Real.exp a * Real.exp (a * |t|) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; ring
  rw [hexp, mul_pow] at hkey
  have ht2 : 1 + t ^ 2 ≤ u ^ 2 := by
    rw [hu]; nlinarith [abs_nonneg t, sq_abs t]
  have h1t : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1t]
  have hE : Real.exp (-a * |t|) * Real.exp (a * |t|) = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-a * |t|) := Real.exp_pos _
  have haN : 0 < a ^ (n + 4) := by positivity
  rw [le_div_iff₀ haN]
  calc u ^ (n + 2) * Real.exp (-a * |t|) * (1 + t ^ 2) * a ^ (n + 4)
      ≤ u ^ (n + 2) * Real.exp (-a * |t|) * u ^ 2 * a ^ (n + 4) := by gcongr
    _ = (a ^ (n + 4) * u ^ (n + 4)) * Real.exp (-a * |t|) := by ring
    _ ≤ (Real.exp a * Real.exp (a * |t|) * (n + 4).factorial) * Real.exp (-a * |t|) := by
        gcongr
    _ = (n + 4).factorial * Real.exp a * (Real.exp (-a * |t|) * Real.exp (a * |t|)) := by ring
    _ = (n + 4).factorial * Real.exp a := by rw [hE, mul_one]

private lemma hchi4M_integrable (hdec : HardyChi4Decay)
    (hcont : Continuous (fun t : ℝ => chi4Xi (1 / 2 + t * I))) (n : ℕ) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < Real.pi / 4) :
    Integrable (fun t : ℝ => hchi4M_L t * t ^ n * Real.exp (φ * t)) := by
  obtain ⟨C, hC0, hC⟩ := hchi4M_bound hdec
  set a : ℝ := Real.pi / 4 - φ with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  refine (integrable_inv_one_add_sq.const_mul
    (C * ((n + 4).factorial * Real.exp a / a ^ (n + 4)))).mono' ?_ ?_
  · exact (((hchi4M_continuous_L hcont).mul (continuous_pow n)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    have hφt : φ * t ≤ φ * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) h0
    have hexp : Real.exp (φ * t) * Real.exp (-(Real.pi / 4) * |t|) ≤ Real.exp (-a * |t|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [ha_def]; nlinarith
    have htn : |t| ^ n ≤ (1 + |t|) ^ n := by gcongr; linarith
    have hP := hchi4M_poly_exp n ha t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc |hchi4M_L t| * |t| ^ n * Real.exp (φ * t)
        ≤ (C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)) * (1 + |t|) ^ n *
            Real.exp (φ * t) := by gcongr; exact hC t
      _ = C * (1 + |t|) ^ (n + 2) *
            (Real.exp (φ * t) * Real.exp (-(Real.pi / 4) * |t|)) := by ring
      _ ≤ C * (1 + |t|) ^ (n + 2) * Real.exp (-a * |t|) := by gcongr
      _ = C * ((1 + |t|) ^ (n + 2) * Real.exp (-a * |t|)) := by ring
      _ ≤ C * (((n + 4).factorial * Real.exp a / a ^ (n + 4)) * (1 + t ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

private lemma hchi4M_phi_ofReal
    (hreal : ∀ t : ℝ, conj (chi4Xi (1 / 2 + t * I)) = chi4Xi (1 / 2 + t * I)) (n : ℕ) (φ : ℝ) :
    hardyChi4Phi n (φ : ℂ) =
      (((1 / (2 * Real.pi)) * ∫ t : ℝ, hchi4M_L t * t ^ n * Real.exp (φ * t) : ℝ) : ℂ) := by
  have h : (fun t : ℝ => chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ n * cexp ((φ : ℂ) * t))
      = fun t => ((hchi4M_L t * t ^ n * Real.exp (φ * t) : ℝ) : ℂ) := by
    funext t; push_cast; rw [hchi4M_ofReal hreal]
  rw [hardyChi4Phi, h, integral_complex_ofReal]; push_cast; ring

private lemma hchi4M_isOpen_strip : IsOpen hardyStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

private lemma hchi4M_upper
    (hEq : Set.EqOn (hardyChi4Phi 0) hardyChi4G hardyStrip)
    (hIter : ∀ (m : ℕ) (z : ℂ), z ∈ hardyStrip →
      iteratedDeriv m (hardyChi4Phi 0) z = hardyChi4Phi m z)
    (hcusp : ∀ m : ℕ, Filter.Tendsto (fun φ : ℝ => iteratedDeriv m hardyChi4G (φ : ℂ))
        (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds 0)) (k : ℕ) :
    ∃ φ : ℝ, 0 < φ ∧ φ < Real.pi / 4 ∧ ‖hardyChi4Phi (2 * k) φ‖ ≤ 1 := by
  have h1 : ∀ᶠ φ : ℝ in nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)),
      ‖iteratedDeriv (2 * k) hardyChi4G (φ : ℂ)‖ < 1 :=
    (hcusp (2 * k)).norm.eventually (gt_mem_nhds (by simp))
  have h2 : Ioo 0 (Real.pi / 4) ∈ nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)) :=
    Ioo_mem_nhdsLT (by positivity)
  obtain ⟨φ, hφ, hφ'⟩ := (h1.and h2).exists
  refine ⟨φ, hφ'.1, hφ'.2, ?_⟩
  have hmem : (φ : ℂ) ∈ hardyStrip := by
    show |(φ : ℂ).re| < Real.pi / 4
    rw [Complex.ofReal_re, abs_of_pos hφ'.1]; exact hφ'.2
  have hnhds := hchi4M_isOpen_strip.mem_nhds hmem
  rw [← hIter _ _ hmem]
  have hev : hardyChi4Phi 0 =ᶠ[nhds (φ : ℂ)] hardyChi4G := Filter.eventuallyEq_of_mem hnhds hEq
  rw [hev.iteratedDeriv_eq]
  exact hφ.le

/-- **Hardy's theorem for `L(s, χ₋₄)` from its analytic inputs** (Landau's one-sided form of
Hardy's argument). -/
theorem hardyChi4_of_inputs (hdec : HardyChi4Decay)
    (hEq : Set.EqOn (hardyChi4Phi 0) hardyChi4G hardyStrip)
    (hIter : ∀ (m : ℕ) (z : ℂ), z ∈ hardyStrip → iteratedDeriv m (hardyChi4Phi 0) z = hardyChi4Phi m z)
    (hG : DifferentiableOn ℂ hardyChi4G hardyStrip)
    (hcusp : ∀ m : ℕ, Filter.Tendsto (fun φ : ℝ => iteratedDeriv m hardyChi4G (φ : ℂ))
        (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds 0))
    (hreal : ∀ t : ℝ, conj (chi4Xi (1 / 2 + t * I)) = chi4Xi (1 / 2 + t * I))
    (heven : ∀ t : ℝ, chi4Xi (1 / 2 + ((-t : ℝ) : ℂ) * I) = chi4Xi (1 / 2 + t * I))
    (hcont : Continuous (fun t : ℝ => chi4Xi (1 / 2 + t * I)))
    (hzero : ∀ t : ℝ, chi4Xi (1 / 2 + t * I) = 0 ↔ DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0) :
    ∀ T : ℝ, ∃ t : ℝ, T < t ∧ DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0 := by
  intro T0
  by_contra hcon
  push Not at hcon
  set T : ℝ := max T0 1 with hT_def
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : 0 < T := by linarith
  -- `Λ` does not vanish for `|t| > T`
  have hne : ∀ t : ℝ, T < |t| → hchi4M_L t ≠ 0 := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      exact hchi4M_L_ne_zero hreal hzero (hcon t (lt_of_le_of_lt (le_max_left _ _) ht))
    · rw [abs_of_neg h] at ht
      rw [← hchi4M_L_neg heven]
      exact hchi4M_L_ne_zero hreal hzero (hcon (-t) (lt_of_le_of_lt (le_max_left _ _) ht))
  -- the sign `σ`
  set σ : ℝ := if 0 < hchi4M_L (T + 1) then 1 else -1 with hσ_def
  have hσabs : |σ| = 1 := by rw [hσ_def]; split_ifs <;> simp
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσabs; simp at hσabs
  set g : ℝ → ℝ := fun t => σ * hchi4M_L t with hg_def
  have hg_cont : Continuous g := continuous_const.mul (hchi4M_continuous_L hcont)
  have hg1 : 0 < g (T + 1) := by
    have hL1 : hchi4M_L (T + 1) ≠ 0 := hne _ (by rw [abs_of_pos (by linarith)]; linarith)
    simp only [hg_def, hσ_def]
    split_ifs with h
    · simpa using h
    · push Not at h
      have : hchi4M_L (T + 1) < 0 := lt_of_le_of_ne h hL1
      linarith
  have hgpos : ∀ t : ℝ, T < t → 0 < g t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hs0⟩ := (isPreconnected_Ioi (a := T)).intermediate_value
      (show t ∈ Ioi T from ht) (show T + 1 ∈ Ioi T by simp) hg_cont.continuousOn ⟨hle, hg1.le⟩
    have hsT : T < |s| := by rw [abs_of_pos (by have := mem_Ioi.mp hs; linarith)]; exact hs
    exact hne s hsT (by
      have : σ * hchi4M_L s = 0 := hs0
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hσne
      · exact h)
  have hgnn : ∀ t : ℝ, T < |t| → 0 ≤ g t := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht; exact (hgpos t ht).le
    · rw [abs_of_neg h] at ht
      have := (hgpos (-t) ht).le
      simpa [hg_def, hchi4M_L_neg heven] using this
  -- minimum of `g` on `[T+1, T+2]`
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := T + 1) (b := T + 2)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hg_cont.continuousOn
  set c : ℝ := g t0 with hc_def
  have hc : 0 < c := hgpos t0 (by linarith [ht0.1])
  -- bound of `|Λ|` on `[-T, T]`
  obtain ⟨C, hC0, hC⟩ := hchi4M_bound hdec
  set B : ℝ := C * (1 + T) ^ 2 with hB_def
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := 2 * T * (B * Real.exp T) with hK_def
  have hK0 : 0 ≤ K := by positivity
  -- choice of `k`
  set r : ℝ := (T + 1) / T with hr_def
  have hr : 1 < r := by rw [hr_def, lt_div_iff₀ hT0]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((K + 2 * Real.pi) / c) hr
  have hk2 : (K + 2 * Real.pi) / c < r ^ (2 * k) :=
    hk.trans_le (pow_le_pow_right₀ hr.le (by omega))
  obtain ⟨φ, hφ0, hφ1, hφ3⟩ := hchi4M_upper hEq hIter hcusp k
  set n : ℕ := 2 * k with hn_def
  have hint := hchi4M_integrable hdec hcont n hφ0.le hφ1
  set J : ℝ := ∫ t : ℝ, hchi4M_L t * t ^ n * Real.exp (φ * t) with hJ_def
  -- upper bound `|J| ≤ 2π`
  have hJabs : |J| ≤ 2 * Real.pi := by
    rw [hchi4M_phi_ofReal hreal, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))] at hφ3
    have hpi := Real.pi_pos
    rw [← hJ_def] at hφ3
    have : |J| = (2 * Real.pi) * (1 / (2 * Real.pi) * |J|) := by field_simp
    rw [this]; nlinarith
  -- lower bound
  have hφle1 : φ ≤ 1 := by linarith [Real.pi_le_four]
  have hlow : c * (T + 1) ^ n - K * T ^ n ≤ σ * J := by
    rw [hJ_def, ← integral_const_mul]
    set h : ℝ → ℝ := fun t => (Icc (T + 1) (T + 2)).indicator (fun _ => c * (T + 1) ^ n) t -
      (Icc (-T) T).indicator (fun _ => B * T ^ n * Real.exp T) t with hh_def
    have hi1 : Integrable ((Icc (T + 1) (T + 2)).indicator (fun _ : ℝ => c * (T + 1) ^ n)) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hi2 : Integrable ((Icc (-T) T).indicator (fun _ : ℝ => B * T ^ n * Real.exp T)) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hhint : ∫ t, h t = c * (T + 1) ^ n - K * T ^ n := by
      rw [hh_def, integral_sub hi1 hi2, integral_indicator_const _ measurableSet_Icc,
        integral_indicator_const _ measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, smul_eq_mul, hK_def]
      ring
    rw [← hhint]
    refine integral_mono (hi1.sub hi2) (hint.const_mul σ) fun t => ?_
    simp only [hh_def]
    have hpow : 0 ≤ t ^ n := by rw [hn_def]; exact (even_two_mul k).pow_nonneg t
    have hE : 0 < Real.exp (φ * t) := Real.exp_pos _
    by_cases htT : |t| ≤ T
    · have hn1 : t ∉ Icc (T + 1) (T + 2) := by
        intro hm; have := hm.1; have := le_abs_self t; linarith
      have hm2 : t ∈ Icc (-T) T := abs_le.mp htT
      rw [indicator_of_notMem hn1, indicator_of_mem hm2, zero_sub]
      have hLt : |hchi4M_L t| ≤ B := by
        refine (hC t).trans ?_
        rw [hB_def]
        have : Real.exp (-(Real.pi / 4) * |t|) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have := abs_nonneg t; have := Real.pi_pos; nlinarith
        calc C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) ≤ C * (1 + T) ^ 2 * 1 := by
              gcongr
          _ = C * (1 + T) ^ 2 := mul_one _
      have htn : |t| ^ n ≤ T ^ n := pow_le_pow_left₀ (abs_nonneg t) htT n
      have hEt : Real.exp (φ * t) ≤ Real.exp T := by
        apply Real.exp_le_exp.mpr
        calc φ * t ≤ |φ * t| := le_abs_self _
          _ = φ * |t| := by rw [abs_mul, abs_of_pos hφ0]
          _ ≤ 1 * T := by gcongr
          _ = T := one_mul T
      have habs : |σ * (hchi4M_L t * t ^ n * Real.exp (φ * t))| ≤ B * T ^ n * Real.exp T := by
        rw [abs_mul, hσabs, one_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hE]
        gcongr
      exact neg_le_of_abs_le habs
    · push Not at htT
      have hn2 : t ∉ Icc (-T) T := fun hm => by
        have := abs_le.mpr hm; linarith
      rw [indicator_of_notMem hn2, sub_zero]
      have hgt := hgnn t htT
      have heq : σ * (hchi4M_L t * t ^ n * Real.exp (φ * t)) = g t * t ^ n * Real.exp (φ * t) := by
        simp only [hg_def]; ring
      rw [heq]
      by_cases hm1 : t ∈ Icc (T + 1) (T + 2)
      · rw [indicator_of_mem hm1]
        have hct : c ≤ g t := isMinOn_iff.mp hmin t hm1
        have hTt : (T + 1) ^ n ≤ t ^ n := pow_le_pow_left₀ (by linarith) hm1.1 n
        have hE1 : 1 ≤ Real.exp (φ * t) := by
          apply Real.one_le_exp; have := hm1.1; nlinarith
        calc c * (T + 1) ^ n = c * (T + 1) ^ n * 1 := (mul_one _).symm
          _ ≤ g t * t ^ n * Real.exp (φ * t) := by gcongr
      · rw [indicator_of_notMem hm1]
        positivity
  -- arithmetic contradiction
  have hTn : 1 ≤ T ^ n := one_le_pow₀ hT1
  have hT1n : (T + 1) ^ n = r ^ n * T ^ n := by
    rw [← mul_pow, hr_def, div_mul_cancel₀ _ hT0.ne']
  have hcr : K + 2 * Real.pi < c * r ^ n := by
    rw [div_lt_iff₀ hc] at hk2; linarith
  have hbig : 2 * Real.pi < c * (T + 1) ^ n - K * T ^ n := by
    have hmul : (c * r ^ n - K) * 1 ≤ (c * r ^ n - K) * T ^ n :=
      mul_le_mul_of_nonneg_left hTn (by linarith [Real.pi_pos])
    rw [hT1n, show c * (r ^ n * T ^ n) - K * T ^ n = (c * r ^ n - K) * T ^ n by ring]
    linarith
  have hσJ : σ * J ≤ |J| := by
    calc σ * J ≤ |σ * J| := le_abs_self _
      _ = |J| := by rw [abs_mul, hσabs, one_mul]
  linarith

end RiemannLab

end
