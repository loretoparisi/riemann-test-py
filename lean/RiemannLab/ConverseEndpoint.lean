import RiemannLab.ConverseTheta
import RiemannLab.MajoranaComplete

/-!
# The strict endpoint of the single-`α` converse, and divergence of the tower

`not_normFinite_of_zero` (`Converse.lean`) shows that a nontrivial zero `ρ` makes the weighted
norm `‖M_χ‖²_α = ∫₀^∞ |M_χ(x)|² x^{1-2α} dx` infinite for `α < (1 + Re ρ)/2`. Here we reach the
endpoint `α = (1 + Re ρ)/2` itself.

Put `β = Re ρ`, `c = 1 - α = (1 - β)/2`, `p = (1 - ρ)/2` (so `Re p = c`), and suppose the norm is
finite at `α`.

* `K_mul_LFunction_eq_on_strip`: by the identity theorem, `K(s) L(1 - 2s, χ) = Γ(s + 1)` on the
  whole strip `-1 < Re s < 1 - α`.
* `norm_I1_le_of_normFinite` (Cauchy–Schwarz in AM–GM form): for `Re s = σ < c` and `λ > 0`,
  `|I₁(s)| ≤ (λ/2) ∫₁^∞ |M_χ|² x^{1-2α} dx + 1/(4λ(c - σ))`.
* Along `s_t = p - t²` (`t → 0+`), take `λ = 1/t`: `|I₁(s_t)| = O(1/t)`, hence
  `|K(s_t)| = O(1/t)`. Since `1 - 2 s_t = ρ + 2t²` and `L(ρ, χ) = 0`, `|L(ρ + 2t², χ)| = O(t²)`.
  So `|Γ(s_t + 1)| = |K(s_t)| |L(ρ + 2t², χ)| = O(t) → 0`, while `Γ(s_t + 1) → Γ(p + 1) ≠ 0`.
  This contradiction gives `not_normFinite_of_zero_le` (and its reflection, for primitive `χ`).
* `re_lt_of_normFinite`: a finite norm at `α` forces `Re ρ < 2α - 1` (strictly) for every
  nontrivial zero.
* `tower_not_bounded_of_zero`, `tower_tendsto_atTop_of_zero`: for `0 < α ≤ (1 + Re ρ)/2`, the
  partial sums `Σ_{m<n} |c_m(α)|²` of Majorana's tower are unbounded and tend to `+∞`, since a
  bound would give a finite norm (`memLp_fVecFun_of_bounded`, `integrableOn_M_of_fM`).
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `K(s)·L(1-2s, χ) = Γ(s+1)` on the whole strip `−1 < Re s < 1 − α` (identity theorem). -/
lemma K_mul_LFunction_eq_on_strip (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα : α < 1) (hfin : NormFinite χ α) {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 1 - α) :
    Kc χ s * LFunction χ (1 - 2 * s) = Gamma (s + 1) := by
  set U : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < 1 - α} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (r := -1)).inter
      (convex_halfSpace_re_lt (r := 1 - α))).isPreconnected
  have hGamma : ∀ s ∈ U, DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1)) s := by
    intro s hs
    refine (differentiableAt_Gamma (s + 1) fun m h => ?_).comp s (differentiableAt_id.add_const 1)
    have h1 : -1 < s.re := hs.1
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => Kc χ s * LFunction χ (1 - 2 * s)) U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    refine ((differentiableAt_Kc_of_normFinite χ hfin hs.1 hs.2).mul ?_).differentiableWithinAt
    exact hLd.differentiableAt.comp s
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => Gamma (s + 1)) U :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hGamma s hs).differentiableWithinAt) hUo
  set V : Set ℂ := {s | -1 < s.re} ∩ {s | s.re < 0} with hV
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hz0V : (-1 / 2 : ℂ) ∈ V := by
    constructor
    · show (-1 : ℝ) < (-1 / 2 : ℂ).re
      norm_num
    · show (-1 / 2 : ℂ).re < 0
      norm_num
  have hz0U : (-1 / 2 : ℂ) ∈ U := by
    have h2 : (-1 / 2 : ℂ).re < 0 := hz0V.2
    exact ⟨hz0V.1, show (-1 / 2 : ℂ).re < 1 - α by linarith⟩
  have hfg : (fun s : ℂ => Kc χ s * LFunction χ (1 - 2 * s)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      (fun s : ℂ => Gamma (s + 1)) :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hz0V)
      (fun s hs => K_mul_LFunction_eq_of_normFinite χ hχ hα hfin hs.1 hs.2)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0U hfg ⟨h1, h2⟩

/-- `t^{σ-1} m ≤ (λ/2) m² t^{1-2α} + (1/(2λ)) t^{2σ-3+2α}` for `t, λ > 0`, `m ≥ 0`. -/
lemma amgm_rpow_lam {t m lam α σ : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    t ^ (σ - 1) * m ≤
      lam / 2 * (m ^ 2 * t ^ (1 - 2 * α)) + 1 / (2 * lam) * t ^ (2 * σ - 3 + 2 * α) := by
  set u := t ^ ((1 - 2 * α) / 2) with hu
  set v := t ^ (σ - 1 - (1 - 2 * α) / 2) with hv
  have e1 : t ^ (σ - 1) = u * v := by
    rw [hu, hv, ← Real.rpow_add ht]; congr 1; ring
  have e2 : t ^ (1 - 2 * α) = u * u := by
    rw [hu, ← Real.rpow_add ht]; congr 1; ring
  have e3 : t ^ (2 * σ - 3 + 2 * α) = v * v := by
    rw [hv, ← Real.rpow_add ht]; congr 1; ring
  rw [e1, e2, e3, ← sub_nonneg]
  have key : lam / 2 * (m ^ 2 * (u * u)) + 1 / (2 * lam) * (v * v) - u * v * m
      = (lam * m * u - v) ^ 2 / (2 * lam) := by
    field_simp
    ring
  rw [key]
  positivity

/-- **Pointwise Cauchy–Schwarz bound.** For `Re s = σ < c = 1 − α` and every `λ > 0`,
`|I₁(s)| ≤ (λ/2) ∫₁^∞ |M_χ|² x^{1-2α} dx + 1/(4λ(c − σ))`. -/
lemma norm_I1_le_of_normFinite (χ : DirichletCharacter ℂ N) {α : ℝ} (hfin : NormFinite χ α)
    {s : ℂ} (hs : s.re < 1 - α) {lam : ℝ} (hlam : 0 < lam) :
    ‖I1 χ s‖ ≤ lam / 2 * (∫ x in Ioi (1:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      + 1 / (4 * lam * (1 - α - s.re)) := by
  have hc : 0 < 1 - α - s.re := by linarith
  have hA : IntegrableOn (fun x : ℝ => ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    (show NormFinite χ α from hfin).mono_set (Ioi_subset_Ioi zero_le_one)
  have hB : IntegrableOn (fun t : ℝ => t ^ (2 * s.re - 3 + 2 * α)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint1 := integrableOn_M_Ioi_of_normFinite χ hfin hs
  unfold I1 mellinOn
  calc ‖∫ t in Ioi (1:ℝ), (t : ℂ) ^ (s - 1) • M χ t‖
      ≤ ∫ t in Ioi (1:ℝ), ‖(t : ℂ) ^ (s - 1) • M χ t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (1:ℝ), t ^ (s.re - 1) * ‖M χ t‖ := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
        simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
    _ ≤ ∫ t in Ioi (1:ℝ), (lam / 2 * (‖M χ t‖ ^ 2 * t ^ (1 - 2 * α))
          + 1 / (2 * lam) * t ^ (2 * s.re - 3 + 2 * α)) := by
        refine setIntegral_mono_on hint1 ((hA.const_mul _).add (hB.const_mul _))
          measurableSet_Ioi (fun t ht => ?_)
        exact amgm_rpow_lam (zero_lt_one.trans ht) hlam
    _ = lam / 2 * (∫ x in Ioi (1:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
          + 1 / (2 * lam) * ∫ t in Ioi (1:ℝ), t ^ (2 * s.re - 3 + 2 * α) := by
        rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = lam / 2 * (∫ x in Ioi (1:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
          + 1 / (4 * lam * (1 - α - s.re)) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
        congr 1
        have h2 : 2 * s.re - 3 + 2 * α + 1 = -(2 * (1 - α - s.re)) := by ring
        rw [h2]
        field_simp
        ring

/-- Core of the strict endpoint: a zero `ρ` makes the norm infinite at `α = (1 + Re ρ)/2`. -/
lemma not_normFinite_of_zero_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α : ℝ} (hα : α = (1 + ρ.re) / 2) : ¬ NormFinite χ α := by
  intro hfin
  obtain ⟨hβ0, hβ1, hLρ⟩ := hρ
  have hα1 : α < 1 := by linarith
  have hc0 : 0 < 1 - α := by linarith
  set p : ℂ := (1 - ρ) / 2 with hp
  have hpre : p.re = 1 - α := by
    rw [hp, div_ofNat_re, sub_re, one_re]; linarith
  set s : ℝ → ℂ := fun t => p - ((t ^ 2 : ℝ) : ℂ) with hs
  have hsre : ∀ t, (s t).re = 1 - α - t ^ 2 := fun t => by
    simp only [hs, sub_re, ofReal_re, hpre]
  have hL1 : ∀ t, 1 - 2 * s t = ρ + 2 * ((t ^ 2 : ℝ) : ℂ) := fun t => by
    simp only [hs, hp]; ring
  -- limits along `t → 0+`
  have hs_cont : Continuous s := by
    simp only [hs]; fun_prop
  have hs_tend : Tendsto s (𝓝[>] 0) (𝓝 p) := by
    have h0 : s 0 = p := by simp [hs]
    rw [← h0]
    exact (hs_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw_cont : Continuous (fun t : ℝ => ρ + 2 * ((t ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hw_tend : Tendsto (fun t : ℝ => ρ + 2 * ((t ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    have h := (hw_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using h
  have hsq_tend : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow 2).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using h
  -- eventual bounds
  have ev_sq : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ 2 < min (1 - α) 1 :=
    hsq_tend.eventually (eventually_lt_nhds (lt_min hc0 one_pos))
  have hp1 : -1 < p.re := by rw [hpre]; linarith
  have hI0t : Tendsto (fun t => ‖I0 χ (s t)‖) (𝓝[>] 0) (𝓝 ‖I0 χ p‖) :=
    ((differentiableAt_I0 χ hp1).continuousAt.tendsto.comp hs_tend).norm
  have ev_I0 : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖I0 χ (s t)‖ < ‖I0 χ p‖ + 1 :=
    hI0t.eventually (eventually_lt_nhds (lt_add_one _))
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  obtain ⟨D, hD⟩ := (hLd ρ).isBigO_sub.bound
  have ev_L : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖LFunction χ (ρ + 2 * ((t ^ 2 : ℝ) : ℂ))
      - LFunction χ ρ‖ ≤ D * ‖ρ + 2 * ((t ^ 2 : ℝ) : ℂ) - ρ‖ :=
    hw_tend.eventually hD
  -- constants
  set Q : ℝ := ∫ x in Ioi (1:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α) with hQ
  have hQ0 : 0 ≤ Q := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hx.le) _)
  set P : ℝ := ‖p‖ + 1 with hP
  set I : ℝ := ‖I0 χ p‖ + 1 with hI
  set E : ℝ := Q / 2 + 1 / 4 with hE
  set R : ℝ → ℝ := fun t => 2 * D * (P * I + ‖Cχ χ‖) * t ^ 2 + 2 * D * P * E * t with hR
  have hR_tend : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have hRc : Continuous R := by simp only [hR]; fun_prop
    have h := (hRc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [hR] using h
  have hpΓ : DifferentiableAt ℂ Gamma (p + 1) := by
    refine differentiableAt_Gamma (p + 1) fun m h => ?_
    have := congrArg re h
    simp only [add_re, one_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hΓt : Tendsto (fun t => ‖Gamma (s t + 1)‖) (𝓝[>] 0) (𝓝 ‖Gamma (p + 1)‖) :=
    (hpΓ.continuousAt.tendsto.comp (hs_tend.add_const 1)).norm
  have ev_main : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖Gamma (s t + 1)‖ ≤ R t := by
    filter_upwards [self_mem_nhdsWithin, ev_sq, ev_I0, ev_L] with t ht hsq hI0 hLt
    have ht0 : (0:ℝ) < t := ht
    have hsq1 : t ^ 2 < 1 - α := lt_of_lt_of_le hsq (min_le_left _ _)
    have hsq2 : t ^ 2 < 1 := lt_of_lt_of_le hsq (min_le_right _ _)
    have hre1 : -1 < (s t).re := by rw [hsre]; linarith
    have hre2 : (s t).re < 1 - α := by rw [hsre]; nlinarith
    have hid := K_mul_LFunction_eq_on_strip χ hχ hα1 hfin hre1 hre2
    rw [hL1] at hid
    -- `|I₁(s_t)| ≤ E/t`
    have hI1 := norm_I1_le_of_normFinite χ hfin hre2 (lam := 1 / t) (by positivity)
    rw [hsre, show 1 - α - (1 - α - t ^ 2) = t ^ 2 by ring] at hI1
    have hI1' : ‖I1 χ (s t)‖ ≤ E / t := by
      refine hI1.trans (le_of_eq ?_)
      rw [hE, ← hQ]
      field_simp
    -- `|s_t| ≤ P`
    have hst : ‖s t‖ ≤ P := by
      have h := norm_sub_le p ((t ^ 2 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
      simp only [hs, hP]
      linarith
    -- `|K(s_t)| ≤ P (I + E/t) + |C_χ|`
    have hK : ‖Kc χ (s t)‖ ≤ P * (I + E / t) + ‖Cχ χ‖ := by
      have h1 : ‖Kc χ (s t)‖ ≤ ‖s t‖ * (‖I0 χ (s t)‖ + ‖I1 χ (s t)‖) + ‖Cχ χ‖ := by
        unfold Kc
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      refine h1.trans (add_le_add_left ?_ _)
      exact mul_le_mul hst (add_le_add hI0.le hI1') (by positivity) (by positivity)
    -- `|L(ρ + 2t², χ)| ≤ 2 D t²`
    have hLb : ‖LFunction χ (ρ + 2 * ((t ^ 2 : ℝ) : ℂ))‖ ≤ D * (2 * t ^ 2) := by
      rw [hLρ, sub_zero, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hLt
      simpa using hLt
    rw [← hid, norm_mul]
    calc ‖Kc χ (s t)‖ * ‖LFunction χ (ρ + 2 * ((t ^ 2 : ℝ) : ℂ))‖
        ≤ (P * (I + E / t) + ‖Cχ χ‖) * (D * (2 * t ^ 2)) :=
          mul_le_mul hK hLb (norm_nonneg _) ((norm_nonneg _).trans hK)
      _ = R t := by
          simp only [hR]
          field_simp
          ring
  have hle := le_of_tendsto_of_tendsto hΓt hR_tend ev_main
  have hΓ0 : Gamma (p + 1) = 0 := norm_le_zero_iff.mp hle
  exact Gamma_ne_zero_of_re_pos (by rw [add_re, one_re, hpre]; linarith) hΓ0

/-- **Strict endpoint.** A nontrivial zero `ρ` makes the norm infinite already at
`α = (1 + Re ρ)/2`, hence for every `α ≤ (1 + Re ρ)/2`. -/
theorem not_normFinite_of_zero_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α : ℝ} (hα : α ≤ (1 + ρ.re) / 2) : ¬ NormFinite χ α := by
  rcases lt_or_eq_of_le hα with h | h
  · exact not_normFinite_of_zero χ hχ hρ h
  · exact not_normFinite_of_zero_eq χ hχ hρ h

/-- **Strict reflected endpoint.** For primitive `χ`, a nontrivial zero `ρ` makes the norm
infinite for every `α ≤ (2 - Re ρ)/2`. -/
theorem not_normFinite_of_zero_reflect_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zeros χ) {α : ℝ} (hα : α ≤ (2 - ρ.re) / 2) :
    ¬ NormFinite χ α := by
  refine not_normFinite_of_zero_le χ hχ (conj_one_sub_mem_zeros χ hprim hχ hρ) ?_
  rw [conj_re, sub_re, one_re]
  linarith

/-- A finite norm at `α` forces `α < 1` and `Re ρ < 2α − 1` (strictly) for every nontrivial
zero `ρ`. -/
theorem re_lt_of_normFinite (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hfin : NormFinite χ α) : α < 1 ∧ ∀ ρ ∈ zeros χ, ρ.re < 2 * α - 1 := by
  refine ⟨(re_le_of_normFinite χ hχ hfin).1, fun ρ hρ => ?_⟩
  by_contra h
  exact not_normFinite_of_zero_le χ hχ hρ (by linarith [not_lt.mp h]) hfin

/-- **The tower diverges.** If `ρ` is a nontrivial zero and `0 < α ≤ (1 + Re ρ)/2`, the partial
sums `Σ_{m<n} |c_m(α)|²` of Majorana's tower are not bounded. -/
theorem tower_not_bounded_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ (1 + ρ.re) / 2) :
    ¬ ∃ C : ℝ, ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ C := by
  rintro ⟨C, hC⟩
  have hα1 : α < 1 := by linarith [hρ.2.1]
  have hF := memLp_fVecFun_of_bounded χ hα0 hC
  have hw : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
    have h := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    exact IntegrableOn.congr_fun h (fun x hx => norm_fVecFun_sq χ α hx) measurableSet_Ioi
  exact not_normFinite_of_zero_le χ hχ hρ hα (integrableOn_M_of_fM χ hα1 hw)

/-- **The tower tends to `+∞`.** If `ρ` is a nontrivial zero and `0 < α ≤ (1 + Re ρ)/2`, then
`Σ_{m<n} |c_m(α)|² → ∞` as `n → ∞`. -/
theorem tower_tendsto_atTop_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ (1 + ρ.re) / 2) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2) atTop atTop := by
  have hmono : Monotone (fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2) :=
    monotone_nat_of_le_succ fun n => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
  refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
  by_contra h
  simp only [not_exists, not_le] at h
  exact tower_not_bounded_of_zero χ hχ hρ hα0 hα ⟨b, fun n => (h n).le⟩

/-- **Two-sided criterion, strict form** (no primitivity needed). Two implications, not an iff: `Θ_χ = 2α - 1` is left
open when `Θ_χ` is not attained. -/
theorem normFinite_iff_strict (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ} :
    (Theta χ < 2 * α - 1 ∧ α < 1 → NormFinite χ α) ∧
    (NormFinite χ α → α < 1 ∧ ∀ ρ ∈ zeros χ, ρ.re < 2 * α - 1) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, re_lt_of_normFinite χ hχ⟩
  have h12 := half_le_Theta χ
  exact integrableOn_M_of_zeroFree χ hχ (by linarith) (by linarith) (zeroFreeRe_Theta χ hχ)
    (by linarith) h2

/-- If `Θ_χ` is attained by a nontrivial zero, the norm is infinite at the endpoint
`α = (1 + Θ_χ)/2`. -/
theorem not_normFinite_Theta_of_attained (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) (hΘ : ρ.re = Theta χ) : ¬ NormFinite χ ((1 + Theta χ) / 2) :=
  not_normFinite_of_zero_le χ hχ hρ (by rw [hΘ])

end RiemannLab
