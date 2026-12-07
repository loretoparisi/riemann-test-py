import RiemannLab.BlowupLimit
import RiemannLab.MajoranaComplete

/-!
# The Majorana tower blows up at the critical exponent

The tower cutoff `Σ_{m<n} |c_m(α)|²` (`c_m = towerCoeff χ α m`, the coefficients of
`f_χ = M_χ − e^{-x}/L(1, χ)` in Majorana's Laguerre level basis) is regularised by the counterterm:
under GRH it increases to `C(α)` as `n → ∞` (`tower_hasSum_counterterm`), and GRH is equivalent to
the bound `Σ_{m<n} |c_m(α)|² ≤ C(α)` for all `n` and all `α ∈ (3/4, 1)` (`grh_iff_tower`).

This file makes the regularised tower quantitative at the critical exponent `α ↓ 3/4`:

* `abs_counterterm_sub_normSq_le`: for `α ∈ (3/4, 1)` and `t > 0`, under GRH,
  `|C(α) − ‖M_χ‖²_α| ≤ t ‖M_χ‖²_α + (1 + 1/t) |C_χ|² Γ(2 − 2α)`.
  The counterterm and the norm of `M_χ` differ only by the constant mode `C_χ e^{-x}`.
* `counterterm_blowup`: `(α − 3/4) C(α) → B_χ`.
* `tower_blowup`: `(α − 3/4) Σ_m |c_m(α)|² → B_χ`, with
  `B_χ = (1/8) Σ_ρ |Γ((1-ρ)/2) / L'(ρ, χ)|²`.
* `tower_partial_blowup`: the same for `sup_n Σ_{m<n} |c_m(α)|²`, the supremum over all cutoffs.

The hypotheses are those of `blowup_limit`: χ primitive, `χ ≠ 1`, GRH, simple zeros and
`Σ_ρ |Γ((1-ρ)/2)/L'(ρ, χ)| < ∞`. GRH itself is not proved.
-/

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The weighted norm of `e^{-x}`, bounded by `Γ(2 − 2α)`. -/
lemma integrableOn_exp_weight {α : ℝ} (hα : α < 1) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) (Ioi 0) :=
  Real.GammaIntegral_convergent (by linarith)

/-- **The counterterm and the norm of `M_χ` differ by the constant mode only.** Under GRH, for
`α ∈ (3/4, 1)` and `t > 0`,
`|C(α) − ‖M_χ‖²_α| ≤ t ‖M_χ‖²_α + (1 + 1/t) |C_χ|² Γ(2 − 2α)`. -/
theorem abs_counterterm_sub_normSq_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    |counterterm χ α - normSq χ α|
      ≤ t * normSq χ α + (1 + 1 / t) * (‖Cχ χ‖ ^ 2 * Real.Gamma (2 - 2 * α)) := by
  have hF := integrableOn_fM_of_GRH χ hχ hGRH hα
  have hM := integrableOn_M_of_fM χ hα.2 hF
  have hE := integrableOn_exp_weight hα.2
  set c : ℝ → ℝ := fun x => t * (‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))
      + (1 + 1 / t) * ‖Cχ χ‖ ^ 2 * (Real.exp (-x) * x ^ ((2 - 2 * α) - 1)) with hc
  have hci : IntegrableOn c (Ioi 0) := (hM.const_mul t).add (hE.const_mul _)
  have hcint : ∫ x in Ioi (0:ℝ), c x
      = t * normSq χ α + (1 + 1 / t) * (‖Cχ χ‖ ^ 2 * Real.Gamma (2 - 2 * α)) := by
    rw [hc, integral_add (hM.const_mul t) (hE.const_mul _), integral_const_mul,
      integral_const_mul, ← Real.Gamma_eq_integral (by linarith [hα.2]), normSq]
    ring
  -- the pointwise estimate
  have hpt : ∀ x ∈ Ioi (0:ℝ),
      |‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) - ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)| ≤ c x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have hw0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
    have hfM : fM χ x = M χ x + (-(Cχ χ * (Real.exp (-x) : ℂ))) := by
      rw [fM_eq_M_sub]; ring
    have h1 := sq_norm_add_sub_le (M χ x) (-(Cχ χ * (Real.exp (-x) : ℂ))) ht
    rw [← hfM, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have he : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by
      have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-x)]
    have hpow' : x ^ ((2 - 2 * α) - 1) = x ^ (1 - 2 * α) := by congr 1; ring
    rw [← sub_mul, abs_mul, abs_of_nonneg hw0, hc]
    simp only
    rw [hpow']
    calc |‖fM χ x‖ ^ 2 - ‖M χ x‖ ^ 2| * x ^ (1 - 2 * α)
        ≤ (t * ‖M χ x‖ ^ 2 + (1 + 1 / t) * (‖Cχ χ‖ * Real.exp (-x)) ^ 2) * x ^ (1 - 2 * α) :=
          mul_le_mul_of_nonneg_right h1 hw0
      _ ≤ (t * ‖M χ x‖ ^ 2 + (1 + 1 / t) * (‖Cχ χ‖ ^ 2 * Real.exp (-x))) * x ^ (1 - 2 * α) := by
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hct : counterterm χ α = ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
    (normF_eq_counterterm χ hχ hGRH hα).symm
  rw [hct, ← hcint, normSq, ← integral_sub hF hM]
  calc |∫ x in Ioi (0:ℝ), (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) - ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α))|
      ≤ ∫ x in Ioi (0:ℝ), |‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) - ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi (0:ℝ), c x :=
        setIntegral_mono_on (by exact (hF.sub hM).abs) hci measurableSet_Ioi hpt

/-- `Γ(2 − 2α)` stays bounded as `α → 3/4`: it is continuous there. -/
lemma tendsto_Gamma_two_sub :
    Tendsto (fun α : ℝ => Real.Gamma (2 - 2 * α)) (𝓝[>] (3 / 4)) (𝓝 (Real.Gamma (1 / 2))) := by
  have hc : ContinuousAt Real.Gamma (1 / 2) := by
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    intro h; linarith
  have hl : Tendsto (fun α : ℝ => 2 - 2 * α) (𝓝 (3 / 4)) (𝓝 (1 / 2)) := by
    have h : Continuous (fun α : ℝ => 2 - 2 * α) := by fun_prop
    have h2 := h.tendsto (3 / 4 : ℝ)
    rwa [show (2:ℝ) - 2 * (3 / 4) = 1 / 2 by norm_num] at h2
  exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto.comp hl)

/-- **The counterterm blows up at the critical exponent at the same rate as `‖M_χ‖²_α`.** -/
theorem counterterm_blowup (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) * counterterm χ α) (𝓝[>] (3 / 4))
      (𝓝 ((1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)) := by
  set B := (1 / 8) * ∑' ρ : zeros χ,
    ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2
  have hN := blowup_limit χ hprim hχ hGRH hsimple habs
  set K : ℝ → ℝ := fun α => ‖Cχ χ‖ ^ 2 * Real.Gamma (2 - 2 * α) with hK
  -- `ε = α − 3/4 → 0⁺` and `√ε → 0`
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      tendsto_id.sub_const _
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hs : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    rw [Real.sqrt_zero] at this
    exact this
  have hKt : Tendsto K (𝓝[>] (3 / 4)) (𝓝 (‖Cχ χ‖ ^ 2 * Real.Gamma (1 / 2))) :=
    tendsto_Gamma_two_sub.const_mul _
  -- the error bound tends to zero
  have hr : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4) * ((α - 3 / 4) * normSq χ α)
      + ((α - 3 / 4) + Real.sqrt (α - 3 / 4)) * K α) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hs.mul hN).add ((hε.add hs).mul hKt)
    simpa using this
  have hev : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α ∈ Ioo (3 / 4 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  have hdiff : Tendsto (fun α : ℝ => (α - 3 / 4) * counterterm χ α - (α - 3 / 4) * normSq χ α)
      (𝓝[>] (3 / 4)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [hev] with α hα
    have hε0 : 0 < α - 3 / 4 := by linarith [hα.1]
    have hs0 : 0 < Real.sqrt (α - 3 / 4) := Real.sqrt_pos.mpr hε0
    have hb := abs_counterterm_sub_normSq_le χ hχ hGRH hα hs0
    have hss : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) = α - 3 / 4 :=
      Real.mul_self_sqrt hε0.le
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hε0]
    calc (α - 3 / 4) * |counterterm χ α - normSq χ α|
        ≤ (α - 3 / 4) * (Real.sqrt (α - 3 / 4) * normSq χ α
            + (1 + 1 / Real.sqrt (α - 3 / 4)) * K α) :=
          mul_le_mul_of_nonneg_left hb hε0.le
      _ = Real.sqrt (α - 3 / 4) * ((α - 3 / 4) * normSq χ α)
            + ((α - 3 / 4) + Real.sqrt (α - 3 / 4)) * K α := by
          have hinv : (α - 3 / 4) * (1 / Real.sqrt (α - 3 / 4)) = Real.sqrt (α - 3 / 4) := by
            have h : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) * (1 / Real.sqrt (α - 3 / 4))
                = Real.sqrt (α - 3 / 4) := by field_simp
            rwa [hss] at h
          linear_combination K α * hinv
  have := hN.add hdiff
  simp only [add_zero, add_sub_cancel] at this
  exact this

/-- **The Majorana tower blows up at the critical exponent.** Under GRH, simple zeros and absolute
convergence of the zero expansion, the full tower `Σ_m |c_m(α)|²` (the cutoff removed) satisfies
`(α − 3/4) Σ_m |c_m(α)|² → B_χ = (1/8) Σ_ρ |Γ((1-ρ)/2) / L'(ρ, χ)|²` as `α ↓ 3/4`. -/
theorem tower_blowup (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) * ∑' m, ‖towerCoeff χ α m‖ ^ 2) (𝓝[>] (3 / 4))
      (𝓝 ((1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)) := by
  refine (counterterm_blowup χ hprim hχ hGRH hsimple habs).congr' ?_
  filter_upwards [(Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1))] with α hα
  rw [(tower_hasSum_counterterm χ hχ hGRH hα).tsum_eq]

/-- Under GRH the supremum over all cutoffs of the tower sums is the counterterm. -/
lemma iSup_tower_sum_eq_counterterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    ⨆ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 = counterterm χ α := by
  have hmono : Monotone fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 :=
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun _ _ _ => by positivity)
  have hbdd : BddAbove (Set.range fun n => ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2) :=
    ⟨counterterm χ α, by
      rintro _ ⟨n, rfl⟩; exact tower_sum_le_counterterm χ hχ hGRH hα n⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono hbdd)
    (tower_hasSum_counterterm χ hχ hGRH hα).tendsto_sum_nat

/-- **The regularised tower cutoff at the critical exponent.** The supremum over all cutoffs `n`
of the tower sums satisfies `(α − 3/4) sup_n Σ_{m<n} |c_m(α)|² → B_χ` as `α ↓ 3/4`. -/
theorem tower_partial_blowup (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) * ⨆ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2)
      (𝓝[>] (3 / 4))
      (𝓝 ((1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)) := by
  refine (counterterm_blowup χ hprim hχ hGRH hsimple habs).congr' ?_
  filter_upwards [(Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1))] with α hα
  rw [iSup_tower_sum_eq_counterterm χ hχ hGRH hα]

end RiemannLab
