import RiemannLab.BlowupMult
import RiemannLab.TowerBlowup

/-!
# The Majorana tower at the critical exponent, zeros of any multiplicity

The multiple-zero versions of `counterterm_blowup`, `tower_blowup` and `tower_partial_blowup`.
If the zeros of `L(s, χ)` have multiplicity at most `K` (`K ≥ 1`), the rate is
`(α − 3/4)^{2K−1}` and the constant is `blowupConst χ K`
(`= ((2K−2)!/2^{2K−1}) Σ_{mult ρ = K} |zeroCoef χ ρ (K−1)|²`), as in `blowup_limit_mult`.
GRH itself is not proved.
-/

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **The counterterm blows up like `‖M_χ‖²_α`, zeros of multiplicity `≤ K`.** -/
theorem counterterm_blowup_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α) (𝓝[>] (3 / 4))
      (𝓝 (blowupConst χ K)) := by
  set e := 2 * K - 1 with he
  have he1 : 1 ≤ e := by omega
  have hN := blowup_limit_mult χ hprim hχ hGRH hK1 hK habsM
  rw [← he] at hN
  set Kf : ℝ → ℝ := fun α => ‖Cχ χ‖ ^ 2 * Real.Gamma (2 - 2 * α) with hKf
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      tendsto_id.sub_const _
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hs : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    rw [Real.sqrt_zero] at this
    exact this
  have hεe : Tendsto (fun α : ℝ => (α - 3 / 4) ^ e) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := hε.pow e
    rwa [zero_pow (by omega)] at this
  have hεe1 : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (e - 1)) (𝓝[>] (3 / 4))
      (𝓝 ((0:ℝ) ^ (e - 1))) := hε.pow (e - 1)
  have hKt : Tendsto Kf (𝓝[>] (3 / 4)) (𝓝 (‖Cχ χ‖ ^ 2 * Real.Gamma (1 / 2))) :=
    tendsto_Gamma_two_sub.const_mul _
  have hr : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4) * ((α - 3 / 4) ^ e * normSq χ α)
      + ((α - 3 / 4) ^ e + (α - 3 / 4) ^ (e - 1) * Real.sqrt (α - 3 / 4)) * Kf α)
      (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hs.mul hN).add ((hεe.add (hεe1.mul hs)).mul hKt)
    simpa using this
  have hev : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α ∈ Ioo (3 / 4 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  have hdiff : Tendsto (fun α : ℝ => (α - 3 / 4) ^ e * counterterm χ α
      - (α - 3 / 4) ^ e * normSq χ α) (𝓝[>] (3 / 4)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [hev] with α hα
    have hε0 : 0 < α - 3 / 4 := by linarith [hα.1]
    have hεe0 : 0 < (α - 3 / 4) ^ e := pow_pos hε0 e
    have hs0 : 0 < Real.sqrt (α - 3 / 4) := Real.sqrt_pos.mpr hε0
    have hb := abs_counterterm_sub_normSq_le χ hχ hGRH hα hs0
    have hss : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) = α - 3 / 4 :=
      Real.mul_self_sqrt hε0.le
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hεe0]
    calc (α - 3 / 4) ^ e * |counterterm χ α - normSq χ α|
        ≤ (α - 3 / 4) ^ e * (Real.sqrt (α - 3 / 4) * normSq χ α
            + (1 + 1 / Real.sqrt (α - 3 / 4)) * Kf α) :=
          mul_le_mul_of_nonneg_left hb hεe0.le
      _ = Real.sqrt (α - 3 / 4) * ((α - 3 / 4) ^ e * normSq χ α)
            + ((α - 3 / 4) ^ e + (α - 3 / 4) ^ (e - 1) * Real.sqrt (α - 3 / 4)) * Kf α := by
          have hinv : (α - 3 / 4) * (1 / Real.sqrt (α - 3 / 4)) = Real.sqrt (α - 3 / 4) := by
            have h : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) * (1 / Real.sqrt (α - 3 / 4))
                = Real.sqrt (α - 3 / 4) := by field_simp
            rwa [hss] at h
          have hpe : (α - 3 / 4) ^ e = (α - 3 / 4) ^ (e - 1) * (α - 3 / 4) := by
            rw [← pow_succ]; congr 1; omega
          rw [hpe]
          linear_combination (α - 3 / 4) ^ (e - 1) * Kf α * hinv
  have := hN.add hdiff
  simp only [add_zero, add_sub_cancel] at this
  exact this

/-- **The Majorana tower blows up at the critical exponent, zeros of multiplicity `≤ K`:**
`(α − 3/4)^{2K−1} Σ_m |c_m(α)|² → blowupConst χ K`. -/
theorem tower_blowup_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * ∑' m, ‖towerCoeff χ α m‖ ^ 2)
      (𝓝[>] (3 / 4)) (𝓝 (blowupConst χ K)) := by
  refine (counterterm_blowup_mult χ hprim hχ hGRH hK1 hK habsM).congr' ?_
  filter_upwards [(Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1))] with α hα
  rw [(tower_hasSum_counterterm χ hχ hGRH hα).tsum_eq]

/-- **The regularised tower cutoff at the critical exponent, zeros of multiplicity `≤ K`:**
`(α − 3/4)^{2K−1} sup_n Σ_{m<n} |c_m(α)|² → blowupConst χ K`. -/
theorem tower_partial_blowup_mult (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) *
        ⨆ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2)
      (𝓝[>] (3 / 4)) (𝓝 (blowupConst χ K)) := by
  refine (counterterm_blowup_mult χ hprim hχ hGRH hK1 hK habsM).congr' ?_
  filter_upwards [(Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1))] with α hα
  rw [iSup_tower_sum_eq_counterterm χ hχ hGRH hα]

end RiemannLab
