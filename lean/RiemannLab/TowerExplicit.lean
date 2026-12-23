import RiemannLab.TowerTail
import RiemannLab.Counterterm
import Mathlib.NumberTheory.ZetaValues

/-!
# The GRH tail rate of Majorana's tower with an explicit constant

`tower_tail_grh` (`TowerTail.lean`) gives, under GRH, `Σ_{m≥n} |c_m(α)|² ≤ C n^{2α'-2α}` for
`3/4 < α' < α ≤ 1` with an existential `C`. Here the constant is made explicit up to the counterterm
`𝓒(α') = ∫_0^∞ |f_χ|² x^{1-2α'} dx` (`normF_eq_counterterm`).

**Proved here (no `sorry`).**

* `tsum_b_eq`: `Σ' n, b n = π²/6` (`b 0 = 0`, `hasSum_zeta_two`).
* `towerConst_eq`: the closed form
  `towerConst χ α I = 2 (3 + 7π²/2 + 3‖C_χ‖)² ((6 + (π²/6 + ‖C_χ‖)²/(2α-1)) (I + 1) + 81/(2α - 5/4))`
  for `α > 5/8`, with `C_χ = 1/L(1, χ)`.
* `tower_tail_grh_explicit`: under GRH, for `χ ≠ 1`, `3/4 < α' < α ≤ 1` and `n ≥ 1`,
  `Σ_{m≥n} |c_m(α)|² ≤ towerConst χ α 𝓒(α') · n^{2α'-2α}`.

The witnesses come from `norm_Gt_succ_sub_le_explicit` (`2ζ(2)`), `norm_Gt_sub_fM_le_explicit`
(`3ζ(2) + ‖C_χ‖`), `norm_fM_sub_le_explicit` (`ζ(2) + ‖C_χ‖`), `sum_fM_sq_le_integral_of` and
`towerCoeff_pointwise_of`. The constant is loose: on the S3.4 data it exceeds the empirical
constant by a factor of `10^{5.7}` to `10^{7.9}`.
-/

open Set Finset

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `Σ' n, b n = π²/6`. -/
theorem tsum_b_eq : ∑' n, b n = Real.pi ^ 2 / 6 := by
  have h : b = fun n : ℕ => 1 / (n : ℝ) ^ 2 := by
    funext n; simp [b]
  rw [h]; exact hasSum_zeta_two.tsum_eq

/-- Closed form of `towerConst`. -/
theorem towerConst_eq (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 5 / 8 < α) (I : ℝ) :
    towerConst χ α I = 2 * (3 + 7 * Real.pi ^ 2 / 2 + 3 * ‖Cχ χ‖) ^ 2 *
      ((6 + (Real.pi ^ 2 / 6 + ‖Cχ χ‖) ^ 2 / (2 * α - 1)) * (I + 1) + 81 / (2 * α - 5 / 4)) := by
  have hpi : 0 ≤ Real.pi ^ 2 / 6 := by positivity
  have hc : 0 ≤ ‖Cχ χ‖ := norm_nonneg _
  have ha : 0 < 2 * α - 1 := by linarith
  unfold towerConst
  rw [tsum_b_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (Real.pi ^ 2 / 6)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (Real.pi ^ 2 / 6) + ‖Cχ χ‖),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 6 + ‖Cχ χ‖),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 + (Real.pi ^ 2 / 6 + ‖Cχ χ‖) ^ 2 / (2 * α - 1))]
  ring

/-- **Tail rate of Majorana's tower under GRH, explicit constant.** For `χ ≠ 1`,
`3/4 < α' < α ≤ 1` and `n ≥ 1`: `Σ_{m≥n} |c_m(α)|² ≤ towerConst χ α 𝓒(α') · n^{2α'-2α}`. -/
theorem tower_tail_grh_explicit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α α' : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (hα' : α' ∈ Ioo (3 / 4 : ℝ) α) (n : ℕ) (hn : 1 ≤ n) :
    ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤
      towerConst χ α (counterterm χ α') * (n : ℝ) ^ (2 * α' - 2 * α) := by
  have hP := tower_tail_grh_partial_explicit χ hχ hGRH hα hα'
  rw [normF_eq_counterterm χ hχ hGRH ⟨hα'.1, lt_of_lt_of_le hα'.2 hα.2⟩] at hP
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun K => ?_
  have h := hP n hn (n + K)
  rw [sum_Ico_eq_sum_range, show n + K - n = K by omega] at h
  simpa only [add_comm n] using h

end RiemannLab
