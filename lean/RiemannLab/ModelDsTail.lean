import RiemannLab.MeasMixSys
import RiemannLab.SysRate
import RiemannLab.ModelDs

/-!
# T1c: the exact tail rate of the model term `x^{-s}(1 - e^{-x})`

The contribution of one zero `ρ` of real part `β` to `f_χ` is modelled by
`D_s(x) = x^{-s}(1 - e^{-x})`, `s = (1 - ρ)/2`, `Re s = (1 - β)/2`. `ModelDs.lean` writes `D_s`
as a continuous Laplace mixture (`dsMix`, `dsMix_f`) for `0 < Re s < 1/2`; `MeasMix.toTowerSys`
and `TowerSys.coeff_tail_two_sided` (`SysRate.lean`) give its tail rate.

**Proved here (no `sorry`).**

* `modelCoeff_eq`: the tower coefficients `modelCoeff α s m` of `D_s` are those of the tower
  system `(dsMix s).toTowerSys`.
* `modelCoeff_tail`: for `α ∈ (3/4, 1]`, `0 < Re s`, `1 - α < Re s ≤ 3/8` and
  `Re s < 3/4 - α/2`, the tower of `D_s` is square-summable and
  `c n^{2-2α-2Re s} ≤ Σ_{m≥n} |c_m(α)|² ≤ C n^{2-2α-2Re s}` for all `n ≥ 1`.
* `modelCoeff_tail_of_zero`: with `s = (1 - ρ)/2`, `1/2 < Re ρ < 1` and `(1 + Re ρ)/2 < α ≤ 1`, the
  tail is `≍ n^{1 + Re ρ - 2α}`, the exponent of S3.4 wave 3.

Unconditional. `K = 1` in the plan's `x^{-s}(1 - e^{-x})^K` suffices for `Re s < 1/2`.
-/

open MeasureTheory Set

noncomputable section

namespace RiemannLab

/-- The model term `D_s(x) = x^{-s}(1 - e^{-x})`. -/
def modelDs (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s) * (1 - Real.exp (-x))

/-- The tower coefficients of `D_s`. -/
def modelCoeff (α : ℝ) (s : ℂ) (m : ℕ) : ℂ := towerCoeffOf (modelDs s) α m

theorem modelCoeff_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) (α : ℝ) (m : ℕ) :
    modelCoeff α s m = (dsMix s hs hs1).toTowerSys.coeff α m := by
  unfold modelCoeff TowerSys.coeff towerCoeffOf
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [MeasMix.toTowerSys_f, dsMix_f hs hs1 hx, modelDs]

private lemma modelDs_sys_f {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) {x : ℝ} (hx : 0 < x) :
    (dsMix s hs hs1).toTowerSys.f x = modelDs s x := by
  rw [MeasMix.toTowerSys_f, dsMix_f hs hs1 hx]; rfl

private lemma modelDs_integrableOn_sq (T : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioi 0) := T.continuousOn_f.norm.pow 2
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma modelDs_rpow_identity {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    X ^ (1 - 2 * σ) = X * (X ^ (-σ)) ^ 2 := by
  rw [show 1 - 2 * σ = 1 + (-σ) + (-σ) by ring, Real.rpow_add hX, Real.rpow_add hX,
    Real.rpow_one]
  ring

private lemma modelDs_mean_square_upper {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    ∃ B, ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * s.re) := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X), ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2 ≤ (X ^ (-s.re)) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [modelDs_sys_f hs hs1 (by linarith)]
    have h1 := (ds_norm_bounds hs hx1).2
    have h2 : x ^ (-s.re) ≤ X ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∫ x in Ioc X (2 * X), ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2
      ≤ ∫ _ in Ioc X (2 * X), (X ^ (-s.re)) ^ 2 :=
        setIntegral_mono_on (modelDs_integrableOn_sq _ hX0) (integrableOn_const (by simp))
          measurableSet_Ioc hpt
    _ = 1 * X ^ (1 - 2 * s.re) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDs_rpow_identity hX0, smul_eq_mul]
        ring

private lemma modelDs_mean_square_lower {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1 / 2) :
    ∃ c > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X ≥ X₀,
      c * X ^ (1 - 2 * s.re) ≤ ∫ x in Ioc X (2 * X), ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2 := by
  set c := 1 - Real.exp (-1)
  have hc : 0 < c := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [c]; linarith
  set d := (2 : ℝ) ^ (-s.re)
  have hd : 0 < d := Real.rpow_pos_of_pos two_pos _
  refine ⟨c ^ 2 * d ^ 2, by positivity, 1, le_rfl, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X),
      (c * (d * X ^ (-s.re))) ^ 2 ≤ ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [modelDs_sys_f hs hs1 (by linarith)]
    have h1 := (ds_norm_bounds hs hx1).1
    have h2 : (2 * X) ^ (-s.re) ≤ x ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hX0.le] at h2
    have h3 : c * (d * X ^ (-s.re)) ≤ c * x ^ (-s.re) := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 : 0 ≤ c * (d * X ^ (-s.re)) := by positivity
    exact pow_le_pow_left₀ h4 (h3.trans h1) 2
  calc c ^ 2 * d ^ 2 * X ^ (1 - 2 * s.re)
      = ∫ _ in Ioc X (2 * X), (c * (d * X ^ (-s.re))) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDs_rpow_identity hX0, smul_eq_mul]
        ring
    _ ≤ ∫ x in Ioc X (2 * X), ‖(dsMix s hs hs1).toTowerSys.f x‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const (by simp)) (modelDs_integrableOn_sq _ hX0)
          measurableSet_Ioc hpt

/-- **T1c: two-sided tail rate of the model term** `x^{-s}(1 - e^{-x})`. -/
theorem modelCoeff_tail {s : ℂ} (hs : 0 < s.re) {α : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hsα : 1 - α < s.re) (hs38 : s.re ≤ 3 / 8) (hs' : s.re < 3 / 4 - α / 2) :
    Summable (fun m => ‖modelCoeff α s m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) ≤ ∑' m, ‖modelCoeff α s (m + n)‖ ^ 2 ∧
          ∑' m, ‖modelCoeff α s (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) := by
  have hs1 : s.re < 1 / 2 := by linarith
  have hcoeff : ∀ m, modelCoeff α s m = (dsMix s hs hs1).toTowerSys.coeff α m :=
    modelCoeff_eq hs hs1 α
  simp only [hcoeff]
  exact (dsMix s hs hs1).toTowerSys.coeff_tail_two_sided hα hsα hs38 hs'
    (modelDs_mean_square_upper hs hs1) (modelDs_mean_square_lower hs hs1)

/-- **The model of one zero.** With `s = (1 - ρ)/2`, `1/2 < Re ρ < 1` and
`(1 + Re ρ)/2 < α ≤ 1`: `Σ_{m≥n} |c_m(α)|² ≍ n^{1 + Re ρ - 2α}`. -/
theorem modelCoeff_tail_of_zero {ρ : ℂ} (hβ : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {α : ℝ}
    (hα : (1 + ρ.re) / 2 < α) (hα1 : α ≤ 1) :
    Summable (fun m => ‖modelCoeff α ((1 - ρ) / 2) m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 + ρ.re - 2 * α) ≤ ∑' m, ‖modelCoeff α ((1 - ρ) / 2) (m + n)‖ ^ 2 ∧
          ∑' m, ‖modelCoeff α ((1 - ρ) / 2) (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (1 + ρ.re - 2 * α) := by
  have hre : ((1 - ρ) / 2).re = (1 - ρ.re) / 2 := by simp
  have he : 2 - 2 * α - 2 * ((1 - ρ) / 2).re = 1 + ρ.re - 2 * α := by rw [hre]; ring
  have h := modelCoeff_tail (s := (1 - ρ) / 2) (α := α) (by rw [hre]; linarith)
    ⟨by linarith, hα1⟩ (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [he] at h
  exact h

end RiemannLab
