import RiemannLab.MeasMixSys
import RiemannLab.SysRateHalf
import RiemannLab.ModelDsK
import RiemannLab.ModelDsTail

/-!
# T1c part 3: the tail rate of `x^{-s}(1 - e^{-x})^K` for `K ≥ 1` and `0 < Re s < 1/2`

`ModelDsK.lean` writes `D_{s,K}(x) = x^{-s}(1 - e^{-x})^K` as a continuous Laplace mixture
(`dsMixK`). `MeasMix.toTowerSys` and `TowerSys.coeff_tail_two_sided_half` (`SysRateHalf.lean`)
give the two-sided tail rate on the whole range `1 - α < Re s < 1/2`, `1/2 < α ≤ 1`.
For `K = 1` this is `modelDs` / `modelCoeff` (`ModelDsTail.lean`), whose earlier results
(`modelCoeff_tail`, range `Re s ≤ 3/8`) stay available.

**Proved here (no `sorry`).** `modelDsK_one`, `modelCoeffK_one`, `modelCoeffK_eq`,
`modelCoeffK_tail`, `modelCoeffK_tail_of_zero`, `modelCoeff_tail_half`.
-/

open MeasureTheory Set

noncomputable section

namespace RiemannLab

/-- The model term `D_{s,K}(x) = x^{-s}(1 - e^{-x})^K`. -/
def modelDsK (s : ℂ) (K : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K

/-- The tower coefficients of `D_{s,K}`. -/
def modelCoeffK (α : ℝ) (s : ℂ) (K : ℕ) (m : ℕ) : ℂ := towerCoeffOf (modelDsK s K) α m

lemma modelDsK_one (s : ℂ) : modelDsK s 1 = modelDs s := by
  funext x
  simp only [modelDsK, modelDs, pow_one]

lemma modelCoeffK_one (α : ℝ) (s : ℂ) (m : ℕ) : modelCoeffK α s 1 m = modelCoeff α s m := by
  unfold modelCoeffK modelCoeff
  rw [modelDsK_one]

theorem modelCoeffK_eq {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2)
    (α : ℝ) (m : ℕ) :
    modelCoeffK α s K m = (dsMixK s K hK hs hs1).toTowerSys.coeff α m := by
  unfold modelCoeffK TowerSys.coeff towerCoeffOf
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [MeasMix.toTowerSys_f, dsMixK_f K hK hs hs1 hx, modelDsK]

private lemma modelDsK_sys_f {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    (dsMixK s K hK hs hs1).toTowerSys.f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K := by
  rw [MeasMix.toTowerSys_f, dsMixK_f K hK hs hs1 hx]

private lemma modelDsK_integrableOn_sq (T : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioi 0) := T.continuousOn_f.norm.pow 2
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma modelDsK_rpow_identity {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    X ^ (1 - 2 * σ) = X * (X ^ (-σ)) ^ 2 := by
  rw [show 1 - 2 * σ = 1 + (-σ) + (-σ) by ring, Real.rpow_add hX, Real.rpow_add hX,
    Real.rpow_one]
  ring

private lemma modelDsK_mean_square_upper {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 1 / 2) :
    ∃ B, ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤
        B * X ^ (1 - 2 * s.re) := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X),
      ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤ (X ^ (-s.re)) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [modelDsK_sys_f K hK hs hs1 (by linarith)]
    have h1 := (dsK_norm_bounds s K hx1).2
    have h2 : x ^ (-s.re) ≤ X ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∫ x in Ioc X (2 * X), ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2
      ≤ ∫ _ in Ioc X (2 * X), (X ^ (-s.re)) ^ 2 :=
        setIntegral_mono_on (modelDsK_integrableOn_sq _ hX0) (integrableOn_const (by simp))
          measurableSet_Ioc hpt
    _ = 1 * X ^ (1 - 2 * s.re) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDsK_rpow_identity hX0, smul_eq_mul]
        ring

private lemma modelDsK_mean_square_lower {s : ℂ} (K : ℕ) (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 1 / 2) :
    ∃ c > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X ≥ X₀,
      c * X ^ (1 - 2 * s.re) ≤
        ∫ x in Ioc X (2 * X), ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2 := by
  have hc0 : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  set c := (1 - Real.exp (-1)) ^ K
  have hc : 0 < c := pow_pos hc0 K
  set d := (2 : ℝ) ^ (-s.re)
  have hd : 0 < d := Real.rpow_pos_of_pos two_pos _
  refine ⟨c ^ 2 * d ^ 2, by positivity, 1, le_rfl, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X),
      (c * (d * X ^ (-s.re))) ^ 2 ≤ ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [modelDsK_sys_f K hK hs hs1 (by linarith)]
    have h1 := (dsK_norm_bounds s K hx1).1
    have h2 : (2 * X) ^ (-s.re) ≤ x ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hX0.le] at h2
    have h3 : c * (d * X ^ (-s.re)) ≤ c * x ^ (-s.re) := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 : 0 ≤ c * (d * X ^ (-s.re)) := by positivity
    exact pow_le_pow_left₀ h4 (h3.trans h1) 2
  calc c ^ 2 * d ^ 2 * X ^ (1 - 2 * s.re)
      = ∫ _ in Ioc X (2 * X), (c * (d * X ^ (-s.re))) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDsK_rpow_identity hX0, smul_eq_mul]
        ring
    _ ≤ ∫ x in Ioc X (2 * X), ‖(dsMixK s K hK hs hs1).toTowerSys.f x‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const (by simp)) (modelDsK_integrableOn_sq _ hX0)
          measurableSet_Ioc hpt

/-- **T1c: two-sided tail rate of `x^{-s}(1 - e^{-x})^K`**, `K ≥ 1`, `1 - α < Re s < 1/2`. -/
theorem modelCoeffK_tail {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs1 : s.re < 1 / 2) {α : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (hsα : 1 - α < s.re) :
    Summable (fun m => ‖modelCoeffK α s K m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) ≤ ∑' m, ‖modelCoeffK α s K (m + n)‖ ^ 2 ∧
          ∑' m, ‖modelCoeffK α s K (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) := by
  have hs : 0 < s.re := by linarith [hα.2]
  have hcoeff : ∀ m, modelCoeffK α s K m = (dsMixK s K hK hs hs1).toTowerSys.coeff α m :=
    modelCoeffK_eq K hK hs hs1 α
  simp only [hcoeff]
  exact (dsMixK s K hK hs hs1).toTowerSys.coeff_tail_two_sided_half hα hsα hs1
    (modelDsK_mean_square_upper K hK hs hs1) (modelDsK_mean_square_lower K hK hs hs1)

/-- **The `K = 1` model on the full range** `1 - α < Re s < 1/2`. -/
theorem modelCoeff_tail_half {s : ℂ} (hs1 : s.re < 1 / 2) {α : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (hsα : 1 - α < s.re) :
    Summable (fun m => ‖modelCoeff α s m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) ≤ ∑' m, ‖modelCoeff α s (m + n)‖ ^ 2 ∧
          ∑' m, ‖modelCoeff α s (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) := by
  have h := modelCoeffK_tail (K := 1) le_rfl hs1 hα hsα
  simp only [modelCoeffK_one] at h
  exact h

/-- **The model of one zero, any `K ≥ 1`.** With `s = (1 - ρ)/2`, `0 < Re ρ` and
`(1 + Re ρ)/2 < α ≤ 1`: `Σ_{m≥n} |c_m(α)|² ≍ n^{1 + Re ρ - 2α}`. -/
theorem modelCoeffK_tail_of_zero {ρ : ℂ} {K : ℕ} (hK : 1 ≤ K) (hβ : 0 < ρ.re)
    {α : ℝ} (hα : (1 + ρ.re) / 2 < α) (hα1 : α ≤ 1) :
    Summable (fun m => ‖modelCoeffK α ((1 - ρ) / 2) K m‖ ^ 2) ∧
      ∃ c C, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 + ρ.re - 2 * α) ≤ ∑' m, ‖modelCoeffK α ((1 - ρ) / 2) K (m + n)‖ ^ 2 ∧
          ∑' m, ‖modelCoeffK α ((1 - ρ) / 2) K (m + n)‖ ^ 2 ≤
            C * (n : ℝ) ^ (1 + ρ.re - 2 * α) := by
  have hre : ((1 - ρ) / 2).re = (1 - ρ.re) / 2 := by simp
  have he : 2 - 2 * α - 2 * ((1 - ρ) / 2).re = 1 + ρ.re - 2 * α := by rw [hre]; ring
  have h := modelCoeffK_tail (s := (1 - ρ) / 2) (α := α) hK (by rw [hre]; linarith)
    ⟨by linarith, hα1⟩ (by rw [hre]; linarith)
  rw [he] at h
  exact h

end RiemannLab
