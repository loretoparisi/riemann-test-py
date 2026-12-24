import RiemannLab.MixG
import RiemannLab.MixExact

/-!
# The abstract tower system

`TowerSys` packages exactly what the tower machinery uses about `f`: continuity on `(0, ∞)`, the
exact formula of the tower coefficients through a discrete twin `G`, two bounds on `G` and a
Lipschitz bound, all with one constant `S`. `SysPointwise.lean`, `SysLower.lean` and
`SysRate.lean` prove the tower results for any `TowerSys`. Instances: every discrete
`LaplaceMix` (`LaplaceMix.toTowerSys`) and every continuous mixture (`MeasMix.toTowerSys`).
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

/-- The tower coefficients `c_m(α) = ∫_0^∞ ℓ_m^α f x^{1-2α}` of a function `f`. -/
def towerCoeffOf (f : ℝ → ℂ) (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (levelFun α m x : ℂ) * f x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

/-- An abstract tower system. -/
structure TowerSys where
  f : ℝ → ℂ
  G : ℕ → ℂ
  S : ℝ
  S_nonneg : 0 ≤ S
  continuousOn_f : ContinuousOn f (Ioi 0)
  coeff_eq_alt : ∀ {α : ℝ}, 1 / 2 < α → ∀ m : ℕ,
    towerCoeffOf f α m
      = ((levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) / 2 : ℝ) : ℂ) *
          (∑ k ∈ Icc 1 m, ((dd (2 * α - 1) m k : ℝ) : ℂ) * (-1) ^ k * G k
            + (-1) ^ m * G (m + 1))
  norm_G_succ_sub_le : ∀ k : ℕ, 1 ≤ k → ‖G (k + 1) - G k‖ ≤ (2 * S) * (k : ℝ) ^ (-1 / 2 : ℝ)
  norm_G_sub_f_le : ∀ k : ℕ, 1 ≤ k → ‖G k - f (2 * k)‖ ≤ (4 * S) * (k : ℝ) ^ (-1 / 2 : ℝ)
  norm_f_sub_le : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
    ‖f x - f y‖ ≤ S * (y - x) * x ^ (-1 / 2 : ℝ)

namespace TowerSys

/-- The tower coefficients of a tower system. -/
def coeff (F : TowerSys) (α : ℝ) (m : ℕ) : ℂ := towerCoeffOf F.f α m

end TowerSys

/-- Every discrete Laplace mixture is a tower system, with `S` its half-moment. -/
def LaplaceMix.toTowerSys (F : LaplaceMix) : TowerSys where
  f := F.f
  G := F.G
  S := F.S
  S_nonneg := F.S_nonneg
  continuousOn_f := F.continuousOn_f.mono Ioi_subset_Ici_self
  coeff_eq_alt := fun hα m => F.coeff_eq_alt hα m
  norm_G_succ_sub_le := F.norm_G_succ_sub_le
  norm_G_sub_f_le := F.norm_G_sub_f_le
  norm_f_sub_le := F.norm_f_sub_le

theorem LaplaceMix.toTowerSys_coeff (F : LaplaceMix) : F.toTowerSys.coeff = F.coeff := rfl

end RiemannLab
