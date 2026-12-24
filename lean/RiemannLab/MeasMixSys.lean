import RiemannLab.MeasMixExact
import RiemannLab.MeasMixG

/-!
# Continuous Laplace mixtures are tower systems

`MeasMix.toTowerSys` packages `MeasMix.coeff_eq_alt` (`MeasMixExact.lean`) and the bounds of
`MeasMixG.lean` as a `TowerSys` with `S = H`, so `SysPointwise.lean`, `SysLower.lean` and
`SysRate.lean` apply to every continuous mixture.
-/

open MeasureTheory Set

noncomputable section

namespace RiemannLab

/-- Every continuous Laplace mixture is a tower system, with `S` its half-moment. -/
def MeasMix.toTowerSys (F : MeasMix) : TowerSys where
  f := F.f
  G := F.G
  S := F.H
  S_nonneg := F.H_nonneg
  continuousOn_f := F.continuousOn_f
  coeff_eq_alt := fun hα m => F.coeff_eq_alt hα m
  norm_G_succ_sub_le := F.norm_G_succ_sub_le
  norm_G_sub_f_le := F.norm_G_sub_f_le
  norm_f_sub_le := F.norm_f_sub_le

theorem MeasMix.toTowerSys_f (F : MeasMix) : F.toTowerSys.f = F.f := rfl

end RiemannLab
