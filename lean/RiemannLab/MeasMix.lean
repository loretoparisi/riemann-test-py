import RiemannLab.TowerSys

/-!
# Continuous Laplace mixtures

A **continuous Laplace mixture** is `f(x) = ∫_0^∞ w(u) (e^{-ux} - 1) du` with a measurable
density `w` and a finite half-moment `H = ∫_0^∞ ‖w(u)‖ √u du`. The nodes `u` are unbounded, so
`q(u) = (1-u)/(1+u)` is negative for `u > 1`. `MeasMixExact.lean` proves the exact coefficient
formula and `MeasMixG.lean` the bounds on `G`; together they make a `TowerSys`
(`MeasMix.toTowerSys`, with `S = H`).
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

/-- A continuous Laplace mixture on `(0, ∞)`. -/
structure MeasMix where
  w : ℝ → ℂ
  meas : AEStronglyMeasurable w (volume.restrict (Ioi 0))
  half_moment : IntegrableOn (fun u => ‖w u‖ * Real.sqrt u) (Ioi 0)

namespace MeasMix

variable (F : MeasMix)

/-- The half-moment `H = ∫_0^∞ ‖w(u)‖ √u du`. -/
def H : ℝ := ∫ u in Ioi (0 : ℝ), ‖F.w u‖ * Real.sqrt u

/-- `f(x) = ∫_0^∞ w(u) (e^{-ux} - 1) du`. -/
def f (x : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), F.w u * g (u * x)

/-- The discrete twin `G(k) = ∫_0^∞ w(u) (q(u)^k - 1) du`. -/
def G (k : ℕ) : ℂ := ∫ u in Ioi (0 : ℝ), F.w u * ((qOf u : ℂ) ^ k - 1)

lemma H_nonneg : 0 ≤ F.H :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => by positivity

end MeasMix

end RiemannLab
