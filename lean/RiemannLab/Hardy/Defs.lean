import Mathlib

/-!
# Hardy's theorem: shared definitions

Hardy (1914): `ζ` has infinitely many zeros on the critical line `Re s = 1/2`.

Route (Hardy's original argument, Titchmarsh §10.5, in Landau's one-sided form):

* `hardyPhi m z = (1/2π) ∫ Λ(1/2+it) t^m e^{zt} dt`, holomorphic in the strip `|Re z| < π/4`
  because `Λ(1/2+it)` decays like `e^{-π|t|/4}`.
* On the strip, `hardyPhi 0 = hardyG`, where `hardyG z = e^{iz/2} θ(e^{2iz}) - 2 cos(z/2)` and
  `θ(x) = Σ_{n∈ℤ} e^{-π n² x}` (Riemann's theta formula plus Mellin inversion).
* As `z = φ ↑ π/4`, `e^{2iφ} → i`, where `θ` vanishes to infinite order (`θ(i+δ) ≈ 2δ^{-1/2}e^{-π/(4δ)}`),
  so every derivative of `hardyG` stays bounded by `2`.
* If `Λ(1/2+it)` had constant sign for `t > T`, the moments `hardyPhi (2k) φ` would grow like
  `(T+1)^{2k}`: contradiction.
-/

open Complex

noncomputable section

namespace RiemannLab

/-- `θ(x) = Σ_{n∈ℤ} e^{-π n² x}` (for `Re x > 0`), via Mathlib's `jacobiTheta τ = Σ e^{π i n² τ}`. -/
def hardyTheta (x : ℂ) : ℂ := jacobiTheta (I * x)

/-- `G(z) = e^{iz/2} θ(e^{2iz}) - 2 cos(z/2)`, holomorphic on the strip `|Re z| < π/4`. -/
def hardyG (z : ℂ) : ℂ := cexp (I * z / 2) * hardyTheta (cexp (2 * I * z)) - 2 * Complex.cos (z / 2)

/-- The theta part of `hardyG`: `e^{iz/2} θ(e^{2iz})`. -/
def hardyGTheta (z : ℂ) : ℂ := cexp (I * z / 2) * hardyTheta (cexp (2 * I * z))

/-- The moments `Φ_m(z) = (1/2π) ∫ Λ(1/2+it) t^m e^{zt} dt`. -/
def hardyPhi (m : ℕ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)

/-- The open strip `|Re z| < π/4`. -/
def hardyStrip : Set ℂ := {z : ℂ | |z.re| < Real.pi / 4}

/-- Decay of `Λ` on the critical line: `|Λ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`. -/
def HardyDecay : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, ‖completedRiemannZeta (1 / 2 + t * I)‖ ≤
    C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)

end RiemannLab

end
