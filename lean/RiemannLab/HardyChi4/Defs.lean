import Mathlib
import RiemannLab.Hardy.Defs
import RiemannLab.EM.Chi4

/-!
# Hardy's theorem for `L(s, χ₋₄)`: shared definitions

Goal (classical, Hardy 1914 / Landau's one-sided argument, transplanted to the odd character
`χ₋₄` of conductor 4): `L(1/2 + it, χ₋₄) = 0` for arbitrarily large `t`.

* `chi4Xi s = 2^s Λ(s, χ₋₄)`, where `Λ(s, χ₋₄) = Γ_ℝ(s+1) L(s, χ₋₄)` is Mathlib's
  `completedLFunction`. It satisfies `Ξ(1-s) = Ξ(s)` (root number `1`) and is real and even on the
  critical line.
* `chi4Psi w = Σ_{n∈ℤ} (n + 1/4) e^{-4π (n+1/4)² w}`
  `= (1/8) Σ_{m∈ℤ} χ₋₄(m) m e^{-π m² w / 4}` for `Re w > 0`; note `chi4Psi x = oddKernel (1/4) (4x)`
  for real `x > 0`.
* Mellin inversion: `(1/2π) ∫ Ξ(1/2+it) e^{iut} dt = 4 e^{-3u/2} ψ(e^{-2u})`, so on the strip
  `|Re z| < π/4`, `hardyChi4Phi 0 = hardyChi4G` with `hardyChi4G z = 4 e^{3iz/2} ψ(e^{2iz})`.
* Cusp: `ψ(w + i) = e^{-iπ/4} ψ(w)` termwise (`(4n+1)² ≡ 1 mod 8`), and `ψ(w) ≈ w^{-3/2} ψ(1/w)`,
  so `ψ` vanishes to infinite order at `w = i` (approached from `Re w > 0`). Unlike `ζ` there is no
  pole term: every derivative of `hardyChi4G` tends to `0` as `z = φ ↑ π/4`.

Numerically checked (mpmath, 25 digits): `Ξ(1/2 ± 3i) = 0.23247652405…`, and the inversion
identity at `u = 0.3` (both sides `0.37489070475032563765…`).
-/

open Complex Real

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- `Ξ(s) = 2^s Λ(s, χ₋₄)`, where `Λ(s, χ₋₄) = Γ_ℝ(s+1) L(s, χ₋₄)` (Mathlib's
`DirichletCharacter.completedLFunction`). -/
def chi4Xi (s : ℂ) : ℂ := (2 : ℂ) ^ s * DirichletCharacter.completedLFunction chi4 s

/-- `ψ(w) = Σ_{n∈ℤ} (n + 1/4) e^{-4π (n+1/4)² w}` (for `Re w > 0`). -/
def chi4Psi (w : ℂ) : ℂ :=
  ∑' n : ℤ, ((n : ℂ) + 1 / 4) * cexp (-4 * π * ((n : ℂ) + 1 / 4) ^ 2 * w)

/-- `G(z) = 4 e^{3iz/2} ψ(e^{2iz})`, holomorphic on the strip `|Re z| < π/4`. -/
def hardyChi4G (z : ℂ) : ℂ := 4 * cexp (3 * I * z / 2) * chi4Psi (cexp (2 * I * z))

/-- The moments `Φ_m(z) = (1/2π) ∫ Ξ(1/2+it) t^m e^{zt} dt`. -/
def hardyChi4Phi (m : ℕ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)

/-- Decay of `Ξ` on the critical line: `|Ξ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`. -/
def HardyChi4Decay : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, ‖chi4Xi (1 / 2 + t * I)‖ ≤
    C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)

end RiemannLab

end
