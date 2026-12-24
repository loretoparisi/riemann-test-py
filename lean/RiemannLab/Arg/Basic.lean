import Mathlib

/-!
# Rectangles, boundary integrals and zero counts (Step 4, Track 2, PR 4)

Shared definitions for the argument principle on rectangles (`Arg/Principle.lean`), the
direction-label winding lemma (`Arg/Winding.lean`, `Arg/RectPath.lean`), the reflection
symmetry (`Arg/Symmetry.lean`) and the counting wrappers (`Arg/Count.lean`).

Conventions (same as `RiemannLab/RectResidue.lean`): `z` is the lower left and `w` the upper
right corner; `rectBdryInt g z w` is literally the four-edge expression of
`RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto`, which for
`z.re ≤ w.re`, `z.im ≤ w.im` is the **counterclockwise** integral `∮_{∂R} g`.
(Numerically, mpmath quadrature: `rectBdryInt (ζ'/ζ) (-1/4 + i) (5/4 + 20 i) / (2πi) = 1.0`.)

**Status.** Definitions only, no `sorry`.
-/

namespace RiemannLab.Arg

open Complex Set
open scoped Interval

/-- The closed rectangle with corners `z`, `w`. -/
def closedRect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]

/-- The open rectangle `(z.re, w.re) × (z.im, w.im)` (the shape of the `hS` hypothesis of the
residue theorem in `RectResidue`; empty unless `z.re < w.re` and `z.im < w.im`). -/
def openRect (z w : ℂ) : Set ℂ := Ioo z.re w.re ×ℂ Ioo z.im w.im

/-- The boundary of the rectangle, written exactly as in `RectResidue`. -/
def rectBoundary (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ [[z.im, w.im]] \
    Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)

/-- The boundary integral of `g` over the rectangle with corners `z`, `w`, in the form used by
`RectResidue` and `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`. -/
noncomputable def rectBdryInt (g : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, g (z.re + y * I))

/-- Number of zeros of `f` in the open rectangle, counted with multiplicity
(`analyticOrderNatAt`). A `finsum`, so it is `0` if the zero set is infinite; in all uses the
zero set is finite (`Arg.finite_zeros_closedRect`). -/
noncomputable def rectZeroCount (f : ℂ → ℂ) (z w : ℂ) : ℕ :=
  ∑ᶠ p ∈ {s | s ∈ openRect z w ∧ f s = 0}, analyticOrderNatAt f p

theorem rectBdryInt_def (g : ℂ → ℂ) (z w : ℂ) :
    rectBdryInt g z w =
      (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, g (z.re + y * I)) := rfl

end RiemannLab.Arg
