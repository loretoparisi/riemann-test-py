import RiemannLab.CombinedNorm
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The combined equation: definitions

This file holds the definitions shared by the whole library (`M`, `GRH`, `zeros`, `normSq`). It used
to hold the statements Lean did not check, each ending in `sorry`; none is left.

* `grh_iff_finite_norm`, the GRH-equivalent half of the combined equation (Hardy–Littlewood 1918 for
  `ζ`, Garg–Maji 2022 for `χ`), is proved in `GRHIff.lean`. Only the equivalence is proved, GRH
  itself stays open.
* `blowup_limit`, the conditional corollary `(α - 3/4) ‖F_χ‖² → B_χ` under GRH, simple zeros and
  absolute convergence of the zero expansion, is proved in `BlowupLimit.lean`.

`Audit.lean` prints `#print axioms` for every theorem; `python -m riemann_lab lean` fails if any of
them depends on `sorryAx`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped LSeries.notation ArithmeticFunction.Moebius

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The Ramanujan–Hardy–Littlewood function `M_χ(x) = Σ μ(n) χ(n)/n · e^{-x/n²}`.

The series converges only conditionally: `Σ |μ(n) χ(n)| / n` diverges. A Lean `tsum` of a series
that is not absolutely summable is `0` by definition, so writing `M` as a `tsum` would silently
make it the zero function. We therefore write it through the absolutely convergent `M̃_χ`:
`M_χ(x) = M̃_χ(x) + Σ μ(n) χ(n)/n`, with the value `Σ μ(n) χ(n)/n = 1/L(1, χ)` for `χ ≠ 1`.
That value is proved in `MuSum.lean` (`tendsto_sum_mu_div`), and `tendsto_M_partial` there proves
that the partial sums of the series converge to this `M χ x` for `x > 0`. -/
def M (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  Mt χ x + 1 / DirichletCharacter.LFunction χ 1

/-- GRH for `χ`: every zero of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`. -/
def GRH (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2

/-- The nontrivial zeros of `L(s, χ)`. -/
def zeros (χ : DirichletCharacter ℂ N) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction χ ρ = 0}

/-- The weighted norm on the GRH-sensitive range: `∫₀^∞ |M_χ(x)|² x^{1-2α} dx`. -/
def normSq (χ : DirichletCharacter ℂ N) (α : ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), ‖M χ x‖ ^ 2 * x ^ (1 - 2 * α)

end RiemannLab
