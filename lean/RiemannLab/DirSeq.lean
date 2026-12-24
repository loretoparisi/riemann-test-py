import RiemannLab.GRHFromNorm
import RiemannLab.TowerSys

/-!
# Dirichlet series with an entire inverse: the abstract setting of the converse

The converse chain `CombinedNorm` → `MtBounds` → `GRHFromNorm` → `Converse` uses only three facts
about the coefficients `μχ(n)` and `L(·, χ)`: absolute convergence of `Σ a(n) n^{-w}` on
`Re w > 1`, an entire function `D` with `(Σ a(n) n^{-w}) D(w) = 1` there, and nothing else.
`DirSeq` packages them. For a `DirSeq` `A`:

* `A.Mt x = Σ_n a(n)/n · (e^{-x/n²} - 1)` (absolutely convergent), `A.Cd = 1/D(1)`,
  `A.M = A.Mt + A.Cd` (the analogue of `M_χ`), `A.f = A.Mt - A.Cd (e^{-x} - 1)` (the analogue of
  `fM χ`, a Laplace mixture), and `A.NormFinite α`.
* `DirSeqMellin.lean`: `𝓜 A.Mt (s) = Γ(s)/D(1 - 2s)` on `-1 < Re s < 0`, and the bounds.
* `DirSeqConverse.lean`: a finite norm at `α < 1` excludes zeros of `D` with `Re w > 2α - 1`.
* `DirSeqTower.lean`: the tower of `A.f` and the converse from a tower tail rate.
* `PlantedSeries.lean`: the planted series `D(w) = L(w, χ)(1 - 2^{β₀ - w})`.

**Proved here (no `sorry`).** `D_ne_zero_of_one_lt`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

/-- A Dirichlet series `Σ a(n) n^{-w}`, absolutely convergent on `Re w > 1`, with an entire
inverse `D` there. -/
structure DirSeq where
  a : ℕ → ℂ
  D : ℂ → ℂ
  summable : ∀ σ : ℝ, 1 < σ → LSeriesSummable a σ
  differentiable : Differentiable ℂ D
  mul_eq_one : ∀ w : ℂ, 1 < w.re → LSeries a w * D w = 1

namespace DirSeq

variable (A : DirSeq)

/-- `a(n)/n`. -/
def coef (n : ℕ) : ℂ := A.a n / n

/-- `M̃_A(x) = Σ_n a(n)/n · (e^{-x/n²} - 1)`. -/
def Mt (x : ℝ) : ℂ := ∑' n : ℕ, A.coef n * g (b n * x)

/-- `C_A = 1/D(1)`. -/
def Cd : ℂ := 1 / A.D 1

/-- `M_A = M̃_A + C_A`. -/
def M (x : ℝ) : ℂ := A.Mt x + A.Cd

/-- `f_A = M̃_A - C_A (e^{-x} - 1)`, the function whose tower is taken. -/
def f (x : ℝ) : ℂ := A.Mt x - A.Cd * g x

/-- The weighted norm `∫₀^∞ |M_A(x)|² x^{1-2α} dx` is finite. -/
def NormFinite (α : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ => ‖A.M x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0)

/-- `Z_A(θ) = Σ_n |a(n)| n^{-1-2θ}`. -/
def Z (θ : ℝ) : ℝ := ∑' n : ℕ, ‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * θ)

/-- The tower coefficients of `f_A`. -/
def towerCoeff (α : ℝ) (m : ℕ) : ℂ := towerCoeffOf A.f α m

lemma D_ne_zero_of_one_lt {w : ℂ} (hw : 1 < w.re) : A.D w ≠ 0 := by
  intro h
  have := A.mul_eq_one w hw
  rw [h, mul_zero] at this
  exact zero_ne_one this

end DirSeq

end RiemannLab
