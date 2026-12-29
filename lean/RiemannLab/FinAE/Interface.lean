import Mathlib
import RiemannLab.CountertermConverse

/-!
# `FinAE` unconditionally: the interface statements

This file fixes, as `Prop`s, the statements of the sub-lemmas of the unconditional proof of
`FinAE χ` (plan: `docs/track3/finae_proof_plan.md`). Each sub-lemma is proved in its own file in
`RiemannLab/FinAE/`, and the assembly lemmas take the others as hypotheses, so the pieces can be
built independently. Nothing here assumes GRH.

* `J1`  zero extraction on a closed disc for an entire function;
* `J2`  Jensen's inequality in product form (Blaschke factors and maximum modulus);
* `J3`  Borel–Carathéodory lower bound for a zero-free function;
* `LocalInvBound`  Lemma A: the local lower bound `|1/f| ≤ (2M)^A δ^{-m}`, `m ≤ B log(2M)`;
* `LBoundAt`  Lemma B: `LocalInvBound` applied to `L(·, χ)` on unit windows;
* `HBound`  the pointwise bound of `H` on the line by `1/L` (the `Γ` factor);
* `SumLemma`  the two summability facts;
* finally `FinAE χ` (defined in `CountertermConverse.lean`, proved in `Assembly.lean` and `FinAEUncond.lean`).
-/

open Complex Metric Set Filter MeasureTheory DirichletCharacter

noncomputable section

namespace RiemannLab.FinAEI

/-- **J1, zero extraction.** An entire `f` with `f c ≠ 0` factors as `f = P · g` with
`P = ∏_{ρ ∈ Z} (z − ρ)^{D ρ}` over the (finitely many) zeros in `closedBall c R`, and `g` entire
and zero-free on `closedBall c R`. -/
def J1 : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), Differentiable ℂ f → f c ≠ 0 → 0 < R →
    ∃ (Z : Finset ℂ) (D : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ, ρ ∈ Z ↔ (ρ ∈ closedBall c R ∧ f ρ = 0)) ∧ (∀ ρ ∈ Z, 1 ≤ D ρ) ∧
      Differentiable ℂ g ∧ (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ D ρ) * g z

/-- **J2, Jensen's inequality (product form).** If `f = ∏_{ρ ∈ Z} (z − ρ)^{D ρ} · g` with `g`
entire and every `ρ ∈ closedBall c r`, and `|f| ≤ M` on `closedBall c R` with `r < R`, then
`|f(c)| ≤ M (r/R)^{Σ D}`. -/
def J2 : Prop :=
  ∀ (f g : ℂ → ℂ) (c : ℂ) (r R M : ℝ) (Z : Finset ℂ) (D : ℂ → ℕ),
    0 < r → r < R → Differentiable ℂ g → (∀ ρ ∈ Z, ρ ∈ closedBall c r) →
    (∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ D ρ) * g z) → (∀ z ∈ closedBall c R, ‖f z‖ ≤ M) →
      ‖f c‖ ≤ M * (r / R) ^ (∑ ρ ∈ Z, D ρ)

/-- **J3, Borel–Carathéodory lower bound.** If `g` is entire, zero-free on `closedBall c R` and
`|g| ≤ K` there, then `|g(z)| ≥ |g(c)| (|g(c)|/K)^{2r/(R−r)}` on `closedBall c r`, `r < R`. -/
def J3 : Prop :=
  ∀ (g : ℂ → ℂ) (c : ℂ) (r R K : ℝ), 0 < r → r < R → Differentiable ℂ g →
    (∀ z ∈ closedBall c R, g z ≠ 0) → (∀ z ∈ closedBall c R, ‖g z‖ ≤ K) →
      ∀ z ∈ closedBall c r, ‖g c‖ * (‖g c‖ / K) ^ (2 * r / (R - r)) ≤ ‖g z‖

/-- **Lemma A, the local lower bound.** Absolute constants `A, B`: for entire `f` with
`|f(c)| ≥ 1/2`, `M ≥ 1` and `|f| ≤ M` on `closedBall c (19/5)`, the zeros `Z` of `f` in
`closedBall c (37/10)` number at most `m ≤ B log(2M)` (with multiplicity), and
`|1/f(z)| ≤ (2M)^A δ^{-m}` on `closedBall c (18/5)` wherever `|z − ρ| ≥ δ` for all `ρ ∈ Z`. -/
def LocalInvBound : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (f : ℂ → ℂ) (c : ℂ) (M : ℝ), Differentiable ℂ f → 1 / 2 ≤ ‖f c‖ → 1 ≤ M →
      (∀ z ∈ closedBall c (19 / 5), ‖f z‖ ≤ M) →
      ∃ (Z : Finset ℂ) (m : ℕ),
        (∀ ρ, ρ ∈ Z ↔ (ρ ∈ closedBall c (37 / 10) ∧ f ρ = 0)) ∧ Z.card ≤ m ∧
        (m : ℝ) ≤ B * Real.log (2 * M) ∧
        ∀ z ∈ closedBall c (18 / 5), ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) →
          ‖f z‖⁻¹ ≤ (2 * M) ^ A * (δ ^ m)⁻¹

variable {N : ℕ} [NeZero N]

/-- **Lemma B, `L(·, χ)` on unit windows.** For each height `t₀` a finite set `Z` (the zeros of
`L` near the window) with `#Z ≤ m ≤ B log(|t₀|+2)`, and `|1/L(w)| ≤ (|t₀|+2)^A δ^{-m}` on the
window `1/2 ≤ Re w ≤ 1`, `|Im w − t₀| ≤ 1/4`, wherever `|w − ρ| ≥ δ` for all `ρ ∈ Z`. -/
def LBoundAt (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ t₀ : ℝ, ∃ (Z : Finset ℂ) (m : ℕ), Z.card ≤ m ∧ (m : ℝ) ≤ B * Real.log (|t₀| + 2) ∧
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 1 → |w.im - t₀| ≤ 1 / 4 →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∀ ρ ∈ Z, δ ≤ ‖w - ρ‖) →
          ‖LFunction χ w‖⁻¹ ≤ (|t₀| + 2) ^ A * (δ ^ m)⁻¹

/-- **The `Γ` factor.** On the line `s = (1−α) + iy`, `α ∈ (3/4, 1)`, with `w = 1 − 2s`:
`|H(s)| ≤ 2 (1−α)^{-1} e^{−π|y|/2} (|1/L(w)| + |1/L(1)|)`. -/
def HBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ α y : ℝ, 3 / 4 < α → α < 1 →
    ‖H χ ((1 - α : ℝ) + y * I)‖ ≤
      2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * |y|) / 2) *
        (‖LFunction χ ((2 * α - 1 : ℝ) - 2 * y * I)‖⁻¹ + ‖LFunction χ 1‖⁻¹)

/-- **Summability.** (i) the bound for the integral over the window `n`; (ii) the measure of the
exceptional sets. -/
def SumLemma : Prop :=
  ∀ A B c : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ c →
    Summable (fun n : ℤ => Real.exp (-(Real.pi * |(n : ℝ)|) / 4) *
      ((|(n : ℝ)| + 3) ^ A * (|(n : ℝ)| + 2) ^ (3 * B * Real.log (|(n : ℝ)| + 3)) + c) ^ 2) ∧
    Summable (fun n : ℤ => B * Real.log (|(n : ℝ)| + 3) * ((|(n : ℝ)| + 2) ^ 3)⁻¹)

end RiemannLab.FinAEI
