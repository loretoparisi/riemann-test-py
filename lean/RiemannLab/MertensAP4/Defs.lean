import Mathlib

/-!
# Definitions for Mertens' first theorem in the progressions mod 4

CLASSICAL. Unconditional. Not RH, GRH or `PickHypF`.

* `chi n` : the real character `χ₋₄(n) ∈ {0, 1, -1}` (Mathlib's `ZMod.χ₄`, cast to `ℝ`);
* `S n = ∑_{m ≤ n} χ(m)/m` (Leibniz partial sums);
* `A n = ∑_{m ≤ n} χ(m) log m / m`;
* `B n = ∑_{d ≤ n} χ(d) Λ(d)/d`.
-/

open Finset Real ArithmeticFunction

noncomputable section

namespace RiemannLab.MertensAP4

/-- The real character `χ₋₄`. -/
def chi (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

/-- `S n = ∑_{m ≤ n} χ₋₄(m)/m`. -/
def S (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, chi m / (m : ℝ)

/-- `A n = ∑_{m ≤ n} χ₋₄(m) log m / m`. -/
def A (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, chi m * Real.log m / (m : ℝ)

/-- `B n = ∑_{d ≤ n} χ₋₄(d) Λ(d)/d`. -/
def B (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ)

end RiemannLab.MertensAP4
