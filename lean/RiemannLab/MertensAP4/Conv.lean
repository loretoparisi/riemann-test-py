import RiemannLab.MertensAP4.Defs

open Finset Real ArithmeticFunction

namespace RiemannLab.MertensAP4

/-- Convolution identity (`log = Λ * 1`, `χ₋₄` completely multiplicative):
`∑_{m ≤ n} χ(m) log m / m = ∑_{d ≤ n} χ(d) Λ(d)/d · S(⌊n/d⌋)`. -/
theorem A_eq_sum (n : ℕ) :
    A n = ∑ d ∈ Ioc 0 n, chi d * Λ d / (d : ℝ) * S (n / d) := by
  sorry

end RiemannLab.MertensAP4
