import RiemannLab.MertensAP4.Defs

open Finset Real

namespace RiemannLab.MertensAP4

/-- `-log 3 / 3 ≤ ∑_{m ≤ n} χ₋₄(m) log m / m ≤ 0` (alternating series, decreasing terms from `m = 3`). -/
theorem A_mem (n : ℕ) : -(Real.log 3 / 3) ≤ A n ∧ A n ≤ 0 := by
  sorry

end RiemannLab.MertensAP4
