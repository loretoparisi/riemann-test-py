import RiemannLab.MertensAP4.Defs

open Finset Real

namespace RiemannLab.MertensAP4

/-- Leibniz remainder: `|∑_{m ≤ n} χ₋₄(m)/m - π/4| ≤ 1/n` for `n ≥ 1`. -/
theorem abs_S_sub_pi_div_four_le {n : ℕ} (hn : 1 ≤ n) :
    |S n - π / 4| ≤ 1 / (n : ℝ) := by
  sorry

end RiemannLab.MertensAP4
