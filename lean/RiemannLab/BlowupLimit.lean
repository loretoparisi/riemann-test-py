import RiemannLab.ContourShift

/-!
# The blow-up at the critical exponent

`blowup_limit`: for a primitive `χ ≠ 1` with GRH, simple zeros and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ, χ)| < ∞`,
`(α - 3/4) ‖M_χ‖²_α → B_χ = (1/8) Σ_ρ |Γ((1-ρ)/2) / L'(ρ, χ)|²` as `α ↓ 3/4`.

This is `blowup_limit_of_expansion` (`Blowup.lean`) with its named hypothesis `ZeroExpansion χ`
discharged by `zeroExpansion_of_GRH` (`ContourShift.lean`). The hypotheses are the ones of the
classical statement: GRH, simple zeros, absolute convergence of the zero sum. GRH itself is not proved.
-/

open Complex Filter Topology

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **The blow-up at the critical exponent.** Under GRH, simple zeros and absolute convergence of
the zero expansion, `(α - 3/4) · ‖F_χ‖²_{D⁺_α} → B_χ = (1/8) Σ_ρ |Γ((1-ρ)/2) / L'(ρ, χ)|²`
as `α ↓ 3/4`. -/
theorem blowup_limit (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    Tendsto (fun α : ℝ => (α - 3 / 4) * normSq χ α) (𝓝[>] (3 / 4))
      (𝓝 ((1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)) :=
  blowup_limit_of_expansion χ hGRH (zeroExpansion_of_GRH χ hprim hχ hGRH hsimple habs) habs

end RiemannLab
