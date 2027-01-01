import RiemannLab.Hardy.Decay
import RiemannLab.Hardy.ImagAxis
import RiemannLab.Hardy.Strip
import RiemannLab.Hardy.ThetaCusp
import RiemannLab.Hardy.Main

/-!
# Hardy's theorem (1914): `ζ` has infinitely many zeros on the critical line

Unconditional. Hardy's original argument (Titchmarsh §10.5), in one-sided (Landau) form:

* `hardyDecay`: `|Λ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`;
* `hardyPhi_zero_imag`: Riemann's theta formula and Mellin inversion give
  `(1/2π) ∫ Λ(1/2+it) e^{iut} dt = e^{-u/2} θ(e^{-2u}) − 2 cosh(u/2)`;
* `hardyPhi_eq_hardyG`: by analytic continuation,
  `(1/2π) ∫ Λ(1/2+it) e^{zt} dt = e^{iz/2} θ(e^{2iz}) − 2 cos(z/2)` on `|Re z| < π/4`;
* `tendsto_iteratedDeriv_hardyGTheta_cusp`: `θ` vanishes to infinite order at the cusp
  `e^{2iφ} → i` (theta transformation + Cauchy estimates);
* `hardy_of_inputs`: if `Λ(1/2+it)` kept one sign for `t > T`, the moments
  `(1/2π) ∫ Λ t^{2k} e^{φt} dt` would exceed `c (T+1)^{2k} − K T^{2k}`, yet they stay bounded
  by `3` as `φ ↑ π/4`: contradiction.
-/

open Complex

namespace RiemannLab

/-- **Hardy's theorem.** For every `T`, `ζ(1/2 + it) = 0` for some `t > T`. -/
theorem hardy_theorem : ∀ T : ℝ, ∃ t : ℝ, T < t ∧ riemannZeta (1 / 2 + t * I) = 0 :=
  hardy_of_inputs hardyDecay
    (hardyPhi_eq_hardyG hardyDecay differentiableOn_hardyG (hardyPhi_zero_imag hardyDecay))
    (fun m _ hz => iteratedDeriv_hardyPhi hardyDecay m hz)
    differentiableOn_hardyGTheta tendsto_iteratedDeriv_hardyGTheta_cusp

/-- **Hardy's theorem**, set form: the zeros of `ζ` on the critical line have infinitely many
distinct heights. -/
theorem hardy_theorem_infinite :
    {t : ℝ | riemannZeta (1 / 2 + t * I) = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨T, hT⟩
  obtain ⟨t, ht, hz⟩ := hardy_theorem T
  exact absurd (hT hz) (not_le.mpr ht)

/-- **Hardy's theorem** for Hardy's `Z` function: `Z` has arbitrarily large zeros. -/
theorem hardy_theorem_hardyZ : ∀ T : ℝ, ∃ t : ℝ, T < t ∧ hardyZ t = 0 := by
  intro T
  obtain ⟨t, ht, hz⟩ := hardy_theorem T
  exact ⟨t, ht, (hardyZ_eq_zero_iff t).mpr hz⟩

end RiemannLab
