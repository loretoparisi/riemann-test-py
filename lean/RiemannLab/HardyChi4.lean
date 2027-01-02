import RiemannLab.HardyChi4.Real
import RiemannLab.HardyChi4.Decay
import RiemannLab.HardyChi4.ImagAxis
import RiemannLab.HardyChi4.Strip
import RiemannLab.HardyChi4.Cusp
import RiemannLab.HardyChi4.Main

/-!
# Hardy's theorem for `L(s, χ₋₄)`: infinitely many zeros on the critical line

**Honesty label: CLASSICAL, unconditional.** Hardy's 1914 argument (in Landau's one-sided form)
transplanted to the odd primitive character `χ₋₄` mod 4. It says nothing about zeros off the
critical line: it is not GRH for `χ₋₄`, and it is not progress on `PickHypF`.

Inputs:
* `hardyChi4Decay`: `|Ξ(1/2+it)| ≤ C (1+|t|)² e^{-π|t|/4}`, `Ξ(s) = 2^s Γ_ℝ(s+1) L(s, χ₋₄)`;
* `conj_chi4Xi_half`, `chi4Xi_half_neg`: `Ξ` is real and even on the critical line
  (functional equation with root number `1`, and Schwarz reflection);
* `hardyChi4Phi_zero_imag`: Mellin inversion for the odd theta kernel
  `ψ(w) = Σ (n+1/4) e^{-4π(n+1/4)² w}`: `(1/2π) ∫ Ξ(1/2+it) e^{iut} dt = 4 e^{-3u/2} ψ(e^{-2u})`;
* `hardyChi4Phi_eq_hardyChi4G`: analytic continuation to the strip `|Re z| < π/4`;
* `tendsto_iteratedDeriv_hardyChi4G_cusp`: `ψ(w+i) = e^{-iπ/4} ψ(w)` and the theta transformation
  make every derivative of `G(z) = 4 e^{3iz/2} ψ(e^{2iz})` tend to `0` as `z = φ ↑ π/4`;
* `hardyChi4_of_inputs`: the one-sided moment contradiction.
-/

open Complex

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- **Hardy's theorem for `L(s, χ₋₄)`.** For every `T`, `L(1/2 + it, χ₋₄) = 0` for some `t > T`. -/
theorem hardy_theorem_chi4 :
    ∀ T : ℝ, ∃ t : ℝ, T < t ∧ DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0 :=
  hardyChi4_of_inputs hardyChi4Decay
    (hardyChi4Phi_eq_hardyChi4G hardyChi4Decay differentiableOn_hardyChi4G
      (hardyChi4Phi_zero_imag hardyChi4Decay))
    (fun m _ hz => iteratedDeriv_hardyChi4Phi hardyChi4Decay m hz)
    differentiableOn_hardyChi4G tendsto_iteratedDeriv_hardyChi4G_cusp
    conj_chi4Xi_half chi4Xi_half_neg continuous_chi4Xi_half chi4Xi_half_eq_zero_iff

/-- **Hardy's theorem for `L(s, χ₋₄)`**, set form: the zeros of `L(s, χ₋₄)` on the critical line
have infinitely many distinct heights. -/
theorem hardy_theorem_chi4_infinite :
    {t : ℝ | DirichletCharacter.LFunction chi4 (1 / 2 + t * I) = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨T, hT⟩
  obtain ⟨t, ht, hz⟩ := hardy_theorem_chi4 T
  exact absurd (hT hz) (not_le.mpr ht)

end RiemannLab
