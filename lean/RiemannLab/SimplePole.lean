import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Residue of a quotient at a simple zero of the denominator

`tendsto_sub_mul_div_nhdsNE_of_hasDerivAt`: if `f` is continuous at `p`, `g p = 0` and `g` has derivative
`g' ≠ 0` at `p`, then `(s - p) f(s) / g(s) → f(p) / g'` as `s → p`, `s ≠ p`. Over `ℂ` this is the residue
of `f / g` at a simple zero of `g`, in the form taken by the rectangle residue theorem
(`integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto`). Stated for any nontrivially normed field,
with no analyticity of `f` needed. Candidate for Mathlib.
-/

open Filter Topology

namespace RiemannLab

/-- **Residue at a simple zero.** If `f` is continuous at `p` and `g` vanishes at `p` with
derivative `g' ≠ 0`, then `(s - p) f(s) / g(s) → f(p) / g'` on the punctured neighbourhood of `p`. -/
theorem tendsto_sub_mul_div_nhdsNE_of_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {p g' : 𝕜} (hf : ContinuousAt f p) (hg : HasDerivAt g g' p)
    (hg0 : g p = 0) (hg' : g' ≠ 0) :
    Tendsto (fun s => (s - p) * f s / g s) (𝓝[≠] p) (𝓝 (f p / g')) := by
  have hinv := (hasDerivAt_iff_tendsto_slope.mp hg).inv₀ hg'
  have h := (hf.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  rw [div_eq_mul_inv]
  refine h.congr fun s => ?_
  rw [slope_def_field, hg0, sub_zero, inv_div]
  ring

/-- The same with `f / g` written as one function, the usual residue form. -/
theorem tendsto_sub_mul_nhdsNE_of_hasDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {p g' : 𝕜} (hf : ContinuousAt f p) (hg : HasDerivAt g g' p)
    (hg0 : g p = 0) (hg' : g' ≠ 0) :
    Tendsto (fun s => (s - p) * (f s / g s)) (𝓝[≠] p) (𝓝 (f p / g')) :=
  (tendsto_sub_mul_div_nhdsNE_of_hasDerivAt hf hg hg0 hg').congr fun s => by ring

end RiemannLab
