import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Logarithmic derivative at an isolated zero

If `E` is analytic at `ρ`, vanishes at `ρ`, and is not identically zero near `ρ`, then
`ρ` is a zero of some order `m ≥ 1`, `E` is nonzero on a punctured neighbourhood of `ρ`,
and `(z - ρ) E'(z) / E(z) → m` as `z → ρ`, `z ≠ ρ`.
-/

open Filter Topology

namespace RiemannLab

/-- Near an isolated zero of order `m ≥ 1`, `(z - ρ) E'(z)/E(z) → m`. -/
theorem tendsto_sub_mul_logDeriv_of_zero {E : ℂ → ℂ} {ρ : ℂ} (hE : AnalyticAt ℂ E ρ)
    (h0 : E ρ = 0) (hnz : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (∀ᶠ z in 𝓝[≠] ρ, E z ≠ 0) ∧
      Filter.Tendsto (fun z => (z - ρ) * deriv E z / E z) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
  obtain ⟨n, g, hg, hg0, hEq⟩ := hE.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have := hEq.self_of_nhds
      simp [h, h0] at this
      exact hg0 this.symm
    · exact h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- derivative formula near ρ
  have hD : ∀ᶠ z in 𝓝 ρ, deriv E z =
      ((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * g z + (z - ρ) ^ (k + 1) * deriv g z := by
    filter_upwards [hEq.eventually_nhds, hg.eventually_analyticAt] with z hz hgz
    have h1 : HasDerivAt (fun w => (w - ρ) ^ (k + 1) * g w)
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * 1 * g z + (z - ρ) ^ (k + 1) * deriv g z) z := by
      have hp : HasDerivAt (fun w => (w - ρ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ (k + 1 - 1) * 1) z :=
        HasDerivAt.fun_pow ((hasDerivAt_id z).sub_const ρ) (k + 1)
      have := HasDerivAt.mul hp hgz.differentiableAt.hasDerivAt
      simp only [Nat.add_sub_cancel] at this
      exact this
    have h2 : HasDerivAt E
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * 1 * g z + (z - ρ) ^ (k + 1) * deriv g z) z :=
      h1.congr_of_eventuallyEq (hz.mono fun w hw => by simpa using hw)
    rw [h2.deriv, mul_one]
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hpunct : ∀ᶠ z in 𝓝[≠] ρ, z ≠ ρ := self_mem_nhdsWithin
  have hEne : ∀ᶠ z in 𝓝[≠] ρ, E z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hEq, nhdsWithin_le_nhds hgne, hpunct] with z hz hgz hzρ
    rw [hz, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzρ)) hgz
  refine ⟨k + 1, hn, hEne, ?_⟩
  have hlim : Tendsto (fun z => ((k + 1 : ℕ) : ℂ) + (z - ρ) * deriv g z / g z) (𝓝 ρ)
      (𝓝 (((k + 1 : ℕ) : ℂ) + (ρ - ρ) * deriv g ρ / g ρ)) := by
    have hc : ContinuousAt (fun z => ((k + 1 : ℕ) : ℂ) + (z - ρ) * deriv g z / g z) ρ := by
      refine continuousAt_const.add (ContinuousAt.div ?_ hg.continuousAt hg0)
      exact (continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt
    exact hc.tendsto
  rw [sub_self, zero_mul, zero_div, add_zero] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hEq, nhdsWithin_le_nhds hD, nhdsWithin_le_nhds hgne,
    hpunct] with z hz hdz hgz hzρ
  have hs : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  rw [hz, hdz, smul_eq_mul]
  field_simp
  ring

end RiemannLab
