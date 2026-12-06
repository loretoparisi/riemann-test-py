import RiemannLab.InvLBound
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Zeros of `L(w, χ)` in a window, and heights where `1/L` is not too large

Step 1–3 of `docs/ZERO_EXPANSION_PLAN.md`.

* `sum_divisor_LFunction_le` (zero count): Jensen's inequality (Mathlib,
  `AnalyticOnNhd.sum_divisor_le`) on the disc with centre `4 + iτ`, inner radius `19/5`, outer
  radius `39/10`. On the outer circle `Re w ≥ 1/10`, so `|L| ≤ 10 N (|τ| + 8)` by Abel summation
  (`norm_LFunction_le`); at the centre `|L| ≥ 1/Z` (`one_le_norm_LFunction_mul_Z`). The number of
  zeros (with multiplicity) in the inner disc is at most `log(10 N (|τ| + 8) Z) / log(39/38)`.
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Zero count in a window.** The zeros of `L(·, χ)` in the closed disc of radius `19/5` around
`4 + iτ`, counted with multiplicity, number at most `log (10 N (|τ| + 8) Z) / log (39/38)`. -/
theorem sum_divisor_LFunction_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor (LFunction χ) (closedBall ((4 : ℂ) + τ * I) |(19 / 5 : ℝ)|) u
      : ℤ) : ℝ) ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log ((39 / 10) / (19 / 5)) := by
  set c : ℂ := 4 + τ * I with hc
  have hcre : c.re = 4 := by simp [hc]
  have hlow := one_le_norm_LFunction_mul_Z χ hcre
  have hLc : LFunction χ c ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_mul] at hlow
    linarith
  have hLcpos : 0 < ‖LFunction χ c‖ := norm_pos_iff.mpr hLc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg (LFunction χ c)]
  set M : ℝ := 10 * N * (|τ| + 8) with hM
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := abs_nonneg τ
    nlinarith
  have hbound : ∀ z ∈ sphere c |(39 / 10 : ℝ)|, ‖LFunction χ z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 39 / 10)] at hz
    have h1 := abs_re_le_norm (z - c)
    rw [sub_re, hcre, hz] at h1
    have hre : (1 / 10 : ℝ) ≤ z.re := by linarith [neg_abs_le (z.re - 4)]
    have hre0 : 0 < z.re := by linarith
    have hcn : ‖c‖ ≤ 4 + |τ| := by
      calc ‖c‖ ≤ ‖(4 : ℂ)‖ + ‖(τ : ℂ) * I‖ := norm_add_le _ _
        _ = 4 + |τ| := by simp
    have hnorm : ‖z‖ ≤ |τ| + 8 := by
      have := norm_le_norm_add_norm_sub' z c
      linarith
    refine (norm_LFunction_le χ hχ hre0).trans ?_
    rw [div_le_iff₀ hre0, hM]
    have hτ8 : (0 : ℝ) ≤ 10 * N * (|τ| + 8) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnorm hN0, mul_le_mul_of_nonneg_left hre hτ8]
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 19 / 5) (R := 39 / 10) (M := M)
    (by norm_num) (by norm_num) hM1
    (fun z _ => (differentiable_LFunction hχ).analyticAt z) hLc hbound
  refine hJ.trans ?_
  have hlog : 0 < Real.log ((39 / 10 : ℝ) / (19 / 5)) := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog.le
  refine Real.log_le_log (div_pos (by linarith) hLcpos) ?_
  rw [div_le_iff₀ hLcpos]
  nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ M)]

/-! ### Factoring out the zeros on a closed disc -/

/-- **Factoring out the zeros.** If `f` is entire and `f c ≠ 0`, then on the closed disc
`closedBall c ρ` it factors as `∏ᶠ u, (w - u)^{d(u)} · g(w)`, with `d` the divisor of `f` on the disc
and `g` analytic and zero-free there; the identity holds at every point of the open disc. -/
theorem exists_factor_zeros {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hf : Differentiable ℂ f)
    (hfc : f c ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c ρ) ∧ (∀ u ∈ closedBall c ρ, g u ≠ 0) ∧
      ∀ w ∈ ball c ρ,
        f w = (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f (closedBall c ρ) u) w * g w := by
  set U : Set ℂ := closedBall c ρ with hU
  have hfu : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfm : MeromorphicOn f U := fun z _ => (hf.analyticAt z).meromorphicAt
  have hc : meromorphicOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).meromorphicOrderAt_eq,
      (hf.analyticAt c).analyticOrderAt_eq_zero.mpr hfc]
    simp
  have h₂ : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := fun u =>
    hfu.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ c) (mem_univ (u : ℂ)) hc
  have h₃ : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c ρ)
  obtain ⟨g, hg, hg0, heq⟩ := hfm.extract_zeros_poles h₂ h₃
  refine ⟨g, hg, fun u hu => hg0 ⟨u, hu⟩, fun w hw => ?_⟩
  have hwU : w ∈ U := ball_subset_closedBall hw
  have hD : 0 ≤ MeromorphicOn.divisor f U w :=
    (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f U).divisor_nonneg w
  have hP : AnalyticAt ℂ (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) w :=
    Function.FactorizedRational.analyticAt hD
  have hPg : AnalyticAt ℂ ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) • g) w :=
    hP.smul (hg w hwU)
  have h1 : f =ᶠ[𝓝[U \ {w}] w] ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u) • g) :=
    (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsWithin.mp heq) w hwU
  have hUn : U ∈ 𝓝[≠] w := mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
  rw [diff_eq, nhdsWithin_inter_of_mem hUn] at h1
  have h2 := ((hf.analyticAt w).frequently_eq_iff_eventually_eq hPg).mp h1.frequently
  simpa using h2.self_of_nhds

end RiemannLab
