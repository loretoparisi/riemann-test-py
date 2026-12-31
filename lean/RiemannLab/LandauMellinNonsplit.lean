import RiemannLab.LandauMellinPoles
import RiemannLab.LandauMellinPrimes

/-!
# Non-split primes: a one-sided bound forces `ζ` and `L(·, χ)` to share their zeros

Candidate B of `docs/plans/step5-arith-input-candidates.md`. For a real Dirichlet character
`χ ≠ 1` the weights `Λ(n)(1 - χ(n)) ≥ 0` live on the non-split primes, and
`Σ Λ(n)(1 - χ(n)) n^{-s} = -ζ'/ζ + L'/L(·, χ)`. By the pole variant of Landau's theorem
(`LandauMellinPoles.lean`, with `E₁ = (s-1)ζ`, `E₂ = L(·, χ)`; `ζ(σ) ≠ 0` on `(0, 1)` by
`ZetaRealNeg.lean`), the one-sided bound

  `Σ_{k ≤ n} Λ(k) (1 - χ(k)) ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`)

implies:
* `analyticOrderAt_zeta_eq_LFunction_of_psi_nonsplit_le`: `(s-1)ζ(s)` and `L(s, χ)` have the same
  order of vanishing at every `s` with `Re s > β`;
* `riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le`: `ζ(s) = 0 ↔ L(s, χ) = 0` there;
* `LFunction_real_ne_zero_of_psi_nonsplit_le`: `L(x, χ) ≠ 0` for real `x > β` (no Siegel zero) —
  no real-zero hypothesis on `L` is needed, unlike candidate A;
* `riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le`: the `χ₋₄` instance.

**Honesty label.** Conditional bridges. The one-sided bound is open for every `β < 1` (for
`β ≥ 1/2` it would follow from RH for `ζ` and `L(·, χ)` up to `ε`). The conclusion is a
*coincidence* of zeros, not zero-freeness: breaking the cancellation needs a second input. Nothing
here proves RH, GRH, or `PickHypF`.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

variable {N : ℕ} [NeZero N]

/-- Core: the entire function `Z(s) = (s-1) ζ(s)` and `L(s, χ)` have the same orders on
`Re s > β`. -/
theorem analyticOrderAt_zetaMulSub_eq_LFunction_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β)
    {Z : ℂ → ℂ} (hZd : Differentiable ℂ Z) (hZ1 : Z 1 = 1)
    (hZ : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s) :
    ∀ s : ℂ, β < s.re → analyticOrderAt Z s = analyticOrderAt (LFunction χ) s := by
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (1 - χ n) with ha_def
  have ha : 0 ≤ a := fun n =>
    mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (hχnn n)
  have hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β := hψ
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  have hlog : ∀ s : ℂ, 1 < s.re → Z s * LFunction χ s * LSeries a s =
      Z s * LFunction χ s / (s - 1) - deriv Z s * LFunction χ s +
        Z s * deriv (LFunction χ) s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have hL : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs.le
    have hev : (LSeries fun n : ℕ => χ n) =ᶠ[𝓝 s] LFunction χ := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show s ∈ {t : ℂ | 1 < t.re} from hs)] with t ht
      exact (LFunction_eq_LSeries χ ht).symm
    have hsplit : LSeries a s = LSeries (fun n => (Λ n : ℂ)) s -
        LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) s := by
      rw [← LSeries_sub (LSeriesSummable_vonMangoldt hs)
        (χ.LSeriesSummable_twist_vonMangoldt hs)]
      congr 1; ext n; simp [ha_def]; ring
    rw [hsplit, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      χ.LSeries_twist_vonMangoldt_eq hs, hev.deriv_eq, hev.eq_of_nhds]
    rw [zetaMulSub_deriv hZ hs1, hZ s hs1]
    field_simp
    ring
  exact analyticOrderAt_eq_of_partialSum_le ha hβ0 hβ1 hC hS hZd.differentiableOn
    hLd.differentiableOn (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith))
    (LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)) hlog

/-- **Candidate B (non-split primes).** For a Dirichlet character `χ ≠ 1` with `1 - χ(n) ≥ 0`
(a real character): if `Σ_{k ≤ n} Λ(k) (1 - χ(k)) ≤ n + C n^β` for all `n ≥ 1`, then `(s-1)ζ(s)`
and `L(s, χ)` have the same order of vanishing at every `s` with `Re s > β`. -/
theorem analyticOrderAt_zeta_eq_LFunction_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re →
      analyticOrderAt (fun z => (z - 1) * riemannZeta z) s = analyticOrderAt (LFunction χ) s := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have hcore := analyticOrderAt_zetaMulSub_eq_LFunction_of_psi_nonsplit_le χ hχ hχnn hβ0 hβ1
    hC hψ hZd hZ1 hZ
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · have hna : ¬ AnalyticAt ℂ (fun z => (z - 1) * riemannZeta z) 1 := by
      intro h
      have h1 : Tendsto (fun z => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 0) := by
        simpa using h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun z => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) := by
        have : Tendsto Z (𝓝[≠] 1) (𝓝 1) := by
          have h3 := (hZd.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
          rwa [hZ1] at h3
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using hZ z hz
      exact one_ne_zero (tendsto_nhds_unique h2 h1)
    rw [analyticOrderAt_eq_zero.mpr (.inl hna), eq_comm, analyticOrderAt_eq_zero]
    exact .inr (LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp))
  · rw [← hcore s hs]
    apply analyticOrderAt_congr
    filter_upwards [isOpen_ne.mem_nhds hs1] with t ht using (hZ t ht).symm

/-- Same zeros: on `Re s > β`, `ζ(s) = 0 ↔ L(s, χ) = 0`. -/
theorem riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → (riemannZeta s = 0 ↔ LFunction χ s = 0) := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have hcore := analyticOrderAt_zetaMulSub_eq_LFunction_of_psi_nonsplit_le χ hχ hχnn hβ0 hβ1
    hC hψ hZd hZ1 hZ
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · exact iff_of_false (riemannZeta_ne_zero_of_one_le_re (by simp))
      (LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp))
  · have e1 : riemannZeta s = 0 ↔ Z s = 0 := by
      rw [hZ s hs1]; simp [sub_ne_zero.mpr hs1]
    have key : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f s → (f s = 0 ↔ analyticOrderAt f s ≠ 0) := by
      intro f hf; rw [Ne, analyticOrderAt_eq_zero]; simp [hf]
    rw [e1, key (hZd.analyticAt s), key ((differentiable_LFunction hχ).analyticAt s),
      hcore s hs]

/-- No Siegel zero: the one-sided non-split bound excludes real zeros of `L(·, χ)` in `(β, 1)`. -/
theorem LFunction_real_ne_zero_of_psi_nonsplit_le (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hχnn : ∀ n : ℕ, 0 ≤ 1 - χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ x : ℝ, β < x → LFunction χ x ≠ 0 := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  intro x hx
  have hx0 : 0 < x := by linarith
  have hζ : riemannZeta x ≠ 0 := by
    rcases eq_or_ne (x : ℂ) 1 with h | h
    · rw [h]; exact riemannZeta_ne_zero_of_one_le_re (by simp)
    · intro h0
      exact zetaMulSub_real_ne_zero hZ1 hZ hx0 (by rw [hZ _ h, h0, mul_zero])
  exact fun hL => hζ ((riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le χ hχ hχnn hβ0 hβ1
    hC hψ x (by simpa using hx)).mpr hL)

open RiemannLab.EM (chi4 chi4_ne_one)

lemma one_sub_chi4_nonneg (n : ℕ) : 0 ≤ 1 - chi4 n := by
  have h : chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
    simp [RiemannLab.EM.chi4, MulChar.ringHomComp_apply]
  rcases ZMod.isQuadratic_χ₄ (n : ZMod 4) with h0 | h1 | h2
  · rw [h, h0]; simp
  · rw [h, h1]; simp
  · rw [h, h2]; norm_num

/-- `χ₋₄` instance: `ψ(n) - ψ(n, χ₋₄) ≤ n + C n^β` forces `ζ` and `L(·, χ₋₄)` to have the same
zeros on `Re s > β`. -/
theorem riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - chi4 k)).re ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → (riemannZeta s = 0 ↔ LFunction chi4 s = 0) :=
  riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le chi4 chi4_ne_one one_sub_chi4_nonneg
    hβ0 hβ1 hC hψ

end RiemannLab
