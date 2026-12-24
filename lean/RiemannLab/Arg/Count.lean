import RiemannLab.Arg.RectPath
import RiemannLab.Arg.Symmetry

/-!
# Zero counting from labelled boundary certificates (Step 4, Track 2, PR 4)

Glue of `Arg/Principle.lean` (argument principle), `Arg/RectPath.lean` (winding by direction
labels) and `Arg/Symmetry.lean` (reflection):

* `rectZeroCount_eq_of_cert`: `#zeros in R (with multiplicity) = N` from a certificate with
  `PieceOK` on every piece and the decidable `cyclicStepSum labels = 8 * N`.
* `riemannZeta_unique_zero_of_cert`, `LFunction_chi4_unique_zero_of_cert`: on a rectangle
  `[x₀, 1 - x₀] × [y₀, y₁]` with `0 ≤ y₀` and label sum `8`, the zero set of `ζ`
  (resp. `L(·, χ₋₄)`) in the open rectangle is a single simple zero on `Re s = 1/2`.

## Target of the next PR (M2, plan PR 5) — not stated here as a theorem

```
theorem riemannZeta_zeros_im_le_20 :
    ∃ γ : ℝ, 14.134 < γ ∧ γ < 14.135 ∧
      {s : ℂ | riemannZeta s = 0 ∧ 0 < s.im ∧ s.im ≤ 20} = {1 / 2 + γ * I} ∧
      analyticOrderAt riemannZeta (1 / 2 + γ * I) = 1
-- and `Set.ncard {s | …} = 1`. Same for `LFunction chi4`, `T = 8`, `6.020 < γ < 6.021`.
```
Route: `f = riemannZeta₁` (entire, `ζ₁ > 0` on the real bottom edge, so no pole issue at
`s = 1`), certificates for `[-1/4, 5/4] × [0, 14134/1000]` (sum `0`; or M1 below 14 plus a thin
one), `[-1/4, 5/4] × [14134/1000, 14135/1000]` (sum `8`) and `[-1/4, 5/4] × [14135/1000, 20]`
(sum `0`), discharged by Cert/TM evaluators on segment covers;
`riemannZeta_unique_zero_of_cert` on the thin rectangle; all zeros with `0 < Im s ≤ 20` lie in
`0 < Re s < 1` (`riemannZeta_zero_re_mem`), hence in one of the three open rectangles or on a
shared horizontal edge (excluded: `ne_zero_on_rectBoundary_of_pieceOK`).

**Status.** Proved.
-/

namespace RiemannLab.Arg

open Complex Set DirichletCharacter RiemannLab.EM
open scoped ComplexConjugate Real

/-- **Zero count from a certificate.** -/
theorem rectZeroCount_eq_of_cert {f : ℂ → ℂ} (c : RectCert) (hwf : c.wf = true)
    (hf : AnalyticOnNhd ℂ f (closedRect c.z c.w))
    (hp : ∀ k < c.n, PieceOK f (c.vtx k) (c.vtx (k + 1)) (c.lab k)) {N : ℕ}
    (hN : cyclicStepSum c.labels = 8 * N) :
    rectZeroCount f c.z c.w = N := by
  -- Sketch: `RectCert.wf_iff` gives `x₀ ≤ x₁`, `y₀ ≤ y₁` (`Rat.cast_le`), `labels.length = n`.
  -- `rectBdryInt_logDeriv_eq_count` (with `ne_zero_on_rectBoundary_of_pieceOK`) and
  -- `rectBdryInt_logDeriv_of_cert`: `2πi · count = (π/4) i · 8N`; cancel `2πi ≠ 0`
  -- (`Real.pi_ne_zero`, `I_ne_zero`), `Nat.cast_inj`.
  obtain ⟨h1, h2, hlen⟩ := (c.wf_iff).1 hwf
  have hre : c.z.re ≤ c.w.re := by
    show ((c.x₀ : ℚ) : ℝ) ≤ c.x₁; exact_mod_cast h1
  have him : c.z.im ≤ c.w.im := by
    show ((c.y₀ : ℚ) : ℝ) ≤ c.y₁; exact_mod_cast h2
  have hA := rectBdryInt_logDeriv_eq_count hre him hf (ne_zero_on_rectBoundary_of_pieceOK c hp)
  have hB := rectBdryInt_logDeriv_of_cert c hlen hp
  rw [hA, hN] at hB
  push_cast at hB
  have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have key : (2 * π * I : ℂ) * (rectZeroCount f c.z c.w : ℂ) = 2 * π * I * (N : ℂ) := by
    rw [hB]; ring
  exact_mod_cast mul_left_cancel₀ hne key

/-- A certificate with label sum `0` proves the rectangle zero-free (interior and boundary). -/
theorem ne_zero_of_cert_zero {f : ℂ → ℂ} (c : RectCert) (hwf : c.wf = true)
    (hf : AnalyticOnNhd ℂ f (closedRect c.z c.w))
    (hp : ∀ k < c.n, PieceOK f (c.vtx k) (c.vtx (k + 1)) (c.lab k))
    (hN : cyclicStepSum c.labels = 0) :
    ∀ s ∈ closedRect c.z c.w, f s ≠ 0 := by
  -- Sketch: `rectZeroCount_eq_of_cert` with `N = 0`; every interior zero has order `≥ 1`
  -- (`one_le_analyticOrderNatAt`, `analyticOrderAt_ne_top_of_rect`) and the zero set is finite
  -- (`finite_zeros_closedRect`), so a zero would make the `finsum` positive
  -- (`finsum_mem_eq_finite_toFinset_sum`, `Finset.single_le_sum`); boundary:
  -- `ne_zero_on_rectBoundary_of_pieceOK`; `mem_openRect_of_not_mem_boundary`.
  obtain ⟨h1, h2, -⟩ := (c.wf_iff).1 hwf
  have hre : c.z.re ≤ c.w.re := by
    show ((c.x₀ : ℚ) : ℝ) ≤ c.x₁; exact_mod_cast h1
  have him : c.z.im ≤ c.w.im := by
    show ((c.y₀ : ℚ) : ℝ) ≤ c.y₁; exact_mod_cast h2
  have hbd := ne_zero_on_rectBoundary_of_pieceOK c hp
  intro s hs h0
  by_cases hb : s ∈ rectBoundary c.z c.w
  · exact hbd s hb h0
  have hso := mem_openRect_of_not_mem_boundary hre him hs hb
  have hcount : rectZeroCount f c.z c.w = 0 :=
    rectZeroCount_eq_of_cert c hwf hf hp (N := 0) (by simp [hN])
  have hfin : {p | p ∈ openRect c.z c.w ∧ f p = 0}.Finite :=
    (finite_zeros_closedRect hf hbd).subset fun p hp' =>
      ⟨openRect_subset_closedRect _ _ hp'.1, hp'.2⟩
  unfold rectZeroCount at hcount
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_eq_zero_iff] at hcount
  have hz := hcount s (by simpa using And.intro hso h0)
  have := one_le_analyticOrderNatAt (hf s hs)
    (analyticOrderAt_ne_top_of_rect hf hbd s hs) h0
  omega

/-- **One simple zero of `ζ` on the critical line** in a symmetric rectangle above the real axis,
from a certificate for `ζ₁` with label sum `8`. -/
theorem riemannZeta_unique_zero_of_cert (c : RectCert) (hwf : c.wf = true)
    (hsym : c.x₀ + c.x₁ = 1) (hy : 0 ≤ c.y₀)
    (hp : ∀ k < c.n, PieceOK riemannZeta₁ (c.vtx k) (c.vtx (k + 1)) (c.lab k))
    (hN : cyclicStepSum c.labels = 8) :
    ∃ ρ : ℂ, {s | s ∈ openRect c.z c.w ∧ riemannZeta s = 0} = {ρ} ∧ ρ.re = 1 / 2 ∧
      analyticOrderAt riemannZeta ρ = 1 := by
  -- Sketch: `rectZeroCount_eq_of_cert` (`N = 1`, `differentiable_riemannZeta₁.analyticAt`-based
  -- `AnalyticOnNhd`: `Differentiable.analyticOnNhd`); then `eq_half_and_simple_of_count_eq_one`
  -- for `f = ζ₁` (`hsym` cast to `ℝ`: `c.z.re + c.w.re = 1`):
  -- * `htop`: `analyticOrderAt_ne_top_of_rect` + `ne_zero_on_rectBoundary_of_pieceOK`;
  -- * `hrefl`: `p ∈ openRect` has `p.im > y₀ ≥ 0`, so `p ≠ 1` and `riemannZeta₁_eq_zero_iff`,
  --   `riemannZeta_zero_re_mem`, `riemannZeta_one_sub_conj_eq_zero`, and back (`1 - conj p ≠ 1`).
  -- Transfer to `ζ`: same zero set in `openRect` (`riemannZeta₁_eq_zero_iff`, `s ≠ 1` as
  -- `s.im > 0`), and `analyticOrderAt riemannZeta ρ = analyticOrderAt riemannZeta₁ ρ`
  -- (`analyticOrderAt_riemannZeta₁_eq`) `= 1` (`analyticOrderNatAt = 1`, order `≠ ⊤`:
  -- `Nat.cast_analyticOrderNatAt`).
  obtain ⟨h1, h2, -⟩ := (c.wf_iff).1 hwf
  have hF : AnalyticOnNhd ℂ riemannZeta₁ (closedRect c.z c.w) :=
    fun s _ => differentiable_riemannZeta₁.analyticAt s
  have hbd := ne_zero_on_rectBoundary_of_pieceOK c hp
  have hcount : rectZeroCount riemannZeta₁ c.z c.w = 1 :=
    rectZeroCount_eq_of_cert c hwf hF hp (N := 1) (by simp [hN])
  have hsym' : c.z.re + c.w.re = 1 := by
    show ((c.x₀ : ℚ) : ℝ) + c.x₁ = 1; exact_mod_cast hsym
  have hy' : (0 : ℝ) ≤ c.y₀ := by exact_mod_cast hy
  have him : ∀ p ∈ openRect c.z c.w, 0 < p.im := fun p hp' => by
    have := hp'.2.1
    exact lt_of_le_of_lt hy' this
  have hne1 : ∀ p ∈ openRect c.z c.w, p ≠ 1 := fun p hp' h => by
    have := him p hp'; rw [h] at this; simp at this
  have htop : ∀ p ∈ openRect c.z c.w, analyticOrderAt riemannZeta₁ p ≠ ⊤ := fun p hp' =>
    analyticOrderAt_ne_top_of_rect hF hbd p (openRect_subset_closedRect _ _ hp')
  have hrefl : ∀ p ∈ openRect c.z c.w, riemannZeta₁ p = 0 → riemannZeta₁ (1 - conj p) = 0 := by
    intro p hp' h0
    rw [riemannZeta₁_eq_zero_iff (hne1 p hp')] at h0
    obtain ⟨a, b⟩ := riemannZeta_zero_re_mem h0 (ne_of_gt (him p hp'))
    have hq : (1 - conj p) ≠ 1 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith [him p hp']
    rw [riemannZeta₁_eq_zero_iff hq]
    exact riemannZeta_one_sub_conj_eq_zero a b h0
  obtain ⟨ρ, hZ, hre, hord⟩ := eq_half_and_simple_of_count_eq_one hsym' hF htop hrefl hcount
  have hρ : ρ ∈ {s | s ∈ openRect c.z c.w ∧ riemannZeta₁ s = 0} := by rw [hZ]; rfl
  refine ⟨ρ, ?_, hre, ?_⟩
  · rw [← hZ]
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs, h⟩; exact ⟨hs, (riemannZeta₁_eq_zero_iff (hne1 s hs)).2 h⟩
    · rintro ⟨hs, h⟩; exact ⟨hs, (riemannZeta₁_eq_zero_iff (hne1 s hs)).1 h⟩
  · rw [← analyticOrderAt_riemannZeta₁_eq (hne1 ρ hρ.1),
      ← Nat.cast_analyticOrderNatAt (htop ρ hρ.1), hord]
    rfl

/-- **One simple zero of `L(·, χ₋₄)` on the critical line** in a symmetric rectangle above the
real axis, from a certificate with label sum `8`. -/
theorem LFunction_chi4_unique_zero_of_cert (c : RectCert) (hwf : c.wf = true)
    (hsym : c.x₀ + c.x₁ = 1) (hy : 0 ≤ c.y₀)
    (hp : ∀ k < c.n, PieceOK (LFunction chi4) (c.vtx k) (c.vtx (k + 1)) (c.lab k))
    (hN : cyclicStepSum c.labels = 8) :
    ∃ ρ : ℂ, {s | s ∈ openRect c.z c.w ∧ LFunction chi4 s = 0} = {ρ} ∧ ρ.re = 1 / 2 ∧
      analyticOrderAt (LFunction chi4) ρ = 1 := by
  -- Sketch: as `riemannZeta_unique_zero_of_cert` with `f = LFunction chi4`
  -- (`differentiable_LFunction_chi4`), `hrefl` from `LFunction_chi4_zero_re_mem` and
  -- `LFunction_chi4_one_sub_conj_eq_zero`; no transfer step.
  have hF : AnalyticOnNhd ℂ (LFunction chi4) (closedRect c.z c.w) :=
    fun s _ => differentiable_LFunction_chi4.analyticAt s
  have hbd := ne_zero_on_rectBoundary_of_pieceOK c hp
  have hcount : rectZeroCount (LFunction chi4) c.z c.w = 1 :=
    rectZeroCount_eq_of_cert c hwf hF hp (N := 1) (by simp [hN])
  have hsym' : c.z.re + c.w.re = 1 := by
    show ((c.x₀ : ℚ) : ℝ) + c.x₁ = 1; exact_mod_cast hsym
  have hy' : (0 : ℝ) ≤ c.y₀ := by exact_mod_cast hy
  have him : ∀ p ∈ openRect c.z c.w, 0 < p.im := fun p hp' => by
    have := hp'.2.1
    exact lt_of_le_of_lt hy' this
  have htop : ∀ p ∈ openRect c.z c.w, analyticOrderAt (LFunction chi4) p ≠ ⊤ := fun p hp' =>
    analyticOrderAt_ne_top_of_rect hF hbd p (openRect_subset_closedRect _ _ hp')
  have hrefl : ∀ p ∈ openRect c.z c.w, LFunction chi4 p = 0 →
      LFunction chi4 (1 - conj p) = 0 := by
    intro p hp' h0
    obtain ⟨a, b⟩ := LFunction_chi4_zero_re_mem h0 (ne_of_gt (him p hp'))
    exact LFunction_chi4_one_sub_conj_eq_zero a b h0
  obtain ⟨ρ, hZ, hre, hord⟩ := eq_half_and_simple_of_count_eq_one hsym' hF htop hrefl hcount
  have hρ : ρ ∈ {s | s ∈ openRect c.z c.w ∧ LFunction chi4 s = 0} := by rw [hZ]; rfl
  refine ⟨ρ, hZ, hre, ?_⟩
  rw [← Nat.cast_analyticOrderNatAt (htop ρ hρ.1), hord]
  rfl

end RiemannLab.Arg
