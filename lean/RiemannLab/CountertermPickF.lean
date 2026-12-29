import RiemannLab.PickMeasure
import RiemannLab.CountertermBlowup
import RiemannLab.CountertermMeasurable

/-!
# The guarded converse of the counterterm Pick criterion

`PickHypF χ`: the two-node Pick (midpoint log-convexity) inequality for `𝓒ᴱ` on every pair of
nodes in `(3/4, 1)` where `𝓒ᴱ` is finite at both nodes **and at their midpoint**.

**Proved here (no `sorry`).** For primitive nontrivial `χ`:
`GRH χ ↔ PickHypF χ ∧ FinAE χ` (`grh_iff_pickHypF_finAE`).

This is an equivalence, a reformulation of GRH, not a proof of it. `PickHypF` is the single named
gap. `FinAE` (finiteness of `𝓒ᴱ` for almost every `α ∈ (3/4, 1)`) is proved unconditionally for
`χ ≠ 1` in `FinAEUncond.lean` (`finAE_of_ne_one`; Jensen lower bound for `|L|` in unit windows plus
Borel–Cantelli, plan in `docs/track3/finae_proof_plan.md`), which gives `grh_iff_pickHypF`.

Unlike `FinPropHypE` (`CountertermConverse.lean`), whose endpoint-only guard makes the
inequality propagate finiteness (`∞² ≤ finite` is false), the midpoint guard of `PickHypF` makes
the inequality vacuous at the pole itself. The proof uses the Pick inequality at finite nodes
near the pole: the blow-up `𝓒ᴱ(α) ≥ c/|α − α*|` (`countertermE_blowup`) and a Steinhaus argument
(`exists_pick_violation`) give nodes `a, b` with `𝓒ᴱ(a), 𝓒ᴱ(b) ≤ M` and midpoint so close to
`α*` that `𝓒ᴱ((a+b)/2) > M`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **The named hypothesis** (guarded two-node Pick inequality): for nodes `a, b ∈ (3/4, 1)` with
`𝓒ᴱ(a)`, `𝓒ᴱ(b)` and `𝓒ᴱ((a+b)/2)` all finite, `𝓒ᴱ((a+b)/2)² ≤ 𝓒ᴱ(a) 𝓒ᴱ(b)`. -/
def PickHypF (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ a b : ℝ, a ∈ Ioo (3 / 4 : ℝ) 1 → b ∈ Ioo (3 / 4 : ℝ) 1 →
    countertermE χ a < ⊤ → countertermE χ b < ⊤ → countertermE χ ((a + b) / 2) < ⊤ →
      countertermE χ ((a + b) / 2) ^ 2 ≤ countertermE χ a * countertermE χ b

/-- Under GRH, `PickHypF` holds. -/
theorem pickHypF_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) :
    PickHypF χ := fun a b ha hb hfa hfb _ => finPropHypE_of_grh χ hχ hGRH a b ha hb hfa hfb

/-- **The guarded reduction**: `PickHypF χ` and `FinAE χ` imply GRH (primitive nontrivial `χ`). -/
theorem grh_of_pickHypF_finAE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hP : PickHypF χ) (hF : FinAE χ) : GRH χ := by
  by_contra hG
  obtain ⟨ρ, hz, h1, h2⟩ := exists_zero_right_of_not_grh χ hprim hχ hG
  set a₀ : ℝ := (1 + ρ.re) / 2 with ha₀
  obtain ⟨c, hc, δ, hδ, hblow⟩ :=
    countertermE_blowup χ hχ (α₀ := a₀) (by linarith) hz (by rw [ha₀]; ring)
  set ε : ℝ := min (a₀ - 3 / 4) (1 - a₀) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hJ : Ioo (a₀ - ε) (a₀ + ε) ⊆ Ioo (3 / 4 : ℝ) 1 := fun a ha =>
    ⟨by linarith [ha.1, min_le_left (a₀ - 3 / 4) (1 - a₀)],
      by linarith [ha.2, min_le_right (a₀ - 3 / 4) (1 - a₀)]⟩
  have hfin : ∀ᵐ a ∂(volume.restrict (Ioo (a₀ - ε) (a₀ + ε))), countertermE χ a < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hJ hF
  obtain ⟨a, b, ha, hb, hfa, hfb, hfm, hlt⟩ :=
    exists_pick_violation (measurable_countertermE χ hχ) hε0 hc hδ hfin hblow
  exact (not_le.mpr hlt) (hP a b (hJ ha) (hJ hb) hfa hfb hfm)

/-- **GRH ⇔ guarded Pick hypothesis + almost-everywhere finiteness** (primitive nontrivial `χ`).
A reformulation of GRH: `PickHypF` is the named gap; `FinAE` is proved separately (`finAE_of_ne_one`). -/
theorem grh_iff_pickHypF_finAE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : GRH χ ↔ PickHypF χ ∧ FinAE χ :=
  ⟨fun hG => ⟨pickHypF_of_grh χ hχ hG, finAE_of_grh χ hχ hG⟩,
    fun h => grh_of_pickHypF_finAE χ hprim hχ h.1 h.2⟩

end RiemannLab
