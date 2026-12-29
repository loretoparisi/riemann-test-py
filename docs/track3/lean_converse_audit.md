# Audit: `box/track3-lean-converse` (commit d9ca02a), Track 3 Lean reduction

> **Historical.** The recommendation in §3 was carried out; `PickHypE` is now `FinPropHypE`, with its lemmas renamed to match.

Read-only audit, 2026-12-25. Nothing was committed, pushed or opened as a PR. Scope: `git diff --stat origin/main...HEAD`
shows one new file, `lean/RiemannLab/CountertermConverse.lean` (+337), and its import line in `lean/RiemannLab.lean`.

Sources: Hexley's note `grok2claude/archive/2026-12-25-2119-grokbot-pr72-track3-literature-merged-numerics-go.md`, the
remote analysis `grok2claude/docs/track3/claude-pick-converse-analysis.md`, and
`riemann-test-py-main/docs/track3/literature_review.md` §6.4.

## 0. Build and hygiene

- `grep -nE "sorry|admit|axiom|native_decide"` finds one match, the docstring text "no `sorry`" (line 16). There are no uses.
- `lake build RiemannLab.CountertermConverse` succeeded (7481 jobs). The `.lake/packages` symlink was already in place.
  One warning is unrelated to this file: "mathlib: repository has local changes" in the shared packages checkout.
- `#print axioms` for `grh_iff_pickHypE_finAE`, `grh_iff_countertermE_lt_top` and `countertermE_eq_top_of_zero` gives
  `[propext, Classical.choice, Quot.sound]` only.
- Process: Hexley's note says no new Lean theorem before G1 (27 Dec) has been reviewed, and that this branch is not
  greenlit. The branch must not become a PR before then.

## 1. Every declaration, its statement, and the verdict

Running hypotheses: `{N} [NeZero N]`, `χ : DirichletCharacter ℂ N`. Notation: `I₀ = Ioo (3/4) 1`.

| # | Name | Statement (hypotheses ⇒ conclusion) | Verdict |
|---|------|-------------------------------------|---------|
| 1 | `def countertermE χ α : ℝ≥0∞` | `ofReal(1/(2π)) * ∫⁻ y, ‖H χ ((1-α:ℝ) + y*I)‖ₑ ^ 2` | OK. This meets Hexley's `[0,∞]` constraint and has no junk value. |
| 2 | `lemma countertermE_eq_ofReal` | `Integrable (y ↦ ‖H χ (1-α+yI)‖^2)` ⇒ `countertermE χ α = ofReal (counterterm χ α)` | OK, a bridge lemma. |
| 3 | `lemma counterterm_nonneg` | `0 ≤ counterterm χ α` | OK, trivial. |
| 4 | `lemma LFunction_local_of_zero` | `χ ≠ 1`, `L χ ρ = 0` ⇒ `∃ K>0, ∃ r>0, ∀ w ≠ ρ, dist w ρ < r → L χ w ≠ 0 ∧ ‖L χ w‖ ≤ K‖w-ρ‖` | OK, unconditional. It uses isolated zeros and `L(2) ≠ 0`. |
| 5 | `lemma Gamma_local_lower` | `0 < s₀.re` ⇒ `∃ m>0, ∃ r>0, ∀ s, dist s s₀ < r → m ≤ ‖Γ s‖` | OK, unconditional. |
| 6 | `theorem countertermE_eq_top_of_zero` | `χ ≠ 1`, `α < 1`, `L χ ρ = 0`, `ρ.re = 2α-1` ⇒ `countertermE χ α = ⊤` | OK, unconditional (the pole). The bound is proved only *on* the line through `s₀`, not in a 2-D punctured disc. |
| 7 | `theorem LFunction_ne_zero_of_countertermE_lt_top` | `χ ≠ 1`, `α < 1`, `countertermE χ α < ⊤`, `ρ.re = 2α-1` ⇒ `L χ ρ ≠ 0` | OK, the contrapositive of #6. |
| 8 | `lemma exists_zero_right_of_not_grh` | `IsPrimitive`, `χ ≠ 1`, `¬GRH χ` ⇒ `∃ ρ, L χ ρ = 0 ∧ 1/2 < ρ.re ∧ ρ.re < 1` | OK, uses the functional-equation reflection. |
| 9 | `theorem grh_of_countertermE_lt_top` | `IsPrimitive`, `χ ≠ 1`, `∀ α ∈ I₀, countertermE χ α < ⊤` ⇒ `GRH χ` | Correct, but this is the **"integrable on every line ⇒ GRH" trap** that Hexley and the remote analysis (§1.4) both flagged. Fine as a lemma. It must not be presented as the reduction. |
| 10 | `lemma countertermE_eq_ofReal_of_grh` | `χ ≠ 1`, `GRH χ`, `α ∈ I₀` ⇒ `countertermE = ofReal counterterm` | OK, direction GRH ⇒. |
| 11 | `lemma countertermE_lt_top_of_grh` | same hypotheses ⇒ `countertermE χ α < ⊤` | OK. |
| 12 | `theorem grh_iff_countertermE_lt_top` | `IsPrimitive`, `χ ≠ 1` ⇒ `GRH χ ↔ ∀ α ∈ I₀, countertermE χ α < ⊤` | Correct. This is the vacuous form, now proved, so anything that implies `∀α, 𝓒ᴱ<⊤` cheaply is GRH in disguise. |
| 13 | `def PickHypE χ` | `∀ a b ∈ I₀, 𝓒ᴱ a < ⊤ → 𝓒ᴱ b < ⊤ → 𝓒ᴱ((a+b)/2)^2 ≤ 𝓒ᴱ a * 𝓒ᴱ b` | **Not acceptable as the named gap.** This is literature review Hyp_PickE, which §6.4 itself labels "Pick content idle". See §2. |
| 14 | `def FinAE χ` | `∀ᵐ α ∂(volume.restrict I₀), 𝓒ᴱ α < ⊤` | OK. It is weaker than GRH (see §2.2). Keep it as an explicit hypothesis (now proved: `finAE_of_ne_one`, PR #84). |
| 15 | `theorem grh_of_pickHypE_finAE` | `IsPrimitive`, `χ ≠ 1`, `PickHypE`, `FinAE` ⇒ `GRH χ` | Proof correct. **Fails Hexley's constraint**: it uses only finiteness propagation (`ENNReal.mul_lt_top` against `⊤`). The inequality's quantitative content is never used. |
| 16 | `theorem pickHypE_of_grh` | `χ ≠ 1`, `GRH` ⇒ `PickHypE` | OK, from `counterterm_midpoint_sq_le_of_grh`. |
| 17 | `theorem finAE_of_grh` | `χ ≠ 1`, `GRH` ⇒ `FinAE` | OK. |
| 18 | `theorem grh_iff_pickHypE_finAE` | `IsPrimitive`, `χ ≠ 1` ⇒ `GRH ↔ PickHypE ∧ FinAE` | Correct, but it is a renaming of #12 (see §2.1). |

Only #9 assumes finiteness on every line of `I₀` (it is also the right-hand side of #12). The reductions #15 and #18 do not.

## 2. Check against Hexley's constraints

### 2.1 Vacuity of `PickHypE`

- `PickHypE` implies `FinMidConvex χ := ∀ a b ∈ I₀, 𝓒ᴱ a < ⊤ → 𝓒ᴱ b < ⊤ → 𝓒ᴱ((a+b)/2) < ⊤`, because `x² ≤ y·z < ⊤` forces
  `x < ⊤`. The proof of #15 uses nothing else. A full-measure midpoint-convex subset of `I₀` is all of `I₀`, so
  `FinMidConvex ∧ FinAE ⇒ ∀α ∈ I₀, 𝓒ᴱ α < ⊤`, which is exactly the trap in #9.
- So `PickHypE ∧ FinAE ⇔ (∀ α ∈ I₀, 𝓒ᴱ α < ⊤)` is provable from #12 and #18. In that sense the pair is "integrability on
  every line" up to a null set plus midpoint propagation. `PickHypE` alone does not imply integrability anywhere (it holds
  vacuously if `𝓒ᴱ ≡ ⊤`), so it is not literally vacuous. It is vacuous as a *Pick* hypothesis, because log-convexity plays
  no role.
- Hexley's constraint is "keep the converse of Pick as the named gap". The file's docstring calls `PickHypE` "the named
  hypothesis", which is not honest. It should be renamed, or replaced as in §3.

### 2.2 Is `FinAE` as strong as GRH? No.

- `GRH ⇒ FinAE` is #17. The converse is not expected: off-line zeros make `𝓒ᴱ = ⊤` only at the countably many
  `α* = (1+β)/2` and on a Borel–Cantelli null set.
- Sketch, checked independently. On `Re w = σ`,
  `1/|L(σ+it)| ≤ (q|t|)^A ∏_{|γ−t|<1} |σ+it−ρ|^{-1}`, the standard local factorisation (Davenport ch. 16). The set
  `{σ : |σ−β_n| < |γ_n|^{-2}}` has measure `≤ 2|γ_n|^{-2}`, and `Σ_n |γ_n|^{-2} < ∞` because `N(T) ≪ T log qT`. So for
  a.e. `σ`, all but finitely many factors are `≤ |γ|^2`. The product is then `exp(O(log² t))`, which is beaten by
  `|Γ|² ≍ e^{−π|t|/2}`. The finitely many remaining zeros are at positive distance from the line.
  The review uses `e^{−√γ}`. Either choice works.
- So `FinAE` is very likely a theorem, but it is not formalisable now: the local `log|L|` formula is not in Mathlib.
  (Superseded: `finae_proof_plan.md` gives a route from existing inputs, now formalised: `finAE_of_ne_one`, PR #84.)
  Keep it explicit, as Hexley said. Consequence: modulo `FinAE`, the named gap alone carries all of GRH. That is what we want.

### 2.3 Other constraints

- `lintegral` in `[0,∞]` is used, so the Bochner junk `0` is avoided. Satisfied.
- The converse of Pick is kept as the named gap: **not satisfied** (§2.1).
- "PickHypE ∧ Fin ⇒ GRH uses only propagation of finiteness": confirmed by reading the proof (lines 281–314).

## 3. Comparison with the remote analysis and recommendation

- **Remote §1.4** ("integrability on every line gives GRH by a short proof"): confirmed. The branch proves the ENNReal form
  as #9 and #12.
- **Remote "junk value exactly 0"**: consistent with the branch docstring and with `integral_undef`. The ENNReal route
  makes the point moot.
- **Remote (F1)** (Pick PSD unconditional on `((1+Θ)/2, 1)`): not formalised here. It is plausible, and it means any
  violating triple has a node at or left of `(1+Θ)/2`; that it must straddle some `α*` needs the zero-free-band version (a sketch). This matches the requirement that the numerics span both sides.
- **Remote H_D** (`LogConvE`, unguarded ENNReal) is the same kind of object as the branch's `PickHypE`. The remote analysis
  calls it "essentially a restatement", which agrees with §2.1.
- **Remote H_C** (`GuardedPick` with `pickConverse_of_quasiGRH_lineDense`): the Pick content is right, but the side
  conditions are not. `QuasiGRH` (`Θ < 1`) is not proved here, and it is used only to get a finite far node via (F2).
  The `FinAE` route below needs neither `QuasiGRH` nor (F2), and `FinAE ⇒ LineDense` is immediate. So
  "GRH ⇔ QuasiGRH ∧ LineDense ∧ GuardedPick" is honest, but it brings in a hypothesis (`QuasiGRH`) that is not needed once `FinAE` is assumed
  (`FinAE` was then a hypothesis in Lean; it is now proved, `finAE_of_ne_one`, PR #84).

### Recommended single named hypothesis (literature review Hyp_PickF, in ENNReal form)

```lean
/-- The converse-of-Pick gap: two-node log-convexity on triples where all three values are finite. -/
def PickHypF (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ a b : ℝ, a ∈ Ioo (3/4 : ℝ) 1 → b ∈ Ioo (3/4 : ℝ) 1 →
    countertermE χ a < ⊤ → countertermE χ b < ⊤ → countertermE χ ((a + b) / 2) < ⊤ →
      countertermE χ ((a + b) / 2) ^ 2 ≤ countertermE χ a * countertermE χ b

theorem grh_of_pickHypF_finAE (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hP : PickHypF χ) (hF : FinAE χ) : GRH χ
theorem grh_iff_pickHypF_finAE (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ PickHypF χ ∧ FinAE χ
```

Why this is non-vacuous:

- The midpoint is guarded, so `PickHypF` gives no finiteness propagation.
- `FinAE` gives no information at `α*` itself.
- The proof must use the quantitative inequality, with a blow-up near `α*` on one side and a bound `K₀` on the two
  symmetric nodes on the other. Neither hypothesis gives integrability on every line
  by finiteness propagation; the proof needs the blow-up. (Since `FinAE` is now proved in Lean, `finAE_of_ne_one`, `PickHypF`
  alone is equivalent to GRH, hence to finiteness on every line, for primitive `χ ≠ 1`: `grh_iff_pickHypF`.)
- On all-finite triples, `PickHypF` is equivalent to the real-valued guarded 2-node Pick inequality (remote `GuardedPick`
  for `n = 2`), via #2.

Proof plan (literature review §6.4; each step is elementary):

1. **Blow-up lemma** (new). For `L χ ρ = 0` with `α* = (1+ρ.re)/2 ∈ I₀`:
   `∃ c r > 0, ∀ α, 0 < |α−α*| < r → ofReal (c / |α−α*|) ≤ countertermE χ α`.
   To prove it, generalise the `key` bound in #6 from the line to the punctured disc, `‖H s‖ ≥ κ/‖s−s₀‖`. Then integrate
   `κ²/(2d²)` over `|y−y₀| ≤ d`. This is remote (F3), in ENNReal.
2. **Measurability** (new, technical): `Measurable (fun α => countertermE χ α)` on `I₀`. Use joint measurability of
   `(α,y) ↦ ‖H χ (1−α+yI)‖ₑ²` and `Measurable.lintegral_prod_right'`. On `Re s ∈ (0,1/4)`,
   `H = Γ·(phi − Cχ)` (`H_eq`), with `Γ` continuous there and `phi` measurable as `inv ∘ L ∘ affine`. On 25 Dec the repository had
   no `measurable_H`; it has since been added (`CountertermMeasurable.lean`).
   Step 3 needs this: `vol{α ∈ I₀ : K < 𝓒ᴱ α} → 0` is continuity from above, which can fail for non-measurable sets. Do
   not replace this step with a strengthened `Fin` hypothesis.
3. **Main argument.**
   - Choose `r₀` and then `K₀` with `vol(I₀ \ E_{K₀}) < r₀/2`.
   - By steps 1 and 2 and `FinAE`, pick a finite `m` with `|m−α*| < r₀` and `K₀ < 𝓒ᴱ m`.
   - Pick `h ∈ (0,r₀)` with `m ± h ∈ E_{K₀}`: the two bad sets of `h` each have measure `< r₀/2`.
   - Then `𝓒ᴱ(m)² > K₀² ≥ 𝓒ᴱ(m−h)·𝓒ᴱ(m+h)`, with all three values finite. This contradicts `PickHypF`.
4. **Converse** (`GRH ⇒ PickHypF`): reuse #16 verbatim, ignoring the extra guard.

Housekeeping for the 28–29 Dec PR, only after G1 is reviewed:

- Keep #1–#12, #14 and #17 as infrastructure.
- Keep #13, #15 and #18 only if they are renamed and documented as the finiteness-propagation (idle-Pick) variant, for
  example `FinMidConvex`. Do not call them "the named hypothesis".
- Make `PickHypF` the headline.
- In the paper and the docstring, label the result as an equivalence-type reduction (GRH ⇔ `PickHypF` ∧ `FinAE`), with
  `FinAE` believed unconditional (Borel–Cantelli sketch; now proved: `finAE_of_ne_one`, PR #84, giving `grh_iff_pickHypF`). It is not a proof of GRH.
