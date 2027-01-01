# Step 5, target (1): multi-node Pick form and regularity (1 Jan 2027)

Lean (0 sorry/admit/new axiom/native_decide; axioms propext, Classical.choice, Quot.sound):

- `MidpointConvex.lean`: **Sierpiński's theorem on ℝ**, `convexOn_Ioo_of_midpoint`: a measurable
  midpoint-convex `f : ℝ → ℝ` is convex on `(a, b)`; corollary `continuousOn_Ioo_of_midpoint`.
  Route: Steinhaus with a reflection → local upper bound; Bernstein–Doetsch → continuity;
  least-maximiser argument → convexity. Not in Mathlib (searched).
- `PickMultiNode.lean`: `PickPSDGuarded χ` (the Pick matrix `𝓒ᴱ((a_j+a_k)/2)` is PSD on every finite node
  family in `(3/4, 1)` with all entries finite). `pickHypF_of_pickPSDGuarded` (unconditional, every χ);
  `pickPSDGuarded_of_grh`; `grh_iff_pickPSDGuarded`, `pickHypF_iff_pickPSDGuarded` (primitive χ ≠ 1).
- `PickRegularity.lean`: under `PickHypF` (primitive χ ≠ 1), `𝓒ᴱ` is finite, convex and continuous on
  `(3/4, 1)`, and either `𝓒ᴱ ≡ 0` there or `𝓒ᴱ > 0` with `log 𝓒ᴱ` convex.

**Honesty.** Reformulation plus regularity under a GRH-equivalent hypothesis. Two-node ⇒ multi-node
goes through GRH (`grh_iff_pickHypF`). The zero branch of the dichotomy is presumably impossible but
is not proved. The only standalone content is the formalised classical Sierpiński lemma. This is not
progress on `PickHypF` or GRH, and it gives no arithmetic input. Independent review: correct, not
circular, no hidden hypotheses. Classified as reformulation + classical lemma.

## Zero branch closed (2027-01-01, evening)
`CountertermPos.lean`: `countertermE_pos` (unconditional, χ ≠ 1, α < 1): `0 < 𝓒ᴱ(α)`. If `𝓒ᴱ(α) = 0`,
then `H = 0` a.e. on the line, hence `L(1 − 2s) = L(1)` a.e.; by the identity theorem `L ≡ L(1)`,
contradicting a trivial zero (`−2` even, `−1` odd) and `L(1) ≠ 0`. Corollary
`countertermE_pos_logConvex_of_pickHypF`: under `PickHypF`, `𝓒ᴱ` is finite, positive and log-convex on
`(3/4, 1)`. Axioms: propext, Classical.choice, Quot.sound. A small regularity lemma; not progress on
`PickHypF` or GRH.
