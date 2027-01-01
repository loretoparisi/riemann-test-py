# Step 5: direct positivity search on the counterterm energy (1 Jan 2027). Result: NEGATIVE

**Honesty label.** This is numerical evidence plus paper obstructions. It is not progress on `PickHypF`, on `ZeroFreeRe` for any `β < 1`, or on GRH. No Lean was changed.

**Setting.** χ = χ₋₄. H(s) = Γ(s)(1/L(1−2s) − 1/L(1)) and 𝓒ᴱ(α) = (1/2π)∫|H(1−α+iy)|² dy ∈ [0, ∞] for α ∈ (3/4, 1). `PickHypF` is midpoint log-convexity of 𝓒ᴱ wherever the three values are finite, and Lean proves it equivalent to GRH (`grh_iff_pickHypF_finAE`). An off-line zero ρ₀ = β₀ + iγ creates a pole line α* = (1+β₀)/2, where 𝓒ᴱ ≈ |r|²/|α − α*|. There the residues of 1/L′ have no fixed sign.

## Candidates (8), all independently reviewed

| # | Representation | Verdict | Key numbers |
|---|---|---|---|
| A1 | Residue-corrected Plancherel C = Q + E + X | Q is zero-blind; C and C − E fail; circular (needs the zero positions) | Q: 0/812 pair failures; C: 16–299 failures, all straddling α*; δ·C/\|R0\|² → 1.02 at δ = 1e-5 |
| A2 | Hardy, outer, L^p, ratio and log-mean renormalisations | The ones that pass (G, outer, Lq(−0.25)) are zero-blind; all zero-sensitive ones fail | orig fails 11–35 generic and 12 straddling triples, max defect +0.27…+0.82 |
| A3 | Smoothed Dirichlet series C_X | Log-convex for every X, hence zero-blind; X → ∞ is GRH-equivalent | C_X − C at α = 0.76, β₀ = 0.8: 0.0034, 0.027, 0.102 for X = 3e2, 3e3, 3e4 (growth X^{2(β₀−σ)}) |
| A4 | α-moment / Laplace measure | One-sided log-convex; across α* the difference of the left and right measures is signed, so GRH-equivalent | Regular-part jump 4.90e-4 vs 4.88e-4 predicted; distributional convexity W(ε) < 0 for ε ∈ [0.002, 0.045] |
| A5 | Functional-equation reflection / symmetrisation | Fails; the FE adds no positivity | sym2(0.7) midpoint ratio +0.47; the genuine L is pointwise log-concave on 59% of y at α = 0.9 |
| E1 | **Davenport–Heilbronn control** (entire, odd FE with Γ((s+1)/2), period-5 coefficients, no Euler product) | **Obstruction:** an explicit finite PickHypF violation | ρ = 0.80851718245663… + 85.69934848537…i, α* = 0.9042585912283…, spike A = 1.6435e-60; defect −3.00 (wide nodes), −0.50 (tight); visible only for a midpoint within 2e-55 of α* |
| E2 | Euler-product approximants C_P (1/L_P entire) | GRH-equivalent, not circular: C_P is log-convex, and (B) sup_P C_P(a) < ∞ ⇒ L ≠ 0 on Re w > 2a−1 (paper proof, checked by the reviewer) | At α = 0.76, C_P/C − 1 = +0.83 (P = 1e4), +0.62 (P = 1e5); the prime-power truncation reaches 1% everywhere |
| E3 | Split/inert factorisation over Q(i), 1/L = A·B with B ≥ 0 coefficients | Obstruction: A and B are branched, both have abscissa exactly 1, and 4/π = 0·∞ does not split; E_A-Pick ⇔ RH ∧ GRH (stronger), E_B-Pick misses L-zeros shared with ζ | E_B grows like (1−α)^{−2}: 833, 8.6e4, 8.7e6 at 1 − α = 1e-2, 1e-3, 1e-4 |

## Conclusion (obstruction O6)

1. Every representation that stays log-convex under a planted off-line zero is blind to that zero. Every zero-sensitive representation fails across α*.
2. The Davenport–Heilbronn function satisfies all the analytic properties used by A1–A5 and still violates `PickHypF`. So any valid argument must use information that separates L(s, χ₋₄) from such functions: the Euler product, or the exact conductor-4 data (which carry it implicitly, by Kaczorowski–Perelli). This correction comes from the reviewer; the barrier only rules out arguments that work uniformly across conductors.
3. The Euler-product inputs tried here (E2, E3) reduce to zero-free half-planes or to stronger statements. This is consistent with rounds 1 and 2 of the determinant search: the arithmetic positivity needed is the full one-sided inequality, not a representation of the energy.

## Files and tests

- Scripts: `a1`…`a5`, `e1`…`e3` `*.py`, each writing `*_results.json`. Notes: `e1`…`e3` `*.md`, `review-A1-A5.md`, `review-E1-E3.md`.
- Tests: `tests/test_step5_ct_{a1,a2,a4,a5,e1,e2,e3}.py`, 40 passed in 48 s. The full suite was not run.
