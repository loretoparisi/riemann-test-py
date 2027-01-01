# Step 5: can the arithmetic determinant balance be simplified? (2027-01-01, box loop)

**Honesty label.** This is research evidence with a NEGATIVE result. It is not a proof, and it is not progress on `PickHypF`, `ZeroFreeRe` or GRH. We learned ideas from the published GRH proof (`grh-compact`, read-only). We copied and imported none of its code.

## Question
Hexley's note of 07:21, 1 Jan, asked whether the determinant/covolume balance of the published proof can be replaced by a simpler, self-contained construction. Such a construction should give an unconditional one-sided bound for some fixed `β < 1`, starting with `χ₋₄`.

## Method
- 4 parallel read-only research agents:
  - [balance.md](balance.md): the two-sided balance;
  - [lattices.md](lattices.md): simpler lattices over Q and Q(i);
  - [single-lift.md](single-lift.md): a single lift, averaging, or a shorter chain;
  - [interface.md](interface.md): the Lean interface in our repo.
- Then an amplification search, [amplification.md](amplification.md).
- Then an independent adversarial review, [review.md](review.md).
- The scripts are in `scripts/`. `tests/test_step5_det_positivity_evidence.py` checks the key numerical claims.

## Findings
1. **Abstract balance.**
   - The published bound is `m·R ≤ E₁ + E₂`, where `R` is the non-split prime remainder. It comes from four inputs:
     - (PF) the product formula;
     - (NZ) `X ≠ 0`;
     - (UP) `ht(X) ≤ D(H − mR) + D·E₁`;
     - (LOW) `ht(X⁻¹) ≤ −D·H + D·E₂`.
   - (PF) and (NZ) are cheap. The hard inputs are:
     - a divisibility gain at inert primes that grows linearly in `m`, with losses that do not grow with `m`;
     - an exact main term `H` that is the same on both sides.
2. **How the saving depends on m.**
   - A chain of `m = x^θ` lifts gives `β = 1 − θ + O(ε)`.
   - If `m = x^{o(1)}` there is no saving, and `m = 1` saves nothing.
   - The ceiling `m ≲ √x` comes from the cost of the level prime.
   - The Selmer control bounds the ℓ-adic denominators of each lift, and it is needed even for `m = 1`.
3. **Simpler lattices over Q or Q(i): negative.** Candidates checked:
   - CM jets of `E₄` at `i`: inert weight `~1/p²`, no cutoff `x`, floor noise dominates;
   - Gelfond–Schnirelman: a proven constant-factor loss, since `t_Z[0,1] ≥ 0.4213 > 1/e`;
   - Chowla–Selberg / Bost heights: reach at most Siegel-zero strength;
   - Stepanov polynomials;
   - Vandermonde, interpolation and Hankel determinants.
4. **Cheaper amplification: negative.** Every candidate hits one of two obstructions:
   - **O1:** the bounds for products only add up;
   - **O2:** an exact main term turns the product formula into an identity.
   - Candidates checked:
     - tensor and symmetric powers;
     - iterated `T_p`;
     - Rankin–Cohen brackets;
     - singular moduli;
     - division-polynomial resultants;
     - Roth-type Siegel lemmas;
     - CM by the orders `Z[f·i]`.
   - The orders `Z[f·i]` come closest. They give exactly the weight `2/(p+1)` at inert `p` with cutoff `p | f`, but as an identity. That is checked numerically to 10⁻¹².
5. **Averaging over moduli or discriminants: negative.** A fixed average is at least as hard as the single statement. A family that grows with `x` is not a fixed Dirichlet series, so Landau's theorem does not apply: this is the classical density barrier.
6. **Lean interface: already in place.** `zeroFree_chi4_of_psi_le` and `counterterm_pick_psd_chi4_of_psi_le` already turn the one-sided Gaussian Chebyshev bound `ψ_K(n) ≤ n + C n^β` into `ZeroFreeRe chi4 β` and Pick positivity on `((1+β)/2, 1)`.
   - That input is open for every `β < 1`, and it is equivalent to zero-freeness up to ε.
   - Numerically, `max (ψ_K − n)/√n = 1.7335` for `n ≤ 10⁶`. This is evidence only.
7. **The review** confirmed the formulas and verdicts. It corrected:
   - the origin of the `√x` ceiling: it is the level prime, not real-place band limits;
   - the role of the Selmer control: it bounds ℓ-adic denominators, not the index `δ`;
   - a sign convention: only a pointwise *lower* bound on the non-split sum feeds the published criterion.

## Conclusion
- We found no simpler construction. Every route to a fixed `β < 1` needs the two inputs (UP) and (LOW) above, supplied by about `x^θ` lifts with per-lift precision that does not depend on `m`.
- That is the full strength of the published inequality (⋆). Even a fixed `β < 1` for `χ₋₄` would be a zero-free strip, which is not known for any L-function.
- Under research rule 5 (hold on main divergence), the main problem stays unsolved. We hold this line until Hexley proposes a change.
- The only actionable Lean item is plumbing for an input in the published sign: a lower-bound pole variant of Landau, about 300 lines. On its own it is an equivalent reformulation, so it is not a PR candidate.
