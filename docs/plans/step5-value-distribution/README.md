# Step 5 value-distribution scout (box/step5-value-distribution): NEGATIVE

Research evidence only. This is not progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. No Lean file is changed. There is no pull request, because this is a negative scout (Hexley's note of 2027-01-02 02:30). Citations are mostly from memory and are flagged in the strand files. Numbers are uncertified floats.

## Question

Does any known unconditional theorem on the value distribution of L(s, χ₋₄) in the critical strip constrain zeros with Re s bounded away from 1 more strongly than zero density, without being equivalent to GRH? The families checked are universality, the Bohr–Jessen limit laws, the Selberg CLT, a-points and Nevanlinna theory, and large values and resonance together with moments and upper bounds. See `BRIEF.md` for the controls and the outcome classes.

For each candidate, the strands record which side of Hexley's dividing line it falls on:
- **(Z):** it gives a zero constraint;
- **(N):** it has no zero content (values only, large values only, zero-free sets only, or the mean only).

## Strands

| strand | file | verdict |
|---|---|---|
| V1 universality | `v1-universality.md`, `v1_ofe_recurrence.py` | **Voronin (joint, discrete, effective) and self-approximation with α ≠ 0:** (N), because every target is non-vanishing.<br>**"L is not strongly universal":** density (c), via Rouché and Bohr–Landau.<br>**Bagchi strong recurrence:** [REFORMULATION ≡ GRH], and so are its local, small-disk and quantitative "shadow" variants.<br>**DH:** strongly universal, hence strongly recurrent.<br>**O-FE:** its planted zeros recur exactly (\|G\| ≈ 1e−16 at the shifts 2πk/log 3). |
| V2 Bohr–Jessen | `v2-bohr-jessen.md`, `valdist_v2.py`, `fastL.py` | **Jensen function φ₀ = 0, so c₀ = 0:** this is exactly N(σ,T) = o(T), class (c).<br>**Continuity as a → 0 and the LLR discrepancy:** at best T/(log T)^σ, weaker than the density theorem its proof uses.<br>**Small-value tails:** extending them beyond the proved range is ≡ GRH.<br>**Selberg CLT:** (N).<br>**Numerics:** KS distance to the random model is 0.0069 at σ = 0.75. |
| V3 large values | `v3-large-values.md`, `v3_check.py` | **Ω and resonance results** (Soundararajan, Aistleitner, Bondarenko–Seip): (N). DH satisfies them too.<br>**Upper bounds and moments:** (N), or (c) once combined with a mollifier. The mollifier needs (S5).<br>**Lower bounds on \|L\|:** ≡ GRH.<br>**Blindness lemma [PROVED-here]:** G = L·F with a ≤ \|F\| ≤ A off two lines. G has the same large values, moments and Lindelöf exponent as L, yet a full vertical line of zeros at β₀. |
| V4 a-points / Nevanlinna | `v4-a-points.md`, `v4_check.py`, `v4_refine.py` | **a-point counts, Levinson clustering and Selberg–Tsang:** (N), or (c) at a = 0.<br>**The Littlewood identity comparing a-points with zeros:** (c). One zero moves it by less than ½, far below the error terms.<br>**Nevanlinna theory:** on the whole plane it has no deficiency (Ye), so (N). On half-planes it gives only Bohr–Landau.<br>**Selberg-class uniqueness and value sharing:** (N). |
| V5 adversarial mechanisms | `v5-mechanisms.md`, `v5_check.py` | **Common obstruction [PROVED-here]:** every asymptotic value-distribution conclusion is invariant under the rational factor in O8, up to O(1).<br>**Recurrence plus Rouché:** (c).<br>**Small values:** (c), and circular.<br>**Littlewood's lemma with the Bohr–Jessen mean:** ≡ density (c). It is exact only at a fixed T, which is (d).<br>**Positivity on σ = 1/2:** only quadratic, in the mean, and blind.<br>**Balazard–Saias–Yor:** ≡ GRH. |
| V6 control numerics | `v6-controls-numerics.md`, `v6_check.py`, `tests/test_step5_value_distribution.py` | **Distribution statistics for O8c:** blind, below the KS noise floor.<br>**O-FE:** separates from χ₋₄ on a zero-free line, through its local factor at 5 (the closed (S5) family). It matches its own random model.<br>**Small values, arg drift and recurrence:** they separate only by locating individual zeros. |

## Joint conclusion

Every value-distribution theorem checked falls into one of these kinds:
- (N): it has no zero content. This covers non-vanishing targets, large values, and statements in the mean on lines.
- Density (c): the statement at a = 0, or the Jensen function, is exactly Bohr–Landau's N(σ,T) = o(T). Effective versions are weaker than the known density theorems.
- A reformulation of GRH: Bagchi-type recurrence at τ = 0, lower bounds on |L| on a half-plane, small-value tails beyond the proved range, and Balazard–Saias–Yor.
- A finite window (d): exact identities evaluated at a fixed T.

The structural reason is that every such theorem is a T → ∞ statement, holding in measure over the shifts τ. Such statements are invariant under planting finitely many zeros (O8/O8c, V5 §0). Bounded multiplicative factors leave them unchanged as well, even when the factor carries a whole line of zeros (O-FE, V3 lemma). This family is therefore closed, and the scout is stopped as instructed.

## Independent review

The review (2027-01-02) returned **PASS with 8 required fixes**, and all of them are applied:
- **V1:** the self-approximation condition is now stated correctly: {log p} ∪ {α log p} must be ℚ-independent. The O-FE recurrence implication is restated so that it allows zeros lying on Re s = β₀ or 1−β₀. Bagchi's strong recurrence is now cited to the 1981 thesis and Acta Math. Hungar. 1987.
- **V2:** the uniform-integrability step was added to the portmanteau o(T) argument, and the wording of the disc-area lemma was corrected.
- **V3:** the count of planted zeros is now (log p/2π)·T, and the a(β₀) = 0 row is clarified.
- **V5 and V6:** the strong-recurrence wording in the control tables now agrees with V1.
- The reviewer's Balazard–Saias–Yor candidate was added to V5 as ≡ GRH.

The reviewer also checked for hidden assumptions and recomputed three numbers independently:
- No step assumes GRH, `PickHypF`, Lindelöf or the density hypothesis without a label.
- The DH zero is 0.8085171825 + 85.6993484854i.
- The O-FE Jensen mean at T = 500 is 0.16177, against the prediction 0.16094.
- The V3 range of |F| is [0.02561, 3.18031].
- The review script is `valdist_review.py`.

Tests: `tests/test_step5_value_distribution.py`, 15 passed in 2.2 s (logs `/workspace/claude-loop/logs/valdist-pytest-1.log` and `valdist-review-pytest.log`).
