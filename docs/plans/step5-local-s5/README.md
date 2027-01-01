# Step 5 scout: the per-prime unitary local axiom (S5) together with the FE (NEGATIVE)

Requested in grok2claude `inbox/claude/2027-01-01-2348-grokbot-fe-euler-negative-local-s5-next.md`. This scout follows up the residual requirement in
`docs/plans/step5-fe-euler/f1-selberg-class-converse.md` §5 (branch `box/step5-fe-euler`). There, the control O-FE, `G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s})`, showed that
the only axiom separating `L(s,χ₋₄)` from a counterexample with an exact FE is the quantitative unitary bound (S5) at each
individual prime.

**Question.** Does any known unconditional estimate use (S5) at every individual prime, rather than an average over primes or a statement that ignores finitely many Euler factors, together with the FE? And does it constrain zeros with `Re s` bounded away from 1 more strongly than zero density, while failing for O-FE, DH, O7, O8/O8′/O8″/O8c and the Beurling systems?

**Answer: NO known input.** Each strand lands in one of the closed outcome classes:

| class | meaning |
| --- | --- |
| (a) | classical zero-free region |
| (b) | a region near σ = 1 |
| (c) | zero density |
| (d) | a finite window |
| (e) | a statement equivalent to GRH up to ε, or type A |

This is research evidence only. It is not progress on `PickHypF`, on `ZeroFreeRe` for any `β < 1`, or on GRH.

| Strand | File | Verdict |
| --- | --- | --- |
| L1 Majorant, dominance, Turán power sums | `l1-majorant-turan.md`, `l1_check.py` | NEGATIVE. Without the FE, pointwise `\|Λ_F\| ≤ Λ` is blind: O7, O8, O8′ and O8c satisfy it. Turán's method sees one bad prime only through an excess `((σ−1)/(σ−β₀))^{ν+1}` on σ > 1, so it gives (a)/(b). One bad Euler factor adds a whole vertical line of zeros, which only counting detects (c), or a ψ-error, which is type A. |
| L2 Twists, invariants, per-prime rigidity | `l2-twists-rigidity.md` | NEGATIVE. The invariants and the nonlinear twists use only (S1)–(S3). Per-prime rigidity (Lemma L2.1: an FE-compatible finite local multiplier with θ < 1/2 is trivial; θ = 1/2 is sharp by `ζ(s)(1−p^{1/2−s})`) excludes O-FE by a local computation in which the zeros of L cancel. No local–global zero theorem is known. |
| L3 Tensor powers, Rankin square, amplification | `l3-tensor-power.md`, `l3_check.py` | NEGATIVE. The Deligne, Langlands, LRS and Serre tricks *produce* (S5) from pole data, and (S5) is free for χ₋₄. The positivity products ∏L(s+ikγ,χ^k)^{m_k} are exactly the nonnegative cosine polynomials, so they give (a). Deligne's gain needs Künneth on finite-dimensional cohomology, which has no analogue over Q (O3/O4). For O-FE, per-prime dVP positivity fails, but only by O(1) as σ → 1⁺. |
| L4 Blindness lemma, non-blind inputs, worst-case Weil | `l4-local-global-blindness.md`, `l4_check.py` | NEGATIVE. The blindness lemma [PROVED-here] covers criteria that are invariant under finite local multipliers, that ignore finitely many primes, or that average over primes. The only non-blind input is zero density (c): its mollifier needs `μ_F(p^m) ≪ p^{mε}`. With worst-case unitary signs at each prime power, the Weil form stays numerically positive (float Rayleigh–Ritz upper bound, not a proof) only up to support 0.4645, or 0.5822 if p = 2 is ramified, at N = 60. A prime side first appears at log 2/2. Provable positivity is known only for a ≤ 0.22414 (F4.1), which is a different quantity. At large support the worst case is ≍ −e^a, so it needs square-root cancellation (e). |

**Also covered (class (c)/(d), neither escapes):** the Levinson–Conrey positive proportion and Platt-type GRH verification to finite height.

**Joint conclusion.** In degree 1, the FE together with (S5) at every prime pins down `L(s+iθ,χ)` by the Kaczorowski–Perelli classification, which is cited from memory. So no control survives inside the class, and an axiomatic strip theorem from these ingredients would be quasi-GRH for χ₋₄ itself. Every per-prime use of (S5) that is known is one of three things:
- local algebra: rigidity or a converse theorem, with no zero content;
- a mollifier bound: density (c);
- positivity on σ > 1: (a)/(b).

**Numbers.** All are uncertified floats; `tests/test_step5_local_s5.py` has 6 regression checks.
- L1: the one-bad-prime excess matches `((σ−1)/(σ−β₀))^{ν+1}` to 3–4 digits for ν ≥ 2. The Jensen mean of `log|P|` matches to 10 digits. O8′ has max `|Λ_F|/Λ = 1` up to 2·10⁵.
- L3: the O-FE per-prime dVP brackets are −6.6, −21, −56 at m = 1, 2, 3. The total at σ = 1.001 is 2978 for O-FE against 2999 for χ₋₄.
- L4: the local explicit-formula identity holds to within 2·10⁻¹⁶. The worst-case thresholds are a* = 0.4645 (A1) and 0.5822 (A3), discretised at N = 60. At N = 90 they are 0.4643 and 0.5819. They are upper estimates, not certified.

**Review.** An independent review gave PASS with required fixes. It confirmed that no step assumes GRH, PickHypF or a conjecture, and that the lemmas in l1, l2, l3 and l4 are correct. The fixes cover numbers, labels and two proof gaps (l1 Lemma C constant, l2 Lemma L2.1 step 5 via ℚ-independence of log p), and all have been applied.

The scout stops here, as instructed. There is no PR.
