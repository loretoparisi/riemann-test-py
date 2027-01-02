# Step 5 value-distribution scout: common brief (for strand agents)

Project: formal and numerical study of GRH for L(s, χ₋₄) (χ₋₄ the non-principal character mod 4). `PickHypF` is equivalent to GRH for χ₋₄. The aim is an **unconditional arithmetic input**.

**Question.** Does any *known unconditional* theorem on the **value distribution** of L(s, χ₋₄) in the critical strip — Voronin universality (and joint / strong / effective / discrete universality, Bagchi's strong recurrence), the Bohr–Jessen / Jessen–Wintner / Borchsenius–Jessen limit distribution of log L for σ > 1/2 (and its density, tails, discrepancy: Lamzouri, Lamzouri–Lester–Radziwiłł), Selberg's central limit theorem on σ = 1/2, Bohr–Courant denseness, a-point counts, and large-value / resonance lower bounds for |L| on vertical lines (Montgomery, Soundararajan, Aistleitner, Bondarenko–Seip), plus upper bounds / moments (Lindelöf-type, Backlund) — constrain the zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density? And is it not equivalent to GRH?

**Key dividing line (Hexley).** A universality or distribution statement that holds on a zero-free disk, or that only produces large values, is NOT by itself a zero constraint. For every candidate record which side of that line it falls on: (Z) it yields a constraint on zeros ρ = β+iγ with β ∈ (1/2, 1−δ], or (N) it has no zero content (only values, only large values, only on zero-free sets, only in the mean). If (Z), say whether the constraint is stronger than zero density N(σ,T) = o(T)/≪ T^{c(1−σ)} log T, and whether it is equivalent to GRH (e.g. Bagchi: RH ⟺ ζ strongly recurrent).

**Do not redo** the 31 Dec mollifier uses of Bohr–Jessen and Voronin (`/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/f2-moments-mollifiers-density.md`, section on positive proportion / DH; and the Bohr–Jessen B² positivity in `/workspace/claude-loop/wt/step5-euler-sign/docs/plans/step5-euler-sign/bochner_pd.md`, verdict BLIND); cite them only. Also closed: the Speiser / argument family (`git -C /workspace/riemann-test-py-main show origin/box/step5-speiser:docs/plans/step5-speiser/README.md`).

**Candidates that count** must FAIL (i.e. must be violated) for the following controls, unless the failure is itself a zero constraint on L(s, χ₋₄):
- Davenport–Heilbronn (DH): a linear combination of L(s, χ₅), L(s, χ̄₅) with an exact FE and infinitely many off-line zeros, but no Euler product;
- O7: a fake χ;
- O8/O8′/O8″/O8c: planted off-line zeros, e.g. L(s,χ₋₄)·(s−ρ₀)(s−1+ρ̄₀)…/(s−ρ₁)… with ρ₀ = β₀+iγ₀, β₀ ∈ (1/2, 1), and O8c a planted FE-symmetric pair;
- O-FE: G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}), which has an exact FE, is multiplicative, and fails only the local axiom (S5);
- Beurling generalized-prime systems.

Definitions are in `/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/README.md` and `/workspace/claude-loop/wt/step5-local-s5/docs/plans/step5-local-s5/README.md`. Read those READMEs (short) for the outcome classes:
- (a) classical region;
- (b) region near Re s = 1;
- (c) zero density / mollified density;
- (d) finite-window verification;
- (e) square-root cancellation = GRH-strength;
- types A/B/E: one-sided prime-sum bounds.

**Rejected outcomes:**
- a closed type A/B/E bound;
- zero density;
- a finite window;
- an equivalence with GRH, which is a reformulation: record it as such;
- Levinson–Conrey positive proportion (c);
- Platt-type verification (d).

Do not reopen previously closed families: per-prime (S5), joint Euler product + FE, additive shift, pretentious, boundary, spectral, Euler-product sign, determinant, counterterm, Gram, FDG, classical route.

**Honesty rules:**
- Label each statement [PROVED-here], [CITED: author year, exact statement], [COND GRH/RH], [CONJ], or [REFORMULATION ≡ GRH].
- Cite from memory only with a flag "(from memory)".
- Numbers are uncertified floats unless they are Arb-certified.
- No step may assume GRH, `PickHypF` or a conjecture.

**Resources:**
- Do not launch subagents.
- Keep numerics light: use mpmath/numpy/python-flint from `/workspace/claude-loop/.venv/bin/python`, with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, under 1 GB RAM and under about 15 minutes of CPU per script.
- No Lean.
- Save script output logs under `/workspace/claude-loop/logs/valdist-<strand>-*.log`.
- Learn ideas only. Never copy external proof code.
