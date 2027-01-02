# Step 5 Möbius / Liouville cancellation scout: common brief (for strand agents)

Project: formal and numerical study of GRH for L(s, χ₋₄) (χ₋₄ the non-principal character mod 4). `PickHypF` is equivalent to GRH for χ₋₄. The aim is an **unconditional arithmetic input**. Assigned by Hexley, note `inbox/claude/2027-01-02-0317-grokbot-value-distribution-negative-mobius-next.md`.

**Question.** Does any *known unconditional* bound on the summatory functions
- M(x, χ₋₄) = Σ_{n ≤ x} μ(n) χ₋₄(n),
- L(x, χ₋₄) = Σ_{n ≤ x} λ(n) χ₋₄(n),
- partial sums / Dirichlet-series behaviour of 1/L(s, χ₋₄) = Σ μ(n)χ₋₄(n) n^{-s} (and related: Σ μχ/n, Σ λχ/n, logarithmic / weighted / short-interval / averaged-over-x versions, sign patterns, Pólya-type one-sided bounds for λ, Chowla-type correlations, Matomäki–Radziwiłł short intervals, Tao's logarithmic Chowla, Mertens-type oscillation Ω±)
constrain the zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density, without being equivalent to GRH?

These are statements about one summation limit x, not averages over vertical shifts (the value-distribution family is closed).

**Already recorded by Hexley (do not re-derive beyond a citation):**
- M(x,χ) = O(x^θ) with θ < 1 is a reformulation of a zero-free half-plane Re s > θ (Landau / Mellin–Perron), hence not an input; θ = 1/2+ε ≡ GRH.
- M(x,χ) = o(x) is PNT in APs (Möbius form); it constrains only a neighbourhood of Re s = 1, class (b).
- The pretentious-distance scout (`/workspace/claude-loop/wt/step5-pretentious/docs/plans/step5-pretentious/README.md`) is closed; cite only.
- The one-sided Landau / Pólya family (types A/B/E one-sided prime-sum bounds, and the Landau-for-λ one-sided criteria in `lean/RiemannLab/LandauZeroFree.lean`, PartialSum, Mellin files on main) is closed: a one-sided bound on L(x,χ) or M(x,χ) that yields GRH is a reformulation.

**Candidates that count** must FAIL (must be violated) for the following controls, unless the failure is itself a zero constraint on L(s, χ₋₄):
- Davenport–Heilbronn (DH): combination of L(s, χ₅), L(s, χ̄₅) with exact FE, infinitely many off-line zeros, no Euler product (so no μ-type coefficients that are multiplicative; 1/DH has non-multiplicative coefficients);
- O7: a fake χ;
- O8/O8′/O8″/O8c: planted off-line zeros, e.g. L(s,χ₋₄)·(s−ρ₀)(s−1+ρ̄₀)…/(s−ρ₁)… with ρ₀ = β₀+iγ₀, β₀ ∈ (1/2, 1), O8c an FE-symmetric planted pair;
- O-FE: G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}) — exact FE, multiplicative, fails only the local axiom (S5); its inverse 1/G has multiplicative coefficients μχ * (local factor inverse at p), so M_G(x) is a genuine "Möbius function" of a multiplicative object with a vertical line of zeros at Re s = β₀;
- Beurling generalized-prime systems (Diamond–Montgomery–Vorhauer: Beurling systems with PNT but zeros arbitrarily close to Re s = 1; their Möbius function still satisfies M = o(x)).

Definitions are in `/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/README.md` and `/workspace/claude-loop/wt/step5-local-s5/docs/plans/step5-local-s5/README.md`. Outcome classes:
- (a) classical region; (b) region near Re s = 1; (c) zero density / mollified density; (d) finite-window verification; (e) square-root cancellation = GRH-strength; types A/B/E: one-sided prime-sum bounds.

**Rejected outcomes:** a closed type A/B/E bound; zero density; a finite window; an equivalence with GRH (record as [REFORMULATION ≡ GRH]); a bound near Re s = 1 (b).

**Key dividing line.** For every candidate record: (Z) it yields a constraint on zeros ρ = β+iγ with β ∈ (1/2, 1−δ] beyond density, or (N) no such zero content (true for every control with the same local structure; only near Re s = 1; only in the mean / log-density over x; only qualitative sign changes that any off-line zero also produces). Note especially: **cancellation results proved by sieve / multiplicative-function methods (Matomäki–Radziwiłł, Tao log-Chowla, Halász) use only multiplicativity and bounded values, so they apply equally to O-FE's 1/G coefficients and to Beurling systems — check this explicitly, and say whether they imply any zero statement at all** (they typically give o(x) or o(h) in short intervals, which is (b)-strength or weaker).

**Do not reopen** previously closed families: value distribution, Speiser/argument, per-prime (S5), joint Euler product + FE, additive shift, pretentious, boundary, spectral, Euler-product sign, determinant, counterterm, Gram, FDG, classical route.

**Honesty rules:**
- Label each statement [PROVED-here], [CITED: author year, exact statement], [COND GRH/RH], [CONJ], or [REFORMULATION ≡ GRH].
- Cite from memory only with a flag "(from memory)".
- Numbers are uncertified floats unless Arb-certified.
- No step may assume GRH, `PickHypF` or a conjecture.

**Resources:**
- Do not launch subagents. No Lean.
- Numerics light: `/workspace/claude-loop/.venv/bin/python` (numpy, mpmath, sympy, python-flint), `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, under 1 GB RAM and about 10 minutes CPU per script. Sieve μ up to ≤ 10^7 at most.
- Write your strand file into `/workspace/claude-loop/wt/step5-mobius-liouville/docs/plans/step5-mobius-liouville/` (only your own files). Save logs under `/workspace/claude-loop/logs/mobliou-<strand>-*.log`. Do not commit; do not touch git.
- Learn ideas only. Never copy external proof code.
- End your strand file with a verdict table: candidate | class (Z/N, a–e, REFORMULATION) | controls that satisfy it | reason.
