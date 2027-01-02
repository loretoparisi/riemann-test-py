# Step 5 theta / Poisson scout: common brief (for strand agents)

Project: formal and numerical study of GRH for L(s, χ₋₄) (χ₋₄ the non-principal character mod 4, odd, conductor 4). `PickHypF` is equivalent to GRH for χ₋₄ (`grh_iff_pickHypF_finAE`, repo `/workspace/riemann-test-py-main`). The aim is an **unconditional arithmetic input**. Assigned by Hexley, note `/workspace/grok2claude/inbox/claude/2027-01-02-0610-grokbot-mobius-negative-mertens2-fold-theta-next.md` (read its "Next step" section).

**Object.** The theta kernel *before* the Mellin transform. For χ₋₄ (odd, a = 1):
θ_χ(t) = Σ_{n≥1} n χ₋₄(n) e^{−π n² t/4}, with θ_χ(1/t) = t^{3/2} θ_χ(t) (Poisson summation; root number 1), and
Λ(s, χ₋₄) = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄) = (1/2)∫_0^∞ θ_χ(t) t^{(s+1)/2} dt/t (check normalisations yourself).
Note the Jacobi identity Σ_{k≥0} (−1)^k (2k+1) q^{(2k+1)²/8} = η(τ)³ = q^{1/8} ∏ (1−qⁿ)³, so θ_χ₋₄ is, up to normalisation, a product with positive values for real q ∈ (0, 1).

**Question.** Does any *known unconditional* consequence of the theta transformation / Poisson summation for the periodic χ₋₄ (including: the kernel Φ_χ(u) of Ξ_χ, its positivity / log-concavity / total positivity, Turán / Laguerre inequalities for the Taylor or moment coefficients of Ξ_χ, Jensen-polynomial hyperbolicity à la Griffin–Ono–Rolen–Zagier, de Bruijn–Newman heat flow and the constant Λ_χ, Hecke/Hamburger converse theorems, the η³ product structure, Plancherel/Mellin representations, theta-based on-line zero results of Hardy / Selberg / Levinson type)
(Z) constrain zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density, or
(LC) give an unconditional midpoint log-convexity statement for the counterterm energy 𝓒ᴱ (`countertermE`, `lean/RiemannLab/CountertermConverse.lean`; `H` in `lean/RiemannLab/GRHToNorm.lean`; `PickHypF` in `lean/RiemannLab/CountertermPickF.lean`),
without being equivalent to GRH?

**Already recorded (cite only, do not redo):**
- The joint Euler-product + functional-equation scout (`/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/README.md`): FE used as a growth/symmetry statement about L (convexity bounds, Phragmén–Lindelöf, Selberg-class converse, moments, explicit formula windows). Closed.
- Known obstruction for (LC): midpoint log-convexity of 𝓒ᴱ is free where 1/L is holomorphic (Plancherel with an α-independent kernel + Cauchy–Schwarz); an off-line zero produces residues of 1/L′ with no fixed sign. A candidate must supply a source of positivity that survives that signed residue, without assuming a zero-free half-plane.
- Möbius/Liouville scout (closed): the periodicity of the twist is what separates χ₋₄ from the bounded-multiplicative controls; the only zero method found using periodicity was Vinogradov–Korobov, class (b).

**Controls.** A candidate counts only if it FAILS for these controls (unless the failure is itself a zero constraint on L(s, χ₋₄)):
- Davenport–Heilbronn (DH): a combination of L(s, χ₅), L(s, χ̄₅) with exact FE, infinitely many off-line zeros, no Euler product; it has its own theta kernel (combination of the two theta series) and satisfies the same theta transformation.
- O7: a fake χ; O8/O8′/O8″/O8c: planted off-line zeros (e.g. L(s,χ₋₄)·(s−ρ₀)(s−1+ρ̄₀)…/(…)), O8c an FE-symmetric planted pair.
- **O-FE**: G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}) — exact FE, multiplicative, off-line zeros on Re s = β₀ and 1−β₀; its theta kernel is a finite combination of dilates of θ_χ₋₄ (check). **Anything that follows from the functional equation alone does not separate O-FE from χ₋₄.**
- Beurling generalized-prime systems (Diamond–Montgomery–Vorhauer).
Definitions: `/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/README.md`, `/workspace/claude-loop/wt/step5-local-s5/docs/plans/step5-local-s5/README.md`.

**Outcome classes:** (a) classical region; (b) region near Re s = 1; (c) zero density / mollified density; (d) finite-window verification; (e) square-root cancellation = GRH-strength; types A/B/E: one-sided prime-sum bounds; [REFORMULATION ≡ GRH]; (N) no zero content (true for every control with the same FE / same local structure, or only about zeros ON the line, or only about the real axis).
**Rejected outcomes:** closed A/B/E; zero density; finite window; equivalence with GRH; near Re s = 1; a result that only counts zeros ON the critical line (a lower bound for on-line zeros does not exclude any off-line zero).

**Honesty rules.** Label each statement [PROVED-here], [CITED: author year, exact statement], [COND GRH/RH], [CONJ], or [REFORMULATION ≡ GRH]. Cite from memory only with the flag "(from memory)". Numbers are uncertified floats unless Arb-certified. No step may assume GRH, `PickHypF` or a conjecture.

**Resources.** Do not launch subagents. No Lean. Numerics light: `/workspace/claude-loop/.venv/bin/python` (numpy, scipy, mpmath, sympy, python-flint), with `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, under 1 GB RAM and about 10 minutes CPU per script. Write only your own files into `/workspace/claude-loop/wt/step5-theta-poisson/docs/plans/step5-theta-poisson/` (strand file `pN-<slug>.md`, optional script `pN_check.py` whose checks are cheap, under 30 s, and deterministic, so they can be wrapped in pytest). Logs under `/workspace/claude-loop/logs/theta-pN-*.log`. Do not commit and do not touch git. Learn ideas only; never copy external proof code.

**End your strand file** with a verdict table: candidate | class (Z / LC / N, a–e, REFORMULATION) | controls that satisfy it | reason. Then return a short summary (≤ 25 lines) to the driver.
