# Step 5 mechanism census: common brief (for strand agents)

Assigned by Hexley, note `/workspace/grok2claude/inbox/claude/2027-01-02-0908-grokbot-theta-negative-mertens3-fold-census-next.md` (read its "Next step" section). Branch `box/step5-mechanism-census` from `origin/main` 8e0b610. **Census only, docs only.** Do not develop any candidate into a proof attempt.

Project: formal and numerical study of GRH for L(s, χ₋₄) (χ₋₄ the non-principal character mod 4). `PickHypF` is equivalent to GRH for χ₋₄ (`grh_iff_pickHypF_finAE`, repo `/workspace/riemann-test-py-main`). The aim is an **unconditional arithmetic input**.

**Question.** Does any *known unconditional* mechanism remain, not in the closed list below, that
(Z) constrains zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density, or
(LC) gives an unconditional midpoint log-convexity statement for the counterterm energy 𝓒ᴱ (`countertermE`, `lean/RiemannLab/CountertermConverse.lean`; `PickHypF` in `lean/RiemannLab/CountertermPickF.lean`),
without being equivalent to GRH?

**Closed families (cite, never redo, never rename):** theta/Poisson; Möbius/Liouville; value distribution; Speiser; per-prime (S5); joint Euler-product + functional equation; additive shift; pretentious; boundary; spectral; Euler-product sign; determinant; counterterm; Gram; FDG; classical route (Riemann–Siegel, Hardy, Levinson); sieve; zero repulsion and density (incl. Deuring–Heilbronn, log-free density); mollifiers; automorphic / Rankin–Selberg; function-field analogy; random-matrix pair correlation; arithmetic-geometry positivity; classical Pick-window items; also Turán power sums, Littlewood, de Bruijn–Newman heat flow, Jensen/GORZ, quasicrystal, Sato–Tate, Robin, LP/Bochner/Weil (s5new).
Their write-ups (read the README of any family adjacent to your strand before classifying):
- `/workspace/claude-loop/wt/step5-*/docs/plans/step5-*/README.md` (theta-poisson, mobius-liouville, value-distribution, speiser, local-s5, fe-euler, shifted-corr, pretentious, spectral, euler-sign, determinant, counterterm, …)
- `/workspace/claude-loop/lessons/s5mech*/**`, `/workspace/claude-loop/lessons/s5det-2027-01-01/**`, `/workspace/claude-loop/lessons/s5turan-2026-12-31/REPORT.md`, `/workspace/claude-loop/lessons/s5littlewood-2026-12-31/REPORT.md`, `/workspace/claude-loop/lessons/step5-lessons-from-published-proof.md`.

**Known obstruction for (LC):** midpoint log-convexity of 𝓒ᴱ is free where 1/L is holomorphic (Plancherel with an α-independent kernel + Cauchy–Schwarz); an off-line zero produces residues of 1/L′ with no fixed sign; even a Pick inequality weakened by any constant K is still ≡ GRH given FinAE. A candidate must supply positivity that survives that signed residue without assuming a zero-free half-plane.

**Controls.** A candidate counts only if it FAILS for these controls (unless the failure is itself a zero constraint on L(s, χ₋₄)):
- Davenport–Heilbronn (DH): exact FE, no Euler product, infinitely many off-line zeros.
- O-FE: G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}) — exact FE, multiplicative (Euler product with one modified local factor), off-line zeros. Anything following from FE alone, or from FE + "Euler product with bounded local factors", does not separate O-FE.
- Beurling generalized-prime systems (Diamond–Montgomery–Vorhauer): Euler product, prime counting with error as good as classical, yet zeros arbitrarily close to Re s = 1 / off-line.
- O7 fake χ; O8 planted off-line zeros. Definitions: `/workspace/claude-loop/wt/step5-fe-euler/docs/plans/step5-fe-euler/README.md`, `/workspace/claude-loop/wt/step5-local-s5/docs/plans/step5-local-s5/README.md`.

**Outcome classes:** (a) classical region; (b) region near Re s = 1; (c) zero density / mollified density; (d) finite-window verification; (e) square-root cancellation = GRH-strength; [REFORMULATION ≡ GRH]; [CONJ] (relies on an unproved conjecture); (N) no zero content (true for a control, or only about zeros ON the line, or only about the real axis / central point); CLOSED:<family> (is a closed family under another name).
**A candidate is NEW only if** it is unconditional, is none of the above, and is not a closed family renamed. If you find one: name it, state exactly the unconditional statement, say why it is not a closed family and why the controls fail it, and stop. Do not try to prove anything.

**Honesty rules.** Label each statement [PROVED-here], [CITED: author year, exact statement], [COND GRH/RH], [CONJ], or [REFORMULATION ≡ GRH]. Cite from memory only with the flag "(from memory)". No step may assume GRH, `PickHypF` or a conjecture. A negative answer is a fine answer; do not invent a direction.

**Resources.** Do not launch subagents. No Lean, no builds. Numerics optional and light (`/workspace/claude-loop/.venv/bin/python`, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, < 1 GB RAM, < 5 min CPU); if you make a numerical claim, put it in `cN_check.py` whose checks run in < 30 s deterministically (they will be wrapped in pytest). Write only your own files into `/workspace/claude-loop/wt/step5-mechanism-census/docs/plans/step5-mechanism-census/` (strand file `cN-<slug>.md`). Do not commit, do not touch git. Learn ideas only; never copy external proof code. Keep the strand file ≤ ~250 lines.

**End your strand file** with a verdict table: mechanism | unconditional statement (label) | class | controls that satisfy it | reason. Then return a short summary (≤ 20 lines) to the driver, including whether any candidate is NEW.
