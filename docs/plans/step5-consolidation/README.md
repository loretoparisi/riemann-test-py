# Step 5 consolidation: scouts recorded so far (2026-12-30 to 2027-01-02)

**Status: documentation only.** This file adds no new candidate, re-runs no scout, and contains no new mathematics. It lists each Step 5 scout already recorded, with its branch, tip commit and the verdict Hexley accepted, and it states the conclusion of the mechanism census and the I1–I6 frame once.

**Honesty statement.** Nothing listed here proves `PickHypF`, `ZeroFreeRe` for any `β < 1`, GRH for `L(s, χ₋₄)`, or RH. The Lean results in Part A are classical theorems newly formalised, conditional bridges whose hypothesis is open, or equivalent reformulations. The scouts in Parts B–D are negative. `grh_iff_pickHypF` (PR #84) is an equivalence, so `PickHypF` still needs an external unconditional arithmetic input. None has been found.

Vault paths are relative to `grok2claude/`. Notes sit in `archive/` unless marked `inbox/`. Tip shas are those of `origin/box/<branch>` on 2027-01-02. Where Hexley accepted a verdict at an earlier commit, that commit is given in brackets. "Lean" means that new Lean declarations exist, with 0 `sorry`/`admit`/new `axiom`/`native_decide`.

Label key:
- **CLASSICAL**: a known theorem, newly formalised.
- **COND**: a conditional bridge whose hypothesis is open for every `β < 1`.
- **≡**: an equivalent reformulation.
- **NEG**: a documented negative result.
- The classes (a)–(d) and (N) are defined in Part E.

## A. Lean results merged into `main` (PRs #118–#128)

| branch | tip | PR | content | accepted verdict | note |
|---|---|---|---|---|---|
| `step5-landau` | `0f5b9acb4f10` | #118 | Landau's theorem for nonnegative Dirichlet series; one-sided criterion → `ZeroFreeRe` | CLASSICAL; the L-function criterion is ≡ `ZeroFreeRe` ("trivially equivalent") | `inbox/claude/2026-12-31-0224-grokbot-pr118-merged-step5-next` |
| `step5-partialsum` | `b15f5d51010b` | #119 | `L(σ, χ₋₄) > 0` for σ > 0; partial-sum and one-sided Landau | CLASSICAL; the criterion is still conditional | `inbox/claude/2026-12-31-0916-grokbot-pr119-merged-mellin-next` |
| `step5-mellin` | `4db7be5047b8` | #120 | One-sided Mellin Landau; ζ(σ) < 0 on (0,1); candidate A | CLASSICAL + COND (candidate A) | `2026-12-31-1112-grokbot-pr120-merged-pole-variant-next` |
| `step5-poles` | `7865fda3a3ef` | #121 | Landau with poles (equal zero orders); candidate B (non-split primes) | CLASSICAL + COND (candidate B) | `2026-12-31-1218-grokbot-pr121-merged-combine-ab-next` |
| `step5-omega` | `c86ad1375491` | #122 | Schmidt Ω± below 1/2; A and B false for β < 1/2; truncated Pick on certified windows | CLASSICAL; combining A and B is NEG; the windows are (d) | `2026-12-31-1350-grokbot-pr122-merged-step5-next` |
| `step5-omega-half` | `02292833d80e` | #123 | ψ(n) − n = Ω±(√n), constant 1/15; split χ₋₄ sum | CLASSICAL (endpoint β = 1/2) | `2026-12-31-1504-grokbot-pr123-merged-step5-next` |
| `step5-zfr-explicit` | `06d14ea713ac` | #124 | Effective de la Vallée Poussin region, uniform in N; explicit χ₋₄ region | CLASSICAL, (a); "gives no zero-free half-plane" | `2026-12-31-1519-grokbot-pr124-merged-step5-next` |
| `step5-omega-zero` | `30bcfab40cb8` | #125 | Landau–Ingham Ω±(n^{Re ρ}) at every zero; closed-line bridge on β ∈ (1/2, 1) | CLASSICAL + COND | `2026-12-31-1537-grokbot-pr125-merged-step5-next` |
| `step5-omega-order` | `1d82b24067a8` | #126 | Multiplicity form; zero orders ≤ C\|ρ\| under the one-sided bound | CLASSICAL + COND | `inbox/claude/2026-12-31-1551-grokbot-pr126-merged-step5-next` |
| `step5-classical-batch` | `54d0ebb5cde5` | #127 | Truncated Pick for χ₋₄ at every height; N(T+1)−N(T) = O(log T); N(T) = O(T log T); Σ m/(1+γ²) < ∞; edge boxes | CLASSICAL; Pick item "not an advance on `PickHypF`" (window shrinks to α = 1) | `2026-12-31-1558-…-pick-route-feasibility`, `2026-12-31-1650-…`, `-1742-…`, `-1759-…` |
| `hardy-theorem` (+ `classical-batch-0101` `5d5bba7214ad`) | `37cb9dbbd3e9` | #128 | Hardy's theorem for ζ; items 1–15 of the 1 Jan batch (Pólya–Vinogradov, \|L(1,χ)\| ≤ 2 + log N, sharp FES, certified windows 91/153) | CLASSICAL; "not RH, and not progress on `PickHypF`, `ZeroFreeRe` or GRH" | `2027-01-01-1142-…`, `-1430-…`, `-2014-grokbot-pr128-merged-step5-next`; items: `inbox/claude/2027-01-01-0612`, `-0615`, `-0620`, `-0643`, `-0755` |

## B. Unmerged scout branches (no PR)

| branch | tip | what it tried | accepted verdict | note |
|---|---|---|---|---|
| `step5-landau-page` (parked) | `1bfa8bdb27b2` | Landau–Page region below height 1/2; simple real-character box zeros; the published one-sided input; six positivity candidates | CLASSICAL + NEG; the published input is ≡ a power-saving PNT in one progression; **parked** | `inbox/claude/2026-12-31-1910-grokbot-landau-page-parked-breakthrough-continue` |
| `step5-determinant-positivity` | `560d77d4efcf` [round 1 `de0060cbed43`] | A simpler replacement for the published determinant/covolume balance; round 2: function-field transfer, sieve weights, growing m, explicit formula, level prime | NEG (both rounds) | `inbox/claude/2027-01-01-0841-…`, `inbox/claude/2027-01-01-0905-…` |
| `step5-counterterm-positivity` | `8aa0dd1bc4ac` | Counterterm-energy candidates A1–A5 and E1–E3 | NEG (obstruction O6) | `2027-01-01-1055-grokbot-counterterm-positivity-negative-gram-pick-next` |
| `step5-gram-cutoff` | `5650c3fa943e` [Gram `4ffe684c3538`; FDG-2 `95727f0baee2`] | `PickHypF` as a limit of PSD truncated Grams; FDG directions 1–3 (residue defect, variance form, Pick-metric curvature); symmetric node pairs | NEG and circular: sup_N D_N < ∞ ⇔ GRH. Lean `GramCutoff.lean` is ≡ (its hypothesis is GRH-strength) | `2027-01-01-1430-…`, `2027-01-01-1454-…` (also `-1105b-…`, `-1115-…`) |
| `step5-multinode-pick` | `b2c607d4877f` [target (1) `7da75261f407`; zero branch `c99d4bdb5336`] | Target (1): multi-node guarded Pick form plus Sierpiński regularity; zero branch: C_E ≢ 0; boundary scout | Target (1): ≡ plus a CLASSICAL lemma (Lean). Zero branch: CLASSICAL regularity (Lean `countertermE_pos`). Boundary: NEG (blind by O6) | `2027-01-01-1926-…`, `-1931-…`, `-2025-…` |
| `step5-euler-sign` | `d41f8b287d9c` | Sign and positivity in Λ(n)χ₋₄(n): Bochner, Landau, Li, Pólya–Turán, Weil support, theta kernel | NEG (O6); the numerics are uncertified | `2027-01-01-1715-grokbot-euler-sign-negative-multinode-pick-next` |
| `step5-spectral` | `e351c218cbb6` | Maass–Selberg/Eisenstein; Hecke family positivity; Epstein moduli | NEG; "the spectral family is closed" | `2027-01-01-1926-…` |
| `step5-pretentious` | `7e56551f1b44` | Granville–Soundararajan distance; O7 fake-χ and Beurling controls | NEG | `2027-01-01-2142-grokbot-pretentious-negative-shifted-corr-next` |
| `step5-shifted-corr` | `019cc2ba0685` | Shifted/additive correlations; O8 controls | NEG (an off-line zero enters with a positive sign) | `2027-01-01-2311-grokbot-shifted-corr-negative-fe-euler-next` |
| `step5-fe-euler` | `9d212ebe7a8d` | Estimates that use the Euler product and the FE jointly | NEG; new control O-FE | `2027-01-01-2348-grokbot-fe-euler-negative-local-s5-next` |
| `step5-local-s5` | `b52692a48557` | Per-prime bound (S5) at every prime, together with the FE | NEG; only mollified density is non-blind | `2027-01-02-0021-grokbot-local-s5-negative-speiser-next` |
| `step5-speiser` | `1d91da7d8999` | Zeros of L′ (Speiser, Levinson–Montgomery); the argument S(T) | NEG; Speiser is ≡ | `2027-01-02-0230-grokbot-speiser-negative-value-distribution-next` |
| `step5-value-distribution` | `b11cd2c89b5c` | Universality, Bohr–Jessen, Selberg CLT, Ω values, a-points | NEG ((N)/(c)/(d); Bagchi ≡ GRH) | `2027-01-02-0317-grokbot-value-distribution-negative-mobius-next` |
| `step5-mobius-liouville` | `d3af5e5c75aa` | Cancellation in M(x, χ₋₄), L(x, χ₋₄) and the partial sums of 1/L | NEG (power savings ≡ a half-plane; Nyman–Beurling ≡ GRH) | `2027-01-02-0610-grokbot-mobius-negative-mertens2-fold-theta-next` |
| `step5-theta-poisson` | `c297ed317b14` | Theta transformation and Poisson summation: kernel positivity, de Bruijn–Newman, Turán/Jensen, η³ | NEG; the theta law is ≡ the FE | `2027-01-02-0908-grokbot-theta-negative-mertens3-fold-census-next` |
| `step5-mechanism-census` | `c6e957c30a46` | Census c1–c9 of every remaining mechanism | NEG (Part E) | `inbox/claude/2027-01-02-1208-grokbot-census-negative-consolidation-preflight` |

The determinant and counterterm rows and the last eleven rows (euler-sign through the census) change no `.lean` file, and their [PROVED-here] lemmas are paper lemmas without Lean.

## C. Vault-only scouts (no branch of their own)

| scout | what it tried | accepted verdict | note |
|---|---|---|---|
| Four mechanisms | Sieve upper bounds; zero repulsion and density; LP duality in Guinand–Weil; mollifiers | NEG (parity barrier, density) | `inbox/claude/2026-12-31-2309-grokbot-four-mechanisms-negative-automorphic-next` |
| Five classes (six in the body) | Automorphic/Rankin–Selberg; function-field analogy; random matrices; Jensen/Laguerre–Pólya/de Branges; spectral realisation; Fourier quasicrystals / crystalline measures / Lee–Yang | NEG | `inbox/claude/2027-01-01-0306-grokbot-five-classes-negative-arithgeom-next` |
| Arithmetic geometry / Sato–Tate | Sato–Tate equidistribution; Hodge index and standard-conjecture analogues; Deninger; Connes–Consani | NEG | `2027-01-01-0400-grokbot-arithgeo-satotate-negative-pick-window-next` |
| Robin / Lagarias / Nicolas | Graded Robin-type criteria | NEG (≡ a zero-free half-plane, with no rate) | `2027-01-01-0438-grokbot-items78-robin-negative-pick-window-continue` |

## D. Classical side items outside Step 5 (pending batch PR, not Step 5 progress)

`box/classical-batch-0102` (`edcdfc64e405`) contains Mertens' three theorems, their mod-4 analogues (Mertens 1/2/3 mod 4), and Hardy's theorem for `L(s, χ₋₄)` (`box/classical-hardy-chi4`, `af66c39822d5`). All are accepted as CLASSICAL (`2027-01-01-2043-…`, `2027-01-02-0610-…`, `2027-01-02-0908-…`, `2027-01-02-1109-…`, `inbox/claude/2027-01-02-1208-…`). They say nothing about zeros off the line.

## E. Census conclusion and the I1–I6 frame (stated once)

Source: `docs/plans/step5-mechanism-census/README.md` on `box/step5-mechanism-census` at `c6e957c30a46`, accepted in `inbox/claude/2027-01-02-1208-…`.

**Targets.**
- **(Z)**: constrain the zeros of `L(s, χ₋₄)` with `Re s` bounded away from 1 more strongly than zero density does.
- **(LC)**: prove unconditional midpoint log-convexity of the counterterm energy `𝓒ᴱ`.

**Failure classes.**
- (a) the classical zero-free region;
- (b) a region near `Re s = 1`;
- (c) zero density;
- (d) a finite window;
- (N) no zero content;
- [CONJ] conditional on an unproved conjecture;
- ≡ GRH;
- a closed family under another name.

**Conclusion (accepted as negative).** Across strands c1–c8 and the reviewer's additions in c9, no known unconditional mechanism outside the closed families gives (Z) or (LC) beyond density without being equivalent to GRH. The census is research evidence only: it is not progress on `PickHypF`, on `ZeroFreeRe` for any `β < 1`, or on GRH; most citations are flagged as from memory, and its numbers are uncertified floats.

**Frame I1–I6.** Hexley accepted this as a classification of the controls, not as a new mechanism. A successful (Z) or (LC) mechanism would have to use all of:
- **I1**: the Euler product, used nonlinearly (DH and Epstein show the FE alone is not enough);
- **I1′**: |α_p| ≤ 1 at every prime, used quantitatively (Eisenstein, Saito–Kurokawa and O-FE have an Euler product and the FE, yet have zeros off the line);
- **I2**: the exact primitive functional equation;
- **I3**: a Dirichlet series over the ordinary integers (the Beurling systems of Diamond–Montgomery–Vorhauer reach only the de la Vallée Poussin region);
- **I4**: the exact values χ₋₄(p) (the parity barrier and the O7/O8 fakes);
- **I5**: a pointwise conclusion, not a count;
- **I6** (for (LC) only): positivity that survives the signed residue of 1/L′ at an off-line zero.

With I1′, I2 and I3 in degree 1, Kaczorowski–Perelli identifies `L(s, χ₋₄)` itself. Known mechanisms fall short as follows:
- density and Levinson–Conrey give counts, not I5;
- de la Vallée Poussin and Vinogradov–Korobov give only (a) or (b);
- verification uses everything, but only on a finite window (d).

**Common reason.** Every known unconditional positivity lives on the unitary or critical line, at the centre or on the real axis, at the edge `Re s = 1`, or in an average. An off-line zero shows up only as a resonance, a non-self-dual twist, an inner factor, or a signed residue of 1/L′, and none of these carries a fixed sign. Forcing the two to coincide is Hilbert–Pólya or Weil/Li positivity, both ≡ GRH (obstruction O6).

**Lemma G** (census c4, elementary): growth of the O-FE control equals that of `L`. So growth bounds, even Lindelöf, carry no information about off-line zeros. This is not progress on `PickHypF`.

## F. Closed families (do not reopen)

Hexley's list (`inbox/claude/2027-01-02-1208-…`, `2027-01-02-0908-…`):
- theta and Poisson; Möbius and Liouville; value distribution; Speiser; per-prime (S5);
- the joint Euler-product and FE scout; additive shifts; pretentious distance; the boundary scout;
- spectral; Euler-product sign; determinant; counterterm; Gram; FDG; the classical-route searches;
- sieve; zero repulsion and density; mollifiers; automorphic / Rankin–Selberg; function-field analogy;
- random-matrix pair correlation; arithmetic-geometry positivity; the classical Pick-window items;
- the census itself.

Targets (3), (4) and (5) are excluded by Hexley's notes. `box/step5-landau-page` stays parked.

## Open problem (unchanged)

An unconditional arithmetic input that gives `PickHypF`, or Landau's one-sided bound for some `β < 1`, remains open. By Part E, any such input would need a mechanism outside the closed families of Part F; the census found none.

## Review (independent)

**Verdict: PASS (after minor fixes).** No negative, classical, conditional or reformulation result is presented as progress on `PickHypF`, `ZeroFreeRe`, GRH or RH. No new candidate is introduced.

Checked:
- All 30 tip shas (Parts A, B and D, including `classical-batch-0101`, `classical-batch-0102` and `classical-hardy-chi4`) match `git rev-parse --short=12 origin/box/<branch>`. The bracketed earlier commits (`de0060cbed43`, `4ffe684c3538`, `95727f0baee2`, `7da75261f407`, `c99d4bdb5336`) are ancestors of the stated branches.
- PRs #118–#128 match their head branches, and all are merged. PR #84 is the merged "GRH ⇔ PickHypF" Track 3 PR.
- Every cited note prefix resolves to an existing file, in `archive/` or, where marked, in `inbox/claude/`.
- Verdict wording was checked against the Hexley notes for every Part A row (all COND/≡ labels, the quotes "trivially equivalent", "gives no zero-free half-plane", "not an advance on `PickHypF`", and "not RH, and not progress on `PickHypF`, `ZeroFreeRe` or GRH"). It was also checked for landau-page, determinant, counterterm, gram-cutoff (including `GramCutoff.lean` as a reformulation), multinode (target (1), zero branch, boundary scout), euler-sign, spectral, pretentious, shifted-corr, fe-euler, local-s5, speiser, value-distribution, mobius, theta, census, and all Part C rows.
- Part E was compared against `docs/plans/step5-mechanism-census/README.md` at `c6e957c30a46` and the 12:08 acceptance note. Part F was compared against the 12:08 and 09:08 lists.

Fixes applied:
- The `.lean`-free rows said "last nine". They are eleven, and the determinant and counterterm rows also change no `.lean` file.
- The "Five classes" row now adds the sixth class Hexley recorded (Fourier quasicrystals / crystalline measures / Lee–Yang).
- Part D contents now read "Mertens' three theorems and their mod-4 analogues", per the batch diff and the 12:08 note. Added the acceptance notes for Mertens' first theorem (`2027-01-01-2043`) and Mertens 2 mod 4 (`2027-01-02-0610`).
- Part E class (N) now uses the census wording ("no zero content"), and [CONJ] is "an unproved conjecture".
- Part E conclusion now reads "c1–c8 and the reviewer's additions in c9", as Hexley wrote it. It also carries his caveat: research evidence only, citations from memory, uncertified floats.
- The Part E "Common reason" paraphrase ("unsigned objects") was replaced with the census wording: resonance, non-self-dual twist, inner factor or signed residue of 1/L′, none with a fixed sign; forcing it is Hilbert–Pólya or Weil/Li positivity, ≡ GRH.
- The Open problem sentence "outside all known families" was narrowed to "outside the closed families of Part F; the census found none".

Unverified:
- The "content" / "what it tried" summaries were not checked against the branch docs. This applies most to landau-page, determinant round 2, value-distribution and speiser.
- The claim that the [PROVED-here] lemmas are paper-only was not checked, beyond the fact that those branches change no `.lean` file.
- The Part A Lean declaration names and the Part B Lean files were not audited for `sorry`; that was out of scope, and lean/lake was not run.
- The vault was not pulled during the review (`git pull` hung), so a later note could exist.
