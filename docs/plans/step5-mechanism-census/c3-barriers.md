# C3: barrier and meta-theorems — what any (Z)/(LC) mechanism must use (census strand, NEGATIVE)

Strand c3 of the Step 5 mechanism census (brief: `BRIEF.md` in this directory). Docs only: no Lean, no numerics, no
git. Literature statements are cited **from memory** unless stated otherwise; exponents and exact hypotheses may be
off. Adjacent closed write-ups used, not redone: `step5-fe-euler` (F1 Selberg class, O-FE), `step5-local-s5` (L2
rigidity, L4 blindness lemma), `step5-shifted-corr` (O7, O8 family, parity window).

**Question for this strand.** Barrier results say which combinations of ingredients are *insufficient* for a
zero-free strip, because a counterexample satisfies them. Read as meta-theorems, they give the minimal ingredient set
that a successful (Z) or (LC) mechanism must use. Is there a known unconditional mechanism that uses the whole set and
still gets more than (a) the classical region, (b) a region near σ = 1, or (c) zero density?

**Answer: no.** Every barrier below is matched by a closed family or a control already in the brief. The full
ingredient set, in degree 1, identifies `L(s+iθ,χ)` (Kaczorowski–Perelli). So a mechanism that uses all of it is a
theorem about Dirichlet L-functions, and no unconditional one of that kind is known beyond (a)/(b)/(c)/(d). **No NEW candidate.**

## 1. The barrier catalogue
Each entry lists: the class of functions it lives in; the ingredients that class keeps; what fails; and the ingredient
that is therefore forced on a mechanism.

### B1. Beurling generalized primes (EP without FE, without ℤ)
- [CITED: Diamond–Montgomery–Vorhauer, Math. Ann. 334 (2006), "Beurling primes with large oscillation" (from memory)]
  There is a Beurling system with integer counting function `N(x) = ax + O(x^θ)` for some θ < 1, and
  `ψ(x) = x + Ω(x·exp(−c√log x))`. Its zeta function `ζ_P` has infinitely many zeros with
  `σ ≥ 1 − c'/log|t|`. So from "Euler product + integers distributed with a power saving" (equivalently, `ζ_P` has a
  meromorphic continuation to `σ > θ` with a simple pole at 1 and polynomial growth), **the de la Vallée Poussin region
  is the best possible** (Landau's theorem is sharp).
- [CITED: W.-B. Zhang, Math. Ann. (2007), "Beurling primes with RH and Beurling primes with large oscillation" (from memory)]
  This refines DMV (cleaner θ, and the RH-type companions). [CITED: Broucke–Debruyne–Vindas, Adv. Math. 370 (2020),
  "Beurling integers with RH and large oscillation" (from memory)] This is the converse direction: there is a system with
  `ψ(x) = x + O(x^{1/2+ε})` (RH for `ζ_P`) and yet `N(x) − ax` oscillates with size `x·exp(−c√(log x·log log x))`.
  The two directions of the PNT ↔ integer-count dictionary are independent: neither side's regularity forces the other's.
- [CITED: Révész, density theorems for Beurling ζ (c. 2021–23) (from memory)] Zero density of the form
  `N(σ,T) ≪ T^{c(1−σ)/(1−θ)}` extends to Beurling systems. So density (c) *also* relativizes to Beurling: it is
  consistent with DMV-type zeros near σ = 1, and with any finite set of zeros.
- **Forced ingredients.** (I3) the primes are the rational primes, i.e. the ℤ-structure of `n` (for example,
  Vinogradov–Korobov beats dlVP only through Weyl–Vinogradov bounds for `Σ n^{it}`, which use that `n` runs over
  consecutive integers), and (I2) the exact FE (Beurling systems have none). Even with (I3), VK gives only (b).
- **Open gap (not a candidate).** A Beurling-type system with an exact FE, a unitary Euler product and off-line zeros
  is not known to me (from memory). Over ℕ in degree 1 it cannot exist (B5). So the "Beurling + FE" control is empty
  or open. This is a remark about controls, not a zero constraint.

### B2. Davenport–Heilbronn and S♯ \ S (FE without EP)
- [CITED: Davenport–Heilbronn 1936; Titchmarsh §10.25 (from memory)] `f = c₁L(s,χ) + c₂L(s,χ̄)` with χ mod 5 complex
  has the exact FE of an L-function of conductor 5, periodic coefficients, and zeros in σ > 1. It also has ≫ T zeros
  with `σ > 1/2 + δ` (from memory: ≍ T for each fixed δ). It has ≫ T zeros on the line (Selberg's remark; Karatsuba).
- [CITED: Bombieri–Hejhal, Duke 80 (1995) — COND GRH for the components + weak pair correlation] 100% of the zeros of
  such combinations lie on the line, yet infinitely many do not. So even "almost all zeros on the line" does not
  imply a strip. It is blind to a density-zero set of off-line zeros, which is the same blindness as (c).
- [CITED: Kaczorowski–Perelli, Acta Math. 182 (1999)] `S♯_1` consists exactly of Dirichlet-polynomial combinations
  of `L(s,χ)` with a common FE. So DH is the generic degree-1 FE-only object.
- **Forced ingredient.** (I1) the Euler product, used *nonlinearly* (through `log L` or `1/L`). Any mechanism that is
  linear in `L`, or stable under forming linear combinations with the same FE, is blind (DH control).

### B3. Epstein zeta functions with class number > 1 (FE, degree 2, no EP)
- [CITED: Potter–Titchmarsh 1935; Davenport–Heilbronn 1936 (from memory)] For positive binary forms Q with `h(D) > 1`,
  `Z_Q` has the FE of `ζ_K` (degree 2), infinitely many zeros in σ > 1, and infinitely many in `1/2 < σ < 1`. Example
  (genus theory): for D = −20, `Z_{x²+5y²} = ½[ζ(s)L(s,χ₋₂₀) + L(s,χ₋₄)L(s,χ₅)]` up to normalisation. This involves
  `L(s,χ₋₄)` itself. A mechanism that also works for `Z_Q` is ruled out.
- [CITED: Chowla–Selberg 1949; Bateman–Grosswald 1964 (from memory)] For suitable forms, `Z_Q` even has a **real**
  zero in (1/2, 1). So real-axis positivity of `L(σ,χ₋₄)` is an Euler-product fact, not an FE fact; outcome (N).
- [CITED: Ki 2005; Lagarias–Suzuki 2006 (from memory)] The two-term (Chowla–Selberg main term) truncations of `Z_Q`
  satisfy RH, with all but finitely many zeros simple. This is the *reverse* barrier: archimedean/FE-only positivity
  (de Branges, Hermite–Biehler, Pólya's Fourier-integral ξ*) proves RH for FE-shaped functions with **no arithmetic**.
  So it cannot separate `L(s,χ₋₄)` from anything with the same gamma factor (DH, Epstein). This is CLOSED: spectral /
  LP–Bochner. It forces (I1) again.
- **Forced ingredient.** Same as B2, at degree 2. Degree does not help.

### B4. Non-tempered Euler products (EP + FE, Ramanujan/(S5) violated)
- [PROVED-here, classical] Normalise the Eisenstein series `E_k` to the unitary axis. Then
  `L(s,E_k) = ζ(s + (k−1)/2)·ζ(s − (k−1)/2)` has an exact FE (s ↔ 1 − s), an Euler product of degree 2 with Satake
  parameters `p^{±(k−1)/2}`, and all its nontrivial zeros in the shifted strips
  `|Re s − (1/2 ± (k−1)/2)| < 1/2` (on the lines `Re s = 1/2 ± (k−1)/2` under RH). For k ≥ 4 these strips miss
  Re s = 1/2, so every zero is off-line unconditionally. The same holds for the Saito–Kurokawa spinor
  L-function `ζ(s−1/2)ζ(s+1/2)L(s,f)`, which is a genuine cuspidal automorphic object on GSp(4) [CITED: Saito–Kurokawa
  lift; from memory]. The zeros of its ζ-factors lie in the open strips
  −1/2 < Re s < 1/2 and 1/2 < Re s < 3/2, never on Re s = 1/2 (on Re s = 0 and Re s = 1 under RH).
- O-FE (closed, `step5-fe-euler` F1 §2) is the degree-1, conductor-4p² version, with *bounded* coefficients (S4) but
  θ = β₀ > 1/2. L2.1 (`step5-local-s5`) shows that θ = 1/2 is sharp via `ζ(s)(1 − p^{1/2−s})`.
- **Forced ingredient.** (I1′) the **quantitative unitary bound at every single prime**, `|α_p| ≤ 1` (for χ₋₄:
  `α_p = χ₋₄(p) ∈ {0, ±1}`), i.e. (S5) with θ < 1/2. Averages over p, statements up to finitely many Euler factors, and
  statements valid on σ ≥ σ₁ > θ are blind (L4 blindness lemma). Bounded coefficients (S4) alone do not suffice.
- [CITED: Saias–Weingartner, Acta Arith. (2009) (from memory)] A Dirichlet series with periodic coefficients and no
  zeros in σ > 1 is `P(s)·L(s,χ)` with `P` a Dirichlet polynomial. Hence, within "periodic coefficients + FE + zero-free
  on σ > 1", the only deformations of `L(s,χ₋₄)` are exactly the O-FE / L4 family `L·P`. They are removed only by (I1′).
  So B2 and B4 together are **exhaustive** in the periodic degree-1 world: one control for "no EP" (DH) and one for
  "EP with a non-unitary factor" (O-FE).

### B5. Degree-1 classification (the ingredient set is complete)
- [CITED: Kaczorowski–Perelli, Acta Math. 182 (1999); Conrey–Ghosh, Duke 72 (1993) for degree < 1 (from memory)]
  `S_1 = {ζ(s+iθ), L(s+iθ,χ) : χ primitive}`. With conductor 4 and parity fixed: an ordinary Dirichlet series over ℕ,
  the exact FE with `Γ((s+1)/2)`, conductor 4, root number 1, and (S5) at every prime pin down `F = L(s,χ₋₄)`.
- **Meta-consequence.** There is **no counterexample** inside the full ingredient set. So no further barrier of the
  DH/Epstein/Beurling type can exist there. But this also means the barrier catalogue is finished: an "axiomatic strip
  theorem" from (I1′)+(I2)+(I3) in degree 1 is *literally* quasi-GRH for Dirichlet L (F1 §4), which is open.
- Imprimitive characters (and non-primitive Hecke characters): `L(s,χ_imp) = L(s,χ*)∏_{p|m}(1 − χ*(p)p^{−s})`. The extra
  zeros lie on σ = 0 and the FE fails in standard form. This is harmless, so it is not a control. It shows only that
  (I2) has to be the *primitive* FE.

### B6. Parity barrier and pretentious fakes (EP + ℤ + |f| ≤ 1, no FE)
- [CITED: Selberg's parity principle; Bombieri, asymptotic sieve (1976); Friedlander–Iwaniec, *Opera de Cribro* (2010)]
  Sieve axioms (type I level of distribution) cannot tell λ from −λ-twisted weights. Closed: sieve.
- O7 (fake χ; `step5-shifted-corr` s1 §) and the O8 family are 1-bounded multiplicative functions on ℤ with planted zeros.
  They satisfy every statement about general bounded multiplicative f (Halász, Matomäki–Radziwiłł, Tao's averaged
  Chowla): these are CLOSED (pretentious, Möbius/Liouville). The parity window `[x^{2β₀−1}, x^{β₀})` in single shifted
  correlations (F4) is the only place where such fakes differ, and no unconditional estimate there is known.
- **Forced ingredient.** (I4) the exact values `a(p) = χ₋₄(p)`, used through the FE (periodicity mod 4 on the
  archimedean side), not only `|a(p)| ≤ 1` or statistical pretentiousness.

### B7. Finite-exception blindness (what the *conclusion* must look like)
- O8c plants a pair of zeros. DMV plants zeros near σ = 1. Bombieri–Hejhal allows a density-zero off-line set. Révész
  extends density to Beurling. So any conclusion that is a **count** (N(σ,T) = o(T), a positive proportion on the
  line, or 100% on the line) is blind to finitely many zeros: that is (c), or (N) for statements about zeros on the line.
- **Forced form.** (I5) the conclusion must be pointwise (`L(ρ) ≠ 0` for each ρ in a region), or for (LC) a
  positivity valid uniformly in the Pick window. It cannot be a statistic.

### B8. Conditional implications between zero hypotheses (no unconditional content)
- [CITED: Sarnak–Zaharescu, Duke Math. J. 111 (2002), "Some remarks on Landau–Siegel zeros" (from memory)] If every `L(s,χ_D)`
  has all its nontrivial zeros either on the line or real, then there are no Landau–Siegel zeros (effective bound
  `h(D) ≫ D^{1/2}/log D`-type; exact form from memory). This is [COND]: it trades one zero hypothesis for another.
- [CITED: Conrey–Iwaniec, Acta Arith. 103 (2002), spacing of zeros ⇒ class numbers (from memory)] A small-gap hypothesis excludes
  Siegel zeros; [COND]. Both concern real exceptional zeros of varying χ. For the fixed χ₋₄ there is no Siegel problem
  (`L(σ,χ₋₄) > 0`, elementary). They are (N) for (Z).
- [CITED: Conrey–X.-J. Li, IMRN (2000), "A note on some positivity conditions related to zeta and L-functions" (from memory)]
  de Branges' positivity condition (which would imply RH) is **false** for ζ and for Dirichlet L-functions. This is a
  barrier for (LC)-type strategies: a natural, α-uniform Hilbert-space positivity can fail outright even though RH may be
  true. It matches the brief's (LC) obstruction, where a constant-K weakening of Pick is still ≡ GRH. CLOSED: spectral /
  counterterm.
- [CITED: Bombieri, Clay problem description (2000); Bombieri, "Remarks on Weil's quadratic functional…", Rend. Lincei
  (2000) (from memory)] Bombieri's remarks are that DH and Epstein show the Euler product is indispensable, and that Weil
  positivity is provable on small support (Yoshida 1992). That is CLOSED: LP/Bochner/Weil, outcome (d).
- [CITED: Conrey–Ghosh remarks (from memory; exact paper uncertain — possibly "Remarks on the generalized Lindelöf
  hypothesis", Funct. Approx. 36 (2006))] As I recall, they show that conductor-aspect Lindelöf-type uniformity is delicate
  in S♯ without EP. No zero content; (N).

### B9. Robustness / "relativization" (Tao's heuristic barrier)
- [CITED: T. Tao, blog posts on why RH is hard / Siegel zeros (2007–2015) (from memory); heuristic, not a theorem]
  A proof must be *non-robust*. It must fail for (i) FE-only perturbations (DH), (ii) EP-only perturbations (Beurling,
  O7), (iii) local perturbations at one prime (O-FE), and (iv) perturbations of finitely many zeros (O8c). Most analytic
  tools are stable under all of these (convexity, Phragmén–Lindelöf, Jensen, mean values, large sieve). Only tools whose
  validity *breaks* under each perturbation can carry zero content.

## 2. The required ingredient set (structural frame for the census)
A mechanism gives (Z) beyond (a)/(b)/(c) or gives (LC) only if **all** of the following hold:

| # | Ingredient | Control it defeats | Barrier |
| --- | --- | --- | --- |
| I1 | Euler product, used nonlinearly (`log L`, `1/L`, `L′/L`) | DH, Epstein h > 1, linear combinations | B2, B3 |
| I1′ | Unitary local factor at **every** prime, `|α_p| ≤ 1` (θ < 1/2), used quantitatively at each p, not averaged | O-FE, Eisenstein / Saito–Kurokawa, `ζ(s)(1−p^{1/2−s})` | B4, L4 |
| I2 | Exact primitive FE (`Γ((s+1)/2)`, conductor 4, ε = 1), used in the strip, not just to reflect σ > 1 | Beurling, O7, O8/O8′/O8c | B1, B5, B6 |
| I3 | Dirichlet series over ℕ (rational primes, additive structure of ℤ) | Beurling (DMV: dlVP sharp without it) | B1 |
| I4 | Exact coefficient values χ₋₄(p), not only |a(p)| ≤ 1 or pretentious statistics | O7, O8 (parity) | B6 |
| I5 | Pointwise conclusion (one zero at a time), not a count | O8c, DMV, Bombieri–Hejhal | B7 |
| I6 | (LC only) a positivity that survives the signed residues of 1/L′ at an off-line zero, with no zero-free half-plane assumed | planted-zero 1/L poles (O8 family) | brief, B8 (Conrey–Li) |

Degree 1 is not an extra ingredient: given I1′+I2+I3, degree 1 and conductor 4 *identify* L(s,χ₋₄) (B5).

## 3. Which known unconditional mechanisms use all of I1–I5?

| Mechanism | I1 | I1′ | I2 | I3 | I4 | I5 | Outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| dlVP / Landau / Stechkin / Siegel / Goldfeld lemma | yes | blind (σ > 1 perturbation) | via convexity only | no | partly | yes | (a) |
| Vinogradov–Korobov | yes | blind | no | yes | yes | yes | (b) |
| Deuring–Heilbronn, Linnik repulsion, log-free density | yes | partly | yes | yes | yes | no | (b)/(c), CLOSED |
| Zero density (Ingham … Guth–Maynard; KP in S) | yes (mollifier) | yes | yes | yes | yes | **no** | (c) |
| Levinson–Conrey positive proportion | yes | yes | **yes** (Levinson's ξ′) | yes | yes | **no** | (c)/(N) |
| KP classification, converse theorems | yes | yes | yes | yes | yes | — | (N): no zero content |
| Weil positivity at restricted support | yes | blind beyond support | yes | yes | yes | yes | (d) |
| Finite-height verification (Platt, Turing) | yes | yes | yes | yes | yes | yes | (d) |
| Sarnak–Zaharescu, Conrey–Iwaniec | yes | yes | yes | yes | yes | yes | [COND] |
| Bombieri–Hejhal | yes | yes | yes | yes | yes | no | [COND], (c) |

**Finding.** The only unconditional mechanisms that use every ingredient I1–I4 jointly are: zero density and
Levinson–Conrey, which fail I5; classification, which has no zero content; and finite verification, which is (d). None
satisfies I5 on an unbounded region below σ = 1 − c/log. The mechanisms that satisfy I5 unconditionally (dlVP, VK) fail
I1′ or I2 in the strip: they are valid for the Beurling / O-FE classes up to bounded perturbation, so DMV caps them at
(a), and (b) with I3. This is the structural reason the census keeps returning (a)/(b)/(c)/(d).

## 4. Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
| --- | --- | --- | --- | --- |
| Beurling EP + integer count (DMV, Zhang, BDV) | dlVP region, sharp in the class [CITED DMV 2006, from memory] | (a) | Beurling (by construction), O7, O-FE | no FE, no ℤ: I2, I3 missing |
| Beurling density (Révész) | N(σ,T) ≪ T^{c(1−σ)/(1−θ)} [CITED, from memory] | (c) | Beurling with finitely many planted zeros, O8c | count: I5 missing |
| DH / S♯_1 classification | S♯_1 = Dirichlet-polynomial combos of L(s,χ) [CITED KP 1999] | (N) | — (it is a description of the controls) | no zero content |
| Epstein h > 1 (incl. real zeros) | off-line and real zeros exist [CITED Potter–Titchmarsh, Chowla–Selberg] | (N) barrier | — | shows I1 is needed |
| Ki / Lagarias–Suzuki / Pólya ξ* | RH for FE-only truncations [CITED, from memory] | (N), CLOSED: spectral/LP | would apply to DH-shaped objects | no arithmetic: I1 missing |
| Eisenstein / Saito–Kurokawa / O-FE | EP + FE with off-line zeros when θ ≥ 1/2 [PROVED-here, classical] | (N) barrier | — | shows I1′ is needed |
| Saias–Weingartner | periodic + zero-free on σ > 1 ⇒ P·L(s,χ) [CITED 2009, from memory] | (N) | O-FE (it is exactly P·L) | σ > 1 only |
| KP degree-1 classification | S_1 = {L(s+iθ,χ)} [CITED KP 1999] | (N) | none (identifies L) | structural, no zero content |
| Parity / pretentious | sieve and bounded-multiplicative averages [CITED] | CLOSED: sieve, pretentious | O7, O8 | I2, I4 unused |
| Bombieri–Hejhal | 100% on line for combos [COND GRH] | [COND], (c) | DH (by design) | conditional; count |
| Sarnak–Zaharescu | (line-or-real zeros) ⇒ no Siegel zeros [COND] | [COND] / (N) | — | conditional; real zeros only |
| Conrey–Iwaniec | small gaps ⇒ no Siegel zeros [COND] | [COND] / (N) | — | conditional |
| Conrey–Li | de Branges positivity fails for ζ, L(s,χ) [CITED 2000, from memory] | (N) barrier for (LC) | — | rules out a positivity route |
| Bombieri's remarks / Yoshida | Weil positivity on small support [CITED] | (d), CLOSED: LP/Weil | O-FE below support log p | finite support |
| Conrey–Ghosh remarks | Lindelöf-type uniformity in S♯ (uncertain) [CITED, from memory] | (N) | DH-type | no zero content |
| Tao robustness heuristic | a proof must break under DH / Beurling / O-FE / O8c perturbations [heuristic] | frame only | — | not a theorem |

**Conclusion.** The barriers give a complete ingredient frame, I1–I6. In degree 1 the ingredient set has no
counterexample: it identifies L(s,χ₋₄). No known unconditional mechanism uses I1–I4 *and* yields a pointwise (I5)
constraint below the (a)/(b) regions, and none supplies I6. **No NEW candidate.** The strand stops here.
