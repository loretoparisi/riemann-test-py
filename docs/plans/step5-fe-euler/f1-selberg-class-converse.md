# F1: the Selberg class and structural / converse theorems (scout, NEGATIVE)

Research-scout note, 1 Jan 2027. This is theory only: no Lean change, no PR. Citations marked "[from memory]" were not
re-checked against the source, and their exact exponents or hypotheses may be off.

**Question.** Is there a known unconditional estimate that uses both (i) the Euler product with unitary local factors at
every prime and (ii) the functional equation (or periodicity) of `L(s,χ)`, and that gives a power saving on the Λ/μ side
constraining zeros with `Re s ≤ 1 − δ`? To count, it must not be a closed type A/B/E bound, and it must fail for DH,
O7, O8/O8′/O8″/O8c and Beurling systems.

**Answer: no.** The Selberg-class theory is where "Euler product + FE" is studied axiomatically. Its theorems fall into
three groups:
- structural: identification, classification and converse theorems, which say nothing about zeros;
- results near `σ = 1` or zero-density results, (b) and (c);
- conditional or GRH-equivalent results, (e).

One new control, **O-FE** (§2), shows that multiplicativity, periodicity, the exact FE, real-axis positivity on `(−1, ∞)`
and even the Ramanujan bound (S4) (its coefficients are bounded) still permit a vertical line of zeros at any
`Re s = β₀ < 1`. What excludes it is only the quantitative local axiom (S5), `θ < 1/2`, at the single prime involved.

## 0. The class and its axioms
`S` (Selberg 1989, [PROVED-lit] definitions; surveys: Kaczorowski–Perelli, *The Selberg class: a survey*, 1999;
Perelli, *A survey of the Selberg class of L-functions I, II*, 2004–05; Kaczorowski, *Axiomatic theory of L-functions:
the Selberg class*, CIME 2006 [from memory]).
- (S1) `F = Σ a(n)n^{-s}` converges absolutely on `σ > 1`.
- (S2) `(s−1)^m F(s)` is entire of finite order.
- (S3) FE: `Φ(s) = Q^s ∏_j Γ(λ_j s + μ_j) F(s)` satisfies `Φ(s) = ω \bar Φ(1−s)`, with `λ_j > 0`, `Re μ_j ≥ 0`, `|ω| = 1`.
- (S4) Ramanujan: `a(n) ≪ n^ε`.
- (S5) Euler product: `log F = Σ b(n)n^{-s}`, with `b` supported on prime powers and `b(n) ≪ n^θ` for some `θ < 1/2`.

`S#` is the class defined by (S1)–(S3) alone. The degree is `d_F = 2Σλ_j`. DH and Epstein zeta functions with class
number `> 1` lie in `S#_1` or `S#_2`, not in `S`.

**Remark (unitarity).** For a polynomial Euler product `F_p = ∏_{j≤k}(1 − α_j(p)p^{-s})^{-1}`, (S4) forces `|α_j(p)| ≤ 1`.
- The reason: `a(p^m) = h_m(α)` is the complete homogeneous symmetric polynomial in the `α_j`.
- Since `Σ_m h_m X^m = ∏(1 − α_j X)^{-1}` has no numerator to cancel a pole, Cauchy–Hadamard gives `limsup |a(p^m)|^{1/m} = max_j |α_j|`.
- So `max_j |α_j| ≤ p^ε` for every ε.

The remark needs the local factor to be the reciprocal of a polynomial. If the factor has a numerator, as in O-FE (§2),
where `α, β` with `|α|, |β| > 1` are roots of a numerator, the coefficients can stay bounded and (S4) says nothing about
them. Then only (S5) sees them. In this sense (S4) + (S5), and (S5) in particular, is the axiomatic form of ingredient (i).

## 1. Survey: what Euler product + FE force

| # | Result | Status | Ingredients | Constrains `Re ρ ≤ 1−δ`? | Class |
| --- | --- | --- | --- | --- | --- |
| 1 | Hamburger (1921) / Bochner (1951) converse | PROVED-lit | FE of ζ-type + growth; no EP | no (identifies `F = cζ`) | escapes controls, no zero info |
| 2 | Hecke (1936), Weil (1967), JPSS/Cogdell–PS converse theorems | PROVED-lit | FE of many twists + growth | no (gives automorphy) | structural |
| 3 | `S_0 = {1}`, no degree in `(0,1)` (Richert 1957 partial; Conrey–Ghosh 1993; Kaczorowski–Perelli 1999) | PROVED-lit | FE (+ growth); in `S#` too | no | structural |
| 4 | `S_1 = {ζ(s+iθ), L(s+iθ,χ)}`; `S#_1` = Dirichlet-polynomial combinations of `L(s,χ)` (KP, Acta Math. 182, 1999) | PROVED-lit | FE + EP (multiplicativity only) | no | structural |
| 5 | No degree in `(1,2)` (KP, Ann. of Math. 173, 2011) | PROVED-lit | FE, nonlinear twists | no | structural |
| 6 | Strong multiplicity one in `S` (Murty–Murty 1994) [from memory] | PROVED-lit | EP + FE | no | structural |
| 7 | Riemann–von Mangoldt `N_F(T) = (d_F/2π) T log T + O(T)` | PROVED-lit | FE + growth (valid in `S#`) | counts all zeros, not their location | structural |
| 8 | `F(1+it) ≠ 0` and PNT `ψ_F(x) ~ m_F x` | PROVED-lit only under extra hypotheses (polynomial EP + a normality / weak-SOC condition; KP 2003) [from memory]; OPEN in general `S` | EP + mean-square prime condition | no | (b), not even known axiomatically |
| 9 | dlVP-type region `σ > 1 − c/log(q_F(|t|+2))` in `S` | COND: needs `F×F̄` (Rankin–Selberg) in the class, or `F` automorphic [from memory] | EP + auxiliary `F×F̄` | no | (b) |
| 10 | Zero density `N_F(σ,T) ≪ T^{c(d_F)(1−σ)+ε}` (KP, *Acta Arith.* 2003-ish) [from memory; exponent uncertain] | PROVED-lit | (S4) + mollifier `μ_F ≪ n^ε` (needs (S5)) + FE / mean values | quantitative only | (c) |
| 11 | Selberg orthonormality conjecture (SOC) `Σ_{p≤x} a_F(p)\bar a_G(p)/p = δ_{FG} log log x + O(1)` | CONJ in `S`; PROVED-lit for automorphic `GL_n × GL_m` via Rankin–Selberg (Liu–Wang–Ye 2005, under Hypothesis H, known for small `n`) [from memory] | EP | no: it is a log-scale statement at `σ = 1` | (b)-strength |
| 12 | Murty (1994): SOC ⇒ unique factorisation in `S` and Artin holomorphy | COND (on SOC) | EP + FE | no | structural |
| 13 | Bombieri–Hejhal (1995): 100% of the zeros of `Σ c_j F_j` (same FE) lie on `σ = 1/2` | COND (GRH for each `F_j`, weak SOC, a density hypothesis) | FE + EP of the `F_j` | yes, but assumes GRH | (e) |
| 14 | Zeros of linear combinations in `σ > 1`: Saias–Weingartner 2009 (periodic coefficients), Booker–Thorne 2014 (automorphic), Righetti (`S`) [from memory] | PROVED-lit | EP failure ⇔ zeros in `σ > 1` | no: only `σ > 1` | escapes controls, no strip info |
| 15 | Universality in `S` (Steuding 2007, Nagoshi–Steuding 2010, under normality / SOC-type hypotheses) [from memory] | PROVED-lit (COND on class hypotheses) | EP statistics in `1/2 < σ < 1` | no: targets must be zero-free | structural / statistical |
| 16 | Bagchi-type "RH ⇔ strong recurrence", Li / Weil positivity criteria in `S` (Smajlović 2010, Omar–Mazhouda) | PROVED-lit equivalences | EP + FE | yes, but as equivalent reformulations | (e) |
| 17 | Ω-results `ψ_F(x) − m_F x = Ω(x^{1/2−ε})` (Schmidt / Landau type, KP) [from memory] | PROVED-lit | FE + explicit formula | lower bounds only | matches repo §8.2 |
| 18 | Hardy-type "infinitely many zeros on `σ = 1/2`" for every `F ∈ S` | OPEN for `d_F ≥ 3` [from memory]; proved for `d ≤ 2` automorphic | FE + EP | no | — |

Notes on the rows that matter:
- **Rows 3–5: the degree classification.** These are the deepest unconditional theorems that use FE and EP together.
  - They work through the analytic properties of the standard and nonlinear twists `F(s,α) = Σ a(n) e(−n^{1/d}α) n^{-s}`: their poles and the "spectrum".
  - FE is used via Mellin–Barnes and hypergeometric transforms.
  - EP enters only algebraically. It forces the multiplicative combination in `S#_1` to collapse to a single `L(s,χ)`.
  - No step controls `F` in `0 < σ < 1` pointwise from below. Their output is a list of functions, not zero-free sets.
- **Row 4 is decisive for the question.** Since `S_1` is exactly the set of shifted Dirichlet L-functions, the statement
  "every degree-1 `F ∈ S` has no zeros in `σ > 1−δ`" is literally quasi-GRH for all Dirichlet L-functions.
  - The axiomatic route therefore has **no more information** than the concrete one in degree 1.
  - Any abstract "EP + FE ⇒ strip" theorem restricted to `d = 1` would be a proof of quasi-GRH for `χ₋₄`, so it is as open as the original problem.
- **Row 8.** Even non-vanishing on `σ = 1` is not known from (S1)–(S5) alone.
  - The classical proof (3-4-1 / Mertens) needs the auxiliary functions `L(s,χ²)` or `F×F̄`. These are arithmetic inputs beyond the axioms.
  - Hence the axioms are strictly weaker than arithmetic even at `σ = 1`, and no strip result can come from them alone.
- **Row 10 is the one that separates DH.**
  - For DH, Voronin and Kaczorowski–Kulas (2007) [from memory] give `N_DH(σ₁,σ₂;T) ≍ T` for `1/2 < σ₁ < σ₂ < 1`. So a density bound `o(T)` fails for DH, and the proof must use EP.
  - It does, through `1/F` having coefficients `≪ n^ε` on `σ > 1`: a `σ > 1` fact.
  - But the output is quantitative. Finitely many zeros, or `o(T)` zeros, off the line are compatible with it.
  - So it cannot be converted into a qualitative strip, in the sense of repo §8.1 "zero-density theorems: quantitative, while Landau's output is qualitative".
- **Row 14.** It says that the failure of EP shows up as zeros in `σ > 1`. Its contrapositive for EP functions ("no zeros in `σ > 1`") is trivial. It explains why DH is excluded from `S`, but says nothing in the strip.

## 2. New control O-FE (local-factor control, with exact FE) [PROVED-here, elementary; folklore]
Fix a prime `p ∤ 4` and `β₀ ∈ (1/2, 1)`. Put `α = −p^{β₀}` and `β = −p^{1−β₀}`, so that `αβ = p`. Define

  `G(s) = L(s,χ₋₄) · P(p^{-s})`, where `P(X) = (1 − αX)(1 − βX) = 1 − (α+β)X + pX²`.

- **Exact FE.** `P(p^{-(1−s)}) = p^{2s−1} P(p^{-s})`, by comparing coefficients. So
  `Λ_G(s) = (36/π)^{(s+1)/2} Γ((s+1)/2) G(s)` (for `p = 3`) satisfies `Λ_G(s) = Λ_G(1−s)`.
  - Numerically, `|Λ_G(s)/Λ_G(1−s) − 1| ≤ 4·10^{-31}` at `s = 0.3+2.7i`, `0.9−11.2i` and `1.7+0.4i` (mpmath, 30 digits, `β₀ = 0.8`).
- **Arithmetic.** The coefficients `g = χ₋₄ * c`, with `c` supported on `{1, p, p²}`, are multiplicative and periodic mod `4p²`.
  `G` is entire of order 1, in `S#_1` (degree 1, conductor `4p²`).
- **Euler product.** `G` has an Euler product in which every local factor is unitary except the one at `p`, which is
  `P(p^{-s})/(1 − χ₋₄(p)p^{-s})`. Its non-unitary roots `α, β` (`|α| = p^{β₀} > 1`) are roots of a numerator.
  - (S4) **holds**: `g` is periodic mod `4p²`, hence bounded. For `p = 3`, `β₀ = 0.8`:
    `g(3^m) = 2.654, 0.346, −0.346, 0.346, …` for `m = 1, 2, 3, 4, …`.
  - (S5) **fails**: `b(p^m) = b_χ(p^m) − (α^m + β^m)/m`, so `|b(p^m)| ≍ p^{mβ₀}/m`, with `θ = β₀ > 1/2`.
  - So O-FE is a stronger control than a Ramanujan violation: bounded coefficients alone do not exclude it.
- **Zeros.** `G` has zeros on the vertical lines `Re s = β₀` and `Re s = 1 − β₀`, at `s = β₀ + iπ(2k+1)/log p`.
  - At `k = 0` (`β₀ = 0.8`, `p = 3`): `|P| ≈ 6·10^{-32}` and `|L| ≈ 1.33`.
  - There is **no real zero in `(−1, ∞)`**: `P(p^{-σ}) = (1 + p^{β₀−σ})(1 + p^{1−β₀−σ}) > 0` for every real `σ`, and
    `L(σ,χ₋₄) > 0` on `(−1, ∞)`. So `G(σ) > 0` on `(−1, ∞)`, and real-axis positivity holds there, as for O8c. The only
    real zeros of `G` are the trivial zeros `−1, −3, …` of `L(s,χ₋₄)`; the completed `Λ_G` has no real zero.
- **Λ side.** `Λ_G(p^m) = Λχ₋₄(p^m) − log p · (α^m + β^m)` at the powers of `p`, and `Λ_G = Λχ₋₄` elsewhere, so
  `|Λ_G(n)| ≤ Λ(n)` except on the powers of the single prime `p`.
  - For every `x` there are only finitely many exceptional `n ≤ x`, about `log x`, but their weight there is `≍ x^{β₀}`.
  - So `ψ_G(x) = ψ(x,χ₋₄) + O(x^{β₀})` with an oscillating `x^{β₀}` term. A power saving below `x^{β₀}` detects it, which is type A, as it should be.

**Consequence.** O-FE satisfies everything DH satisfies, and in addition multiplicativity, a (non-unitary) Euler product,
periodicity and real-axis positivity. It also satisfies everything `L(s,χ₋₄)` satisfies "away from one prime".

An escaping input must therefore use the local axiom at each individual prime, quantitatively: every Euler factor is
`1/∏_j(1 − α_j(p)p^{-s})` with `|α_j(p)| ≤ 1` (equivalently, Λ-coefficients `≪ p^{mθ}` with `θ < 1/2`).
- Bounded coefficients alone (Ramanujan, (S4)) do not exclude O-FE.
- It cannot be an asymptotic or averaged statement over `p → ∞`: those are blind to one prime.
- It cannot be a statement "up to finitely many Euler factors".
- This refines the S4 verdict: the FE does not distinguish O-FE from `L(s,χ₋₄)`. Only (S5) does; (S4) does not.
- This is exactly why `S` insists on `θ < 1/2`. Then every local factor is zero-free on `σ > θ`, and the planted local zeros are forced into `σ ≤ θ < 1/2`. But that is a statement about local factors only.

## 3. Checks against the controls
| Result | DH | O7 | O8 / O8′ / O8″ / O8c | O-FE | Beurling | Outcome |
| --- | --- | --- | --- | --- | --- | --- |
| Degree classification, converse (rows 1–6) | fails or is excluded (DH is in `S#_1 \ S`) | n/a (no FE) | n/a (no FE) | n/a: O-FE is not in `S` ((S5) fails; (S4) holds) | n/a | escapes, but yields no zero constraint |
| σ = 1 non-vanishing, regions (rows 8–9) | DH has zeros in `σ > 1` | holds for O7 on `σ = 1` | holds | holds | holds (BDV) | (a)/(b) |
| Zero density (row 10) | **fails** for DH | n/a | holds (a single planted zero, or a planted pair) | **fails** (`≈ T log p/π ≍ T` zeros with `|γ| ≤ T` on `Re s = β₀`, i.e. `T log p/(2π)` with `0 < γ ≤ T`) | holds for DMV/BDV (Révész) | (c); blind to finitely many zeros |
| SOC (row 11) | n/a | holds (`D(f,χ₋₄) < ∞`) | holds | holds (one prime) | holds (Beurling analogue) | (b) |
| Bombieri–Hejhal, Li / Weil, Bagchi (13, 16) | — | — | — | — | — | (e) |
| Linear combinations in `σ > 1` (14) | detects DH | no | no | no | no | `σ > 1` only |

Remark on O-FE and zero density. O-FE has `≍ T` zeros on `Re s = β₀` up to height `T`, so a density bound with
`N(σ,T) = o(T)` at `σ = β₀` would exclude it.
- The Selberg-class density theorem does not apply, because O-FE violates (S5) (it satisfies (S4)).
- And a Landau-type qualitative conclusion would still need the bound at every `β₀`. It gives at most (c) for genuine `S` members.
- Density theorems therefore separate DH and O-FE from `S`, but not the single-zero controls (O8′, O8c).
- Those controls, in turn, are not in `S`. What matters is that the conclusion of a density theorem is consistent with
  finitely many exceptional zeros, so it cannot yield `ZeroFreeRe`.

## 4. Is there any theorem "Euler product + FE ⇒ no zeros in `σ > 1 − δ`"?
**No** [PROVED-lit absence to the best of my knowledge; the statement itself is CONJ: the GRH for `S` (Selberg) implies it with `δ = 1/2`].

Why DH-type counterexamples do not apply:
- DH, Epstein zetas with `h > 1`, and in general all of `S# \ S` at degree 1, are nontrivial Dirichlet-polynomial combinations of L-functions (row 4).
- They violate EP already at `σ > 1`: they have zeros there (row 14). So `S` rules them out by a `σ > 1` test.
- They prove only that the FE alone does not imply a strip.
- The analogous witness for "EP alone" is O7, or Beurling systems with `β_k → 1` (DMV 2006, BDV 2020).
- The witness for "FE + multiplicative EP with one non-unitary factor" is O-FE. It shows that the unitarity/θ axiom is what carries the content.
- No witness inside `S` is known. Selberg's conjecture is that none exists.

Why the question is open. Neither axiom controls `|F|` from below in `0 < σ < 1`:
1. **EP** gives lower bounds only where the Euler product converges absolutely, on `σ > 1`. In the strip it survives only
   in mean (Bohr–Landau, Carlson mean squares) or statistically (universality, row 15).
   - Universality makes the strip look like random Euler products with independent unitary phases.
   - These are almost surely zero-free on `σ > 1/2` (Bagchi). This is the heuristic for GRH, but there is no deterministic transfer.
2. **FE** reflects `σ > 1` onto `σ < 0`. Phragmén–Lindelöf interpolates upper bounds (convexity) across the strip, never
   lower bounds, and never zero-freeness.
3. The only known mechanisms that turn EP positivity into zero-freeness are the de la Vallée Poussin / Landau one-sided
   log-derivative arguments.
   - Their reach is governed by the one-sided error term, so they are type A/B/E (repo §8.1).
   - At log-power accuracy they give only (a)/(b).
4. By row 4, in degree 1 the axioms pin down `L(s,χ)` exactly. So an axiomatic strip theorem is neither easier nor
   harder than quasi-GRH itself. Higher degrees only add cases.

## 5. VERDICT
**NEGATIVE.** No known unconditional Selberg-class or converse-theorem result gives a power-saving, Λ/μ-side constraint on
zeros with `Re s ≤ 1 − δ` that fails for the controls.
- **Structural theorems** escape every control: Hamburger/Bochner, Hecke/Weil/JPSS, Conrey–Ghosh, Kaczorowski–Perelli
  `d ∉ (0,1) ∪ (1,2)`, `S_1` classification, strong multiplicity one, Murty's SOC ⇒ Artin. But they carry no zero
  information. In degree 1 they show that the axioms are equivalent to `L(s,χ)` itself, so there is no abstract shortcut.
- **σ = 1 results** are (a)/(b). In full `S` they are not even unconditional: they need polynomial EP + normality/SOC,
  or `F×F̄`.
- **Zero density in `S`** (c) is the one analytic result that uses EP and FE jointly and fails for DH and O-FE. It is
  quantitative, so it is compatible with finitely many exceptional zeros and cannot give `ZeroFreeRe`.
- **Bombieri–Hejhal, Li/Weil positivity, Bagchi recurrence** are COND or GRH-equivalent (e).
- **New control O-FE** (§2): exact FE + multiplicativity + periodicity + bounded coefficients (S4) + real-axis positivity on `(−1, ∞)` + a vertical line of zeros
  at `Re s = β₀`. It shows that the only ingredient separating `L(s,χ₋₄)` from a counterexample is the **quantitative unitary
  bound at each individual prime**. Statements averaged over primes, or holding "up to finitely many Euler factors", are blind to it.

**Candidate that might escape: none with zero content.** The nearest is a hypothetical "density ⇒ qualitative"
upgrade of row 10, for example a density bound with a `T`-uniform constant forcing `N(σ,T) = 0`. No such result is known; it is
type (e) in strength. The degree-classification machinery (nonlinear twists) is the only unconditional joint use of
EP + FE that genuinely goes beyond either axiom alone. Its output is structural, and I see no route from it to zeros.
