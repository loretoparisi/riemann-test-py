# V2: limit distributions of log L(σ+it, χ₋₄) and a-points (Bohr–Jessen family)

Strand V2 of the Step 5 value-distribution scout (see `BRIEF.md`). Research evidence only. It is not progress on
`PickHypF` or on GRH. No Lean was used. Literature is cited from memory and flagged. Numbers are uncertified floats:
script `/workspace/claude-loop/scripts-v2/valdist_v2.py` (with `fastL.py`), log `/workspace/claude-loop/logs/valdist-v2-bohr-jessen.log`.
The earlier uses of Bohr–Jessen are not redone here: the mollifier/DH use is in `f2-moments-mollifiers-density.md`,
and the B² positivity in `bochner_pd.md` (verdict BLIND).

## 1. The theorems and where zero density enters

- **Bohr–Jessen 1930/32; Jessen–Wintner 1935** [CITED, from memory]. Fix σ > 1/2. Define log L(σ+it) by continuation
  from +∞ along the horizontal line (t ≠ γ for zeros with β ≥ σ). Then (1/T)·meas{t ≤ T : log L(σ+it) ∈ E} → P(log L(σ,X) ∈ E).
  Here L(σ,X) = ∏_p (1 − χ(p)X_p p^{−σ})^{−1}, with the X_p i.i.d. uniform on the unit circle.
  - The limit law is a convolution of infinitely many "circle" laws. It has a C^∞ density F_σ on C.
  - For 1/2 < σ ≤ 1 the support is all of C, because Σ p^{−σ} = ∞.
  - Strict positivity of F_σ everywhere is believed true and plausible from the convolution structure, but I do not
    have a reference I trust [CONJ / from memory].
  - **Zero density is an input.** Proofs approximate log L by log L_N, the truncated Euler product, in mean square.
    They must discard t-intervals of bounded length around zeros with β > σ − ε. The discarded measure is o(T) only
    because N(σ−ε, T) = o(T) (Bohr–Landau / Carlson). Without density, log L is not even B²-close to log L_N.
- **Borchsenius–Jessen 1948** [CITED, from memory]. For a ≠ 0 and 1/2 < σ₁ < σ₂ < 1:
  N_a(σ₁,σ₂,T) = c_a T + o(T), with c_a = (φ_a′(σ₂) − φ_a′(σ₁))/2π and φ_a(σ) = E log|L(σ,X) − a|. The Jensen function
  φ_a is convex, and c_a > 0 for a ≠ 0.
  - This is Jessen's theory of almost periodic functions in strips, applied through the B²-almost periodicity of
    log L. So it inherits the density input above.
  - At a = 0: φ₀(σ) = E log|L(σ,X)| = 0, because E log(1 − χ(p)X_p p^{−σ}) = 0. So φ₀ is linear and c₀ = 0.
  - This is *equivalent* to N(σ₁,σ₂,T) = o(T), by Littlewood's lemma, which gives
    ∫_{σ₁}^{σ₂} N(u,T) du = (1/2π)∫_0^T log|L(σ₁+it)| dt − … + O(log T).
- **Bagchi 1981 random model** [CITED, from memory]. τ ↦ L(s+iτ) converges weakly in H(K), the analytic functions on a
  compact K inside the strip, to L(s,X). This needs only the mean square of L, not density.
  - L(s,X) = exp(Σ random series) is a.s. zero-free on the whole strip.
  - The set {f : f has a zero in K} is closed in H(K). By the portmanteau theorem, the fraction of τ ≤ T for which
    L has a zero in K + iτ tends to ≤ P(L(·,X) has a zero in K) = 0.
  - (Reviewer, 02 Jan) This τ-fraction bound alone gives only N ≪ o(T)·log T (a unit box can hold ≪ log T zeros). To
    get o(T) one adds uniform integrability of the zero count: by Jensen on a disc centred at c > 1 (where
    log|L(c+iτ)| = O(1)) that still lies in σ > 1/2, #zeros in K+iτ ≪ 1 + log⁺ max_D |L(·+iτ)|, whose mean square is
    bounded by the mean-square theorem. Convergence in probability + UI then gives the L¹ statement, still density-free.
  - **[PROVED-here, standard]** This is an independent, density-free proof of N(σ₁,σ₂,T) = o(T). It is the *entire*
    zero content of the random model: "the limit object has no zeros". It is exactly class (c), in Bohr's o(T) form.
- **Discrepancy: Lamzouri–Lester–Radziwiłł 2019** [CITED, from memory]. Unconditionally for fixed σ > 1/2,
  sup_R |P_T(log ζ(σ+it) ∈ R) − P(log ζ(σ,X) ∈ R)| ≪ (log T)^{−σ}. They deduce an error term of roughly
  O(T(log T)^{−σ}·(log log T)^c) in Borchsenius–Jessen. The proof *uses* a power-saving zero-density theorem to
  discard t near zeros. Transferring it to χ₋₄ (fixed modulus) is standard.
  - Read back at a = 0, the best it could return is N ≪ T/(log T)^σ. That is weaker than the density theorem it
    consumes, N ≪ T^{1−c(σ−1/2)}.
- **Tails: Montgomery–Odlyzko 1988; Lamzouri 2011** [CITED, from memory]. P(log|L(σ,X)| > V) and P(log|L(σ,X)| < −V)
  both equal exp(−A(σ)V^{1/(1−σ)}(log V)^{σ/(1−σ)}(1+o(1))). The same holds for L(σ+it) with t ≤ T, uniformly in
  V ≤ c(log T)^{1−σ}/(log log T)^{?}. The exact loss factor is not recalled.
  - This is unconditional for ζ and for fixed χ, and it again uses density to approximate log L by short Euler
    products off an exceptional set.
  - Consequence: the law of L(σ,X) near 0 vanishes to infinite order, P(|L(σ,X)| < ε) = ε^{ω(ε)} with ω → ∞.
    So c_a → 0 as a → 0 faster than any power [PROVED-here, heuristic-level from the tail; not needed below].
- **Selberg CLT on σ = 1/2** [CITED, from memory]: log L(1/2+it)/√(½ log log T) → standard complex Gaussian.
  - Proofs: Selberg; Tsang 1984; Radziwiłł–Soundararajan 2017 (short proof, real part, unconditional, via a mollifier at
    σ₀ = 1/2 + W/log T and an averaged local zero count).
  - Selberg's extension to σ = 1/2 + ψ(T)/log T uses his density bound N(σ,T) ≪ T^{1−(σ−1/2)/4} log T.
- **Bombieri–Hejhal 1995** [COND GRH + a weak pair-correlation hypothesis, from memory]. For linear combinations with a
  common FE (DH included), the normalised log L_j are asymptotically independent Gaussians, so 100% of the zeros lie on
  the line. This is a conditional on-line statement, not an off-line constraint.

## 2. The crucial question: does a → 0 give more than N(σ,T) = o(T)?

**Answer: no.** Three separate routes were tried.

1. **Continuity in a.** Near a zero ρ of order 1, Rouché gives an a-point within |a|/|L′(ρ)|·(1+o(1)). Hence
   N₀ ≤ N_a + (boundary terms), provided |a| ≤ a(ρ) ≍ |L′(ρ)|·(local scale).
   - No unconditional lower bound on |L′(ρ)| at off-line zeros is known. Proving one is itself zero-location strength.
   - So only "N₀ ≤ N_a + o(T) for every fixed a" follows, with a non-uniform o(T). That gives N₀ ≤ inf_a c_a T + o(T) = o(T).
   - This is (c) in Bohr's form, not even a rate.
   - With the LLR error term, uniform in a ≥ a₀(T), the rate is at best T/(log T)^σ, which is worse than Ingham/Huxley.
2. **Density of the Jessen–Wintner law at log|L| = −∞, as small values versus zeros.** Let M = sup|L′| on a unit disc,
   with M ≤ T^A by convexity. A zero ρ with β ∈ [σ₁,σ₂] makes {|L| < ε} contain a disc of radius ε/M. So
   #{ρ : |γ| ≤ T, β ∈ [σ₁,σ₂]}·(ε/M)²/log T ≤ ∫_{σ₁}^{σ₂} meas{t ≤ T : |L(σ+it)| < ε} dσ [PROVED-here, elementary].
   - The Lamzouri tail makes the right side ≈ T·exp(−A V^{1/(1−σ)}) with V = log(1/ε).
   - This forces N = 0 (beating the trivial bound needs only < T^{−2A}) only if exp(−A V^{1/(1−σ)}) < T^{−1−2A}, i.e. V ≥ C(log T)^{1−σ}. That is at or
     beyond the edge of the proved uniformity range.
   - In the proved range: no information, or at most (c).
   - Beyond it: "the random-model small-value tail holds for V ≫ (log T)^{1−σ}" says that log|L| is never ≪ −(log T)^{1−σ}
     on [σ₁,σ₂] × [0,T], which forbids zeros there. It is a restatement of the zero-free strip, since under GRH
     log|L(σ+it)| ≥ −C(log T)^{2−2σ}/log log T. That is **[REFORMULATION ≡ GRH in the strip]** (class (e)).
3. **Bagchi's zero-free limit.** Route 2 of §1 gives o(T) and nothing uniform. Effective weak convergence in H(K)
   (effective universality / limit theorems with rates; V1 territory) again gives at best T/(log T)^c.

In every route, the zero content is "the limiting random object is zero-free" (equivalently, φ₀ is linear). That is
exactly density o(T), and the rates, where available, are weaker than the density theorems used as input.

## 3. Controls

- **DH.** DH(s+iτ) also has a Bagchi limit in H(K): a·L(s,Xχ₅) + b·L(s,Xχ̄₅). It is B²-almost periodic, and log|DH|
  has a limit law. But the random model has zeros with positive probability, so φ₀^{DH} is convex and non-linear, and
  c₀ > 0, consistent with N_DH(σ₁,σ₂,T) ≍ T.
  - The Bohr–Jessen theorem for log DH (the continued logarithm) *fails*. The proof breaks exactly at the discarded-set
    step, because N_DH(σ,T) ≍ T, and the log-coefficients are unbounded (no Euler product).
  - So DH is excluded **exactly as zero density excludes it**, no more. [PROVED-here from the cited facts]
- **O8 / O8′ / O8″ / O8c** (finitely many planted zeros). The rational factor tends to 1 uniformly on K + iτ as τ → ∞.
  So the limit laws, a-point asymptotics, discrepancy rates (up to O(1/T)), tails and Selberg CLT are all identical to
  those of L(s,χ₋₄). Every statement in §1 holds for O8c. Nothing limiting in T → ∞ sees finitely many zeros; seeing them needs a finite window (d).
- **O-FE**, G = L·(1+p^{β₀−s})(1+p^{1−β₀−s}). log|G(σ+it)| is B²-almost periodic for every σ > 1/2 and has a limit law,
  with random model G(σ,X) = L(σ,X)(1+X_p p^{β₀−σ})(1+X_p p^{1−β₀−σ}).
  - Jensen: φ₀^G(σ) = max(0, (β₀−σ) log p). It has a kink of size log p at β₀, so c₀ > 0 on any strip containing β₀,
    matching the ≈ (log p/2π)·T zeros with 0 < γ ≤ T on Re s = β₀.
  - The Bohr–Jessen theorem for the *continued* log G fails for σ ≤ β₀. The log-coefficients b(p^m) ≍ p^{mβ₀}/m give
    Σ|b(n)|² n^{−2σ} = ∞. This is (S5) again, but the failure registers only through counting zeros.
  - O-FE violates density (≍ T zeros at σ = β₀). So ruling it out is **only a reproof of density**. A statement that
    excludes O-FE but not O8c is (c).
- **O7 (fake χ).** If it has an Euler product with unitary local factors, the random model is zero-free and
  everything in §1 holds. If not, it behaves like DH. Either way the verdict is (c)/blind.
- **Beurling systems.** Bohr–Jessen needs ℚ-linear independence of the log p_k (the Kronecker–Weyl step) and a
  mean-square bound. When these hold, the random model is zero-free, so the theory *forces* o(T) density. A Beurling
  ζ with ≍ T zeros at some σ > 1/2 violates that hypothesis chain. One with o(T) off-line zeros (or finitely many)
  passes. So Beurling is excluded iff it fails density: (c).

## 4. Numerics (uncertified floats; L via a vectorised Euler–Maclaurin Hurwitz sum, checked against mpmath to about 1e−12)

Sample sizes: t uniform in [10³, 2·10⁴], n = 4·10⁴ (σ = 0.75) and 2·10⁴ (other σ); 4·10⁴ random-model draws, primes < 2·10⁵.
O-FE with p = 3, β₀ = 0.75.

| σ | mean log\|L\| (se) | model | KS(log\|L\|, model) | mean log\|G\| | Jensen max(0,(β₀−σ)log 3) |
| --- | --- | --- | --- | --- | --- |
| 0.75 | −0.0010 (0.0025) | +0.0023 | 0.0069 (n^{−1/2} = 0.0050) | +0.0041 (0.0054) | 0 |
| 0.70 | −0.0017 (0.0040) | −0.0040 | 0.0061 (0.0071) | +0.0549 (0.0072) | 0.0549 |
| 0.60 | −0.0003 (0.0053) | +0.0014 | 0.0151 (0.0071) | +0.1614 (0.0074) | 0.1648 |

The σ = 0.9 run was cut by the 15-minute CPU cap. At σ = 0.6, the KS distance is about 2× the sampling level and the
upper 1% quantile is 1.65 against the model's 1.76. This is a finite-T effect, consistent with a slow discrepancy
rate ((log T)^{−σ}-type) at t ≤ 2·10⁴.

Small values at σ = β₀ = 0.75 (fraction of t):

| ε | P(\|L\|<ε) | model | P(\|G\|<ε) | model | P(\|G\|<ε)/ε |
| --- | --- | --- | --- | --- | --- |
| 0.3 | 0.0035 | 0.0032 | 0.122 | 0.119 | 0.41 |
| 0.1 | 0 | 0 | 0.0445 | 0.0420 | 0.45 |
| 0.03 | 0 | 0 | 0.0135 | 0.0128 | 0.45 |
| 0.01 | 0 | 0 | 0.0044 | 0.0047 | 0.44 |
| 0.003 | 0 | 0 | 0.0013 | 0.0016 | 0.44 |

- Bohr–Jessen matches the random Euler product to sampling accuracy: the quantiles agree to about 0.01.
- Jensen's φ₀ ≈ 0 for L. For G it equals the predicted kinked function.
- At σ = β₀, |G| has a *linear* small-value law (≈ 0.44·ε, the planted line), while |L| has none below 0.1 in 4·10⁴
  samples (super-polynomial tail).
- This confirms the controls behave as §3 says. It is not evidence about the zeros of L beyond (c).

## 5. Candidate table

| # | Statement | (Z)/(N) | Stronger than density? | ≡ GRH? | Fails DH | Fails O8c | Fails O-FE | Class |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Bohr–Jessen / Jessen–Wintner law of log L, σ > 1/2 | N (uses density) | no | no | yes, via density | no | yes, via density | (c) input |
| 2 | JW density smooth, support C, (positivity CONJ) | N | — | no | n/a (log\|DH\| has a law) | no | no | N |
| 3 | Borchsenius–Jessen c_a, a ≠ 0 | N | — | no | no (DH has a-points) | no | no | N |
| 4 | Borchsenius–Jessen at a = 0, φ₀ linear | Z | = o(T), Bohr form | no | yes | no | yes | (c) |
| 5 | Continuity c_a → 0 (any rate) | Z | no (needs \|L′(ρ)\| lower bounds) | no | yes | no | yes | (c) |
| 6 | Bagchi limit in H(K) + zero-free random model | Z | = o(T) | no | yes | no | yes | (c) |
| 7 | LLR discrepancy ≪ (log T)^{−σ} | Z (weak) | no: T/(log T)^σ, weaker than its input | no | yes | no | yes | (c) |
| 8 | Lamzouri tails, proved range | N/(c) | no | no | yes (DH tail ≍ ε²) | no | yes at σ = β₀ | (c) |
| 9 | Random-model small-value tail beyond V ≍ (log T)^{1−σ} | Z | yes | **≡ GRH in the strip** | yes | yes | yes | (e) |
| 10 | Selberg CLT on σ = 1/2 (Tsang, Radziwiłł–Soundararajan) | N | — | no | conditional (Bombieri–Hejhal) | no | no (the factor is O(1)) | N |
| 11 | Selberg CLT on σ = 1/2 + ψ/log T | N (uses density) | no | no | — | no | no | N |

## Verdict

**DENSITY (c)** for every zero-sensitive statement (rows 4–8), **NO ZERO CONTENT (N)** for the value laws themselves
(rows 1–3, 10, 11), and **REFORMULATION ≡ GRH** for the only strengthening that would see individual zeros
(row 9: the small-value tail beyond the natural range (log T)^{1−σ}).

The zero content of the whole Bohr–Jessen family is one fact: the limiting random Euler product is a.s. zero-free,
equivalently φ₀ is linear, which is the same as N(σ₁,σ₂,T) = o(T). Effective versions (LLR) are weaker than the
density theorems they consume. All of these statements are blind to O8c, because they are limits as T → ∞. The O-FE
and DH controls fail only because they violate density. No CANDIDATE.
