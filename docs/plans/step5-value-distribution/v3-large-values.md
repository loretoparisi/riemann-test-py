# V3: large values, resonance, Ω-results, upper bounds and moments for |L(σ+it, χ₋₄)|

Strand V3 of the step-5 value-distribution scout ([BRIEF](BRIEF.md)). Research evidence only. It is not progress
on `PickHypF` or GRH. Citations are from memory unless stated otherwise. Numbers are uncertified floats.
Outcome classes (a)–(e) and the controls are as in `step5-fe-euler/README.md` and `step5-local-s5/README.md`.
Tags: (N) no zero content; (Z-density) a zero statement of density type, class (c); (Z-GRH) an equivalence with GRH.

## 1. Large-value / Ω-results (lower bounds for max |L|)

| Result | Statement (from memory) | Conditional? | Zero input used | Tag |
| --- | --- | --- | --- | --- |
| Titchmarsh (book, Thm 8.12) | log\|ζ(σ+it)\| = Ω((log t)^{1−σ−ε}), 1/2<σ<1 | unconditional | a zero-density/"most t have no nearby zero" input so that log ζ ≈ short prime sum | (N) |
| Montgomery 1977 | log\|ζ(σ+it)\| = Ω₊((σ−1/2)^{1/2}(log t)^{1−σ}(log log t)^{−σ}) | under RH; unconditionally only a weaker exponent (from memory: via zero density, restricting to t away from zeros) | RH is used to write log ζ as a prime sum everywhere; not to produce a zero constraint | (N) |
| Balasubramanian–Ramachandra (1977) | Ω-results for \|ζ\| on short intervals, σ = 1/2 and 1/2<σ≤1 | unconditional | none (mean values of ζ^k against Dirichlet polynomials) | (N) |
| Soundararajan 2008 (resonance) | max_{T≤t≤2T}\|ζ(1/2+it)\| ≥ exp((1+o(1))√(log T/log log T)) | unconditional | none: ∫ζ\|R\|² vs ∫\|R\|², approximate formula | (N) |
| Aistleitner 2016 (Math. Ann.) | max_{0≤t≤T}\|ζ(σ+it)\| ≥ exp(c_σ(log T)^{1−σ}(log log T)^{−σ}), c_σ = 0.18(2σ−1)^{1−σ}, 1/2<σ<1 | unconditional | none (long resonator, positive multiplicative coefficients, ζ(s)=Σ_{n≤t}n^{−s}+O(t^{−σ})); this removes RH from Montgomery's exponent, **without** using zero density | (N) |
| Bondarenko–Seip 2017/18 | σ=1/2: exp((1/√2+o(1))√(log T log₃T/log₂T)) (constant 1 by de la Bretèche–Tenenbaum); also Ω for S(t) | unconditional | none (GCD sums) | (N) |
| Aistleitner–Mahatab–Munsch 2019; Bondarenko–Seip | max_{√T≤t≤T}\|ζ(1+it)\| ≥ e^γ(log₂T + log₃T − C) | unconditional | none | (N) |

**Observation [PROVED-here, sketch].** The resonance method applies verbatim to χ₋₄, to O-FE, to DH and to Beurling
ζ_P with a resonator r supported on primes ≡ 1 (mod 4) (mod 5 for DH; p ≠ 3 for O-FE). For n, m in the support
of r, a(n/m) = 1 whenever n/m ∈ ℕ: for χ₋₄ because χ(k)=1 on k≡1 (4); for DH because its coefficients are
periodic mod 5 and all k ≡ 1 (5) have coefficient 1 (DH coefficients at 1 equal 1); for O-FE because its
coefficients agree with χ₋₄ off multiples of 3. The Euler product is **not** needed (DH has none): only a
nonnegative coefficient pattern on a multiplicative semigroup of positive relative prime density, which changes
c_σ by a constant. So DH, O-FE and Beurling systems with a usable approximate formula satisfy Ω-results of the same
order. Large values carry no zero content, as Hexley's dividing line says. **Every row above is (N).**

Where zero input enters (Titchmarsh 8.12, Montgomery unconditional) it is used *as an input* (density, to find t
with no zero nearby), never produced as an output. The modern resonance proofs need no zero input at all.

**Small values / Ω₋.** log|L(σ+it)| = Ω₋(·) results are trivial if there is an off-line zero (log|L| = −∞ there).
Nontrivial Ω₋((log t)^{1−σ}…) results are of the same resonance/prime-sum type and are (N) or [COND GRH].

## 2. Upper bounds (convexity, subconvexity, Lindelöf) and lower bounds off zeros

| Result | Statement | Tag |
| --- | --- | --- |
| Convexity (Phragmén–Lindelöf) | L(σ+it,χ₋₄) ≪ t^{(1−σ)/2+ε}, 0≤σ≤1 | (N) |
| Weyl / van der Corput, Heath-Brown hybrid (1978), Bourgain 2017 (ζ: 13/84) | L(1/2+it,χ) ≪_q t^{θ+ε}, θ = 1/6, 13/84 (the t-aspect exponents for ζ transfer to fixed-modulus L, from memory); Burgess is q-aspect, irrelevant here | (N) as growth; Jensen ⇒ N(σ,T+1)−N(σ,T) ≪ log T only (same order as trivial) |
| Backlund 1918 | Lindelöf ⟺ for every σ>1/2, N(σ,T+1)−N(σ,T) = o(log T) | equivalence with a *short-box* zero count; weaker than DH-type density; not ≡ GRH. Open. (Z-density, conjectural) |
| Lindelöf ⇒ density | Lindelöf ⇒ N(σ,T) ≪ T^{2(1−σ)+ε} (density hypothesis); Halász–Turán: Lindelöf ⇒ N(σ,T) ≪ T^ε for σ ≥ 3/4+ε | [COND Lindelöf], conclusion (c) |
| Littlewood | RH ⇒ log\|ζ(1/2+it)\| ≪ log t/log log t; RH ⇒ \|log ζ(σ+it)\| ≪ (log t)^{2−2σ}/log log t for fixed 1/2<σ<1 | [COND RH] |
| Littlewood / Titchmarsh §14.2 | RH ⟺ 1/ζ(s) = O(t^ε) for every σ>1/2 ⟺ log ζ(s) = O((log t)^{2−2σ+ε}) | (Z-GRH) [REFORMULATION ≡ GRH] |
| Unconditional lower bounds off zeros | \|L(σ+it)\| ≥ (log t)^{−C}-type only in the classical zero-free region | (a) |
| Lower bound on one line σ₀ | \|L(σ₀+it)\| ≥ exp(−C(log t)^{A}) for all large t ⇒ no zeros on that line only | (Z-GRH) per line; not known for any σ₀<1 |

## 3. Moments ⇒ zero density

Ingham (4th moment ⇒ N(σ,T) ≪ T^{3(1−σ)/(2−σ)} log⁵ T), Halász–Montgomery large values of Dirichlet polynomials,
Huxley (12/5), Guth–Maynard 2024 (30/13): all (c). The zero content does **not** come from the moment alone. It
comes from the mollifier M_X(s) = Σ_{n≤X} μ_L(n) n^{−s} (or the zero-detecting polynomial Σ_{X<n≤Y} a(n)n^{−s}
with a = 1 * μ_L), which needs μ_L(p^m) ≪ p^{mε}, i.e. the unitary local axiom (S5) at every prime. This is the
same non-blind input identified in `step5-local-s5/l4-local-global-blindness.md`; not redone here.

## 4. Key blindness argument: O-FE satisfies every size statement [PROVED-here, elementary]

Let G = L·F with F(s) = (1+p^{β₀−s})(1+p^{1−β₀−s}), p ∤ 4, β₀ ∈ (1/2,1). For σ ≥ σ₁ (any fixed σ₁):
A(σ) := (1+p^{β₀−σ})(1+p^{1−β₀−σ}) ≥ |F(σ+it)|, and for σ ∉ {β₀, 1−β₀},
a(σ) := |1−p^{β₀−σ}|·|1−p^{1−β₀−σ}| ≤ |F(σ+it)|, with a(σ) > 0. Hence:

1. **Upper bounds transfer.** |L(σ+it)| ≤ B(σ,t) ⇒ |G(σ+it)| ≤ A(σ)B(σ,t). So μ_G(σ) = μ_L(σ) for every σ
   (Lindelöf exponent). Convexity, Weyl, Bourgain and Lindelöf hold for G iff they hold for L.
2. **Moments transfer.** ∫_T^{2T}|G|^{2k} ≤ A^{2k}∫_T^{2T}|L|^{2k}, and ≥ a^{2k}∫|L|^{2k} off the two lines.
3. **Large values transfer.** max|G| ≥ a(σ)·max|L| off the two lines; on σ = β₀ use §1 Observation applied to G
   directly (G has bounded multiplicative periodic coefficients).
4. **Yet G has (log p/2π)·T + O(1) zeros on Re s = β₀ with 0 < γ ≤ T**, i.e. a full vertical line, for every β₀ ∈ (1/2,1).

**Corollary (blindness).** No theorem whose hypothesis is a size condition stable under multiplication by a function
bounded above (upper bounds, moments, Lindelöf, subconvexity) and whose conclusion is robust to ≪-constants can
imply a zero-free region in β ∈ (1/2, 1−δ] for L(s,χ₋₄), or even a density bound N(σ,T) = o(T) at σ = β₀: G
would satisfy the hypothesis and violate the conclusion. Large-value hypotheses are blind for the same reason (3).
Consequences:
- "Lindelöf ⇒ density hypothesis" (Halász–Turán) cannot be a pure growth implication: its proof must also use
  μ_L(p^m) ≪ p^{mε}, and for G it fails (G satisfies Lindelöf iff L does, but has ≍ T zeros at σ = β₀ > 3/4).
  [PROVED-here as a logical consequence; consistent with the mollifier proof.]
- Backlund's equivalence is not contradicted: G has O(1) zeros per unit height on σ = β₀, which is o(log T).
- The GRH reformulation 1/L = O(t^ε) is *not* a size statement of the stable kind (it bounds 1/L); it fails for G
  on σ = β₀, as a GRH-equivalent must.

So the only size-type statements with zero content are (i) lower bounds / bounds for 1/L or log L — these are ≡ GRH
on the relevant half-plane (Z-GRH) — and (ii) moment + Euler-product mollifier arguments, which give (c).

## 5. Light numerics (uncertified floats; `/workspace/claude-loop/logs/valdist-v3-largevalues.log`)

mpmath, p = 3, β₀ = 0.8, grid of 8001 points t ∈ [1, 200], about 3 CPU minutes.

| σ | max\|L\| (t) | max\|G\| (t) | \|F\| range = a-priori [a, A] | mean\|G\|²/mean\|L\|² | Bohr–Jessen local prediction | min\|G\| |
| --- | --- | --- | --- | --- | --- | --- |
| 0.60 | 4.05 (140.1) | 7.69 (195.2) | [0.087, 3.69] | 2.38 | 2.12 | 2.4e−2 |
| 0.75 | 3.07 (140.1) | 5.07 (195.2) | [0.026, 3.18] | 1.96 | 1.91 | 1.5e−2 |
| 0.80 | 2.84 (140.1) | 4.50 (195.2) | [0 (a(β₀) = 0; grid min 0.0002), 3.03] | 1.87 | 1.84 | 4.7e−4 (zeros on this line) |

The large-value profile of G is that of L up to the bounded factor |F| ∈ [a, A]; mean squares agree with the
limiting local-factor ratio to within 3–12% at T = 200. Fourth moments (ratio ≈ 7 vs local prediction ≈ 4) have not
converged at T = 200. Only min|G| on σ = β₀ sees the planted line, i.e. the zero content sits in the *lower* bound.

## 6. Controls

| Statement family | χ₋₄ | DH | O7 | O8/O8′/O8″ | O8c | O-FE | Beurling | Outcome |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Resonance Ω-results (§1) | holds | holds (resonator on 1 mod 5) | holds | holds | holds | holds | holds (positive coefficients) | (N) |
| Titchmarsh/Montgomery Ω via density input | holds | the density input fails for DH, but the same-size Ω-result still holds via the resonance route | holds | holds | holds | holds (via resonance) | holds | (N) |
| Convexity / subconvexity / Lindelöf (growth) | holds / open | holds / Lindelöf for DH ⟸ Lindelöf for χ₅ | holds | holds | holds | iff χ₋₄ | convexity-type only | (N); Jensen ⇒ ≪ log T per unit box |
| Moments ∫\|L\|^{2k} | holds | same order | same | same | same | same up to A^{2k} | varies | (N) |
| Moments + Euler mollifier ⇒ density | holds | fails (DH has ≍T zeros) | — | O8: ≍T | passes (finitely many zeros) | fails (line at β₀) | fails (Diamond–Montgomery–Vorhauer) | (c) |
| Backlund short-box count (≡ Lindelöf) | open | open | — | O8 fails if planted densely | passes | passes (O(1) per box) | — | (Z-density), blind to O-FE, O8c |
| 1/L = O(t^ε), σ>1/2 (Littlewood) | ≡ GRH | fails | fails | fails | fails | fails | fails | [REFORMULATION ≡ GRH] |
| log L ≪ (log t)^{2−2σ}/log log t | [COND GRH] | fails | fails | fails | fails | fails on σ=β₀ | fails | (Z-GRH) |

O7 entries assume O7 has a usable approximate formula and coefficients equal to 1 on a multiplicative semigroup of positive prime density (not checked here). O8c (finitely many planted zeros, rational factor → 1 as t → ∞) passes every T → ∞ size statement and every density
statement, so everything in §§1–3 is blind to it; only pointwise zero-freeness ((e)/GRH) or finite windows ((d))
see it.

## 7. Answer to the crucial question

No. Every unconditional large-value, resonance, moment or upper-bound theorem for L(σ+it,χ₋₄) known to me is either
(N) — it produces values only, and DH, O-FE and O8c satisfy it, the resonance method not even needing an Euler
product — or, combined with the Euler-product mollifier, a zero-density statement (c) that O8c passes. The statements
that do constrain individual zeros with β ∈ (1/2,1−δ] are lower bounds for |L| (equivalently upper bounds for 1/L or
|log L|), and on a half-plane these are ≡ GRH (Littlewood, Titchmarsh §14.2). The O-FE blindness argument (§4) makes
the obstruction explicit: a bounded multiplier preserves every size statement while adding a full vertical line of
zeros, so no size statement stable under bounded multipliers can exclude even a line of zeros.

**Verdict: NO ZERO CONTENT (N)** for large values, resonance, Ω-results, upper bounds and moments; **DENSITY (c)**
for moments + mollifier and for Backlund/Lindelöf-type links; **REFORMULATION ≡ GRH** for lower bounds / 1/L bounds.
No CANDIDATE.
