# Step 5 scout, part 1: the pretentious distance D(χ n^{-it}, 1; x) and zeros with β < 1

Date: 2027-01-01 (Europe/Rome). Theory scout only. No Lean or Python was run, and no external code
was copied. Labels: **[PROVED-classical]** is in the literature, unconditional. **[COND]** is
conditional. **[OPEN]** is open, GRH strength. **[NEGATIVE]** is a no-go argument given here.
Notation: χ is primitive mod q, the main case is χ₋₄, σ_x = 1 + 1/log x, and
D_t(x)² := D(χ n^{-it}, 1; x)² = Σ_{p≤x} (1 − Re χ(p)p^{-it})/p.

## 1. The exact link between D and L

1. **[PROVED-classical]** The prime sum Σ_{p≤x} χ(p)p^{-1-it} equals Σ_p χ(p)p^{-σ_x-it} + O(1),
   uniformly in t (Granville–Soundararajan; compare p ≤ x with p > x against the Mertens weights).
   The prime powers k ≥ 2 converge absolutely. Hence
   **D_t(x)² = log log x − log|L(σ_x + it, χ)| + O(1)**, uniformly for t ∈ ℝ.
2. **[PROVED-classical]** As x → ∞ with t fixed, PNT in progressions and L(1+it, χ) ≠ 0 give
   D_t(x)² = log log x + A_t + o(1), where A_t = M − log|L(1+it,χ)| + (prime-power constant).
   M is the Mertens constant.
3. So D carries two kinds of information. The first is the *limit* data, the values |L(1+it,χ)|
   on the line Re s = 1. The second is the *rate* at which D_t(x)² − log log x − A_t tends to 0.
   Only the rate can see zeros with β < 1.

## 2. What a zero ρ = β + iγ does to D (explicit formula, exponents)

- The tail is T_t(x) := Σ_{p>x} χ(p)p^{-1-it} = ∫_x^∞ u^{-1-it} dθ_χ(u)/log u.
  The explicit formula gives ψ_χ(u) = −Σ_ρ u^ρ/ρ + O(log² u); for real χ, θ_χ(u) = ψ_χ(u) − √u + O(u^{1/3}) (prime squares), which is the O(x^{−1/2}) floor below.
- Each zero contributes about ∫_x^∞ u^{ρ-2-it}/log u du = x^{ρ−1−it}/((1 + it − ρ) log x)·(1+O(1/log x)).
- Therefore **[PROVED-classical, standard]**
  D_t(x)² − log log x − A_t = Re Σ_ρ x^{ρ−1−it}/((1+it−ρ) log x) − E_ζ(x) + O(x^{-1/2}).
  - E_ζ(x) = Σ_{p≤x}1/p − log log x − M carries the ζ-zeros with the same shape.
  - The O(x^{-1/2}) comes from the prime squares dropped in D, against log L.
- **Exponent.** A zero at β + iγ moves D_t(x)² by **≍ x^{β−1}/(|1+it−ρ| log x)**, oscillating
  with phase (γ − t) log x. Landau's oscillation argument makes this Ω± sharp. Under GRH (and RH)
  the whole rate is O(x^{-1/2} log x). The prime-square floor x^{-1/2} means that even a perfect D
  sees nothing below β = 1/2.
- **Hadamard picture (same thing at scale x).** −log|L(σ_x+it)| = −Σ_ρ log|σ_x + it − ρ| + smooth.
  - A zero with 1 − β ≥ δ changes this by O(1/(δ log x)) as x varies. That stays inside the O(1).
  - It becomes unbounded only if 1 − β ≲ 1/log x and |γ − t| ≲ 1/log x.
  - So at scale x, an O(1)-accurate statement about D sees only the box
    **1 − β ≤ C/log x, |γ − t| ≤ C/log x**. As x → ∞ that box shrinks onto the line Re s = 1.

**[NEGATIVE] Mechanism (blindness).** Every pretentious inequality is stated with O(1),
(1+o(1))-factor or log-power errors. Against the x^{β−1}/log x signal of a zero with fixed β < 1,
such an error is exponentially coarse. So such inequalities constrain exactly the zeros at
distance ≲ 1/log(q(|t|+2)) from the 1-line. That is the de la Vallée Poussin scale, type (a).
Seeing β < 1 would need D to accuracy x^{β−1}. That accuracy is equivalent to zero-freeness of
Re s > β (§4).

## 3. The pretentious toolkit, item by item

| Tool | Best unconditional output | Reduces to |
| --- | --- | --- |
| Triangle inequality / repulsion D(χ,n^{it₁}) + D(χ,n^{it₂}) ≥ D(n^{it₁},n^{it₂}) ≈ √(log log x) | L(1+it,χ) ≠ 0; width c/log(q(|t|+2)); Siegel-type for real χ | (a). It is the pretentious 3-4-1 |
| Halász: Σ_{n≤x}χ(n)n^{-it} ≪ x(1+M)e^{-M} + x/T, with M = min_{|τ|≤T} D² | M ≤ 2 log log x + O(1) always, so the saving is ≥ (log x)^{-2}(log log x) | log-power: β = 1 |
| Granville–Soundararajan (2003) Lipschitz: S(x)/x vs (x/w)^{it}S(w)/w, error (log(2x/w)/log x)^{1−2/π+o(1)} | a log-scale modulus of continuity | β = 1 |
| GHS / Montgomery–Halász mean values, large sieve | averages over t or χ | (c) zero density, only quantitative |
| Koukoulopoulos pretentious PNT, error x·exp(−c√log x) | the input is |L(σ_x+it)|^{-1} ≪ log(|t|+2), i.e. the classical region | (a) |
| Pretentious routes to Vinogradov–Korobov | need exponential-sum bounds for n^{it} (Korobov–Vinogradov) | (b) |
| Certified D-values at finite x | any finite window | (d) |

All rows are **[PROVED-classical]** as stated. None of them gives any β < 1.

## 4. Strengthened D-statements: exactly type A/B, and GRH-equivalent

- **(i) Two-sided.** Claim: D_t(x)² = log log x + A_t + O(x^{β−1+ε}) for fixed t.
  - By partial summation this is equivalent to θ_χ(x) = O(x^{β+ε}) plus the ζ analogue.
  - By §2 and Landau it is equivalent to L(s,χ)ζ(s) ≠ 0 on Re s > β, modulo ε.
  - **[OPEN]** for every β < 1. It is equivalent to GRH when β = 1/2, which is item (e).
- **(ii) One-sided.** Claim: D_t(x)² ≤ log log x + A_t + C x^{β−1}.
  - The weights (1 − Re χ(p)p^{-it})/p are ≥ 0, so Landau's lemma applies.
  - The statement is a one-sided bound for a smoothed prime sum. That is **type A**, closed by §8.1
    of the background note.
  - Landau applied to the raw series Σ_p (1 − Re χ(p)p^{-it})p^{-s} (nonnegative coefficients) has
    its real singularity at s = 1 (the log pole of the prime zeta function). So it says nothing
    below 1.
- **(iii) The t = 0, χ = χ₋₄ case is literally type B.**
  D(χ₋₄,1;x)² = ½ + 2 Σ_{p≤x, p≡3 (4)} 1/p. This is a log-weighted count of inert primes, i.e.
  the non-split weight of type B.
- **(iv)** Sup, inf or averages over t only add cancellation (§8.1, "mixing" loophole).

## 5. Obstruction O7 (new): pretentious invariance, the "fake-χ" test

**[NEGATIVE], elementary construction.** Fix β ∈ (1/2, 1), γ ∈ ℝ and c ∈ (0, 1]. Define a real
completely multiplicative f by:
- f(p) = χ₋₄(p) for p ≢ 1 (4);
- f(p) = 1 − c·p^{β−1}(1 + cos(γ log p)) for p ≡ 1 (4).

Then |f| ≤ 1, and:
- **D(f, χ₋₄; ∞)² = Σ_{p≡1(4)} c p^{β−2}(1 + cos(γ log p)) < ∞.** By the triangle inequality,
  D(f n^{-it},1;x) = D_t(x) + O(1) uniformly in t and x. So every pretentious statement that holds
  up to O(1) holds for f if and only if it holds for χ₋₄.
- For Re s > β, log F(s) = log L(s,χ₋₄) − (c/2)[P(s+1−β) + ½P(s+1−ρ) + ½P(s+1−ρ̄)] + H(s).
  - P is the prime zeta function, P(w) = −log(w−1) + holomorphic near w = 1.
  - The factor ½ is the density of p ≡ 1 (4); Only a local statement is claimed (holomorphy of H on all of Re s > 1/2 would be GRH-flavoured): F = L(s, χ₋₄)·G(s), where G continues along slits from Re s > 1 to neighbourhoods of β and β ± iγ, and there G ~ (s−β)^{c/2}(s−ρ)^{c/4}(s−ρ̄)^{c/4} times a nonzero holomorphic factor (this uses only that ζ and L(·, χ₋₄) do not vanish at 1 + iγ, 1 + 2iγ, and that P_χ is holomorphic near w = 1). Conditions: c ∈ (0, 1], β < 1.
- Hence F(s) = Σ f(n)n^{-s} ~ (s−β)^{c/2}(s−ρ)^{c/4}(s−ρ̄)^{c/4}·(nonzero). So **F vanishes at
  s = β and at ρ = β ± iγ**, as a branch-type zero, and β can be taken arbitrarily close to 1.

Consequence: multiplicativity, |f| ≤ 1 and pretentious closeness to χ together do not control
zeros in Re s > 1/2. The toolkit uses only the Euler product near Re s = 1. The information that
rules out off-line zeros for χ itself (exact periodicity mod q, the functional equation) is
invisible to D. O7 complements O6:
- DH has the functional equation but no Euler product.
- f has an Euler product (and is D-close to χ) but no functional equation.
- Any valid input must use both.

## 6. Davenport–Heilbronn: is the distinction real or only definitional?

- DH coefficients a(n) = ½(1−iκ)χ₅(n) + ½(1+iκ)χ̄₅(n) are not multiplicative: "D_DH" is undefined.
- **Honest analogue (analytic):** D̃_F(x,t)² := log log x − log|F(σ_x + it)|. It agrees with D²
  up to O(1) for every Euler product.
  - **[PROVED-classical]** DH has zeros in Re s > 1 (Davenport–Heilbronn; Bombieri–Ghosh). So
    D̃_DH = +∞ at x = e^{1/(σ₀−1)}, t = γ₀, and the repulsion inequality fails for DH.
  - So the distinction is real, not only definitional. But it sits at Re s ≥ 1: it detects a
    missing Euler product (zeros with σ > 1, via Bohr–Jessen almost periodicity), not zeros in
    1/2 < Re s < 1.
- **Honest analogue (constituent-wise):** DH is a combination of χ₅ and χ̄₅, and each has finite
  D-values. The constituent-wise D data of DH is identical to genuine data, yet DH has off-line
  zeros. Here D passes the DH test only vacuously.
- **Verdict on O6.** Pretentious inequalities are genuine arithmetic input (Euler product). They
  escape O6 only because they fail on DH at σ > 1. By O7 they carry no information about
  1/2 < β < 1.

## 7. Verdict

**NEGATIVE.** The link is exact: D_t(x)² = log log x − log|L(1+1/log x+it, χ)| + O(1). A zero
ρ = β + iγ enters D_t(x)² only through a term of size x^{β−1}/(|1+it−ρ| log x) → 0, above a
prime-square floor of O(x^{-1/2}). Every unconditional pretentious inequality carries O(1) or
log-power errors:
- repulsion and the triangle inequality;
- Halász, whose saving is never better than (log x)^{-2}, because D² ≤ 2 log log x + O(1);
- the GHS Lipschitz bounds, with modulus (log(2x/w)/log x)^{1−2/π};
- Koukoulopoulos's PNT, with error exp(−c√log x).

So these inequalities see only zeros in the box 1 − β ≲ 1/log(q(|t|+2)), and reduce to:
- (a), the de la Vallée Poussin region;
- (b), Vinogradov–Korobov, once exponential-sum input is added;
- (c), zero density, when averaged over t or χ;
- (d), finite windows.

Any strengthening to accuracy x^{β−1}:
- two-sided, it is equivalent (modulo ε) to zero-freeness of L·ζ on Re s > β, which is (e) at
  β = 1/2;
- one-sided, it is exactly type A;
- at t = 0 for χ₋₄, D² = ½ + 2Σ_{p≡3(4)}1/p is literally the type-B inert-prime weight.

A new obstruction, O7, shows the blindness is structural. The completely multiplicative f above
satisfies D(f,χ₋₄;∞) < ∞, so it has the same D-profile as χ₋₄ up to O(1). Yet its Dirichlet series
vanishes at a real β ∈ (1/2,1) and at β ± iγ. For DH the analytic analogue D̃ = log log x −
log|F(σ_x+it)| does fail, but only because DH has zeros with Re s > 1. That is a real distinction
(the Euler product), but it lives at σ ≥ 1, not in the critical strip. No positive candidate.
