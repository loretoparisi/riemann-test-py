# Strand M1: explicit and classical upper bounds for M(x, χ₋₄) and Σ μχ₋₄(n)/n

Scope: [BRIEF](BRIEF.md). Notation: χ = χ₋₄, a(n) = μ(n)χ(n) (real, |a| ≤ 1, supported on odd squarefree n),
M(x) = Σ_{n≤x} a(n), S(x) = Σ_{n≤x} a(n)/n, and F(s) = Σ a(n) n^{-s} = 1/L(s, χ). L(1, χ) = π/4, so 1/L(1, χ) = 4/π ≈ 1.2732.
Script: [m1_check.py](m1_check.py). Log: `/workspace/claude-loop/logs/mobliou-m1-check.log`.

## 0. Result in one paragraph

No known unconditional bound on M(x, χ₋₄) or S(x) that holds for every x has zero content at Re s ≤ 1 − δ. The reason is
a dichotomy (§2). If a zero exists at β₀, then M(x) cannot be O(x^θ) for any θ < β₀. So a bound uniform in x excludes zeros
with β ≤ 1 − δ only if it saves a power. A power saving is equivalent to a zero-free half-plane, which is a
[REFORMULATION]. Every known unconditional bound (de la Vallée Poussin, Korobov–Vinogradov, and the explicit bounds of
Ramaré, El Marraki and Cohen–Dress–El Marraki type) saves less than any power of x. Each one is compatible with a planted
zero at every fixed β₀ < 1, and the O-FE and O7 controls satisfy each one (§4). Boundedness statements about S(x) say even
less. They give only abscissa of convergence ≤ 1, so they exclude only zeros in Re s > 1, which the Euler product already
excludes. The literal statement "|S(x)| ≤ 1" is **false** for χ₋₄: S(3) = 4/3 and S(x) → 4/π > 1. The true statement is
the twisted-by-χ₀ bound (§3).

## 1. Landau: S(x) → 1/L(1, χ)

- [CITED: Landau 1906/1909, Handbuch (from memory)] Σ_{n≥1} μ(n)χ(n)/n converges to 1/L(1, χ) for non-principal χ.
  Both this and M(x, χ) = o(x) are equivalent to the PNT in APs [CITED classical, from memory]. The zero content is
  L(1 + it, χ) ≠ 0 only, class (b).
- Convergence at s = 1 of a Dirichlet series gives convergence only on Re s > 1 and at s = 1 itself. [PROVED-here: this
  is the standard abscissa argument.]

## 2. Rates and the dichotomy

**Lemma 2.1 (M-rate ⟺ S-rate) [PROVED-here].** For 0 < θ < 1: M(x) = O(x^θ) ⟺ S(x) − 4/π = O(x^{θ−1}).
- (⇒) Write S(x) − 4/π = −∫_x^∞ t^{-1} dM(t) = M(x)/x − ∫_x^∞ M(t) t^{-2} dt. Both terms are O(x^{θ−1}).
- (⇐) Write R(x) = S(x) − 4/π. Then M(x) = Σ n·(a(n)/n) = x R(x) − ∫_1^x R(t) dt + O(1), which is O(x^θ).

So S-rates add nothing to M-rates. The rate family is the one Hexley already closed.

**Lemma 2.2 (power saving ⟺ half-plane) [PROVED-here ⇒; CITED ⇐].**
- (⇒) If M(x) = O(x^θ), then F(s) = s∫_1^∞ M(x) x^{-s-1} dx is holomorphic for Re s > θ, so L(s, χ) has no zero there.
- (⇐) [CITED: Titchmarsh, Theory of ζ, §14.25-type argument for ζ, transferred to L(s, χ) (from memory)] A zero-free
  region Re s > θ gives M(x) ≪ x^{θ+ε}.
- This is [REFORMULATION]. The case θ = 1/2 + ε is ≡ GRH.

**Proposition 2.3 (dichotomy) [PROVED-here from 2.2(⇒)].** Let B(x) be any bound with |M(x)| ≤ B(x) for all x ≥ x₀.
- If L(s, χ) had a zero ρ₀ = β₀ + iγ₀, the contrapositive of 2.2(⇒) gives M(x) ≠ O(x^θ) for every θ < β₀.
- So B excludes a zero at β₀ only if B(x) = O(x^θ) for some θ < β₀. That is a power saving, so by 2.2 it is a zero-free
  half-plane statement, i.e. [REFORMULATION].
- (review fix) Strictly, 2.2(⇒) proves only "B = O(x^θ), θ < β₀ ⇒ no zero at β₀". The converse "B not a power saving ⇒ B does
  not exclude the zero" is not a theorem about χ₋₄ itself. It is certified by controls: O-FE, f_S (M6 B3) and O-BM (M3 §3) have a
  singularity at β₀ and inherit every sub-power bound x·E(x) proved for M(x, χ₋₄) (M6 Lemma B1 transfer, with E(√x) in place of E(x)). For non-monotone B (small only on a sparse
  sequence) the dichotomy is not claimed.
- So a uniform-in-x bound with (Z) content at β ∈ (1/2, 1 − δ] does not exist unless it is a reformulation.
- Applied to the real function a(n) and to one-sided bounds, the same holds by Landau's theorem on Dirichlet series with
  non-negative coefficients. That is the closed one-sided Landau/Pólya family [CITED: repo `LandauZeroFree.lean`, brief].

## 3. "Bounded Möbius sums": what |S(x)| ≤ C gives

**3.1. Elementary bound [PROVED-here].** For all x ≥ 1,

  |S(x)| ≤ (4/π)(3/2 + 1/(2x))  (so ≤ 8/π always, and ≤ 6/π + o(1)).

Proof:
1. Σ_{k≤x} (1/k) Σ_{nm=k} a(n)χ(m) = 1, since (a * χ)(k) = [k = 1]. Hence S(x)·π/4 = 1 + Σ_{n≤x} (a(n)/n)·T(x/n), where
   T(y) = Σ_{m>y} χ(m)/m.
2. T is the tail of an alternating series with decreasing terms, so |T(y)| ≤ 1/(⌊y⌋ + 1) < n/x for y = x/n.
3. a(n) ≠ 0 only for odd n, and #{odd n ≤ x} ≤ (x + 1)/2. Hence |S(x)·π/4 − 1| ≤ (x + 1)/(2x). ∎

The script checks this bound on [1, N] as an assertion.

**3.2. "|S(x)| ≤ 1" is false for χ₋₄ [PROVED-here].**
- S(3) = 1 + μ(3)χ(3)/3 = 1 + 1/3 = 4/3.
- S(x) → 4/π > 1.
- Numerically, |S(x)| > 1 for every x ∈ [10⁶, 10⁷], and max |S| = 1.3671, at x = 11 (uncertified float).
- The "Möbius sums bounded by 1" theorems concern the principal character:
  - [CITED: classical] |Σ_{n≤x} μ(n)/n| ≤ 1.
  - [CITED: Granville–Soundararajan, and Ramaré, Math. Comp. 2015, "Explicit estimates on several summatory functions
    involving the Moebius function" (from memory; attribution and exact form unverified)] |Σ_{n≤x, (n,q)=1} μ(n)/n| ≤ 1.
  - [PROVED-here, q = 2] |Σ_{n≤x, n odd} μ(n)/n| ≤ 1/2 + 5/(2x). It follows from Σ_{n odd ≤ x} μ(n)·#{odd m ≤ x/n} = 1
    and #{odd m ≤ y} = y/2 + O(1/2). So the bound is ≤ 1 for x ≥ 5, and it also holds for x < 5 by direct check.
  - None of these concern μχ₋₄. I know of no published sharp constant for sup_x |S(x, χ₋₄)|. The numerics suggest
    4/3 ≤ sup ≤ 1.3671 (uncertified).

**3.3. Zero content of |S(x)| = O(1) [PROVED-here].**
- Partial summation gives Σ a(n) n^{-s} = Σ (a(n)/n) n^{1−s}. So bounded S gives convergence on Re s > 1 only.
- Its zero content is "no zeros of L in Re s > 1", which is trivial from the Euler product.
- The statement also holds for every control whose 1/G series converges at s = 1. That includes:
  - O-FE: Σ g(n)/n converges to (4/π)·[(1 + p^{β₀−1})(1 + p^{−β₀})]^{−1}, because the local inverse converges absolutely for Re s > β₀;
  - O7;
  - Beurling systems with PNT (their Σ μ_B/n → 0).
- DH fails it, but only because DH has zeros in Re s > 1 [CITED: Saias–Weingartner 2009 (from memory): a periodic-coefficient
  Dirichlet series with no zeros in σ > 1 is P(s)·L(s, χ); DH is not of that form]. That is not a constraint at Re s ≤ 1 − δ.
- Class (N).

**3.4. One-sided Granville–Soundararajan.**
- [CITED: Granville–Soundararajan, "Negative values of truncations to L(1, χ)", Clay Math. Proc. 7 (2007) (from memory,
  constant from memory)] For completely multiplicative real f with values in [−1, 1], Σ_{n≤x} f(n)/n ≥ −δ₀ + o(1) with
  δ₀ ≈ 0.4553. This applies to f = λχ₋₄, not to μχ₋₄, which is not completely multiplicative.
- The proof uses only multiplicativity and |f| ≤ 1, so it holds verbatim for O7's λ-analogue and for 1-bounded Beurling
  analogues.
- The statement is not a zero statement. Class (N).

## 4. Classical and explicit unconditional bounds, checked against the controls

Write E_α(x) = exp(−c (log x)^α (log log x)^{−κ}).

| bound | source | zero input / output |
|---|---|---|
| M(x,χ) ≪ x E_{1/2}(x) | [CITED: de la Vallée Poussin-type region σ > 1 − c/log(q(|t|+2)), via Perron (from memory)] | region of width c/log t ⟹ bound. [CITED: Pintz-type converse for ψ (from memory; I have not checked the M version)]. Only near σ = 1, class (a)/(b) |
| M(x,χ) ≪ x E_{3/5}(x), κ = 1/5 | [CITED: Korobov 1958, Vinogradov 1958; Walfisz for μ; same for fixed χ (from memory)] | region σ > 1 − c (log t)^{−2/3}(log log t)^{−1/3}, class (a)/(b) |
| \|M(x)\| ≤ x/4345 for x ≥ 2 160 535; \|M(x)\| ≤ 0.013 x/log x for x ≥ 1 078 853 | [CITED: Cohen–Dress–El Marraki 1996/2007; Ramaré 2013 Acta Arith., "From explicit estimates for primes to explicit estimates for the Moebius function" (from memory, constants unverified)]. These are for μ, not μχ. Twisted versions come from explicit ψ(x,χ) bounds (McCurley 1984; Bennett–Martin–O'Bryant–Rechnitzer 2018) through Ramaré's transfer (from memory) | explicit region plus finite computation, classes (a)+(d) |
| Helfgott-style explicit Σ μ(n)/n with coprimality and smoothing | [CITED: Helfgott, ternary Goldbach book (from memory)] | principal character, explicit (a)+(d) |
| M(x,χ) = Ω±(x^{1/2}) | [CITED: classical Landau oscillation argument; L(s, χ) has zeros on Re s = 1/2 (from memory)] | lower bound. Every control with a zero satisfies it, (N) |

**4.1. O-FE satisfies every bound of the form x E_α(x) [PROVED-here].**
1. Write 1/G = F · H with H(s) = [(1 + p^{β₀}u)(1 + p^{1−β₀}u)]^{−1}, where u = p^{−s}, and h = coefficients of H.
2. Then |h(p^k)| ≤ (k + 1)p^{kβ₀} (for β₀ ≥ 1/2), and M_G(x) = Σ_k h(p^k) M(x/p^k, χ).
3. For p^k ≤ √x, the terms contribute ≪ x E(√x) Σ (k + 1)p^{−k(1−β₀)} ≪ x E(√x).
4. For p^k > √x, use |M(y)| ≤ y: the terms contribute ≪ x (log x)² x^{−(1−β₀)/2}.
5. Both are ≪ x E_α(x) with a smaller c.

So O-FE, which has a whole vertical line of zeros on Re s = β₀, satisfies every classical-strength bound, including
KV-strength. Its coefficients are unbounded, (−1)^k p^{kβ₀} up to the factor, so the failure of "bounded μ" does not matter
here.

**4.2. O7 satisfies every such bound.** O7's inverse coefficients are μf, with 1-bounded completely multiplicative f. Its M
carries an x^{β}-size drift from the branch singularity (cf. `step5-shifted-corr/.../s1-correlations-lambda-mu.md`, O7),
and x^β = o(x E_α(x)).

**4.3. O8 family.**
- O8, O8′, O8″ and O8c have rational factors in s, so they are not Dirichlet series with Möbius-type coefficients. The
  statements are undefined for them, and they pass vacuously.
- The Dirichlet-series analogue of a planted zero is O-FE or O7.

**4.4. Beurling (DMV).**
- [CITED: Diamond–Montgomery–Vorhauer 2006 (from memory)] There are Beurling systems with ψ_B = x + O(x E_{1/2}) and with
  zeros on σ = 1 − c/log t, so dVP strength is optimal for Beurling.
- So Beurling systems satisfy dVP-strength bounds and fail KV-strength bounds.
- The KV bound is a genuine arithmetic (integer) input beyond multiplicativity, namely Vinogradov's mean-value theorem for
  Σ n^{−it}. Its zero content is still only a region of width (log t)^{−2/3−} near σ = 1, class (b).
- This is the strongest "non-Beurling" x-bound in the family, and it is still (N) at Re s ≤ 1 − δ.

**4.5. DH.** DH fails every bound in the table, because 1/DH has poles in Re s > 1, so M_DH(x) ≠ O(x). The failure is a
constraint only in Re s > 1, which is trivial for χ₋₄.

## 5. Numerics (uncertified floats, numpy int64 cumsum, μ sieve to N = 10⁷, about 3 s)

- M(10⁷) = 349. max M = 1326 (x = 9 046 745). min M = −936 (x = 4 845 633).
- max |M(x)|/√x:
  - 1.1547 over all x, at x = 3;
  - 0.6556 over 10² ≤ x ≤ 10⁷, at x = 629 021, where M = −520;
  - 0.5031 over 10⁶ ≤ x ≤ 10⁷, at x = 3 004 617.
- S(10⁷) = 1.27328506, and S(10⁷) − 4/π = 4.55e−5. max_{10² ≤ x ≤ 10⁷} |S(x) − 4/π|·√x = 0.661.
- The elementary bound of 3.1 holds on [1, 10⁷]. |S| > 1 on all of [10⁶, 10⁷]. The first x with |S| > 1 is 3.
- These numbers agree with square-root cancellation, but they are a finite window, class (d). They prove nothing about
  zeros.
- The pytest entry point is `m1_check.check(10**5)`, about 0.1 s.

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Σ μχ₋₄(n)/n = 1/L(1,χ) (Landau) | N, (b) | O-FE, O7, Beurling-PNT; O8 vacuous | only L(1+it) ≠ 0 |
| \|S(x)\| = O(1); explicit \|S\| ≤ (4/π)(3/2 + 1/(2x)) [PROVED-here] | N, trivial | O-FE, O7, Beurling; DH fails only via zeros in σ > 1 | gives abscissa ≤ 1 only |
| "\|S(x)\| ≤ 1 for all x" for μχ₋₄ | FALSE | — | S(3) = 4/3, S → 4/π. The valid ≤ 1 theorems are for μ·1_{(n,q)=1} |
| S(x) − 4/π = O(x^{θ−1}) | REFORMULATION (≡ M = O(x^θ), Lemma 2.1; ≡ GRH at θ = 1/2+) | none with a zero at β > θ | zero-free half-plane |
| M(x,χ) ≪ x exp(−c√log x) (dVP) | N, (a)/(b) | O-FE, O7, Beurling (DMV) | x^{β₀} = o(bound) for every β₀ < 1 |
| M(x,χ) ≪ x E_{3/5} (Korobov–Vinogradov) | N, (b) | O-FE, O7 (Beurling fails, only near σ = 1) | width (log t)^{−2/3−} near σ = 1 |
| Explicit Ramaré / El Marraki / Cohen–Dress / Helfgott type | N, (a)+(d) | O-FE, O7 | sub-power saving plus finite computation |
| Granville–Soundararajan one-sided Σ λχ/n ≥ −δ₀ | N | O7 and every 1-bounded completely multiplicative f | uses only multiplicativity and \|f\| ≤ 1 |
| M(x,χ) = Ω±(√x) | N | every control with a zero | a lower bound; any zero produces it |
| M(x,χ) = O(√x) (Mertens-type) | REFORMULATION, stronger than GRH [CONJ, likely false] | none with off-line zeros | implies GRH plus simple zeros |
| Any uniform-in-x bound with (Z) content at β ≤ 1 − δ | must be power saving ⟹ REFORMULATION (Prop. 2.3) | — | M = Ω(x^{β₀−ε}) if there is a zero at β₀ |

**Strand verdict: NEGATIVE.** The explicit/classical Mertens family for χ₋₄ is closed. Every known unconditional bound is
(N) or class (a)/(b). Every bound with (Z) content is a power saving and is a [REFORMULATION] by Prop. 2.3.
