# c7: higher-order Fourier, short-interval and probabilistic mechanisms (census strand, NEGATIVE)

Census only, docs only. This file is research evidence, not progress on `PickHypF` or GRH. No Lean, no numerics.
Citations are from memory unless stated otherwise. Outcome classes, controls and labels are as in `BRIEF.md`.

**Read first (closed families, cited, not redone):**
- Möbius/Liouville: `/workspace/claude-loop/wt/step5-mobius-liouville/docs/plans/step5-mobius-liouville/README.md`.
  Its M3 (`m3-multiplicative.md` §1.2–1.7) already classifies Matomäki–Radziwiłł, MRT, Tao log-Chowla,
  Tao–Teräväinen, Helfgott–Radziwiłł and Sarnak-type disjointness (incl. Green–Tao nilsequences for μ) as (N),
  with the control O-BM (bounded ±1 multiplicative f, finite pretentious distance to χ₋₄, yet 1/F has a pole at a
  prescribed b < 1). M1 Prop. 2.3 gives the dichotomy "a zero at β₀ forces M ≠ O(x^θ) for every θ < β₀".
- Pretentious: `/workspace/claude-loop/wt/step5-pretentious/docs/plans/step5-pretentious/README.md` (O7, O-Beurling).
- Euler-sign: `/workspace/claude-loop/wt/step5-euler-sign/docs/plans/step5-euler-sign/README.md`
  (Chebyshev bias one-sided ⇔ GRH: closed as the Landau one-sided type).
- Additive shift (`step5-shifted-corr`), Landau/Ω (`step5-landau*`, `step5-omega*`), value distribution, zero density,
  Turán power sums, Littlewood: closed per BRIEF.

This strand therefore only has to check the mechanisms *not* literally covered there: the short-interval results for
**Λχ₋₄** (not μ), the Gowers-norm / nilsequence statements for **Λχ₋₄**, exponential sums over primes, random
multiplicative models, multiplicative chaos, and the unconditional prime-race theorems for mod 4.

## 0. One structural lemma that governs the whole strand

**Lemma 0 (short-window invisibility) [PROVED-here, sketch; standard truncated explicit formula].** Let
ψ(x, χ) = Σ_{n≤x} Λ(n)χ(n), χ = χ₋₄. By the truncated explicit formula (Davenport ch. 19/20, [CITED (from memory)]),
for 2 ≤ h ≤ x and T ≤ x,

  ψ(x+h, χ) − ψ(x, χ) = − Σ_{|γ|≤T} ((x+h)^ρ − x^ρ)/ρ + O(x log² x / T).

A single zero ρ₀ = β₀ + iγ₀ contributes at most |(x+h)^{ρ₀} − x^{ρ₀}|/|ρ₀| ≤ h x^{β₀−1}(1 + O(h/x)), i.e. a relative
contribution x^{β₀−1} to a window of length h. Consequences:
1. Any statement "ψ(x+h,χ) − ψ(x,χ) = o(h)" (or the μ/λ analogue), for any h = h(x), even for all x, is consistent
   with a zero at every fixed β₀ < 1 as far as that zero alone is concerned. Such statements constrain only the
   **number** of zeros with |γ| ≲ x/h, i.e. they are (c)-type (density) in content.
2. To exclude a zero at β₀ one needs a relative saving x^{β₀−1−ε} in the window, i.e. a power-saving short-window
   bound. Summing windows recovers a long power-saving bound, which by M1's dichotomy is a zero-free half-plane
   reformulation.
3. The same holds for any bounded-weight average over windows (almost-all-x statements): the zero term is x^{β₀−1}
   relative, below every (log x)^{−A}.

So every result whose saving is o(1), (log x)^{−A}, (log log x)^{−c}, or any averaged-in-x o(1), has no individual-zero
content below Re s = 1 except through its proof's inputs (zero-free region near 1, zero density).

## 1. Short intervals

### 1.1 Selberg 1943 and successors (Λχ₋₄ in short intervals)
- [COND RH/GRH] Selberg 1943 (from memory): under RH, ψ(x+h) − ψ(x) ~ h for almost all x when h/log² x → ∞.
  The χ₋₄ version under GRH for χ₋₄ is identical. Not usable (conditional).
- [CITED (from memory): Selberg 1943, Huxley 1972, Heath-Brown] Unconditionally, almost all intervals
  (x, x + x^{1/6+ε}] contain the expected number of primes in each class mod 4 (Huxley's density exponent 12/5 gives
  x^{1/6+ε}); all intervals (x, x + x^{7/12+ε}] (Huxley; Baker–Harman–Pintz get primes in x^{0.525}).
  - Class **(c)**: the proofs *are* zero-density estimates (plus, for BHP, sieve: closed family).
  - By Lemma 0 the conclusions cannot exclude any single zero with β < 1.
  - Controls: DH has no Λ; O-FE (p, β₀) perturbs Λ_G only on powers of one prime p. Λ_G(p^m) differs from
    Λχ₋₄(p^m) by ≍ p^{mβ₀} log p. Only the O(1) windows around some p^m ≍ x are affected. So O-FE passes the
    almost-all statements. It fails the all-intervals statement for windows around p^m once β₀ > 7/12. That failure
    is the density/per-prime content already recorded (c4 §4: N_G(β₀,T) ≍ T), class (c), not a new separation.
    Beurling: short intervals of generalized integers are
    defined but the Beurling zero-density theory is what DMV/BDV violate near Re s = 1, i.e. the control fails only
    through a density/near-1 statement. Consistent with (c).

### 1.2 Matomäki–Radziwiłł and descendants
- For μχ₋₄, λχ₋₄: **CLOSED: Möbius/Liouville** (M3 §1.2, (N); O-BM passes).
- For Λχ₋₄: [CITED (from memory): Matomäki–Radziwiłł–Teräväinen and Matomäki–Teräväinen 2019–2023] results on
  primes/Λ in almost all intervals of length x^{θ} with θ below the Huxley range (e.g. x^{0.45}-type for products of
  primes, "almost primes in almost all short intervals" of length (log x)^{3.51}, Teräväinen 2016). These combine
  MR-type Dirichlet-polynomial mean values with **zero density** or with sieve (Harman). Class **(c)** / CLOSED: sieve.
  Lemma 0 applies: no individual-zero content.

### 1.3 Maier-type irregularities
- [CITED (from memory): Maier 1985; Granville–Soundararajan 2007 "uncertainty principle"; Friedlander–Granville for
  APs] ψ(x + (log x)^λ) − ψ(x) is not ~ (log x)^λ for λ > 1 fixed; the same irregularity holds in each class mod 4.
- The proof is Buchstab-function oscillation + Gallagher/Siegel-type control of exceptional zeros for moduli
  around the Maier matrix; it is an Ω-statement. Class **(N)** (CLOSED: Landau/Ω); it is true for every control that
  has the relevant sieve structure, and says nothing about β < 1 zeros of L(s, χ₋₄) (Lemma 0).

## 2. Higher-order Fourier analysis

### 2.1 Green–Tao nilsequence orthogonality, Gowers norms of Λχ₋₄
- [CITED (from memory): Green–Tao, Annals 2012 "The Möbius function is strongly orthogonal to nilsequences"]
  Σ_{n≤N} μ(n)F(g(n)Γ) ≪_{A} N(log N)^{−A}. **CLOSED: Möbius/Liouville** (M3 §1.7). Its proof uses Siegel–Walfisz,
  i.e. the (a)/(b) zero-free region near 1 (ineffectively); the saving is a log power, so by Lemma 0 it is (b)/(N).
- [CITED (from memory): Green–Tao 2008/2010; Green–Tao–Ziegler 2012 inverse U^{s+1}] After the W-trick,
  ‖Λ_{b,W} − 1‖_{U^k[N]} = o(1); the rate is ineffective/very weak (Tao–Teräväinen 2021 quantitative:
  (log log N)^{−c}, from memory). Since χ₋₄ is 4-periodic, Λχ₋₄ = Σ_{a mod 4} χ₋₄(a)Λ·1_{n≡a(4)}, so
  ‖Λχ₋₄ − (model)‖_{U^k} = o(1) follows with the model Λ restricted to classes; Λχ₋₄ itself is **not** Gowers-small
  (it correlates with e(n/4)).
  - Zero content: the o(1) in the relevant class-mod-4 main terms is exactly PNT in APs mod 4, class **(a)/(b)**.
    Any power-saving Gowers bound would, at k = 2 and the phase e(n/4), give a power-saving bound for ψ(x,χ₋₄):
    a zero-free half-plane [REFORMULATION].
  - Controls [PROVED-here, elementary]: the Λ-version of O-BM (F = L·(s−b)H, coefficients of −F′/F equal Λχ₋₄
    except on a set of primes of counting function ≍ x^{b}/log x) differs from Λχ₋₄ by g with ‖g‖_{L¹[N]} ≪ N^{b}
    (normalized: N^{b−1}) and ‖g‖_∞ ≪ log N. Using ‖g‖_{U^k} ≤ ‖g‖_{L^{p_k}}, p_k = 2^k/(k+1) (Gowers–Cauchy–Schwarz
    / Eisner–Tao, from memory), ‖g‖_{U^k} ≪ (log N)·N^{(b−1)/p_k} → 0. So O-BM (Λ-version) satisfies every o(1)
    Gowers/nilsequence statement χ₋₄ satisfies. It has an off-line singularity at b. ⇒ (N).

### 2.2 Exponential sums over primes twisted by χ₋₄ (Vinogradov–Vaughan minor arcs)
- [CITED (from memory): Vinogradov 1937, Vaughan 1977] For |α − a/q| ≤ q^{−2}, (a, q) = 1,
  Σ_{n≤x} Λ(n)χ₋₄(n)e(αn) ≪ (x q^{−1/2} + x^{4/5} + x^{1/2}q^{1/2}) log⁴ x. This is an **unconditional power-saving**
  bound, the only one in this strand, so it needs a direct check.
- **Zero content [PROVED-here, sketch].** For α = a/q with (q, 4) = 1, e(an/q) = φ(q)^{−1} Σ_{ψ mod q} τ(ψ̄)ψ(a)ψ̄(n)
  for (n, q) = 1. The zeros of L(s, χ₋₄) enter only through the principal ψ, with weight τ(ψ₀)/φ(q) = μ(q)/φ(q).
  A zero at β₀ contributes ≍ x^{β₀}/φ(q), which is always ≤ x q^{−1/2} (the first term of the bound). All other
  terms involve L(s, χ₋₄ψ̄), different L-functions. At q | 4 (α near 0, 1/4, 1/2, 3/4: the major arcs that carry
  L(s, χ₋₄)) the bound is trivial (x q^{−1/2} ≍ x). Hence the minor-arc bound is consistent with a zero of
  L(s, χ₋₄) at every β₀ < 1: class **(N)** for L(s, χ₋₄). (Like Bombieri–Vinogradov, it constrains families of
  L(s, χ₋₄ψ) on average over q, i.e. density (c), not a single L-function.)
- This is also the additive-structure input singled out in the pretentious README ("What escapes"); it escapes
  O7/O-Beurling but, as shown, carries no L(s, χ₋₄) zero content. CLOSED-adjacent to additive shift.

## 3. Probabilistic models

### 3.1 Random multiplicative functions (Wintner, Helson, Harper)
- [CITED (from memory): Wintner 1944] For Rademacher random multiplicative f, Σ_{n≤x} f(n) = O(x^{1/2+ε}) almost
  surely ("RH holds almost surely"). [CITED (from memory): Harper, Forum Math. Pi 2020] For Steinhaus/Rademacher f,
  E|Σ_{n≤x} f(n)| ≍ √x/(log log x)^{1/4} (better than square-root cancellation, confirming Helson's conjecture; from memory).
- Zero content: these are statements about a probability measure on multiplicative functions. χ₋₄ (or μχ₋₄) is a
  single, measure-zero point; no almost-sure statement transfers to it. The deterministic controls O-BM and O7 are
  also measure-zero points. Class **(N)** (model only). Harper's deterministic corollary for character sums
  (typical size of Σ_{n≤x} χ(n) over χ mod large prime r, 2023, from memory) is an average over the family, i.e. (c)
  at best, and does not involve L(s, χ₋₄).

### 3.2 Multiplicative chaos / Fyodorov–Hiary–Keating
- [CONJ] Fyodorov–Hiary–Keating maximum of |ζ| (or |L|) in a random unit window. [CITED (from memory):
  Arguin–Belius–Bourgade–Radziwiłł–Soundararajan 2019; Arguin–Bourgade–Radziwiłł 2020–2023; Saksman–Webb 2020]
  unconditional upper/lower bounds for max_{|h|≤1} log|ζ(½+it+ih)| for most t, and convergence of randomly shifted
  ζ on the critical line to Gaussian multiplicative chaos.
- These are distributional statements on Re s = ½ (or of ζ on mesoscopic windows). **CLOSED: value distribution**;
  zero content (N) (only zeros *on* the line / counting near the line). The controls: DH has the same Selberg-type
  CLT on the line (its Euler-product-free part is a sum of two Euler products; Bombieri–Hejhal type, from memory),
  O-FE differs by a bounded almost-periodic factor invisible after normalization (as in local-s5 L4).

## 4. Prime races mod 4 (unconditional theorems)

Let Δ(x) = π(x;4,3) − π(x;4,1).
- [CITED (from memory): Littlewood 1914] Δ(x) changes sign infinitely often, unconditionally. Proof: dichotomy — if GRH
  for χ₋₄ fails, Landau's theorem gives Δ = Ω±(x^{Θ−ε}); if GRH holds, Littlewood's Ω±(√x log log log x / log x).
  Class **(N)**: true whatever the zeros are. CLOSED: Landau/Ω, Littlewood.
- [CITED (from memory): Knapowski–Turán 1962–65, Comparative prime-number theory I–VIII] sign changes of Δ in
  explicit ranges [T, T^{c}] / [T, exp(…)], unconditionally for mod 4 using the Turán power-sum method; some results
  need the Haselgrove condition (no zeros of L(s, χ₋₄) in 0 < σ < 1, |t| ≤ A) — a **finite window (d)** that is a
  verified hypothesis, not a consequence. CLOSED: Turán power sums.
- [CITED (from memory): Kaczorowski 1992–1995] the number of sign changes of Δ in [2, T] is ≥ c log T
  unconditionally (and larger under hypotheses); Kaczorowski–Pintz one-sided oscillation: a zero β₀ + iγ₀ gives
  Δ = Ω±(x^{β₀−ε}). Class **(N)**: lower bounds on oscillation are implied by, never contrary to, zeros.
- [COND GRH+LI] Rubinstein–Sarnak 1994: logarithmic density of {Δ > 0} ≈ 0.9959. The Knapowski–Turán "density 1"
  conjecture is false in natural density under GRH (Kaczorowski, from memory). Not usable.
- [CITED: Hardy–Littlewood–Landau 1918] Σ_p χ₋₄(p)e^{−p/x} → −∞ ⇔ GRH for χ₋₄. **CLOSED: Euler-sign**
  (Landau one-sided) — a reformulation.
- Observation: the only direction of the prime-race literature that bears on *off-line* zeros is "zeros ⇒ more
  oscillation". An unconditional **upper** bound on oscillation (e.g. "Δ(x) ≥ −x^{θ} for all large x") would, by
  Landau's theorem applied to the Dirichlet series with the sign-definite weight, be a zero-free half-plane
  [REFORMULATION] of the closed one-sided type. None is known.

## 5. (LC): midpoint log-convexity of 𝓒ᴱ

- Every positivity in this strand is of two kinds: (i) mean-square Dirichlet-polynomial / Plancherel positivity
  (MR, Selberg, Huxley, Gowers norms as iterated L² averages), or (ii) probabilistic moments.
- (i) is exactly the "free" positivity of the known obstruction: Plancherel with an α-independent kernel plus
  Cauchy–Schwarz gives midpoint log-convexity wherever 1/L is holomorphic and is blind to the signed residue of 1/L′
  at an off-line zero. Gowers U^k norms are nested Cauchy–Schwarz of the same type. No α-dependent, sign-fixing
  kernel arises.
- (ii) Hölder log-convexity of moments in the **exponent** k (E|X|^k) is not log-convexity in the shift α; the chaos
  literature gives no statement about off-line residues.
- Verdict for (LC): nothing. Class (N) / REFORMULATION (if one insisted on a power-saving positivity).

## 6. Conclusion

No candidate is NEW. The governing reason is Lemma 0 plus M1's dichotomy: short-interval, higher-order-Fourier
and almost-all statements have saving o(1), (log x)^{−A} or averaged o(1), so an individual zero at β < 1 (relative
size x^{β−1}) is invisible; their unconditional inputs are the classical region near 1 and zero density.
The one power-saving unconditional input (Vinogradov–Vaughan minor arcs) carries L(s, χ₋₄) only with weight
μ(q)/φ(q), below its own error term. Prime-race theorems only go "zeros ⇒ oscillation". Probabilistic models concern
random objects (χ₋₄ is a null point) or critical-line value distribution. The Λ-version of O-BM passes all o(1)
statements (§2.1), as the μ-version does in M3.

## Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Selberg/Huxley short intervals, Λχ₋₄ | almost all (x, x+x^{1/6+ε}], all (x, x+x^{7/12+ε}] have ~ expected primes in each class mod 4 [CITED (from memory)] | (c) | O-FE (almost-all form only), O-BM(Λ); Beurling fails only via density | proof is zero density; Lemma 0 |
| Selberg h ≫ log² x | almost all intervals [COND RH] | COND | — | conditional |
| MR / MRT for μχ₋₄, λχ₋₄ | short/averaged cancellation o(1) [CITED, M3] | (N), CLOSED: Möbius/Liouville | O-BM | already classified |
| MR-type for Λ (MRT, Teräväinen, Matomäki–Teräväinen) | almost primes / primes in almost all short intervals [CITED (from memory)] | (c), CLOSED: sieve | O-FE, O-BM(Λ) | density + sieve; Lemma 0 |
| Maier / Granville–Soundararajan | ψ(x+(log x)^λ)−ψ(x) ≁ (log x)^λ [CITED (from memory)] | (N), CLOSED: Landau/Ω | all | Ω-result |
| Tao log-Elliott/Chowla, Tao–Teräväinen | log-averaged correlations o(log x) [CITED, M3] | (N), CLOSED: Möbius/Liouville | O-BM | pretentious-stable hypotheses |
| Green–Tao nilsequences (μ) | ≪ N(log N)^{−A} [CITED (from memory)] | (b)/(N), CLOSED: Möbius/Liouville | O-BM | Siegel–Walfisz input; log saving |
| Gowers norms of Λχ₋₄ (GT, GTZ) | ‖Λχ₋₄ − model‖_{U^k} = o(1) [CITED (from memory)] | (a)/(b)/(N) | O-BM(Λ) [PROVED-here, §2.1] | o(1); power-saving version ≡ zero-free half-plane |
| Vinogradov–Vaughan minor arcs | Σ Λχ₋₄(n)e(αn) ≪ (xq^{−1/2}+x^{4/5}+√(xq)) log⁴x [CITED (from memory)] | (N) for L(s,χ₋₄) | — (no L(s,χ₋₄) content) | zero enters with weight μ(q)/φ(q) ≤ error [PROVED-here, §2.2] |
| Random multiplicative f (Wintner, Harper) | a.s. O(x^{½+ε}); E\|Σf\| ≍ √x/(log log x)^{1/4} [CITED (from memory)] | (N) | all (deterministic controls untouched) | model only; χ₋₄ is a null point |
| Multiplicative chaos / FHK (ABBRS, Saksman–Webb) | max of log\|ζ\| on unit windows, chaos limit on Re s=½ [CITED (from memory)]; FHK [CONJ] | (N), CLOSED: value distribution | DH, O-FE | critical-line distribution only |
| Littlewood sign changes of Δ | Δ changes sign i.o. [CITED] | (N), CLOSED: Landau/Ω, Littlewood | all with the dichotomy | true for any zero configuration |
| Knapowski–Turán | sign changes in explicit ranges; some under Haselgrove [CITED (from memory)] | (N)/(d), CLOSED: Turán | — | power-sum method; Haselgrove is a verified window |
| Kaczorowski (–Pintz) | ≥ c log T sign changes; zero ⇒ Ω±(x^{β−ε}) [CITED (from memory)] | (N) | all | zeros ⇒ oscillation only |
| Rubinstein–Sarnak bias | log density 0.9959 [COND GRH+LI] | COND | — | conditional |
| Chebyshev bias one-sided | Σχ(p)e^{−p/x} → −∞ ⇔ GRH [CITED] | REFORMULATION, CLOSED: Euler-sign | — | Landau one-sided |
| (LC) from any of the above | none | (N) | — | Plancherel/Cauchy–Schwarz positivity, free where 1/L holomorphic |

**NEW candidates: none.**
