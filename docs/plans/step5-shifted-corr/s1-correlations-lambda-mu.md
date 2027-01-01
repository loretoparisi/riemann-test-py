# S1: shifted correlations of Λχ, μχ, λχ, χ·n^{it} and χ (NEGATIVE)

Step 5 scout, strand S1, 1 Jan 2027. Theory only: no Lean, no numerics, no PR. I took ideas only.
Tags: [PROVED-classical] = in the literature; [PROVED-here] = short proof given below; [COND] = conditional or heuristic
step; [CONJ] = conjecture; [from memory] = citation or exponent not checked against the source.
Notation: C_f(h; x) = Σ_{n≤x} f(n) conj f(n+h). For a nonprincipal χ mod q, ψ(y, χ) = Σ_{n≤y} Λ(n)χ(n).

## 1. Exactly computable correlations: no zero information (item a)

**1.1 χ itself.** [PROVED-here] The function n ↦ χ(n) conj χ(n+h) has period q. So
C_χ(h; x) = (x/q) J_χ(h) + O(q), where J_χ(h) = Σ_{a mod q} χ(a) conj χ(a+h) (a Jacobi-type sum).
- Let q be prime, χ ≠ χ₀ and h ≢ 0. On a ∉ {0, −h}, the map a ↦ u = a/(a+h) is a bijection onto F_q \ {0, 1}, with inverse
  a = uh/(1−u). So J_χ(h) = Σ_{u≠0,1} χ(u) = −χ(1) = −1. At h ≡ 0 mod q, J_χ(h) = q − 1.
- χ₋₄: for odd h, one of n and n+h is even, so C = 0. Since χ₋₄(n+2) = −χ₋₄(n), C_{χ₋₄}(h; x) = ∓x/2 + O(1) for
  h ≡ 2 or 0 (mod 4).
- For composite q, the CRT makes J_χ(h) multiplicative over the prime-power components.
- The shifted Dirichlet series Σ_n χ(n) conj χ(n+h) n^{-s} equals q^{-s} Σ_a χ(a) conj χ(a+h) ζ(s, a/q), a combination of
  Hurwitz zetas. It has one simple pole, at s = 1, with residue J_χ(h)/q. No L(s, χ) appears, so zeros cannot appear either.
- This is a power-saving correlation (error O(q) = O(x⁰)), but it carries no information about zeros. It also holds verbatim
  for the Davenport–Heilbronn coefficients, which are periodic mod 5 (control O6). So it is blocked.

**1.2 χ·n^{it}.** [PROVED-here] Let w(n) = (n/(n+h))^{it}. Then w(n) = 1 + O(|t|h/n), and its total variation on [1, x]
is O(|t|h). Partial summation against the periodic part of 1.1 gives
C_{χn^{it}}(h; x) = (J_χ(h)/q) Σ_{n≤x} w(n) + O(q(1+|t|h)) = (x/q) J_χ(h) + O(q(1+|t|h) + |t|h log x).
- Mixed twists work the same way. The correlation of χ n^{it} with χ n^{iu} is
  (J_χ(h)/q) x^{1+i(t−u)}/(1+i(t−u)) + O_{q,t,u}(h log x): an integral.
- These are exact with power saving, and zero-free of content for the same reason as 1.1.

**1.3 A mixed correlation of Λχ against a periodic function is type A.** [PROVED-here] For ψ running over characters mod q:
Σ_{n≤x} Λ(n) χ(n) conj χ(n+h) = Σ_{a mod q} χ(a) conj χ(a+h) ψ(x; q, a) = φ(q)^{-1} Σ_ψ c_ψ(h) ψ(x, ψ),
with c_ψ(h) = Σ_a χ(a) conj χ(a+h) conj ψ(a).
- A power saving here is exactly a power-saving PNT in progressions mod q. That is two-sided and GRH-strength (outcome (e)).
- For χ = χ₋₄ itself, c_ψ(h) ≠ 0 only for principal ψ (χ(a)conj χ(a+h) is supported on odd a with a+h odd and depends
  only on h mod 4), so this mixed correlation is a PNT for ζ in progressions mod 4 and does not involve L(s, χ₋₄) at all.
- General rule [COND]: a correlation sees zeros only if at least one factor is a "denominator" function (Λχ, μχ or λχ, i.e. the
  coefficients of L'/L, 1/L or L(2s)/L(s)).

**1.4 Numerator functions do have power savings, with no zero content.** [PROVED-classical]
- Σ_{n≤x} d(n)d(n+h) = x P_h(log x) + O(x^{2/3+ε}) (Deshouillers–Iwaniec 1982, Motohashi 1994) [from memory for the
  exponent].
- The same holds for r₂(n)r₂(n+h), where r₂ = 4(1*χ₋₄) (Estermann 1932, later improved spectrally) [from memory].
- Shifted convolutions Σ λ_f(n)λ_g(n+h) of cusp forms (Good, Sarnak, Blomer) [from memory].
- Their Dirichlet series are products of entire L-functions, so this is candidate D of step5-arith-input-candidates §3.
- The shifted Dirichlet series D(s, h) has poles at the spectral points s = 1/2 ± it_j (Kuznetsov). These are not zeros of
  L(s, χ).

## 2. Unconditional state of the art for μχ, λχ, Λχ (item b)

Fixed h: no asymptotic is known for Σ μ(n)μ(n+1), Σ λ(n)λ(n+1) or Σ Λ(n)Λ(n+2). These are the Chowla and Hardy–Littlewood
conjectures [CONJ]. The best fixed-h results are non-trivial upper bounds without an asymptotic:
- Harman–Pintz–Wolke (1985): |Σ λ(n)λ(n+1)| ≤ x − x/(log x)^{7+ε}, a saving of only about x/(log x)^{7+ε} [from memory].
- Matomäki–Radziwiłł (2015): |Σ λ(n)λ(n+1)| ≤ (1 − δ)x, and sign patterns [from memory].

| Result | Statement | Saving | Range in h |
|---|---|---|---|
| Matomäki–Radziwiłł, Ann. Math. 2016 | Σ_{y<n≤y+H} λ(n) = o(H) for almost all y ≤ x; also for real bounded multiplicative f, in terms of its mean | (log H)^{-c} + (log x)^{-c} [from memory] | H → ∞ arbitrarily slowly |
| Matomäki–Radziwiłł–Tao, ANT 2015 (averaged Chowla/Elliott) | Σ_{h≤H} \|Σ_{n≤x} λ(n)λ(n+h)\| = o(Hx); the Elliott version needs f non-pretentious | about log log H/log H + (log log x)^{-c} [from memory] | H → ∞ |
| Tao, Forum Math. Pi 2016 (log two-point Elliott) | Σ_{x/ω<n≤x} f(n) conj g(n+h)/n = o(log ω) if inf_{\|t\|≤Ax, q≤A} D(f, χ n^{it}; x) → ∞ | o(1) only | fixed h, logarithmic weights |
| Helfgott–Radziwiłł 2021; Pilatte 2023 | quantitative log two-point Chowla | (log log x)^{-c}, then (log x)^{-c} [from memory] | fixed h, logarithmic weights |
| Tao–Teräväinen, JTNB 2018 (odd-order log Chowla); Duke 2019 (structure of log correlations) | odd-order log Chowla; structure of log correlations (pretentious main terms) | o(1) | fixed h, logarithmic weights |
| Klurman, Compositio 2017 | for pretentious f, g: C = x · Euler-product main term + o(x) | o(1) | fixed h |
| Lavrik 1961; Mikawa 1992 | Σ_{h≤H} \|Σ_{n≤x} Λ(n)Λ(n+h) − 𝔖(h)x\|² ≪ H x²(log x)^{-A}: Lavrik for H = x, Mikawa for H ≥ x^{1/3+ε} | (log x)^{-A} | long ranges [from memory] |
| Matomäki–Radziwiłł–Tao, Proc. LMS 2019 (Λ, d_k correlations I) | Σ_{h≤H} \|C_Λ(h) − 𝔖(h)x\| ≪_A H x(log x)^{-A} | (log x)^{-A} | x^{8/33+ε} ≤ H ≤ x^{1−ε} [from memory] |
| Matomäki–Radziwiłł–Tao, Math. Ann. 2019 (part II) | d_k·d_l correlations in short ranges of h; Λ only for longer ranges | o(1) or log-power | H ≥ (log x)^{C_k} [from memory] |
| Montgomery–Vaughan, Acta Arith. 1975 (Goldbach) | the number of exceptional n ≤ x is ≪ x^{1−δ} | a power saving, but in the COUNT of exceptions | all even n ≤ x |
| Heath-Brown, Proc. LMS 1983 ("Prime twins and Siegel zeros") | a Siegel zero β₁ → 1 implies Σ_{n≤x} Λ(n)Λ(n+2) ~ 𝔖(2)x in a range of x | asymptotic, conditional on the zero | fixed h; classic zero ⇒ correlation implication, works only as β → 1, i.e. outcome (b) [from memory] |
| Titchmarsh divisor problem (Fouvry 1985; Bombieri–Friedlander–Iwaniec 1986) | Σ_{p≤x} d(p−1) = main + O(x(log x)^{-A}) | (log x)^{-A} | — [from memory] |

- The twist by χ is free: Λχ(n) conj Λχ(n+h) splits into twin-prime counts in residue classes mod q, with a χ-twisted
  singular series 𝔖_χ(h). The same theorems apply with the same savings.
- For every entry, the size of the error term is o(1) or (log x)^{-A}. Every entry that involves Λ or μ has no power saving.
- Source of the savings: Siegel–Walfisz or the classical zero-free region on the major arcs, combined with zero-density
  estimates for characters of small conductor in short intervals (Huxley type). That is outcomes (a) and (c).
- The Montgomery–Vaughan power saving counts exceptions. Its proof uses Gallagher's log-free zero density plus
  Deuring–Heilbronn (outcomes (b) and (c)). It cannot exclude a zero: a zero with β < 1 shifts every representation count by
  only x^β = o(x), so no n becomes exceptional.

## 3. How an off-line zero enters, and what a power saving would mean (item c)

**3.1 Exact identities.** [PROVED-here] Let a be supported on [1, x] and S(α) = Σ a_n e(nα).
- (i) Σ_{h∈ℤ} |C_a(h)|² = ∫_0^1 |S(α)|⁴ dα (Parseval).
- (ii) The Fejér-weighted shift average is a short-interval second moment:
  Σ_{|h|<H} (H − |h|) C_a(h) = Σ_{m∈ℤ} |Σ_{m<n≤m+H} a_n|² =: V_a(x, H).
  Proof: expand the square. The pair (n, n') lies in a common window (m, m+H] for exactly (H − |n − n'|)_+ values of m.

So averaged correlations are the variance of a in short intervals. That is the Selberg (1943) / Saffari–Vaughan (1977) /
Goldston–Montgomery (1987) object.

**3.2 What a zero contributes.** [COND, standard heuristic] Take a = Λχ. The explicit formula gives
ψ(y + H, χ) − ψ(y, χ) ≈ −Σ_ρ H y^{ρ−1} for H|γ| ≤ y. So a zero ρ = β + iγ contributes about
H² ∫_1^x y^{2β−2} dy ≍ H² x^{2β−1}/(2β−1) to V (for β > 1/2).
- The contributions of distinct zeros are almost orthogonal in L² (Plancherel in the Mellin variable), and V is a positive
  quadratic form, so different zeros cannot cancel each other. This is the key difference from the one-sided linear sums of
  types A, B and E.
- On the Fourier side, the same term sits on the arcs a/r with q | r. It is quadratic in the zero (the disjointness lemma
  of S3 §3; S5 P2 check ΔC ≈ 𝔖Z₁): per shift h it is about 𝔖(h)·2x^{2β−1}/(2β−1), not x^β/|ρ|. So
  Σ_{h≤H} |C(h) − 𝔐(h)x|² ≳ H x^{4β−2} unless there is arithmetic cancellation in h. (The argument in 3.3 uses the
  Fejér form H² x^{2β−1}, which is consistent with this.)
- Model main terms for V:
  - about H x log(x/H) in the random model [CONJ] (Goldston–Montgomery / Montgomery–Soundararajan);
  - ≪ H x^{1+ε} under GRH [COND] (Selberg-type).
- For μχ, the residue of 1/L at ρ gives H² x^{2β−1}/|L'(ρ)|², and V_{μχ} ≍ Hx is expected. λχ behaves the same way.

**3.3 Power saving means a zero-free strip.** Suppose Σ_{h≤H} |C_{Λχ}(h) − 𝔐(h)x| ≪ H x^{1−δ} for some H = x^θ.
- Then V = (main) + O(H² x^{1−δ}), and the zero term H² x^{2β−1} is excluded once 2β − 1 > 1 − δ, i.e. β > 1 − δ/2.
- The converse holds up to ε: a zero-free strip Re s > 1 − δ/2 gives such bounds by the explicit formula.
- Rigorous version (proportional windows H = δ′y): if ∫_X^{2X} |ψ(y(1+δ′), χ) − ψ(y, χ)|² dy ≪ X^{2σ₀+1+ε} for all X, then
  y^{-σ}(ψ(y(1+δ′)) − ψ(y)) ∈ L²(dy/y) for every σ > σ₀. Its Mellin transform −(L′/L)(s)((1+δ′)^s − 1)/s is therefore
  analytic on Re s > σ₀, so L(s, χ) has no zeros there ((1+δ′)^ρ ≠ 1 is automatic, since (1+δ′)^s = 1 only on Re s = 0
  and Re ρ > 0). [PROVED-classical in method:
  Plancherel / Paley–Wiener on a strip.]
- This long-range statement is an L² form of ψ(x, χ) ≪ x^{σ₀+ε}: two-sided and GRH-equivalent up to ε (outcome (e)). The
  short-range exponent bookkeeping β > 1 − δ/2 is [COND], only a heuristic.
- So a power-saving averaged correlation of a denominator function is exactly as hard as quasi-GRH at 1 − δ/2. No known
  method gives δ > 0.
- With zero density N(σ, T) ≪ T^{A(1−σ)} log^B T and the Vinogradov–Korobov region, the zero sum Σ_ρ x^{2β−1} gives only
  V ≪ H² x exp(−c(log x)^{1/3−ε}) [from memory: Huxley-range results for H ≥ x^{1/6+ε}]. So δ = 0: outcomes (b) and (c).

**3.4 Is there a non-circular power saving?** Within this strand, every power saving in Section 1 or 2 is of one of three
kinds:
- it comes from periodicity or modularity of a numerator function (1.1, 1.2, 1.4), with no zeros involved;
- it is a saving in a count of exceptions (Montgomery–Vaughan), derived from zero density (outcome (c));
- it is a two-sided PNT in disguise (1.3), which is outcome (e).

None excludes a fixed β < 1.

## 4. Controls (item d)

- **O6 (Davenport–Heilbronn).**
  - Correlations of the DH coefficients are exact periodic sums mod 5, with an O(1) error, so the facts in 1.1 hold for DH.
    That confirms they carry no zero information.
  - DH has no Euler product, so Λ_DH is only defined as the coefficient sequence of −F′/F.
  - DH has zeros with Re s > 1, so the coefficients of −F′/F grow like n^{σ₁−1} with σ₁ > 1. They are not bounded by Λ,
    and neither the Type I/II decompositions nor the MRT/Tao hypotheses apply.
  - So the Λ-results of Section 2 are not DH statements. They pass O6 vacuously.
- **O7 (fake χ).** Let f(p) = χ₋₄(p) for p ≢ 1 (4), and f(p) = 1 − c p^{β−1}(1 + cos(γ log p)) for p ≡ 1 (4).
  - (i) f is 1-bounded, real and completely multiplicative. Every theorem in Section 2 that is stated for all 1-bounded
    multiplicative f applies to it:
    - the MR and MRT averaged results apply, in their pretentious-case form;
    - Tao's theorem has a vacuous hypothesis, since f pretends χ₋₄;
    - Klurman's asymptotic applies, with a convergent change in the local factors at p ≡ 1 (4).
    
    So f has the same o(1) correlation behaviour as χ₋₄ [PROVED-classical, by the statements; the transfer of hypotheses is
    checked for Klurman, MR and MRT-Elliott, which are stated for general f; from memory on the exact conditions].
  - (ii) Its prime function Λ_f(p^k) = f(p)^k log p satisfies |Λ_f| ≤ Λ and has an Euler product. It also has
    ψ_f(y) − ψ(y, χ₋₄) = −(c/(2β)) y^β (1 + O(β/|γ|)) + lower-order terms (the factor ½ is the density of split primes),
    an x^β drift exactly like a zero.
  - The short-interval drift −(c/2)H y^{β−1}(1 + cos(γ log y)) (as in p1-twist-nit §5) puts H² x^{2β−1} into V_{Λ_f}. So O7 **violates** every
    power-saving statement of 3.3 and **satisfies** every log-power statement: x^β = o(x(log x)^{-A}).
  - Whether the MRT Λ-correlation proof transfers verbatim to Λ_f is [COND], and I expect yes. Its major-arc input needs only
    log-precision for F_f(s, ψ) = L(s, χ₋₄ψ)G_ψ(s) near Re s = 1, and G_ψ is regular there. Its Type I/II input uses only
    multiplicativity and boundedness.
  - This is decisive: the known correlation technology cannot separate χ₋₄ from a model with zeros at a fixed β < 1.
- **O-Beurling.** The shift n + h is undefined for Beurling integers, so shifted correlations are formally outside the class
  B of p3. They do use the additive structure of ℤ.
  - That structure buys only o(1) or log-power precision. On the analytic side, the proofs use Beurling-valid ingredients
    (the zero-free region and zero density on the major arcs), which DMV/BDV systems lack only at the 1 − o(1) level.
  - So passing O-Beurling does not help at a fixed β.

## VERDICT

**NEGATIVE** on all five functions.
- The outcome is (e), GRH-equivalent / type A, for the only version that would help, with (a)/(b)/(c) for everything known.
- For χ and χ·n^{it}, correlations are exact periodic sums or integrals with power-saving error (1.1, 1.2). They contain no
  L-function and hold verbatim for the DH coefficients.
- Mixed Λχ-against-periodic correlations are a two-sided PNT in progressions (1.3): type A/(e).
- For the denominator functions Λχ, μχ and λχ, the Fejér-averaged correlation is exactly a short-interval variance (3.1).
  There an off-line zero contributes a non-cancellable H² x^{2β−1}, so an averaged bound with power saving δ is equivalent,
  up to ε, to zero-freeness on Re s > 1 − δ/2 (3.3, rigorous in the long-range form).
- Every unconditional result (Tao, Tao–Teräväinen, Helfgott–Radziwiłł, Pilatte, MR, MRT I/II, Lavrik, Mikawa, Klurman) has
  o(1) or (log x)^{-A} savings. Their major-arc input is the classical zero-free region plus zero density, outcomes (a)/(b)/(c).
- The only power savings around are for numerator functions (no zero content) or for exceptional-set counts (zero density, (c)).
- The fake χ (O7) satisfies every known statement here: those stated for general bounded multiplicative f, and [COND] the
  MRT Λ version. Yet it has an x^β drift, which closes the strand.
