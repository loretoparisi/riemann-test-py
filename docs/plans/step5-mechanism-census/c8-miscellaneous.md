# c8: remaining miscellaneous families (census strand)

Census only, docs only. No Lean, no proofs attempted, no numerics (so no `c8_check.py`; this file makes no
numerical claim). Citations are from memory unless marked otherwise. Brief: `BRIEF.md`.

**Closed families checked first (cited, not redone).**
- Automorphic / Rankin–Selberg: `lessons/s5mech2-2026-12-31/rankin/REPORT.md`. Every nonnegative-coefficient
  auxiliary gives width ≍ 1/log(conductor), because Landau's theorem only sees the real abscissa.
- F3, `wt/step5-fe-euler/.../f3-automorphic-central-value.md`: §2.7 covers Iwaniec–Sarnak and
  Conrey–Soundararajan central values, §2.8 covers Platt, §2.6 covers Deuring–Heilbronn and Goldfeld.
- Theta/Poisson P6, `wt/step5-theta-poisson/.../p6-online-converse.md`: Waldspurger and Kohnen–Zagier are (N),
  Turing's method is (d), and theta positivity gives L(σ,χ₋₄) > 0 on the real axis (N).
- Value distribution, `wt/step5-value-distribution/.../README.md`: V1 universality (Baker is used there for
  ℚ-independence), V2 Bohr–Jessen, V4 Nevanlinna, and the blindness lemma in V3.
- Euler sign, `wt/step5-euler-sign/.../bochner_pd.md`: positive-definiteness in the Besicovitch B² mean is
  unconditional via density and is blind to density-zero sets.
- Möbius/Liouville M4: Nyman–Beurling–Báez-Duarte ≡ GRH.
- Speiser S3: the Conrey–Iwaniec spacing ⇒ no Siegel zero link is (b), family only.
- Pretentious P3 and Möbius M1: the Diamond–Montgomery–Vorhauer Beurling control.
- Littlewood and Jensen reports.

For each item below, the question is whether it has (Z) or (LC) content for L(s,χ₋₄) that is beyond density,
survives the controls, and is not ≡ GRH.

---

## (i) Central-value positivity and symmetry type

**i.1 Waldspurger / Kohnen–Zagier.**
- [CITED: Kohnen–Zagier 1981 (from memory)] For f of level 1 and weight 2k, with g its weight-k+½ Shimura
  correspondent and D a fundamental discriminant with (−1)^k D > 0:
  L(f, D, k) = c_f · |c(|D|)|² · |D|^{½−k} ≥ 0.
- [CITED: Waldspurger 1981] The general form: L(½, f⊗χ_D) is proportional to |c(|D|)|².
- Content: nonnegativity at the **central point only**, for GL(2) twists. It says nothing about L(s,χ₋₄) at
  s ≠ ½. Class **(N)**. This is already recorded in P6.

**i.2 Lapid's nonnegativity.**
- [CITED: Lapid 2003, "On the nonnegativity of Rankin–Selberg L-functions at the center of symmetry" (from memory)]
  L(½, π×π′) ≥ 0 for cuspidal π, π′ on GL_n, GL_m, self-dual, with π symplectic and π′ orthogonal, so that π×π′ is of
  symplectic type (from memory). The proof goes through periods, i.e. L(½) = |period|² up to positive
  factors.
- Why it cannot reach off-line zeros of L(s,χ₋₄) [PROVED-here, elementary]:
  - The value L(β+iγ, χ₋₄) equals L(½, χ₋₄|·|^{β−½+iγ}).
  - The twisted character is neither self-dual (for γ ≠ 0) nor unitary (for β ≠ ½), so it is outside the
    hypotheses of Lapid's theorem.
  - Any self-dual product containing χ₋₄ as a factor, such as L(s, f⊗χ₋₄), is evaluated at s = ½ only.
- Controls: for O-FE, G(½) = L(½,χ₋₄)(1+p^{β₀−½})(1+p^{½−β₀}), and the extra factor is > 0, so G(½) > 0 like
  L(½,χ₋₄).
- Class **(N)**, central point only.

**i.3 Iwaniec–Sarnak nonnegativity ⇒ no Landau–Siegel zeros.**
- [CITED: Iwaniec–Sarnak 2000 (from memory)] If more than ½ of the central values in a family L(½, f⊗χ_D) are
  ≫ (log D)^{−A}, then there are no Landau–Siegel zeros. Their symmetry-type argument uses central values
  being ≥ 0.
- This is **[CONJ]**: the 50% barrier is not crossed.
- Its target is real zeros near 1 in the family D → ∞, so class **(b)**. It says nothing for the fixed
  character χ₋₄, whose real zero-freeness on (0,1) is already known from theta positivity (P6, N).
- CLOSED:automorphic (F3 §2.7).

**i.4 Conrey–Iwaniec.**
- [CITED: Conrey–Iwaniec 2000, "The cubic moment of central values" (from memory)] L(½, f⊗χ_q) ≪ q^{1/3+ε}.
  Nonnegativity of the central values is what makes the cubic moment usable.
  - Upper bounds carry no zero content: this is the blindness lemma, V3. Class **(N)**.
- [CITED: Conrey–Iwaniec 2002] Enough small gaps between zeros imply no Siegel zero. This is **[CONJ]** as an
  input, and its output is (b). CLOSED:Speiser S3.

**i.5 Symmetry type and low-lying zeros.**
- [CITED: Katz–Sarnak; Iwaniec–Luo–Sarnak 2000] These are one-level densities with restricted Fourier support.
  ILS interpret the statistic under GRH. The unconditional versions are averages over families of zeros near
  the central point.
- For a fixed L they are density or averages, class **(c)**. **CLOSED:random-matrix pair correlation.**

**Obstruction common to (i)** [PROVED-here, elementary]:
- All positivity of this kind is positivity of a **value at one point** (the centre, or real points of self-dual
  data), or of an average over a family.
- A zero at β+iγ with γ ≠ 0 is a value of a non-self-dual twist, and positivity is not defined for a complex
  number.
- Moving the point to the centre needs the twist |·|^{iγ}, which destroys self-duality. This is the same
  obstruction as Landau's real-abscissa point in the Rankin report.

## (ii) Transcendence and Diophantine methods

**ii.1 Baker, linear forms in logarithms.**
- [CITED: Baker 1966–68] |Σ b_i log α_i| ≥ B^{−C} when it is nonzero.
- Uses in this subject:
  - Baker and Stark class number one, through L(1,χ) values: the real axis at s = 1, (N).
  - Effective Kronecker in effective universality: CLOSED:value-distribution V1.
  - ℚ-independence of {log p}, which unique factorisation already gives.
  - The determinant `lattices.md` found that Baker only gives |nonzero integer| ≥ 1 type bounds: CLOSED:determinant.
- No known theorem turns a Baker bound into a constraint on complex zeros of a fixed L. Class **(N)**.

**ii.2 Schanuel; linear independence of the ordinates (LI).**
- Schanuel's conjecture is **[CONJ]**.
- The Wintner / Ingham LI hypothesis on the γ's is **[CONJ]**. It is about zeros *on* the line, and its use
  (Ingham 1942: LI ⇒ Mertens false) assumes RH.
- Proven fragments, such as Martin–Ng style partial independence results, are conditional on GRH (from memory,
  flagged) or are statistics of zeros on the line. Class **[CONJ]/(N)**.

**ii.3 Algebraic independence and irrationality of special values.**
- [CITED] Nesterenko 1996: π, e^π, Γ(¼) are algebraically independent. Note L(1,χ₋₄) = π/4.
- [CITED (from memory)] Rivoal–Zudilin 2003: at least one of β(2), β(4), …, β(14) is irrational.
- These are values at integer points, on the real axis. Class **(N)**.
- Whether the ordinates γ are transcendental is unknown. No unconditional theorem exists (from memory).

## (iii) Logic and computation

**iii.1 GRH(χ₋₄) is Π⁰₁.**
- [CITED: Davis–Matiyasevich–Robinson 1976; Lagarias 2002 (from memory)] RH is equivalent to a Π⁰₁ sentence.
  For a fixed χ the same holds via an effective, interval-certified argument principle, or a Robin/Lagarias-type
  arithmetic criterion.
- Consequence: if GRH(χ₋₄) were independent of PA, it would be true.
- No constraint on zeros follows. The criterion itself is **[REFORMULATION ≡ GRH]**, and the metatheorem
  is **(N)**.

**iii.2 Turing's method and Platt's rigorous verification.**
- [CITED: Turing 1953; Platt 2016 (from memory)] GRH is verified for q ≤ 400 000 up to height ≈ 10⁸/q, with
  interval arithmetic. Turing's method closes the count using Littlewood's ∫S(t) bound.
- Class **(d)**, a finite window. Already recorded in F2, F3 §2.8, P6 and L4.
- Combining it with an explicit zero-free region or explicit density (Kadiri, McCurley, Kadiri–Lumley–Ng) gives
  (a) + (c) + (d), still classical (from memory).
- O8 with planted zeros above the verified height passes.

**iii.3 Each finite statement "GRH up to T" is decidable (Σ⁰₀ given certified L-evaluation).**
- No uniformity in T is known. A uniform version would be GRH. Class **(d)**.

## (iv) Generalised-function and Tauberian methods

**iv.1 Wiener–Ikehara, Ingham, Newman, and Korevaar's distributional versions.**
- [CITED] The input is that L(s,χ₋₄) has no zeros on Re s = 1, or more weakly pseudo-function boundary behaviour
  of ζ′/ζ-type quotients on Re s = 1. The output is ψ(x,χ₋₄) = o(x).
- Conversely, the conclusion forces non-vanishing on Re s = 1. The whole mechanism lives **only on Re s = 1**.
  Class **(b)**, and weaker than (a).

**iv.2 Quantitative Tauberian and Mellin converses.**
- [CITED: Landau; Ingham 1932 (from memory)] ψ(x,χ) − 0 = O(x^θ) for all θ > θ₀ ⇔ no zeros in Re s > θ₀.
  This is an equivalence, so any power-saving input is **[REFORMULATION]**, and for θ₀ = ½ it is ≡ GRH.
- The unconditional error terms, de la Vallée Poussin and Vinogradov–Korobov, are class (a).
- Beurling control [CITED: Diamond–Montgomery–Vorhauer 2006]: there are systems with ψ_B(x) = x + O(x·exp(−c√log x))
  whose zeta has zeros arbitrarily close to Re s = 1. Tauberian input of classical strength therefore separates
  nothing. CLOSED:pretentious P3 / Möbius M1.
- Landau-type oscillation (Ω) theorems are the same equivalences read in reverse, CLOSED:Möbius M2.

## (v) Complex-analytic uniqueness and Hardy-space factorisation

**v.1 Carlson's theorem** (uniqueness of entire functions of exponential type < π from their values at the integers).
- It identifies functions and says nothing about where they vanish. Class **(N)**.
- Converse-theorem style uniqueness is CLOSED:theta-Poisson P6 / fe-euler F1.

**v.2 Inner–outer factorisation on a half-plane.**
- On H_a = {Re s > a} with a ∈ (½,1), set F(s) = L(s,χ₋₄)/(s+1). Carlson's mean square
  ∫_{−T}^{T} |L(σ+it)|² dt ≪ T (σ > ½) puts F in H²(H_a) [CITED (from memory), standard].
- Canonical factorisation F = B·S·O, where B is the Blaschke product over the zeros in H_a, S is a singular
  inner factor and O is outer.
- The Blaschke condition Σ (β−a)/(1+|γ|²) < ∞ follows from N(T) ≪ T log T. It is far weaker than density.
  Class **(c)** at best.
- [CITED: Balazard–Saias–Yor 1999 (from memory)]
  (1/2π)∫ log|ζ(½+it)| /(¼+t²) dt = Σ_{Re ρ>½} log|ρ/(1−ρ)|.
  So RH is equivalent to the integral being 0, i.e. to (s−1)ζ(s)/s-type functions being outer on Re s > ½.
  The χ-analogue is the same. This is **[REFORMULATION ≡ GRH]**, and it is the Jensen/Littlewood lemma in
  Hardy-space form, CLOSED:Littlewood / Jensen.
- For (LC): the log-convexity obstruction in the brief is exactly "1/F ∈ H² needs F outer with no inner part".
  An off-line zero is an inner (Blaschke) factor, and the brief's signed residue is its trace. Outer-ness is
  ≡ GRH. **No escape.**

**v.3 The Hardy space of Dirichlet series and the Bohr lift.**
- [CITED: Hedenmalm–Lindqvist–Seip 1997; Helson (from memory)] The Bohr lift n^{−s} ↦ z^{κ(n)} identifies
  ℋ² with H²(𝔻^∞ ∩ ℓ²).
- The Euler product of L lifts to Π_p (1 − χ₋₄(p) p^{−s₀} z_p)^{−1}. This product is **zero-free** on the
  polydisc, because every local factor is.
- The zeros of L(s) in the strip are invisible to the lift. They arise only on restriction to the Kronecker flow
  z_p = p^{−it}, and for σ < 1 that restriction is not in ℋ^∞,
  and for σ ≤ ½ not even in ℋ² (the coefficients of L(s+σ) are not
  square-summable for σ ≤ ½).
- Cyclicity criteria (Nyman-type, in ℋ²) are **[REFORMULATION ≡ GRH]**, CLOSED:Möbius M4.
- The polydisc positivity is per-prime, CLOSED:per-prime S5 / joint Euler product + FE.
- O-FE's lift has one modified local factor, which vanishes inside the polydisk when s₀ < β₀. The separation
  is the per-prime bound |α_p| ≤ 1, CLOSED:per-prime S5, with no strip content for L.

**v.4 Helson's almost-sure theorem.**
- [CITED: Helson 1969 (from memory)] For almost every random completely multiplicative unimodular f (Steinhaus),
  Σ f(n) n^{−s} continues to Re s > ½ without zeros.
- χ₋₄ is a measure-zero point. Almost-sure statements give nothing at a fixed character, and the random model is
  CLOSED:value-distribution (Bagchi recurrence ≡ RH). Class **(N)**.

## (vi) Almost-periodic structure beyond value distribution

**vi.1 Bohr: uniform almost-periodicity (u.a.p.).**
- [CITED: Bohr (from memory)] A Dirichlet series that is bounded on a half-plane converges uniformly there, so
  it is u.a.p.
- L(σ+it,χ₋₄) is unbounded for every σ ≤ 1 (Bohr–Landau Ω results via Kronecker), so it is not u.a.p. there.
- "log L is u.a.p. on Re s > a" would imply that L has no zeros on Re s > a (Bohr–Rouché: one zero of a u.a.p.
  function forces a relatively dense set of zeros, and log L has singularities at zeros). Together with the
  boundedness of log L this is at least GRH-strength for a = ½, so it is not an unconditional input. The weaker
  B² (mean) version is unconditional, and it is exactly density (vi.2).

**vi.2 Besicovitch B² almost-periodicity.**
- [CITED: Carlson; Borchsenius–Jessen 1948] L ∈ B² on σ > ½ unconditionally, and log L ∈ B² on σ > ½ using
  N(σ,T) = o(T).
- This is exactly density, class **(c)**, CLOSED:euler-sign `bochner_pd.md` and value-distribution V2.
- The (LC) analogue:
  - In the B²-mean, M(σ) = Σ |μχ₋₄(n)|² n^{−2σ} is log-convex in σ [PROVED-here: a Dirichlet series with
    nonnegative coefficients is log-convex by Cauchy–Schwarz].
  - Identifying M(σ) with the mean of |1/L(σ+it)|² is at best density-dependent (I do not recall an
    unconditional proof for σ < 1; flagged).
  - In any case it is an **asymptotic mean**: O8 with finitely many planted zeros, or a density-zero set of them,
    leaves it unchanged. So it gives no pointwise Pick/𝓒ᴱ inequality. Class **(c)/(N)**.
- Jessen–Tornehave mean motion of the argument: CLOSED:value-distribution V2 (Jessen function, c₀ = 0 ⇔ density).

**vi.3 Bohr equivalence (Righetti).**
- Equivalent Dirichlet series take the same values in vertical strips. This is a value statement, so class
  **(N)**. O-FE versus L: the series are not Bohr-equivalent, yet both have FE and Euler product, and the
  statement says nothing about which one has zeros off the line.

---

## Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Kohnen–Zagier / Waldspurger | L(½, f⊗χ_D) ∝ \|c(\|D\|)\|² ≥ 0 [CITED] | N | O-FE, DH (central value real) | central point only (P6) |
| Lapid symplectic nonnegativity | L(½, π×π′) ≥ 0, self-dual symplectic [CITED] | N | O-FE (G(½) > 0) | off-line values are non-self-dual, non-unitary twists |
| Iwaniec–Sarnak ⇒ no Siegel zero | >½ nonvanishing ⇒ no L–S zero [CONJ input] | CONJ / b | O8c | family, real zeros near 1; CLOSED:automorphic F3 §2.7 |
| Conrey–Iwaniec cubic moment / spacing | Weyl bound [CITED]; spacing ⇒ no Siegel zero [CONJ] | N / CONJ→b | DH, O-FE (upper bounds) | blindness lemma V3; CLOSED:Speiser S3 |
| Low-lying zeros, symmetry type | restricted-support one-level density [CITED, GRH-interpreted] | c | O8 | CLOSED:random-matrix |
| Baker linear forms | \|Λ\| ≥ B^{−C} [CITED] | N | all | no route to complex zeros; CLOSED:determinant / V1 |
| Schanuel, LI of ordinates | — [CONJ] | CONJ | — | conjectural, about on-line zeros |
| Nesterenko, Rivoal–Zudilin | values at integers [CITED] | N | all | real axis |
| RH/GRH is Π⁰₁ | arithmetic criterion [REFORMULATION ≡ GRH]; independence ⇒ truth | N / REF | — | metatheorem, no zero content |
| Turing / Platt | GRH(χ mod q ≤ 4·10⁵) to height ≈ 10⁸/q [CITED] | d | O8 (plants above height) | finite window |
| Wiener–Ikehara / Newman / Korevaar | non-vanishing on Re s = 1 ⇒ PNT [CITED] | b | Beurling, O-FE | only Re s = 1 |
| Quantitative Tauberian / Landau | O(x^θ) ⇔ zero-free Re s > θ [CITED] | REF / a | Beurling (DMV) | equivalence; classical input gives (a) |
| Carlson uniqueness | exp-type < π vanishing on ℤ ⇒ 0 [CITED] | N | all | uniqueness, no zeros |
| H² inner–outer on Re s > a | Blaschke condition [PROVED-here from N(T) ≪ T log T] | c | O8, O-FE | weaker than density |
| Balazard–Saias–Yor outer-ness | integral = Σ log\|ρ/(1−ρ)\| [CITED]; = 0 ⇔ GRH | REF ≡ GRH | — | Jensen/Littlewood in H² form |
| Bohr lift / ℋ² of Dirichlet series | lift zero-free on 𝔻^∞ [PROVED-here, per-factor] | N | Beurling (O-FE fails, via per-prime S5 only) | zeros only on Kronecker restriction; cyclicity ≡ GRH |
| Helson almost-sure zero-freeness | a.s. random f: no zeros Re s > ½ [CITED] | N | — | χ₋₄ is a null point; CLOSED:value-distribution |
| Bohr u.a.p. | bounded ⇒ u.a.p. [CITED]; L unbounded for σ ≤ 1 | N / REF | DH, O-FE | u.a.p. of log L ⇒ zero-free (GRH-strength) |
| Besicovitch B², B²-mean log-convexity | log L ∈ B² via density [CITED]; mean log-convexity [PROVED-here] | c / N | O8 | asymptotic mean, blind to finite plants |
| Bohr equivalence | same values in strips [CITED] | N | O-FE | values only |

**Verdict: no NEW candidate.** Every item in (i)–(vi) is one of four kinds:
- a central-point or real-axis statement, (N);
- a family or real-zero statement, (b), or [CONJ];
- density, (c), or a finite window, (d);
- an equivalence with GRH, or a closed family under another name (automorphic, random-matrix, Speiser,
  determinant, value distribution, Littlewood/Jensen, Möbius M4, per-prime).

The structural reason repeats across families: positivity and Tauberian leverage act at one point (the centre),
one line (Re s = 1) or on average. An off-line complex zero is reachable only through a non-self-dual twist, an
inner factor, or a Kronecker-flow restriction. Controlling those is ≡ GRH.
