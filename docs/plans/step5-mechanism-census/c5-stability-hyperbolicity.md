# c5: zero location through stability and hyperbolicity preservation

Strand c5 of the Step 5 mechanism census. Brief: [BRIEF.md](BRIEF.md). No subagents, no Lean, no git. Numerics:
`c5_check.py` (3 checks, about 4.5 s, mpmath at 30 digits, uncertified floats).

**Honesty.** This is research evidence only. It is not progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH.
Almost every citation is **(from memory)** and has not been re-checked against the source. Exact constants and the
precise hypotheses of the cited theorems may be off; where that matters it is flagged.

**Closed context read first.** Theta/Poisson README (heat flow = P1, Pólya kernel / Turán / Jensen / GORZ = P2, Laguerre
inequality on ℝ = P5), `lessons/s5mech2-2026-12-31/jensen/REPORT.md` (Jensen, LP class, Csordas–Varga, de Branges /
Conrey–Li), Speiser S3 (zeros of derivatives of Ξ), euler-sign `hb_local.md` (Hermite–Biehler / Herglotz property of
Λ′/Λ). None of these is redone here; below they are cited as CLOSED:<family>.

**Verdict line: NEGATIVE. No candidate is NEW.**

---

## 0. The one structural fact behind the whole strand

Every theorem in this area is a **preserver** statement: an operator T (multiplier sequence, φ(D), Lee–Yang coupling,
Borcea–Brändén symbol, finite free convolution, universal factor, Hurwitz limit) maps a set of stable or hyperbolic objects
into itself. Such a theorem yields zero information about Ξ_χ only through one of three routes:

- **(R1) Seed route.** Write Ξ_χ = T[f] with f known to be hyperbolic unconditionally. Nothing of the kind is known.
  Doing it with T from any of the classes below would prove GRH. So a seed route that gives Ξ_χ itself is not an
  unconditional mechanism; it is a programme, and it counts as [REFORMULATION ≡ GRH].
- **(R2) Contrapositive route.** If T[Ξ_χ] is known to have a non-real zero, then Ξ_χ has one. This produces off-line
  zeros and never excludes them. It is useless for (Z).
- **(R3) Counting route.** Some preservers do not increase the number of non-real zeros (Hermite–Poulain, Laguerre,
  Pólya–Schur CZDS). For Ξ_χ the count is either 0 (GRH) or unknown and possibly infinite. The inequality "≤ ∞" is empty
  unless a finite count is known first, and a finite count is already a (Z) statement of GRH type.

A fourth, **approximant route (R4)**, runs through Hurwitz's theorem. The LP class is closed under locally uniform limits.
So an unconditionally real-rooted family converging to Ξ_χ would prove GRH. The quantitative version (Rouché on a compact
set) gives only a finite window (d). §5 checks that every known unconditionally real-rooted family near Ξ either fails to
converge to Ξ or is the Jensen family with n → ∞ (GORZ, closed), whose limit is a Hermite polynomial, not Ξ.

For (LC) the situation is worse. These theories act on entire functions, polynomials and measures. 𝓒ᴱ is built from 1/L.
The meromorphic analogue of LP (real meromorphic functions with interlacing zeros and poles, i.e. Nevanlinna/Pick functions)
carries a residue of **fixed sign** (negative for the convention Im f > 0 on the upper half-plane) at every pole. An off-line zero of L gives 1/L′ a signed residue, and this is
exactly the recorded obstruction. So the Pick-function closure theorems cannot supply the missing positivity (§7).

---

## 1. Lee–Yang circle theorem and Newman's formulation

- **Lee–Yang 1952 [CITED, from memory].** For a ferromagnetic pair interaction (J_ij ≥ 0), the partition function
  Z(z₁,…,z_n) = Σ_S ∏_{i∈S} z_i ∏_{i∈S, j∉S} a_ij with |a_ij| ≤ 1, a_ij = a_ji real, does not vanish when all |z_i| < 1
  (or when all |z_i| > 1). On the diagonal its zeros lie on |z| = 1. This is a multi-affine stability statement
  (Asano contraction, Ruelle's extension).
- **Newman 1974/1976 [CITED, from memory; Newman, "Zeros of the partition function for generalized Ising systems", CPAM
  1974, and "Fourier transforms with only real zeros", Proc. AMS 1976].** Let ρ be an even probability measure on ℝ with
  ∫e^{bx²}dρ < ∞ for all b. Then ρ has the **Lee–Yang property** (every ferromagnetic system with single-spin measure ρ
  has partition-function zeros only on the imaginary field axis) if and only if ∫e^{zx}dρ(x) has only imaginary zeros.
  Applied to ρ = Φ(u)du (the Riemann kernel), RH ⇔ Φ(u)du is a Lee–Yang measure. The χ₋₄ version with the η³ kernel
  Φ(u) = 2e^{3u/2}θ(e^{2u}) is the same statement for GRH for χ₋₄.
  **[REFORMULATION ≡ GRH].**
- **Unconditional Lee–Yang content.** The Lee–Yang class is closed under products of Fourier transforms (convolution of
  measures) and under ferromagnetic coupling. These are preservers: routes R1–R3 only. The known Lee–Yang single-spin
  measures (two-point, φ⁴ measures e^{−ax⁴−bx²}, Ellis–Newman classes) do not produce the η³ kernel by any known
  convolution or coupling identity. Class (N).
- **O-FE control [PROVED-here, elementary; `c5_check.py` check 2].** Φ_G = Φ(·−a) + Φ(·+a) + 2cosh(δa)Φ, with a = log p
  and δ = β₀ − ½. This is Φ convolved with the three-point measure ν = δ_{−a} + 2cosh(δa)δ₀ + δ_a. The Fourier transform of
  ν is Q(z) = 2cos(az) + 2cosh(δa). A measure αδ_{−a} + βδ₀ + αδ_a is Lee–Yang iff β ≤ 2α; here β/(2α) = cosh(δa) > 1,
  so ν is not Lee–Yang, and Q vanishes at z = π/a + iδ. The Lee–Yang criterion therefore "sees" O-FE, but only as the
  GRH-equivalent criterion sees every off-line zero. It supplies no unconditional exclusion. DH's kernel is positive and
  log-concave (theta README). Whether it is Lee–Yang is equivalent to "DH has only real Ξ-zeros", which is false.
  So the criterion is not satisfied by DH either, but again only as a reformulation.
- **Knauf's number-theoretic spin chain [CITED, from memory: Knauf, CMP 1993 and 1998; Contucci–Knauf 1997].** ζ(s−1)/ζ(s)
  is the partition function of a spin chain whose interaction is ferromagnetic (GKS-type positivity was proved). The proved
  content is thermodynamic: the phase transition at the pole s = 2 and the positivity of the coefficients. The link to RH
  is a reformulation in terms of analyticity of the free energy. No χ₋₄ analogue is known to me. Class (N) /
  [REFORMULATION ≡ GRH]. Its positivity is at the Dirichlet-coefficient level, which the Euler-sign family already covers
  (CLOSED:Euler-product sign).

## 2. Borcea–Brändén classification of stability preservers

- **[CITED: Borcea–Brändén, Invent. Math. 177 (2009), 'The Lee–Yang and Pólya–Schur programs I'; CPAM 62
  (2009), '… II'; Ann. Math. 170 (2009), 'Pólya–Schur master theorems for circular domains and their boundaries'
  (from memory).]** A linear operator T on polynomials of degree ≤ n (with rank > 2) preserves real
  stability iff its symbol T[(z + w)^n] is real stable in (z, w), or the same holds for (z − w)^n. The transcendental
  version uses the symbol T[e^{−zw}], which must lie in the Laguerre–Pólya class in two variables. The versions for
  multi-affine polynomials give the Lee–Yang and Asano theorems as corollaries.
- **Use for Ξ_χ.** This is the complete list of linear real-rootedness preservers. So route R1 with a *linear* T reduces to
  finding some f ∈ LP and a T in this list with T[f] = Ξ_χ. No such f is known, and finding one is GRH. Nonlinear maps
  (products, compositions) fall under the same scheme with the product LP·LP ⊂ LP.
- **Multivariate lift of the Euler product.** F(z_p) = ∏_p (1 − χ(p)z_p)^{−1} is zero-free on the open unit polydisk
  (each factor is). So it is "stable" there trivially, and the diagonal z_p = p^{−s} gives L ≠ 0 for σ > 1: class (a).
  Below σ = 1 the specialisation leaves the polydisk of absolute convergence, and the multivariate object has no
  continuation that detects zeros. That region belongs to the Bohr–Jessen / Bagchi torus picture, which is
  CLOSED:value distribution. O-FE is **not** zero-free on the polydisk: its modified factor at p vanishes at z_p = −p^{−β₀} and
  z_p = −p^{β₀−1}, both inside the unit disk. So polydisk zero-freeness does separate O-FE, but only through the
  per-prime bound |α_p| ≤ 1. That is exactly the (S5) axiom, CLOSED:per-prime S5. On the diagonal z_p = p^{−s} it
  still gives only σ > 1, class (a).

## 3. Pólya–Schur multiplier sequences, Csordas–Varga, CZDS

- **Pólya–Schur 1914 [CITED, from memory].** (γ_k) is a multiplier sequence (it maps real-rooted polynomials to
  real-rooted ones via Σa_kx^k ↦ Σγ_ka_kx^k) iff Σγ_kx^k/k! ∈ LP with coefficients of one sign, or the same after
  x ↦ −x.
- **Application.** Write Ξ_χ(t) = F(−t²) = Σ γ(n)(−t²)^n/n!. Then "(γ(n)) is a multiplier sequence" ⇔ F ∈ LP ⇔ GRH. This
  is Pólya's Jensen-polynomial criterion in another form: CLOSED:Jensen/LP (s5mech2 jensen REPORT, theta P2).
- **Complex zero decreasing sequences (CZDS) and Csordas–Varga [CITED, from memory: Craven–Csordas 1995; Csordas–Varga
  1990 "Necessary and sufficient conditions and the Riemann hypothesis", Adv. Appl. Math.].** A CZDS does not increase the
  number of non-real zeros. This is route R3, empty for Ξ_χ. The Csordas–Varga conditions (generalized Laguerre inequalities
  L_n ≥ 0 for all n, and moment / Turán-type inequalities) are closed: the Laguerre inequality on ℝ is P5, and Turán and
  GORZ are P2. The unconditional Csordas–Norfolk–Varga Turán inequalities b_n² > (…)b_{n−1}b_{n+1} hold for O-FE too,
  for m ≤ 38 (theta P2 numerics). Class (N).
- **Schur–Szegő / mixture structure of the Jensen polynomials [PROVED-here, elementary].**
  - Set b_k = ∫u^{2k}Φ(u)du = ∫v^k dμ(v), where μ is the push-forward of Φ under v = u². This is a positive measure
    because Φ > 0.
  - Then J^{d,n}(X) = M[∫ v^n (1 + vX)^d dμ(v)], where M is the diagonal operator with the multiplier sequence
    k ↦ k!4^k/(2k)!, i.e. Σ 4^k x^k/(2k)! = cosh(2√x), which is in LP⁺.
  - So J^{d,n} is a multiplier-sequence image of a **positive mixture** of real-rooted polynomials (1 + vX)^d.
  - Mixtures preserve real-rootedness only under a common interlacer (Fisk / Chudnovsky–Seymour, from memory).
    Polynomials (1 + vX)^d with d ≥ 2 and different v have none.
  - So the positivity of Φ, which O-FE and DH share (theta README), cannot give hyperbolicity. What does give it is the
    fine structure of μ, and hyperbolicity for all d is GRH.
  - Class (N) for the controls; CLOSED:Jensen.

## 4. Hermite–Poulain, Laguerre, φ(D) operators, Pólya's universal factors

- **Hermite–Poulain [CITED, classical].** If p is real with only real zeros and f is a real polynomial, then the number of
  non-real zeros of p(D)f is at most that of f. Laguerre and Pólya extend this to φ(D) with φ ∈ LP acting on LP and
  on LP* functions. φ(D) = e^{−λD²} is the de Bruijn heat flow (CLOSED:de Bruijn–Newman). φ(D) = cos(aD) gives
  ½(Ξ(z + a) + Ξ(z − a)), which is route R3 and empty.
- **Finite count ⇒ derivatives eventually LP [CITED, from memory: Craven–Csordas–Smith 1987; Ki–Kim, Duke 2000].** If a
  real entire f of order < 2 (genus ≤ 1) has finitely many non-real zeros, then f^{(m)} ∈ LP for large m. Ki–Kim prove
  results for Ξ^{(m)} (zeros tend to the real line) that hold for any such function with zeros in a strip. These results
  concern zeros of derivatives, are blind to DH and O-FE, and are already in Speiser S3: CLOSED:Speiser.
- **Pólya universal factors [CITED, from memory: Pólya 1927, "Über trigonometrische Integrale mit nur reellen
  Nullstellen", Crelle; de Bruijn 1950].** These are the functions φ such that, whenever ∫Φ(t)e^{izt}dt has only real
  zeros, so does ∫φ(t)Φ(t)e^{izt}dt. Examples are e^{λt²} (λ ≥ 0), which is the heat flow, and cosh(λt). Pólya
  characterised them through LP membership of φ(it) (exact statement not re-checked).
  - These are pure preservers: route R1 with an unknown seed.
  - de Bruijn's theorem, that e^{λt²}Φ has real-rooted transform for λ ≥ 1/8 unconditionally, is the one case with a
    known seed, and it is CLOSED:de Bruijn–Newman (theta P1: Λ_χ ≤ t₀ is a finite window, (d)).
  - de Bruijn's "trigonometric integrals" theorem (kernels exp(−P(cosh t)) and similar have real-rooted transforms) is a
    kernel-shape result. The η³ kernel is not of that form, and kernel-shape properties are CLOSED:theta (P3, P5).

## 5. Real-rooted approximants of Ξ (route R4)

- **Pólya's ξ* [CITED, from memory: Pólya 1926, "Bemerkung über die Integraldarstellung der Riemannschen ξ-Funktion",
  Acta Math.].** Pólya replaced Φ by its leading asymptotic term (symmetrised). The transform is a combination of K-Bessel
  functions K_{iz/2±9/4}(2π) and has only real zeros (unconditional). Its zeros have the right counting asymptotics, but
  ξ* does not converge to ξ in any sense that Hurwitz could use.
  - χ₋₄ analogue [PROVED-here, numerical, `c5_check.py` check 1]. Keep only the n = 1 theta term e^{−πt/4} and
    symmetrise with the weight-3/2 transformation law. The Mellin transform is
    A(s) = L₀(s) + L₀(1 − s), with L₀(s) = c^{(s+1)/2}Γ((s+1)/2) and c = 4/π.
  - In the box Re s ∈ [−0.9, 1.9], Im s ∈ [1, 30], the argument-principle count equals the number of sign changes on
    Re s = ½ (9 zeros, all on the line).
  - The same holds for the DH first term (c = 5/π: 10 zeros) and for the O-FE first term in its own conductor
    normalisation (c = 4p²/π with p = 3: 20 zeros).
  - So the approximant is real-rooted (numerically, in this window) for both controls: class (N).
  - If instead O-FE is truncated through its dilate decomposition Φ_G = Φ*(·−a) + Φ*(·+a) + 2cosh(δa)Φ*, the result is
    A·Q, which has non-real zeros. But those zeros are exactly the zeros of the planted factor Q, put in by hand. The
    outcome depends on the truncation convention, not on L.
  - Lagarias–Suzuki / Ki and related unconditional results (from memory), for example that the truncated Eisenstein
    constant term y^sξ(2s) + y^{1−s}ξ(2 − 2s) has only zeros on the line for y ≥ 1, belong to the same first-term /
    Hermite–Biehler-shift family (§6).
- **Taylor sections [CITED, from memory: Rosenbloom 1969; Edrei–Saff–Varga; Ostrovskii, Katkova–Vishnyakova on Hutchinson's
  q_k ≥ 4].**
  - Zeros of suitably normalised sections of an entire function of finite positive order equidistribute in angle along
    a Szegő-type curve. So sections of Ξ_χ (in z or in x = −t²) have non-real zeros for large degree, whatever the
    truth of GRH.
  - Hutchinson's sufficient condition for every section and the limit to be real-rooted is q_k = a_k²/(a_{k−1}a_{k+1}) ≥ 4.
    It fails for every LP function of the Ξ type, since q_k → 1.
  - Sanity check [`c5_check.py` check 3]: the sections of the LP function cos√x have non-real zeros in every degree
    3…14, and q_k → 1.
  - Class (N): section real-rootedness is neither necessary nor sufficient for f ∈ LP.
- **Jensen polynomials J^{d,n}** with n → ∞ at fixed d are hyperbolic (GORZ) but converge, after rescaling, to Hermite
  polynomials, not to Ξ. With d → ∞ at n = 0 they converge to Ξ, and hyperbolicity for all d is GRH. CLOSED:Jensen. The
  quantitative form (d_min ≈ 1.2γ²log γ/… to see a planted zero) is the finite window (d) recorded in s5mech2.
- **de Bruijn H_t for t ≥ 1/8** converges to Ξ only as t → Λ⁺. CLOSED:de Bruijn–Newman.
- **Hurwitz/Rouché finite window [PROVED-here, elementary].** If P is real-rooted and |Ξ_χ − P| < |P| on ∂R for a region R
  whose only zeros of P are real, then Ξ_χ has no non-real zeros in R. Every such unconditional statement is for a fixed
  compact R: class (d), i.e. zero verification.

## 6. Hermite–Biehler shifts: the only family with genuine (Z) form

- **Taylor 1945, Lagarias 2006, Ki 2008 [CITED, from memory; exact ranges of h not re-checked].** Write
  ξ(s + h) ± ξ(s − h) = E ± E* with E(s) = ξ(s + h). If E is Hermite–Biehler, i.e. |E(s)| > |E(1 − s̄)| for
  Re s > ½ (after the change of variables), then E ± E* have only zeros on the line. This is known unconditionally for
  h ≥ ½ (Taylor for h = ½). Under RH it holds for all h > 0.
- **Zero content.** E(s) = Λ(s + h) being HB forces Λ(s + h) ≠ 0 for Re s > ½, i.e. ZeroFree(½ + h). Conversely, the
  proofs need only zero-freeness in a half-plane plus the Hadamard product (log|Λ| increases in σ to the right of all
  zeros). So:
  - "HB at shift h" ⇔ [zero-free half-plane Re s > ½ + h, plus a modulus condition]. Statements of that kind, for h ∈
    (0, ½), are the zero-free half-plane statements. For h → 0 the statement is GRH:
    **[REFORMULATION ≡ quasi-GRH(½ + h)]**. This is the shift version of `hb_local.md` item 1 (CLOSED:Euler-product
    sign / zero-free half-plane).
  - Unconditionally proved only for h ≥ ½: it uses Re s ≥ 1 zero-freeness, class (a).
  - O-FE: the same proof works for any h ≥ β₀ − ½ (its zeros lie in Re s ≤ β₀ < 1), in particular for h = ½. So the
    unconditional case holds for O-FE: (N)/(a). DH fails it at h = ½, but only because DH has zeros with σ > 1
    (Davenport–Heilbronn 1936, from memory), i.e. through the absence of an Euler product in σ > 1. That
    separation is class (a), not a constraint inside the strip.

## 7. Finite free probability and Marcus–Spielman–Srivastava interlacing

- **[CITED, from memory: MSS, Ann. Math. 2015 (Kadison–Singer, Ramanujan bipartite graphs); MSS "Finite free
  convolutions of polynomials", PTRF 2022].** The finite free additive and multiplicative convolutions ⊞_d, ⊠_d
  (Walsh / Schur–Szegő / Grace compositions) preserve real-rootedness. Interlacing families give, for a real-rooted family
  with a common interlacer, a member whose largest root is at most that of the expected polynomial. The barrier method
  bounds roots of a polynomial that is **already** real-rooted.
- **Use for Ξ_χ.**
  - J^{d,0} ⊞_d H_d (a Hermite polynomial) is a finite heat flow: CLOSED:de Bruijn–Newman / Jensen.
  - Writing J^{d,n} as an expected characteristic polynomial of a random real-symmetric matrix would be a finite
    Hilbert–Pólya operator: CLOSED:spectral.
  - The mixture obstruction of §3 (no common interlacer for distinct (1 + vX)^d) is exactly why interlacing families do
    not apply to positive kernels.
  - Barrier bounds need real-rootedness as input.
  - Class (N) / CLOSED.
- **(LC) angle: Pick/Nevanlinna closure.** Real meromorphic R-functions (Im f > 0 on the upper half-plane) are exactly
  the ratios with interlacing real zeros and poles. They are closed under positive combinations and under the
  Chebotarev–Krein operations, and all their residues have the same fixed (negative) sign. "−Ξ_χ′/Ξ_χ is an R-function" ⇔ all zeros of Ξ_χ real
  ⇔ GRH. This is the same HB_{1/2} statement, CLOSED:Euler-product sign (`hb_local.md`).
  - For 𝓒ᴱ one would need 1/L′ (or its completed form) to be an R-function, or a positive combination of them, across
    α_ρ. An off-line zero produces a residue of 1/L′ with no fixed sign, so it lies outside the cone by construction.
  - Preservers of the cone cannot create a sign the input lacks. This is the recorded (LC) obstruction, restated:
    **[REFORMULATION ≡ GRH]**.

## 8. What would have to be true for this strand to produce a NEW item

An unconditional **seed**: an explicit f in LP (or Lee–Yang, or real stable), together with an explicit preserver T from
the Borcea–Brändén list, such that T[f] agrees with Ξ_χ on a region larger than a finite window. Alternatively, a
preserver statement whose hypothesis is a **finite** non-real zero count proved by other means. Neither exists in the
literature I know. The first is GRH. The second needs a finite-count theorem, which would itself be far stronger than
zero density and is unknown. I found no third route.

---

## Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Lee–Yang circle / Asano / Ruelle | zeros of ferromagnetic multi-affine partition functions on \|z\| = 1 [CITED, from memory] | (N) | all (no L content) | preserver; no LY-coupling identity produces the η³ kernel |
| Newman Lee–Yang formulation | Φ du Lee–Yang ⇔ Ξ_χ real-rooted [CITED, from memory] | [REFORMULATION ≡ GRH] | — | O-FE kernel = Φ ∗ (non-LY three-point measure), check 2 |
| Knauf spin chain | ζ(s−1)/ζ(s) ferromagnetic partition function [CITED, from memory] | (N) / CLOSED:Euler-product sign | n/a for χ₋₄ | coefficient positivity only; RH link is a reformulation |
| Borcea–Brändén classification | complete list of linear stability preservers [CITED, from memory] | (N); route R1 ≡ GRH | all | needs an unknown LP seed |
| Multivariate Euler lift | ∏(1 − χ(p)z_p)^{−1} zero-free on the polydisk [PROVED-here] | (a); below σ = 1 CLOSED:value distribution | Beurling (O-FE fails, via per-prime S5 only) | diagonal leaves the polydisk at σ = 1 |
| Pólya–Schur multiplier sequences | (γ(n)) multiplier sequence ⇔ GRH [CITED] | CLOSED:Jensen/LP | — | same as Jensen for all d |
| CZDS, Csordas–Varga | ≤ non-real zeros; L_n ≥ 0 ∀n ⇔ GRH [CITED, from memory] | (N) / CLOSED:Laguerre (P5) | O-FE (Turán m ≤ 38, P2) | count route empty |
| Jensen mixture / Schur–Szegő | J^{d,n} = M[∫v^n(1 + vX)^d dμ], μ ≥ 0 [PROVED-here] | (N) | O-FE, DH (positive kernels) | no common interlacer for d ≥ 2 |
| Hermite–Poulain, φ(D) | p(D) does not increase non-real count [CITED] | (N) / CLOSED:de Bruijn–Newman | all | count route empty; e^{−λD²} is heat flow |
| Craven–Csordas–Smith, Ki–Kim | derivatives eventually LP given a finite count [CITED, from memory] | CLOSED:Speiser (S3) | DH, O-FE | derivative zeros |
| Pólya universal factors, de Bruijn integrals | preserve real zeros of Fourier transforms [CITED, from memory] | (N) / CLOSED:theta, de Bruijn–Newman | all | no seed; kernel shape closed |
| Pólya ξ* first-term approximant | real-rooted (ζ: Pólya 1926 [CITED]; χ₋₄, DH, O-FE in window [PROVED-here, numerical, check 1]) | (N) | DH, O-FE | approximant is not Ξ; O-FE separation is convention-dependent |
| Taylor sections | non-real zeros for large degree; Hutchinson q_k → 1 [CITED, from memory; check 3] | (N) | all | neither necessary nor sufficient for LP |
| Hurwitz / Rouché with a real-rooted P | no non-real zeros in a compact R [PROVED-here, elementary] | (d) | — | fixed compact only |
| HB shifts ξ(s + h) ± ξ(s − h) | zeros on the line for h ≥ ½ [CITED, from memory: Taylor 1945, Lagarias, Ki] | (a) for h ≥ ½; [REFORMULATION ≡ quasi-GRH] for h < ½ | O-FE (h ≥ β₀ − ½); DH fails only via zeros in σ > 1, class (a) | HB ⇒ ZeroFree(½ + h); CLOSED:euler-sign hb_local |
| Finite free / MSS interlacing | ⊞_d, ⊠_d preserve real-rootedness; barrier bounds [CITED, from memory] | (N) / CLOSED:spectral, Jensen | all | needs real-rootedness as input |
| Pick/R-function closure for (LC) | −Ξ′/Ξ R-function ⇔ GRH [CITED, classical] | [REFORMULATION ≡ GRH] | — | residue of 1/L′ at an off-line zero is signed |

**NEW candidates: none.**
