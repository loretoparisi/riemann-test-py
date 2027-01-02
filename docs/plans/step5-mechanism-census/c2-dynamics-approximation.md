# Census strand c2: dynamics, equidistribution and Hilbert-space approximation criteria

Strand c2 of the Step 5 mechanism census (`BRIEF.md` in this directory). Docs only. No Lean, no numerics,
no numerical claims. Nothing here is a proof attempt.

**Verdict: no candidate in this strand is NEW.** Every mechanism is one of three things. (i) A restatement
of GRH (the same Mellin/Plancherel or resonance statement in dynamical or Hilbert-space language).
(ii) A statement with only classical-region content (class (a)/(b)). (iii) A finite-window device (d), or
a statement about zeros on the line (N). Several are closed families under another name: spectral,
Möbius/Liouville, boundary (Landau one-sided), and classical Pick-window / Lagarias Herglotz.

Closed write-ups checked before classifying:
- `/workspace/claude-loop/wt/step5-spectral/docs/plans/step5-spectral/README.md` and `maass_selberg.md`. S1
  already covers Maass–Selberg for PSL2(Z[i]) and Γ0(4)-type scattering. It says explicitly that
  "Pavlov–Faddeev and Lax–Phillips reformulations restate RH".
- `/workspace/claude-loop/lessons/s5mech3-2027-01-01/spectral/REPORT.md`: SL2(Z) scattering, Weyl law,
  Hilbert–Pólya.
- `/workspace/claude-loop/wt/step5-theta-poisson/docs/plans/step5-arith-input-candidates.md` §§9–12:
  the boundary Landau theorem and the closed-line bridge.
- `/workspace/claude-loop/wt/step5-classical-batch/docs/track3/literature_review.md` §5: Nyman–Beurling,
  Burnol, Riesz, Hardy–Littlewood, Balazard–Saias–Yor, Lagarias. That review already records that the repo's
  `grh_iff_finite_norm` is the L² form of Hardy–Littlewood–Riesz.

Notation: ρ = β + iγ is a zero of L(s, χ₋₄) (or of ζ, in classical statements). "Off-line" means
β ≠ 1/2.

---

## 1. Horocycle-flow equidistribution (Zagier, Sarnak, Verjovsky, Hejhal, Strömbergsson)

**Setting.** X = SL2(Z)\H. Take f ∈ C_c^∞(X) and the closed horocycle of height y, so that
I_f(y) = ∫_0^1 f(x + iy) dx. Rankin–Selberg unfolding gives ∫_0^∞ I_f(y) y^{s−2} dy = ∫_X f E(·, s) dμ.
We have E(z, s) = E*(z, s)/ξ(2s), where E* is entire apart from s = 0, 1. So the poles of the right side in
0 < Re s < 1/2 sit at s = ρ/2, and each one contributes y^{1−ρ/2} to I_f(y) − ∫f dμ.

- [CITED: Sarnak 1981, CPAM 34, "Asymptotic behavior of periodic orbits of the horocycle flow and
  Eisenstein series" (from memory)] Long closed horocycles equidistribute. For SL2(Z) the error is
  O(y^{1/2}) for f ∈ C_c^∞. The continuous spectrum at Re s = 1/2 is regular because ζ(1 + 2it) ≠ 0. This
  is the Eisenstein-series route to ζ ≠ 0 on Re s = 1.
- [CITED: Zagier 1981, "Eisenstein series and the Riemann zeta function" (from memory)] RH ⇔
  I_f(y) = ∫f dμ + O(y^{3/4−ε}) for every f ∈ C_c^∞(X) and every ε > 0. **[REFORMULATION ≡ RH]**
- [CITED: Verjovsky 1993/94 (from memory)] gives discrete versions: equidistribution of the points
  j/n + i/n, or of Farey points on the horocycle, at rate n^{−1/2+ε} is ≡ RH. The discrete measures unfold
  to Σ μ(d) and Farey-discrepancy sums. This is the Franel–Landau criterion. **CLOSED: Möbius/Liouville.**
- [CITED: Hejhal 2000; Strömbergsson 2004, Duke (from memory)] Uniform versions hold for shrinking
  segments of the horocycle. Their rates are set by the spectral gap and the continuous spectrum, not by
  the zero locations.

**Transfer to χ₋₄ [PROVED-here: parity remark; the rest is a sketch, not checked].** χ₋₄ is odd, and
−I ∈ Γ0(4). So there is no weight-0 Maass–Eisenstein series with nebentypus χ₋₄. The natural objects are:

- odd-K-type Eisenstein series, weight 1 (or any odd weight), on Γ0(4) with nebentypus χ₋₄. Their
  normaliser is L(2s, χ₋₄). Equivalently, one tests the horocycle flow on Γ1(4)\SL2(R) against the
  χ₋₄-isotypic, odd part.
- the Bianchi group PSL2(Z[i]), whose Eisenstein series carries ζ_K = ζ · L(·, χ₋₄). This is spectral S1.

The same unfolding puts the poles at s = ρ/2 again. The expected dictionary is: unconditional rate
y^{1/2} times a classical zero-free-region saving, and GRH ⇔ rate y^{3/4−ε}.

**Classification.**
- **(Z): class (b).** The unconditional rate is exactly the zero-free region near Re s = 1, pulled back
  through s = ρ/2. The sharp rate is ≡ GRH.
- **One-sided variant [PROVED-here, elementary].** For f ≥ 0 we have I_f ≥ 0. Its Mellin transform
  ∫_0^1 I_f y^{s−2} dy has abscissa 1, and Landau/Pringsheim puts the real singularity at s = 1, the pole
  from ∫f dμ. Positivity of I_f therefore sees only s = 1. To reach ρ/2 one would need a one-sided bound
  on I_f − ∫f dμ − c·y^{1/2}. That is the one-sided Landau bridge. **CLOSED: boundary** (§§9–12 of the
  arith-input note).
- **(LC): nothing.** ⟨f, E(s)⟩ has no sign. Its residues at ρ/2 are ⟨f, Res E⟩, with no fixed sign. This
  is the same signed-residue obstruction as for 𝓒ᴱ.
- **As a family: CLOSED: spectral.** It uses the same Eisenstein unfolding as S1, where Maass–Selberg
  positivity controls only Re s ≥ 1.
- **Controls.** O-FE and Beurling systems have no automorphic realisation, so the literal statement does
  not exist for them. Its unconditional content, zero-free on Re s = 1 plus a classical-type region, holds
  for O-FE: the modified local factor vanishes only on Re s = β0 < 1. Planted O8 zeros with β0 < 1 leave
  the unconditional y^{1/2} rate intact. The mechanism does not separate the controls.

## 2. Nyman–Beurling and Báez-Duarte; Burnol's lower bound; Balazard–Saias

- [CITED: Nyman 1950, Beurling 1955] RH ⇔ χ_(0,1] lies in the L²(0,1) closure of the span of
  {ρ(θ/x) : 0 < θ ≤ 1}, where ρ is the fractional part.
- [CITED: Báez-Duarte 2003] It suffices to take θ = 1/k: RH ⇔ d_N → 0.
- [CITED: de Roton 2006/07 (from memory)] extends the criterion to the Selberg class, including
  L(s, χ₋₄). **[REFORMULATION ≡ GRH]**
- [CITED: Báez-Duarte–Balazard–Landreau–Saias 2000, Adv. Math. 149, "Notes … 3" (from memory); Burnol 2002]
  Unconditionally, liminf d_N² log N ≥ Σ_{Re ρ = 1/2} m_ρ²/|ρ|². The sum runs over zeros **on** the line
  only. **(N).**
- **Off-line content [PROVED-here, standard reproducing-kernel estimate].** After Mellin transform, d_N is
  an H²(Re s > 1/2) distance from 1/s to ζ(s)·(Dirichlet polynomial)/s. If ζ(ρ) = 0 with β > 1/2, then
  evaluating at ρ gives d_N ≥ |1/ρ| / ‖k_ρ‖ ≍ √(2β − 1)/|ρ|, where k_ρ is the reproducing kernel of
  H²(Re s > 1/2).
  - **Consequence.** A rigorously computed upper bound d_N ≤ δ excludes off-line zeros with
    √(2β − 1)/|ρ| ≫ δ. That is a **finite window (d)**. [CITED: Nikolski 1995, Ann. Inst. Fourier,
    distance formulae and zero localisation (from memory)] uses this idea.
  - d_N → 0 is not known unconditionally, so the window never reaches all heights. The window is also far
    below direct verification (Platt–Trudgian height 3·10^{12}).
- **(LC).** For each fixed approximant P, the approximation error 1 − L·P is entire. Its L² norm on
  vertical lines is log-convex in σ, but this is the "free" case with no poles. Taking the infimum over P
  destroys log-convexity. The pole problem of 1/L is traded for the non-convergence d_N ↛ 0. No
  positivity survives the signed residue.
- **Controls.** The criterion is pure Beurling–Lax (outer functions in H²) and uses no Euler product. The
  analogue for DH is also valid (DH's d_N ↛ 0), and the analogue for O-FE is also ≡ its own GRH. It does
  not separate.
- [CITED: Alcántara-Bode 1993 (from memory)] RH ⇔ the integral operator with kernel ρ(y/x) on L²(0,1)
  is injective. **[REFORMULATION]**, same H² content.

## 3. Balazard–Saias–Yor integral identity (and Volchkov, Sekatskii)

- [CITED: Balazard–Saias–Yor 1999, Adv. Math. 143] (1/2π) ∫_{Re s = 1/2} log|ζ(s)| |s|^{−2} |ds|
  = Σ_{β > 1/2} log|ρ/(1 − ρ)| ≥ 0, with equality iff RH.
  - The proof is Poisson–Jensen in a half-plane. The analogue for L(s, χ₋₄), in the completed
    normalisation, follows the same way (from memory).
- **Unconditional content [PROVED-here, elementary].** By Jensen's inequality applied to the probability
  measure |s|^{−2}|ds|/2π, the left side is ≤ (1/2) log ∫|ζ|²|s|^{−2}|ds|/2π < ∞. Since
  log|ρ/(1 − ρ)| ≈ (2β − 1)/γ² for large |γ|, this yields Σ_{β > 1/2} (2β − 1)/γ² < ∞.
  - That bound already follows from N(T) ≪ T log T, so it is weaker than zero density.
  - A certified numerical value ≤ ε for the left side would exclude off-line zeros with (2β − 1)/γ² ≫ ε,
    which is a **finite window (d)**.
- **Controls.** DH (and O-FE) satisfy the analogous identity with a positive right side. It does not
  separate.
- **(LC).** log|L| is locally integrable at zeros, so the identity is an equality, not a blow-up. It gives
  no convexity for |1/L|²-type energies. This contrast is already recorded in the literature review §5.4.

## 4. Riesz, Hardy–Littlewood and Báez-Duarte sequential criteria

- [CITED: Riesz 1916] F(x) = Σ_{k ≥ 1} (−1)^{k+1} x^k/((k − 1)! ζ(2k)) = x Σ μ(n) n^{−2} e^{−x/n²}.
  RH ⇔ F(x) = O(x^{1/4+ε}).
- [CITED: Hardy–Littlewood 1918] RH ⇔ Σ μ(n) n^{−1} e^{−x/n²} = O(x^{−1/4+ε}).
- [CITED: Garg–Maji 2023, arXiv 2208.07596] χ-twisted versions, ≡ GRH.
- [CITED: Báez-Duarte 2005 (from memory)] RH ⇔ c_k = Σ_{j ≤ k} (−1)^j C(k, j)/ζ(2j + 2) = O(k^{−3/4+ε}).
- **Unconditional content.** Mellin–Barnes puts the poles at s = ρ/2, so the unconditional bounds are
  F(x) = o(x^{1/2}) (and the corresponding c_k = o(k^{−1/2}) from memory). The saving is exactly the
  classical zero-free region. **Class (b).**
- **Family:** these are smoothed Möbius sums. The repo's `grh_iff_finite_norm`, `grh_iff_counterterm` and
  `grh_iff_tower` are their L² forms (literature review §5.2). **CLOSED: Möbius/Liouville and counterterm.**
- **Controls.** Beurling systems with a zero near Re s = 1 still satisfy o(x^{1/2})-type bounds once they
  have a zero-free region of classical shape (DMV). It does not separate.

## 5. Newton and gradient flows of ξ; horizontal monotonicity

- **Flows.** Consider ż = ξ(z) (holomorphic flow) and ż = −ξ(z)/ξ′(z) (Newton flow). [CITED:
  Broughan–Barnett 2003/04, Math. Comp.; Neuberger–Feiler–Maier–Schleich 2014/15 (from memory)]
  - [PROVED-here, linearisation] ξ is real on the critical line, so a simple on-line zero has
    ξ′(ρ) ∈ iR and is an (isochronous) centre of ż = ξ(z). A simple off-line zero is a centre only if
    ξ′(ρ) happens to be purely imaginary.
  - So "every zero is a centre" is a zero-location reformulation: necessary for RH, and close to
    sufficient only with extra non-degeneracy. Its unconditional content is the phase portrait near known
    on-line zeros. **(N) / [REFORMULATION].**
  - Newton-flow separatrix pictures are numerical observations, not inequalities.
- **Monotonicity.** [CITED: Sondow–Dumitrescu 2010 (from memory)] |ξ(σ + it)| is increasing in σ on every
  right half-plane that is free of zeros. RH ⇔ it is increasing on Re s > 1/2. Also cited:
  Matiyasevich–Saidak–Zvengrowski 2014 (from memory), unconditional horizontal monotonicity of |ζ| for
  σ < 0, |t| ≥ 8.
  - ∂_σ log|ξ| = Re ξ′/ξ, so this is Lagarias' Herglotz criterion (Re ξ′/ξ > 0 on Re s > 1/2 ⇔ RH).
  - Unconditionally it holds only right of all zeros, i.e. in a zero-free region. **Class (a)/(b).**
    **CLOSED: classical Pick-window / LP–Bochner–Weil (s5new).**
- **(LC).** log|ξ(σ + it)| is subharmonic in s but not convex in σ across a zero. Monotonicity of
  log-modulus is first order and says nothing about midpoint log-convexity of 𝓒ᴱ beyond the free case.
- **Controls.** DH, O-FE and O8: the same monotonicity holds in their zero-free half-planes and fails
  exactly at their off-line zeros. It does not separate.

## 6. Lax–Phillips and Pavlov–Faddeev automorphic scattering

- [CITED: Pavlov–Faddeev 1972; Lax–Phillips 1976, "Scattering theory for automorphic functions" (from
  memory)]
  - On SL2(Z)\H the scattering matrix is φ(s) = ξ(2s − 1)/ξ(2s).
  - The Lax–Phillips semigroup Z(t) = P₊U(t)P₋ is a contraction semigroup on the orthocomplement of the
    incoming and outgoing spaces. Its generator has discrete spectrum: the cusp-form eigenvalues on the
    unitary line, and the resonances at the poles of φ, s = ρ/2.
  - RH ⇔ all resonances lie on one vertical line. This has a norm-decay form: ‖Z(t)‖ restricted to the
    cusp-form orthocomplement is O(e^{−(1/4 − ε)t}) in the spectral normalisation (from memory; exponent
    not checked). **[REFORMULATION ≡ RH]**
- **Unconditional content.** Dissipativity ‖Z(t)‖ ≤ 1 places the resonances in the closed half-plane,
  which only means β ≤ 1. Regularity on the unitary line is ζ(1 + it) ≠ 0. **Class (b).** This is exactly
  the S1 "Re s ≥ 1 only" mechanism.
- For χ₋₄ the analogue uses the Γ0(4), odd-K-type, nebentypus χ₋₄ system, or PSL2(Z[i]) on H³. Both are in
  S1. **CLOSED: spectral.**
- Also [CITED: Uetake; Burnol's co-Poisson scattering; Yoshida (from memory)]: these are scattering
  reinterpretations of the explicit formula. Their positivity is Weil positivity. **CLOSED: LP/Bochner/Weil.**
- **(LC).** The resonances are not spectrum. No self-adjoint or contractive positivity reaches the
  residues at ρ/2, and the residue sign is free. The obstruction is the same.
- **Controls.** The Lax–Phillips contraction bound holds for any scattering system. Its content
  (β ≤ 1, regularity on the unitary line) is satisfied by every control that is zero-free on Re s ≥ 1 (O-FE, O8
  with β₀ < 1, Beurling). DH, which has zeros in σ > 1, fails it only at class (a).

## 7. Cross-cutting observation

Every mechanism in this strand converts zeros into one of three things:
- poles of a Mellin or spectral transform (horocycle, Riesz, scattering);
- H² non-membership (Nyman–Beurling, Alcántara-Bode);
- weighted counts in an exact identity (BSY).

In each case the available positivity (f ≥ 0, a contraction semigroup, an H² norm, Jensen) controls only
one of: the right edge Re s ≥ 1; zeros on the line; or a finite window. This is obstruction O6 again
(spectral README): the positivity lives on the unitary axis or on the right edge, and the off-line zeros
are resonances or non-membership, with no sign. No mechanism supplies positivity that survives the signed
residue of 1/L′ at an off-line zero.

## Verdict table

| Mechanism | Unconditional statement (label) | Class | Controls that satisfy it | Reason |
|---|---|---|---|---|
| Horocycle equidistribution (Zagier/Sarnak) | error O(y^{1/2}), classical-region saving [CITED Sarnak 1981]; O(y^{3/4−ε}) ≡ RH [CITED Zagier 1981] | (b); CLOSED: spectral | O-FE, O8 (content-wise); Beurling (classical region) | poles at ρ/2 with signed residues; same unfolding as S1 |
| Horocycle, positivity f ≥ 0 | Mellin of I_f has real singularity at s = 1 only [PROVED-here] | CLOSED: boundary | all | Landau positivity sees only the pole from ∫f; reaching ρ/2 needs a one-sided error bound |
| Verjovsky / Farey discrete horocycles | rate n^{−1/2+ε} ≡ RH [CITED] | [REFORMULATION]; CLOSED: Möbius/Liouville | — | Franel–Landau |
| χ₋₄ transfer (Γ0(4), odd K-type; PSL2(Z[i])) | parity forces odd weight [PROVED-here]; rest by the same unfolding (sketch) | CLOSED: spectral | as above | normaliser L(2s, χ₋₄); S1 already covers it |
| Nyman–Beurling / Báez-Duarte / de Roton | d_N → 0 ≡ (G)RH [CITED] | [REFORMULATION] | DH, O-FE analogues valid | pure H²/Beurling–Lax, no Euler product used |
| Burnol / BBLS lower bound | liminf d_N² log N ≥ Σ_{Re ρ = 1/2} m_ρ²/|ρ|² [CITED] | (N) | all | on-line zeros only |
| NB distance ⇒ zero exclusion (Nikolski) | d_N ≤ δ excludes √(2β − 1)/|ρ| ≫ δ [PROVED-here, standard] | (d) | all | finite window; d_N → 0 not known |
| Alcántara-Bode operator | injectivity ≡ RH [CITED] | [REFORMULATION] | — | same H² content |
| Balazard–Saias–Yor identity | ∫ log|ζ| |s|^{−2} = Σ_{β>1/2} log|ρ/(1−ρ)| [CITED]; hence Σ (2β−1)/γ² < ∞ [PROVED-here] | (c)-weak / (d) | DH, O-FE | weaker than N(T) ≪ T log T; numerics give a finite window only |
| Riesz / Hardy–Littlewood / Báez-Duarte c_k | o(x^{1/2}), o(k^{−1/2}) [CITED/from memory]; sharp ≡ GRH [CITED Garg–Maji] | (b); CLOSED: Möbius/Liouville, counterterm | Beurling (DMV), O8 | poles at ρ/2; repo's finite-norm criteria are their L² form |
| Holomorphic / Newton flow of ξ | on-line simple zeros are centres [PROVED-here] | (N) / [REFORMULATION] | all | phase portrait, no inequality off the line |
| Horizontal monotonicity of |ξ| | increasing in σ in zero-free half-planes [CITED Sondow–Dumitrescu]; ≡ RH on Re s > 1/2 | (a)/(b); CLOSED: classical Pick-window / Lagarias Herglotz | DH, O-FE, O8 in their zero-free regions | ∂_σ log|ξ| = Re ξ′/ξ |
| Lax–Phillips / Pavlov–Faddeev | ‖Z(t)‖ ≤ 1, so β ≤ 1; regular on the unitary line [CITED] | (b); CLOSED: spectral | all controls zero-free on Re s ≥ 1 | resonances are not spectrum; decay rate ≡ RH |
| Scattering readings of the explicit formula (Burnol, Uetake, Yoshida) | positivity for small support only [CITED] | CLOSED: LP/Bochner/Weil | — | Weil positivity |

**NEW candidates: none.** (LC): no mechanism in this strand gives midpoint log-convexity of 𝓒ᴱ beyond the
free case where 1/L is holomorphic.
