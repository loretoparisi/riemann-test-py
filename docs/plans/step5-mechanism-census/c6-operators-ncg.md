# Census strand c6: operator-theoretic, noncommutative-geometry and physics mechanisms

Date: 2027-01-02. Docs only, no numerics, no Lean. Brief: `BRIEF.md` (this directory).
Target: L(s, χ₋₄). Question (Z): an unconditional constraint on zeros with Re s bounded away from 1,
stronger than zero density. Question (LC): unconditional midpoint log-convexity of 𝓒ᴱ.

**Verdict: nothing NEW.** Every mechanism in this strand is one of:
- a **spectral realisation of the zero set as it is** (the operator's spectrum is the set of zeros, off-line
  ones included, or the set of critical zeros only). Such a theorem holds for any function with the same
  analytic shape, so DH, O-FE and O8 satisfy it. Class (N);
- a **self-adjointness or positivity statement that would give RH**, which is Weil positivity under another
  name. Class [REFORMULATION ≡ GRH] or [CONJ], CLOSED:spectral / CLOSED:LP-Bochner-Weil / CLOSED:arithgeo;
- a **semiclassical count** that reproduces only the smooth term of N(T). Class (N).

The closed spectral family (`/workspace/claude-loop/wt/step5-spectral/docs/plans/step5-spectral/README.md`,
`/workspace/claude-loop/lessons/s5mech3-2027-01-01/spectral/REPORT.md`) already covers Berry–Keating,
Sierra–Townsend, BBM, Connes' absorption spectrum, de Branges and Selberg/Eisenstein for PSL2(Z[i]). The
arithmetic-geometry family (`/workspace/claude-loop/lessons/s5mech4-2027-01-01/arithgeo/REPORT.md`) covers
Deninger, the Connes–Consani arithmetic and scaling sites, and Connes–Consani archimedean small-support
positivity. Those items are marked CLOSED below and not redone. Only the statements not written up in those
files get a new entry here: Meyer, Burnol, Nyman–Beurling/de Roton, Lagarias HB spaces, zeta-cycles, prolate
operators, Suzuki screw functions.

All citations are **from memory**. Volume and page details may be wrong; the content of the theorems is what
matters for the classification.

## 1. Connes: trace formula on the adele class space (CLOSED:spectral)

- [CITED: Connes, Selecta Math. 5 (1999), "Trace formula in noncommutative geometry and the zeros of the
  Riemann zeta function" (from memory)].
  1. For a Grössencharacter χ (this includes χ₋₄) and the Hilbert space L²_δ(X_S) with polynomial weight
     δ > 1, the idele class group acts on the cokernel of the map E. The spectrum of that action is exactly
     {t ∈ ℝ : L(1/2 + it, χ) = 0}, the **critical** zeros only, with multiplicity capped in terms of δ.
  2. The **semi-local** trace formula (finite set S of places) is proved unconditionally.
  3. The **global** trace formula is equivalent to the Weil explicit formula **with positivity**. Connes
     states that proving it is equivalent to RH for all L(s, χ).
- Zero content:
  - Item 1 is about zeros ON the line. Off-line zeros are simply absent from this Hilbert-space spectrum.
    Class (N).
  - Item 2 is a finite-S identity. Class (d)/(N): it is a local computation.
  - Item 3 is [REFORMULATION ≡ GRH] (Weil positivity).
- Connes also has a **non-Hilbert (absorption) variant** in which off-line zeros appear. It is Meyer's
  theorem, §7.
- Already classified in `spectral/REPORT.md` §(b). **CLOSED:spectral** (positivity part:
  CLOSED:LP/Bochner/Weil).

## 2. Connes–Consani: arithmetic site, scaling site, archimedean positivity, zeta-cycles, prolate operator

- **Arithmetic site / scaling site, Riemann–Roch on Spec Z̄** [CITED: Connes–Consani, C. R. 2014;
  Compositio 2016; J. Number Theory / preprints 2022–23 (from memory)]. These give a topos, a Frobenius
  (scaling) flow and a Riemann–Roch theorem. RH would need a Hodge-index positivity on the "square", which is
  a programme, not a theorem. [CONJ]. **CLOSED:arithgeo** (arithgeo REPORT, "Conditional").
- **Weil positivity at the archimedean place** [CITED: Connes–Consani, Selecta 27 (2021)]. W(f) ≥ 0 for
  log-support ⊂ [−log√2, log√2], where no prime enters. Class (d), prime-blind: DH also satisfies it
  (tested in arithgeo REPORT). **CLOSED:arithgeo**.
- **Spectral triples and ζ-cycles** [CITED: Connes–Consani, "Spectral triples and ζ-cycles", Enseign. Math.
  (2023) (from memory)].
  - Unconditional statement (as I recall it): for a circle of length L, the Sonin-type subspace has a
    spectral triple whose Dirac spectrum lies among the imaginary parts of **critical** zeros. As L varies,
    all critical zeros with γ up to about e^L are reached (numerically and partly proved).
  - Off-line zeros never enter a self-adjoint spectrum. Class (N) (on-line zeros only).
  - Its finite-L content is the small/finite-support Weil form: (d), with the height ceiling ~ 2π e^L
    measured in arithgeo REPORT table 2. **CLOSED:spectral**.
- **Prolate wave operator** [CITED: Connes–Moscovici, PNAS 2022, "The UV prolate spectrum matches the zeros
  of zeta" (from memory)].
  - Statement: a self-adjoint extension of the prolate operator W_λ has a negative ("UV") spectrum whose
    counting function matches the smooth term of N(T) (the Riemann–von Mangoldt main term), with numerical
    agreement to the zeros. The positive part matches the squares of the trivial zeros.
  - The theorem concerns the operator's spectrum, not ζ. The zero correspondence is numerical. Class (N)
    (only the smooth count) plus [CONJ] for the individual zeros. **CLOSED:spectral** (semiclassical count,
    same as Berry–Keating).

## 3. Berry–Keating xp and its regularisations; Sierra (CLOSED:spectral)

- [CITED: Berry–Keating, SIAM Rev. 41 (1999); Connes 1999 (cutoff version); Sierra–Townsend, PRL 101
  (2008), Landau levels; Sierra, "xp with interaction", Nucl. Phys. B (2008); Sierra–Rodríguez-Laguna,
  "H = x(p + ℓ²/p)", PRL 106 (2011); Sierra, "The Riemann zeros as spectrum and the Riemann hypothesis",
  Symmetry 2019 (from memory)].
- What is proved: with a phase-space cutoff (|x| ≥ ℓ_x, |p| ≥ ℓ_p), Weyl/Bohr–Sommerfeld counting gives
  (T/2π) log(T/2πe) + 7/8 + o(1), the smooth part of N(T). In the Sierra–Rodríguez-Laguna model the
  self-adjoint spectrum has that smooth asymptotic. An exact match with the zeros is obtained only by
  **imposing** a boundary condition built from ζ itself, or by adding an interaction that is not specified.
- The same smooth count holds for L(s, χ₋₄) with conductor 4, and equally for DH (same gamma factor and
  conductor 5). Class (N). Reality of the spectrum gives RH only for an operator whose spectrum is known to
  be the zero set, which is not available: [CONJ]. **CLOSED:spectral** (spectral REPORT §(b)).

## 4. Bender–Brody–Müller (CLOSED:spectral)

- [CITED: Bender–Brody–Müller, PRL 118 (2017) 130201; Bellissard, comment arXiv:1704.02644 (from memory)].
  - Operator: Ĥ = Δ⁻¹(x̂p̂ + p̂x̂)Δ with Δ = 1 − e^{−ip̂}.
  - Unconditional content: the eigenfunctions on ℝ₊ are ψ_s(x) = −ζ(s, x + 1) (Hurwitz). The boundary
    condition ψ_s(0) = 0 holds iff ζ(s) = 0, and the eigenvalue is i(2s − 1). This holds for **every** zero
    in the strip, off-line ones included, because it is the identity ζ(s, 1) = ζ(s).
  - The claim that the eigenvalues are real rests on a heuristic "PT-symmetry plus metric" argument. Ĥ is not
    shown to be self-adjoint or PT-quasi-Hermitian on any specified domain (Bellissard's critique).
- The correspondence "eigenvalue ↔ zero" is a rewriting of ζ(s) = 0. It transfers verbatim to
  L(s, χ₋₄) = 4^{−s}(ζ(s, 1/4) − ζ(s, 3/4)) and to DH (a linear combination of Hurwitz zetas mod 5). Class
  (N). Reality: [CONJ] ≡ RH. **CLOSED:spectral**.

## 5. Burnol: co-Poisson formula, Sonine spaces, Nyman–Beurling lower bound

- [CITED: Burnol, "On Fourier and zeta(s)", Forum Math. 16 (2004); "Sur les 'espaces de Sonine' associés
  par de Branges à la transformation de Fourier", C. R. 335 (2002); "A lower bound in an approximation
  problem involving the zeros of the Riemann zeta function", Adv. Math. 170 (2002) (from memory)].
  1. **Co-Poisson intertwining.** The co-Poisson map (Poisson summation with the roles of the sum and the
     integral swapped) intertwines the Fourier transform on a closed subspace of L²(ℝ) with the "zeta
     multiplication". Multiplicities of the zeros are realised as dimensions of quotient spaces. This is an
     unconditional spectral interpretation of **all** nontrivial zeros with multiplicity, as eigenvalues of a
     non-self-adjoint (dissipative or closed) operator.
  2. **Sonine spaces are de Branges spaces.** This is unconditional structure. RH is not implied, because the
     de Branges positivity that would give it is the Weil/de Branges positivity (Conrey–Li counterexample to
     de Branges' sufficient condition).
  3. **Nyman–Beurling lower bound.** Let d_N be the L²(0, ∞; dt/t²) distance from the indicator 1_{(0,1]}
     to the span of the ρ(θ/t) for the first N Möbius-type coefficients. Unconditionally,
     liminf d_N² log N ≥ Σ_ρ m_ρ²/|ρ|². Here Báez-Duarte's theorem gives RH ⟺ d_N → 0.
- Zero content:
  - (1) reproduces the zero set: (N).
  - (2) is structure: (N).
  - (3) is a *lower* bound on an approximation error, in terms of the (on-line part of the) zeros. It places
    no zero. The criterion d_N → 0 is [REFORMULATION ≡ RH].
- The Dirichlet analogue: de Roton, "Généralisation du critère de Beurling–Nyman pour l'hypothèse de Riemann
  généralisée" (from memory), for the Selberg class including L(s, χ₋₄). Same class, [REFORMULATION ≡ GRH].
- Controls: (1) and (2) are built from the FE and the Mellin/Fourier structure. The analogous construction for
  DH gives its zero set, off-line zeros included, so DH satisfies them. (3) needs only the Hadamard
  product/zero multiplicities, so O-FE and O8 satisfy its analogue. **CLOSED:spectral** for (1)–(2) (the
  de Branges item in spectral REPORT). (3) is [REFORMULATION ≡ GRH]; it is a Hilbert-space approximation
  criterion in the LP/Bochner/Weil line, so CLOSED:LP/Bochner/Weil (s5new).

## 6. Deninger: foliated dynamical systems (CLOSED:arithgeo)

- [CITED: Deninger, Doc. Math. Extra Vol. ICM 1998 I, 163–186; later surveys (from memory)].
- Conjectural: a foliated space with a flow whose leafwise H¹ generator Θ has spectrum = zeros − 1/2. A
  Kähler/Hodge-type positivity would make Θ − 1/2 skew-adjoint (RH). Unconditional theorems concern only
  geometric analogues: Lefschetz trace formulas for foliated flows, and Kim–Tondeur / Álvarez López–Kordyukov
  results on leafwise cohomology. None concerns ζ or L(χ₋₄).
- [CONJ]. The positivity is Weil's. **CLOSED:arithgeo**.

## 7. Meyer: unconditional spectral realisation on a non-Hilbert space

- [CITED: R. Meyer, "On a representation of the idele class group related to primes and zeros of
  L-functions", Duke Math. J. 127 (2005) 519–595 (from memory)].
  - For a global field K and a Hecke character χ, Meyer builds a representation of the idele class group
    C_K on a nuclear Fréchet (Schwartz-type, **not Hilbert**) space H_χ, a cokernel of the map
    f ↦ Σ_{q∈K*} f(qx) on Bruhat–Schwartz functions.
  - Theorem: the spectrum (as a set of characters s with multiplicities) is **exactly the set of all
    nontrivial zeros** of L(s, χ), wherever they lie in the strip.
  - Theorem: the distributional character of the representation equals the Weil explicit formula.
  - This makes Connes' "absorption spectrum" picture rigorous, with no positivity and no Sobolev weight.
- Zero content: none. It is an exact encoding of the zero set and the explicit formula.
  - Remark [PROVED-here, elementary]: the same mechanism works for any entire F of order 1 that is the Mellin
    transform of a Schwartz-type pair obeying a functional equation. Take the quotient of the Mellin image of
    a Paley–Wiener/Schwartz space by F times that space. Multiplication by s on the quotient has spectrum
    equal to Z(F) with multiplicities, because the quotient is locally ⊕_ρ ℂ[s]/(s − ρ)^{m_ρ}.
  - So DH (a combination of Hurwitz-type Mellin transforms), O-FE and O8 have Meyer-type realisations with
    their off-line zeros in the spectrum.
- Because the space is not Hilbert, there is no unitarity and hence no constraint on Re s. Class (N).
  Self-adjointness / a Hilbert structure on it would be [REFORMULATION ≡ GRH]. It is not a closed family
  verbatim; it belongs with the spectral family's Connes absorption item, so **CLOSED:spectral (absorption
  spectrum)**. It is not NEW because it has no zero content.

## 8. Pólya–Hilbert attempts for Dirichlet L-functions (including χ₋₄)

| Attempt | Unconditional content (from memory) | Class |
|---|---|---|
| Connes 1999 / Meyer 2005 with Grössencharacter χ₋₄ | §1, §7: critical zeros as Hilbert spectrum; all zeros as Fréchet spectrum | (N); CLOSED:spectral |
| Selberg/Eisenstein on PSL2(Z[i]) or Γ₀(4) with nebentypus χ₋₄ | unitarity controls only Re s ≥ 1 (Sarnak) | (b) at β₀ = 1; CLOSED:spectral (S1) |
| Hecke-character families / twists mod q | average positivity gives density only | (c); CLOSED:spectral (S2) |
| Epstein zeta at τ = i (ζ·L(χ₋₄) = ζ_{Q(i)}) | blind in the strip | CLOSED:spectral (S3) |
| Lagarias, "Hilbert spaces of entire functions and Dirichlet L-functions" (2006) | E_h(z) = ξ(1/2 + h − iz, χ) is Hermite–Biehler for h ≥ 1/2 (trivial strip). For 0 < h < 1/2, HB ⟺ no zeros with Re s > 1/2 + h | HB at h: [REFORMULATION ≡ zero-free half-plane]. The unconditional part is (a)/(N) |
| Suzuki, screw functions / canonical systems for ζ and L (2020s) | a Hamiltonian H_ζ exists unconditionally; RH ⟺ H positive-definite | [REFORMULATION ≡ GRH]; CLOSED:spectral (de Branges) |
| Sierra/BBM-type Hamiltonians for L(s, χ) | Hurwitz-combination eigen-equation (§4) | (N) + [CONJ] |
| Katz–Sarnak / Frobenius over F_q | real theorem, wrong base | CLOSED:function-field |
| Lax–Phillips / Pavlov–Faddeev scattering | RH ⟺ a semigroup property | [REFORMULATION]; CLOSED:spectral |

## 9. (LC): does any operator positivity give midpoint log-convexity of 𝓒ᴱ?

- Midpoint log-convexity of 𝓒ᴱ is automatic where 1/L is holomorphic (Plancherel + Cauchy–Schwarz). Off-line
  zeros give signed residues of 1/L′.
- An operator mechanism would supply positivity only as ⟨Af, f⟩ ≥ 0 for some operator A attached to L.
  - In every case above where A is positive (Connes L²_δ, zeta-cycles, prolate, Selberg), the spectrum of A
    is at most the **critical** zeros, or lies on Re s ≥ 1. The signed residues come from off-line zeros,
    which are exactly the points such an A does not see.
  - In every case where A sees off-line zeros (Meyer, Burnol, BBM), A has no positivity.
- This is the same dichotomy as the spectral obstruction O6: "positive ⇒ blind, sighted ⇒ unsigned". Making
  the two coincide is the Hilbert–Pólya conjecture itself, which by Weil's criterion is equivalent to GRH,
  and therefore also to `PickHypF` given FinAE. No (LC) candidate.

## 10. Why no weaker, β-graded version exists in this class

- A unitary (Hilbert) realisation of all zeros forces them all onto one line. There is no known operator
  whose unitarity would force Re ρ ≤ β for a fixed β ∈ (1/2, 1) without forcing β = 1/2.
  - The nearest such device is a weighted Hilbert space L²(e^{2(β−1/2)|u|}) in the Connes setting. The
    cokernel spectrum then includes zeros with |Re s − 1/2| ≤ β − 1/2, but the theorem only *lists* them; it
    does not exclude the others.
  - Lagarias's HB_h family is the one explicit β-graded reformulation: HB_h ⟺ zero-free for Re s > 1/2 + h.
    It is proved only for h ≥ 1/2, i.e. only for the trivial region. [REFORMULATION].
- So this whole strand is all-or-nothing, like the F_q Hodge index case (arithgeo REPORT, "Precise
  obstruction" 4).

## Verdict table

| Mechanism | Unconditional statement (label) | Class | Controls that satisfy it | Reason |
|---|---|---|---|---|
| Connes adelic trace formula | critical zeros = Hilbert spectrum on L²_δ; semi-local TF proved [CITED Connes 1999]; global TF ≡ Weil positivity | (N); global part [REFORMULATION ≡ GRH] | DH, O-FE, O8 (off-line zeros just absent) | CLOSED:spectral |
| Connes–Consani arithmetic/scaling site | topos + scaling Frobenius + RR on Spec Z̄ [CITED]; Hodge positivity open | [CONJ] | n/a | CLOSED:arithgeo |
| Connes–Consani archimedean positivity | W ≥ 0 for support ≤ log 2 [CITED 2021] | (d), prime-blind | DH (tested in arithgeo) | CLOSED:arithgeo |
| ζ-cycles spectral triples | Dirac spectrum ⊂ critical zeros, up to height ~e^L [CITED, from memory] | (N)/(d) | all (on-line only) | CLOSED:spectral |
| Prolate wave operator | UV spectrum count = smooth N(T) [CITED Connes–Moscovici 2022] | (N) + [CONJ] | DH (same gamma factor) | CLOSED:spectral |
| Berry–Keating / Sierra xp | smooth N(T) from a regularised xp [CITED] | (N) + [CONJ] | DH, O-FE, O8 | CLOSED:spectral |
| Bender–Brody–Müller | ψ_s(0) = 0 ⟺ ζ(s) = 0 (Hurwitz identity) [CITED 2017]; reality unproved | (N) + [CONJ ≡ RH] | DH (Hurwitz combination) | CLOSED:spectral |
| Burnol co-Poisson / Sonine | all zeros as non-s.a. spectrum; Sonine = de Branges [CITED 2002–04] | (N) | DH, O-FE, O8 | CLOSED:spectral (de Branges) |
| Burnol Nyman–Beurling bound / de Roton | liminf d_N² log N ≥ Σ m_ρ²/\|ρ\|² [CITED 2002]; d_N → 0 ⟺ RH | lower bound (N); criterion [REFORMULATION ≡ GRH] | O-FE, O8 (analogue) | CLOSED:LP/Bochner/Weil |
| Deninger foliated systems | conjectural; only geometric analogues proved [CITED 1998] | [CONJ] | n/a | CLOSED:arithgeo |
| Meyer spectral realisation | all zeros (with multiplicity) = spectrum of C_K on a nuclear Fréchet space; character = explicit formula [CITED Meyer 2005] | (N) | DH, O-FE, O8 (same quotient construction, §7 remark) | no unitarity, no Re-s content; CLOSED:spectral (absorption) |
| Lagarias HB_h for L(s, χ) | HB for h ≥ 1/2 [CITED 2006]; HB_h ⟺ zero-free Re s > 1/2 + h | (a) + [REFORMULATION] | all (trivial h) | no proof below h = 1/2 |
| Suzuki screw / canonical systems | Hamiltonian exists; RH ⟺ positivity [CITED, from memory] | [REFORMULATION ≡ GRH] | — | CLOSED:spectral (de Branges) |
| Selberg / Eisenstein / families / Epstein for χ₋₄ | unitarity on Re s ≥ 1; family averages | (b) at β₀ = 1; (c) | DH, planted | CLOSED:spectral (S1–S3) |
| Lax–Phillips / Pavlov–Faddeev | RH ⟺ semigroup / scattering property | [REFORMULATION] | — | CLOSED:spectral |

**NEW candidates: none.** The strand's structural reason: operator positivity sees only critical zeros or
Re s ≥ 1, and the operators that see off-line zeros have no positivity. Joining the two is Hilbert–Pólya,
which is equivalent to GRH.
