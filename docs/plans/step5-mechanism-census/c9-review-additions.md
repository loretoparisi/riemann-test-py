# c9: families the review found missing (Landau–Gonek, Turán/Montgomery, Salem, BPY, Iwasawa, Mayer, Volchkov/Sekatskii)

Strand c9 of the Step 5 mechanism census, written by the driver after [REVIEW.md](REVIEW.md) ("Significant
unconditional families missing from the census"). Brief: [BRIEF.md](BRIEF.md). No subagents, no Lean, no git, no
numerics. Literature is cited from memory, the same standard as c1–c8.

**Honesty.** This is research evidence only. It is not progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on
GRH. No step assumes GRH, RH, `PickHypF` or a conjecture.

## 1. Landau–Gonek explicit formula

[CITED: Landau 1912; Gonek 1993, "An explicit formula of Landau and its applications to the theory of the
zeta-function" (from memory)] For fixed x > 1 and T → ∞, Σ_{0<γ≤T} x^ρ = −(T/2π)Λ(x) + O_x(log T), with a uniform
error in x that Gonek makes explicit. The Dirichlet analogue has χ̄(x)Λ(x) (= χ(x)Λ(x) for real χ₋₄) on the right.
This is the same form, and it is proved the same way (from memory). **Class.** This is the explicit formula with a
sharp cutoff in T instead of a test function. It is the dual side of the Weil explicit formula, so it is
CLOSED:LP/Bochner/Weil (s5new). Its zero content is (c)/(N). An off-line zero ρ₀ contributes one term of modulus
x^{β₀}. That term sits among ≍ T log T terms of modulus ≍ x^{1/2}, so it cannot be seen at fixed x. Averaged in x, the
formula is what drives pair-correlation and density arguments, which are closed. **Controls.** The proof uses only
the Dirichlet series of −F′/F for σ > 1, the FE and Stirling growth. O-FE satisfies it, with Λ_G(p^m) ≍ p^{mβ₀} log p
on one prime ([PROVED-here]: −G′/G still converges absolutely for σ > 1). O8 and Beurling systems satisfy it too.
DH fails it, because −D′/D has poles in σ > 1. That failure is class (a), as in the c2 Lax–Phillips item.

## 2. Turán's partial-sum criterion and Montgomery's refutation

[CITED: Turán 1948 (from memory)] If Σ_{n≤N} n^{−s} ≠ 0 for σ > 1 and all N ≥ N₀, then RH holds. Turán proved a
quantitative form, in which zero-freeness in σ > 1 + C N^{−1/2} would suffice. [CITED: Montgomery 1983, "Zeros of
approximations to the zeta function" (from memory)] For every 0 < c < 4/π − 1, the partial sums Σ_{n≤N} n^{−s} have
zeros in σ > 1 + c (log log N)/log N for all large N. So Turán's hypothesis is false. A χ-twisted analogue for
Σ_{n≤N} χ₋₄(n) n^{−s} is obtained the same way (from memory; exact constants not checked). **Class.** (N), as a barrier:
the implication is unconditional, but its hypothesis fails. The surviving content is the location of zeros of
Dirichlet polynomials, which says nothing about L(s,χ₋₄) below Re s = 1. This is a different Turán from the closed
"Turán power sums" family (s5turan), but it lands in the same place. **Controls.** Partial sums of O-FE and of
Beurling systems have zeros in σ > 1 by the same Bohr–Jessen/Kronecker argument, so the statement does not separate
(n/a as a zero constraint).

## 3. Salem's integral-equation criterion (and Wiener–Tauberian criteria)

[CITED: Salem 1953, C. R. Acad. Sci. Paris 236 (from memory)] RH holds if and only if, for every σ in (½, 1), the
integral equation ∫_{−∞}^{∞} e^{−σy} f(x − y)/(e^{e^{x−y}} + 1) dy = 0 (exact kernel normalisation from memory) has no
bounded solution f other than f ≡ 0. This is a Wiener–Tauberian statement: the Fourier transform of the kernel is
(1 − 2^{1−s})Γ(s)ζ(s) on Re s = σ, and Wiener's theorem converts "the transform has no real zeros" into "the
translates are dense". The χ₋₄ analogue with the Dirichlet-β kernel is the same (from memory). **Class.**
[REFORMULATION ≡ GRH]. It is an approximation/density criterion of Nyman–Beurling type, so CLOSED:Möbius/Liouville
(M4, Nyman–Beurling–Báez-Duarte ≡ GRH). **Controls.** For O-FE the analogous equation has the bounded non-zero
solution e^{iγ₀x}-type at σ = β₀ or 1 − β₀, exactly because of its off-line zeros. So the criterion separates O-FE
only as a restatement of the zero location. There is no unconditional residue.

## 4. Biane–Pitman–Yor probabilistic representation of ξ

[CITED: Biane–Pitman–Yor 2001, Bull. AMS 38, "Probability laws related to the Jacobi theta and Riemann zeta
functions, and Brownian excursions" (from memory)] 2ξ(s) = E[Y^s], where Y is a positive random variable whose law is
a scaled maximum of a Brownian excursion (equivalently a range of a Brownian bridge; exact scaling from memory). Its
density is built from the Jacobi theta function. The paper also treats the χ₋₄ case through the law with Laplace
transform 1/cosh√(2λ) (hitting times), whose Mellin moments involve L(s, χ₋₄) (from memory). **Class.** (N). The
identity is the Mellin transform of a positive theta-type kernel, i.e. Riemann's second proof in probabilistic
language, CLOSED:theta/Poisson. Statements "RH ⇔ a distributional property of Y" are [REFORMULATION ≡ GRH].
**Controls.** O-FE satisfies the same kind of representation. Its kernel is Φ_G = Φ(·−a) + Φ(·+a) + 2cosh(δa)Φ, a
positive combination of translates of the positive kernel Φ ([PROVED-here], c5 §1, check 2). So Ξ_G is also a
moment function of a positive measure. Positivity of the law cannot separate O-FE.

## 5. p-adic L-functions and the Iwasawa main conjecture

[CITED: Kubota–Leopoldt 1964; Iwasawa 1969; Mazur–Wiles 1984, Invent. Math. 76 (from memory)] For each prime p
there is a p-adic analytic L_p(s, χ₋₄ω^k) interpolating (1 − χ₋₄ω^{−n}(p)p^{n−1}) L(1 − n, χ₋₄ω^{−n}) at negative
integers. The main conjecture over ℚ (Mazur–Wiles) identifies its characteristic ideal with that of an Iwasawa
module. The Ferrero–Washington theorem gives μ = 0. **Class.** (N). The content is special values at integers (real
axis) and congruences between them, plus p-adic zeros of L_p, which are unrelated to complex zeros. Nothing
constrains a complex zero of L(s,χ₋₄) in 0 < Re s < 1. This sits next to the closed arithmetic-geometry positivity
and central-value items. **Controls.** n/a as a zero constraint: the values G(1 − n) = L(1 − n)E(1 − n) of O-FE are
explicit, and the statement is about the real axis only.

## 6. Mayer transfer operator and Lewis–Zagier period functions

[CITED: Mayer 1991, Bull. AMS 25; Lewis–Zagier 2001, Ann. Math. 153 (from memory)] For PSL(2,ℤ) the Selberg zeta
function is a Fredholm determinant, Z(s) = det(1 − 𝓛_s²) up to a trivial factor, for the Gauss-map transfer operator
𝓛_s f(z) = Σ_{n≥1} (z + n)^{−2s} f(1/(z + n)). Its eigenfunctions with eigenvalue ±1 correspond to Lewis–Zagier period
functions, i.e. to Maass cusp forms and Eisenstein data. **Class.** CLOSED:spectral / determinant. The ζ-zeros enter
Z(s) only through the scattering determinant, at s = ρ/2, as in the c2 horocycle and Lax–Phillips items. The
operator is not self-adjoint on the relevant spaces, so the determinant carries no positivity. For χ₋₄ it is (N):
L(s,χ₋₄) enters only through ζ_{ℚ(i)} = ζ·L(s,χ₋₄) in the scattering of a Bianchi or congruence group, with the same
resonance/non-spectrum issue. **Controls.** Structural identities, n/a. Transfer-operator determinants exist for any
Fredholm-type zeta, with no zero constraint.

## 7. Volchkov and Sekatskii integral criteria

[CITED: Volchkov 1995, Ukr. Math. J. (from memory)] RH ⇔ ∫_0^∞ ∫_{1/2}^∞ (1 − 12t²)(1 + 4t²)^{−3} log|ζ(σ + it)| dσ dt
= π(3 − γ)/32. [CITED: Sekatskii–Beltraminelli–Merlini 2009 and later (from memory)] A family of generalisations,
with analogues for Dirichlet L-functions (from memory). **Class.** [REFORMULATION ≡ GRH]. Each is a Littlewood-lemma
(Jensen in a half-plane) integral of log|L|. The right side equals the "all zeros on the line" value plus a sum of
non-negative off-line contributions, exactly as in Balazard–Saias–Yor (c2 §3). So it is the same family as BSY,
CLOSED:Littlewood / Jensen. The unconditional content is at most the BSY-type bound Σ_{β>1/2} (2β − 1)/|ρ|² < ∞
(weaker than density), or a finite window (d) from a certified numerical integral. **Controls.** DH and O-FE satisfy
the analogous identity with a strictly positive off-line term. It does not separate.

## Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Landau–Gonek formula | Σ_{0<γ≤T} x^ρ = −(T/2π)χ(x)Λ(x) + O_x(log T) [CITED (from memory)] | (c)/(N); CLOSED:LP/Bochner/Weil | O-FE, O8, Beurling; DH fails only at (a) | explicit-formula dual; one x^{β₀} term is swamped |
| Turán partial sums / Montgomery | zero-free partial sums ⇒ RH [CITED]; hypothesis false [CITED Montgomery 1983] | (N) barrier | n/a (O-FE, Beurling partial sums also have zeros in σ > 1) | vacuous implication; Dirichlet-polynomial zeros only |
| Salem / Wiener–Tauberian | no bounded non-zero solution ⇔ RH [CITED (from memory)] | [REFORMULATION ≡ GRH]; CLOSED:Möbius/Liouville (M4) | — (O-FE fails exactly by its zeros) | Nyman–Beurling-type density criterion |
| Biane–Pitman–Yor | 2ξ(s) = E[Y^s], Y a Brownian-excursion functional [CITED (from memory)] | (N); CLOSED:theta/Poisson | O-FE (positive kernel Φ_G) | positivity of the law is theta positivity |
| p-adic L / Iwasawa main conj. | L_p interpolates L(1 − n, ·); Mazur–Wiles main conjecture [CITED (from memory)] | (N) | n/a | special values and p-adic zeros only |
| Mayer transfer operator / Lewis–Zagier | Z(s) = det(1 − 𝓛_s²); period functions ↔ Maass forms [CITED (from memory)] | CLOSED:spectral / determinant; (N) for χ₋₄ | n/a | ζ-zeros only as scattering resonances, no positivity |
| Volchkov / Sekatskii | double integral of log\|ζ\| = explicit constant ⇔ RH [CITED (from memory)] | [REFORMULATION ≡ GRH]; CLOSED:Littlewood/Jensen | DH, O-FE (identity with a positive off-line term) | same as BSY; unconditional residue weaker than density |

**Verdict: no NEW candidate.** The seven families are explicit-formula duals (closed), vacuous implications, GRH
reformulations of Nyman–Beurling or Littlewood–Jensen type (closed), theta positivity (closed), or statements with
no complex-zero content. None reaches (Z) beyond density or (LC).
