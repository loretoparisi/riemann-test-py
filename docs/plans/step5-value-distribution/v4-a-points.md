# V4: a-points, value sharing, Nevanlinna theory and uniqueness theorems for L(s, χ₋₄)

Strand V4 of the Step 5 value-distribution scout (`BRIEF.md`). Research evidence only: this is not progress on
`PickHypF`, on `ZeroFreeRe`, or on GRH. No `.lean` file changed. Nearly all citations are **from memory**; the
constants in them are not guaranteed. Numbers are uncertified floats.

Already closed and only cited here: the 02 Jan Speiser reviewer (`box/step5-speiser`, README l.44) checked
"a-point results of Levinson type" and "Bohr–Landau". F2 (zero density, the Selberg CLT) and L4 (the blindness lemma:
the only non-blind input is a mollifier, which needs (S5)) are also closed. Below, V4.1 extends those checks only
where there is something new: the a-point *vs* zero comparison, Nevanlinna theory on half-planes, value sharing, and
the O-FE control.

Notation: N_a(σ₁,σ₂;T) = #{ρ_a = β_a+iγ_a : L(ρ_a) = a, σ₁ < β_a < σ₂, 0 < γ_a ≤ T}, and N(T) ≍ (T/2π) log T.

## V4.1 Catalogue of a-point theorems

1. **Landau / Bohr–Landau–Littlewood counting** [CITED, from memory]. For a Dirichlet series with a_1 = 1 and an FE of
   degree 1, N_a(T) = (T/2π) log(qT/(2πe m_a)) + O(log T), where m_a = 1 if a ≠ 1. For a = 1, m_a is the least
   n > 1 with a_n ≠ 0, which is 3 for χ₋₄. The proof uses only the Dirichlet series at σ ≫ 1, the FE, and Stirling. It
   holds verbatim for DH, O-FE and O8c (O8c only up to O(1)). **(N)**: it counts all a-points.
2. **Levinson 1975 clustering** [CITED, from memory]. All but O(N(T)/log log T) of the a-points lie in
   |σ−1/2| < (log log T)²/log T. The proof combines Littlewood's lemma for L − a with mean values of log|L − a|
   near the line, and these need only mean-square bounds. DH satisfies the same mean-square bounds, and its ≍ T
   off-line zeros are far fewer than N(T)/log log T ≍ T log T/log log T, so the statement holds for DH too. For a = 0 it is **weaker
   than zero density**: it allows ≍ T log T/log log T off-line zeros, whereas Selberg's density allows only
   T^{1−c(σ−1/2)} log T. **(c⁻)**, closed by the Speiser reviewer.
3. **Selberg / Tsang left–right split** [CITED, from memory; constant uncertain]. For a ≠ 0, about half of the
   a-points satisfy β_a > 1/2, with a bias to the left of order T√(log log T). So "RH for a-points" is false for every
   a ≠ 0. Tsang's thesis (1984) and Selberg (Amalfi 1992) state this; Garunkštis–Steuding discuss it.
   - The proof uses Selberg's CLT for log|L(1/2+it)| and the argument principle on σ = 1/2.
   - For a = 0 the same machinery gives only the Levinson–Montgomery identity, which the Speiser strand S1 closed.
   - **(N)** for a ≠ 0. The a = 0 analogue is (c) or an identity.
4. **Bohr–Jessen a-point density in σ > 1/2** [CITED, from memory; Bohr–Jessen 1932, Borchsenius–Jessen 1948]. For
   1/2 < σ₁ < σ₂ < 1 and a ≠ 0:
   - N_a(σ₁,σ₂;T) = c_a(σ₁,σ₂) T + o(T), with c_a > 0;
   - c_a = (φ_a′(σ₂) − φ_a′(σ₁))/2π, where φ_a(σ) = E log|Z_σ − a| and Z_σ is the random Euler product (Jensen
     function);
   - for a = 0, φ_0 ≡ 0 on σ > 1/2, so c_0 = 0. That is Bohr–Landau's N(σ,T) = o(T).
   **(Z) only at a = 0, and there it is exactly zero density (c).** For a ≠ 0 it is (N).
5. **Landau-type formulas for a-points** [CITED, from memory; Steuding LNM 1877 ch. 7; Garunkštis–Steuding 2014].
   Σ_{0<γ_a≤T} x^{ρ_a} = −(T/2π) Λ_a(x) + O_x(log T).
   - At a = 0 this is Landau's formula. It holds for DH with Λ_DH, which is not supported on prime powers.
   - The error is O(log T) for each fixed x, so it cannot see one zero. This is the F4 explicit-formula family: (d)
     for fixed x, (e) for uniform x.
6. **Steuding 2012 and Garunkštis–Steuding** [CITED, from memory].
   - The ordinates of a-points are uniformly distributed mod 1 after scaling.
   - Discrete moments Σ L′(ρ_a) have explicit main terms.
   - Some refinements near the line are [COND RH].
   These are (N): they are statistical and hold for any entire Dirichlet series with the same FE data.
7. **Selberg-class versions** [CITED, from memory; Steuding LNM 1877 ch. 7]. For F ∈ S, N_a^F(T) = (d_F/2π) T log T + O(T),
   and Levinson clustering holds under a mean-square hypothesis. These are the same as items 1–2 with d_F in place of 1.

## V4.2 Question (ii): an a-point vs zero comparison with an unconditional sign or asymptotic?

Apply Littlewood's lemma to L − a and to L on [σ₀, B] × [0, T], with σ₀ > 1/2 and B large:

  Σ_{β_a>σ₀} (β_a − σ₀) − Σ_{β>σ₀} (β − σ₀) = (1/2π) ∫_0^T log|1 − a/L(σ₀+it)| dt + O_a(log T).   (★)

[PROVED-here, standard. Both integrals on σ = B are o(1)·T + O(1) because L → 1 as σ → ∞ and a ≠ 1.]

- The right side of (★) is T·E log|1 − a/Z_{σ₀}| + o(T), by Bohr–Jessen (uniform integrability near L = 0 needs
  N(σ,T) = o(T)). So (★) is an unconditional **asymptotic** for the difference. But the zero sum is o(T) only
  *because of* zero density, and the error term is o(T).
- **A single off-line zero moves (★) by at most β₀ − σ₀ < 1/2.** The best known error terms in the Bohr–Jessen
  asymptotics come from the discrepancy of the value distribution: Matsumoto, and Lamzouri–Lester–Radziwiłł with
  ≍ 1/(log T)^σ relative error (from memory). They are T/(log T)^{c}, so no comparison of the type (★) can detect
  O(1), or even o(T/(log T)^c), zeros. To get a *sign* of the zero part one would need the error in (★) to be smaller
  than the smallest possible zero contribution. That is a statement of the form N(σ₀,T) = 0, i.e.
  [REFORMULATION ≡ GRH up to the line σ₀].
- Is any comparison "Euler-product only" in a way that one zero breaks? No. The Euler product enters (★) only
  through the limit law Z_σ. Finitely many zeros change neither the law nor any discrepancy bound. This is the L4
  blindness lemma: the statistic is invariant under finite multipliers of the form (s−ρ₀)/(s−ρ₁) up to o(T).
- The sign of N_a − N_0 is trivially positive for a ≠ 0 in σ > 1/2 (≍ T vs o(T)). That is again density.

**Verdict (ii): (c) or (e).** The a-point counts carry zero content only at a = 0, and there it is zero density.

## V4.3 Question (iii): Nevanlinna theory, including the half-plane characteristic

- **Whole plane** [CITED, from memory; Ye 1999; Steuding LNM 1877 §7.1]:
  - T(r, L) = (r log r)/π + O(r), so L has order 1 and maximal type;
  - N(r, a) = T(r) + O(r) for every a ∈ C, so δ(a) = 0 for all a ≠ ∞, and δ(∞) = 1 since L is entire.
  These follow from the Stirling growth of the Γ-factor and the Dirichlet series in σ > 1. They hold for DH, O-FE and
  O8c, with T(r, E) ≍ r for the O-FE factor E. **(N).**
- **Half-plane Π_ε = {σ > 1/2 + ε}** (Tsuji characteristic; Levin–Ostrovskii / Goldberg–Ostrovskii half-plane
  Nevanlinna theory) [PROVED-here, assembling CITED items]:
  - the half-plane counting function of a-points is ≍ T for a ≠ 0 (V4.1.4), and the characteristic is ≍ T;
  - the counting function of zeros is o(T) (Bohr–Landau), so δ_Π(0) = 1 and δ_Π(∞) = 1;
  - the second main theorem then forces δ_Π(a) = 0 for every other a. That is a consequence, not a constraint.
  - δ_Π(0) = 1 cannot tell o(T) zeros from none, so it is **exactly Bohr–Landau density (c)**. A deficiency-type
    statement that sees one zero would need a ramification or error term of size O(1) in the SMT. The SMT error term
    S(r) is never better than O(log T(r)), and here it is ≫ log T.
- **Deficiency at 0 fails for DH** (δ_Π(0) < 1, since DH has ≍ T zeros in Π_ε) and for O-FE (the zero line σ = β₀
  carries (log p/2π) T zeros). It holds for O8/O8′/O8″/O8c. Same pattern as density.

**Verdict (iii): (c).**

## V4.4 Question (i): Selberg-class uniqueness and value sharing

[CITED, from memory; statements paraphrased, hypotheses possibly incomplete]:
- **Steuding 2008 (LNM 1877 §7.2).** If F, G ∈ S have a(1) = 1, satisfy the same FE, and share one value c ≠ ∞
  counting multiplicity (CM), then F = G.
- **B. Q. Li 2010/2011.** Two L-functions with the same FE, a(1) = 1, sharing two values IM, or one value CM in a
  suitable class, are equal. Garunkštis–Grahl–Steuding 2011 ("Uniqueness theorems for L-functions") contains
  variants.
- **Bombieri–Perelli 1998 ("Distinct zeros of L-functions").** Distinct F, G ∈ S have many zeros that are not shared.
  The count is a power of T (exponent from memory, unreliable).
- **Murty–Murty 1994.** Strong multiplicity one in S: agreement at all but finitely many p forces F = G.

Zero content: **none (N)**. Every such theorem compares *two* functions and concludes F = G. GRH is a statement
about one function, and no second function with provably on-line zeros is available to share zeros with L(s, χ₋₄).
On the controls:
- **O8/O8c** are L·R with R a non-constant rational function. Since R − 1 ~ c/s, O8/O8c is not a Dirichlet series,
  so it is not in S and the theorems say nothing. If one tried "G ∈ S with zero set = Z(L) ∪ {planted}", then
  Bombieri–Perelli only says such a G ≠ L has many distinct zeros. That is consistent: no such G exists, and this
  says nothing about Z(L).
- **O-FE** satisfies S1–S4 and fails only (S5). It differs from L on an infinite vertical zero line, so "sharing 0"
  fails, and the uniqueness theorems give F ≠ G, which is trivially true. Where the theorems require (S5), it is
  used only to make F, G Dirichlet series with an Euler product at all. It is never used to locate zeros.

**Verdict (i): (N).**

## V4.5 O-FE and DH a-points for a ≠ 0

- G = L·E with E(s) = (1 + p^{β₀−s})(1 + p^{1−β₀−s}). The factor E depends on t only through p^{−it}, and it is
  bounded above and below away from its two zero lines.
- By Bohr–Jessen applied to the product, the limit law of G(σ+it) is Z_σ^{(p)} times a modified p-factor. Here
  Z_σ^{(p)} is the random Euler product with p removed, independent of the p-factor. The modified p-factor is
  (1 − χ(p)p^{−σ}e^{iθ})^{−1}(1 + p^{β₀−σ}e^{iθ})(1 + p^{1−β₀−σ}e^{iθ}).
- So for a ≠ 0, G has positive, continuous a-point densities c_a^G on every strip in σ > 1/2, qualitatively like L.
  The values differ: the p-factor changes φ_a.
- For a = 0, φ_0^G(σ) = log⁺(p^{β₀−σ}) + (a linear term) by Jensen. Its kink gives an **atom of zero density
  (log p)/2π at σ = β₀** [PROVED-here, Jensen's formula]. So a-point statistics for a ≠ 0 cannot separate O-FE from
  L. Only a = 0 can, via density (c), which is consistent with L1 and L4.
- DH has a-point densities c_a > 0 for a ≠ 0 as well, and c_0 > 0 (Bombieri–Ghosh, from memory). It is caught only at
  a = 0, i.e. by density.

**Light numerics** (uncertified; `/workspace/claude-loop/logs/valdist-v4-apoints.log`, `valdist-v4-refine.log`). These
are argument-principle winding numbers on R = [0.6, 0.9] × [200, 250]. Step h = 0.005 gave the same integers as
h = 0.02, with maximal phase step < 0.75.

| Function | a | Count in R | Random-model prediction c_a·H (MC, N = 6·10⁴, P = 2000) |
| --- | --- | --- | --- |
| L(s, χ₋₄) | 0 | 0 | ≈ 0 (MC noise −0.04) |
| L(s, χ₋₄) | 0.5 | 19 | 11.4 |
| L(s, χ₋₄) | 1.5 | 9 | 9.3 |
| O-FE, p = 3, β₀ = 0.75 | 0 | 9 | zero line: H·log 3/2π = 8.74 |
| O-FE, p = 3, β₀ = 0.75 | 0.5 | 1 | (not modelled) |

- The a = 0.5 count for L exceeds the model at this low height and in this single window. a-points cluster, and
  convergence in T is slow. Treat it as a qualitative illustration only.
- The a = 0 counts confirm the dividing line: O-FE is caught by a = 0 counting (density), and the a ≠ 0 counts are
  generic.

## V4.6 Control table

"holds" means the candidate statement is true for the control, so the candidate does **not** separate it.

| Candidate | (Z)/(N) | Stronger than density? | ≡ GRH? | DH | O7 | O8/O8′/O8″/O8c | O-FE | Beurling |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 Landau N_a(T) | N | — | no | holds | holds | holds (O(1)) | holds | holds (with its FE, if any) |
| 2 Levinson clustering | Z only at a = 0 | no, weaker (c⁻) | no | holds | holds | holds | holds (zeros on σ = β₀ are O(T)) | n/a or holds |
| 3 Selberg–Tsang split | N (a ≠ 0) | — | no | holds | holds | holds | holds | n/a |
| 4 Bohr–Jessen c_a; c_0 = 0 | Z at a = 0: (c) | no, = density | no | **fails** (c_0 > 0) | holds | holds | **fails** (atom at β₀) | fails or holds by system |
| 5 Landau-type a-point sums | N / (d) | no | (e) if uniform | holds (Λ_DH) | holds | holds | holds | holds |
| 6 Equidistribution, discrete moments | N | — | no | holds | holds | holds | holds | — |
| (★) a-point vs zero comparison | Z via density | no (error ≫ T/(log T)^c) | sharp version ≡ GRH | fails | holds | **holds** | fails | as density |
| Nevanlinna, whole plane | N | — | no | holds | holds | holds | holds | — |
| Half-plane deficiency δ_Π(0) = 1 | Z: (c) | no, = Bohr–Landau | no | fails | holds | **holds** | fails | as density |
| Uniqueness / value sharing in S | N | — | no | n/a | n/a | n/a (not in S) | trivially F ≠ G | n/a |
| "RH for a-points" (all a) | — | — | false for a ≠ 0 | — | — | — | — | — |

Every (Z) row is caught only at a = 0 and only at density strength. Every one of them holds for O8/O8c, which are
the controls a candidate must break.

**Verdict: NEGATIVE.** Known unconditional a-point, Nevanlinna and uniqueness theorems are either (N) (no zero
content, or they compare two functions) or, specialised to a = 0, reduce to zero density (c): Bohr–Landau o(T), the
Levinson clustering, which is weaker, and the half-plane deficiency δ_Π(0) = 1. Any sharp version (an O(1) error in
(★), or in the half-plane SMT) is [REFORMULATION ≡ GRH]. No candidate beats density without being GRH, and none
breaks O8c.
