# Strand M2: oscillation and lower-bound (Ω, sign-change) results for M(x,χ₋₄) and L(x,χ₋₄)

Brief: [BRIEF.md](BRIEF.md). Script: [m2_check.py](m2_check.py). Log: `/workspace/claude-loop/logs/mobliou-m2-check.log`.

Notation: χ = χ₋₄, M(x) = Σ_{n≤x} μ(n)χ(n), L_λ(x) = Σ_{n≤x} λ(n)χ(n), Θ = sup Re ρ over zeros of L(s,χ),
1/L(s,χ) = Σ μχ n^{-s}, and Σ λχ n^{-s} = L(2s,χ²)/L(s,χ) = ζ(2s)(1−4^{-s})/L(s,χ).

## 1. Logical structure of Ω and sign-change statements (the main point)

**Landau's oscillation theorem** [CITED: Landau 1905, from memory; closed family, cite only]. Let F(s) = Σ a_n n^{-s} with a_n real and A(x) = Σ_{n≤x} a_n. If A(x) is eventually of one sign, then the abscissa of convergence σ_c of F is a singularity of F on the real axis.

**Corollary (standard, integral form of Landau) [PROVED-here from the cited theorem, sketch].** Let a = β₀−ε where ρ₀ = β₀+iγ₀ is a zero of L. Suppose M(x) ≤ c x^a for all large x. Then c x^a − M(x) ≥ 0 and its Mellin transform ∫₁^∞ (c x^a − M(x)) x^{−s−1} dx = c/(s−a) − 1/(s L(s,χ)) + (entire) is, by Landau's integral theorem, analytic in Re s > a as long as it has no real singularity in (a, ∞). The same holds for M(x) ≥ −c x^a. Both contradict the pole at ρ₀ (Re ρ₀ > a), provided 1/L has no real pole in (a,∞). For χ₋₄ the real-axis condition holds: L(σ,χ₋₄) = Σ (−1)^k (2k+1)^{-σ} > 0 for σ > 0 by the alternating-series test [PROVED-here, elementary], so 1/L has no real pole in (0,∞). Hence M(x) = Ω±(x^{Θ−ε}). Same for L_λ(x) − x^{1/2}/(2L(1/2,χ)) (the ζ(2s) pole at s=1/2 is the only real singularity).

**Consequence (the dividing line).** Every unconditional Ω or "infinitely many sign changes" statement about M(x), L_λ(x) is of the form ¬(one-sided O-bound). By Landau, a one-sided O(x^θ) bound ⇔ no zeros in Re s > θ (and it is the closed one-sided family). The contrapositive is: *an off-line zero implies the Ω statement*. So:

- An Ω±(x^a) result is implied by the existence of any zero with Re ρ ≥ a (and for a = 1/2 by a zero on the line, see §2). Adding zeros with β ∈ (1/2,1) can only *strengthen* the Ω size (exponent β₀−ε > 1/2). **No Ω-result can exclude an off-line zero**: it is a lower bound on |M|, and an off-line zero makes |M| larger, not smaller. [PROVED-here: monotonicity, given Landau.]
- All known unconditional proofs (Ingham, Odlyzko–te Riele type, Kaczorowski–Pintz) split into cases: "GRH false" (then the Ω result follows trivially from an off-line zero with exponent > 1/2) or "GRH true" (then the explicit formula is used). The off-line branch is the *easy* branch. This is a structural reason why they carry no upper zero constraint.

**Only exception: real zeros.** The sign-change statement "M(x) changes sign infinitely often" *does* exclude a real zero β₀ ∈ (1/2,1) that dominates (a real pole of 1/L makes M eventually one-signed ~ c x^{β₀}). For χ₋₄ real zeros are already excluded elementarily (alternating series), so this is not a new constraint and says nothing about non-real ρ with β ∈ (1/2, 1−δ]. Class N.

## 2. Catalogue

1. **Ω±(√x) for M(x,χ), unconditional** [CITED: Ingham-type argument, cf. Ingham 1932 book for ζ, from memory; χ version standard]. If Θ > 1/2: follows from §1 with a larger exponent. If Θ = 1/2: apply Landau to 1/L(s,χ) ± c/(s−1/2)-type comparison and use a zero on the line (Hardy's theorem for L(s,χ); first ordinate γ₁ ≈ 6.0209). Zero content: needs only *existence* of a zero with β ≥ 1/2. Class N.

2. **Ingham 1942** [CITED: Ingham, "On two conjectures in the theory of numbers", Amer. J. Math. 1942, from memory]. If M(x)/√x is bounded on one side then RH, all zeros simple, Σ 1/|ρζ'(ρ)|² < ∞ (or similar), and the ordinates satisfy Z-linear relations (failure of LI in a strong sense); under LI, limsup M(x)/√x = +∞, liminf = −∞. The χ analogue holds verbatim for 1/L(s,χ₋₄) (Landau + Bohr almost periodic functions; the argument uses only the Dirichlet series with real coefficients and the real-axis analyticity established in §1) [CITED, analogue from memory]. As a hypothesis ("M(x,χ)/√x bounded") this is [REFORMULATION ≥ GRH] (strictly stronger than GRH; expected false). As a theorem (LI ⇒ unbounded) it is [COND GRH+LI] or unconditional in the form "GRH false, or ...". Class N.

3. **Odlyzko–te Riele 1985** [CITED: Odlyzko, te Riele, J. reine angew. Math. 357 (1985): limsup M(x)/√x > 1.06, liminf < −1.009; later improvements Kotnik–te Riele 2006, Hurst 2018 (≈ ±1.83), from memory]. Method: either RH fails (then trivially unbounded) or RH holds, and then a lattice-reduced (LLL) combination of ~2000 zeros gives the explicit-formula lower bound via a positive kernel. χ analogue: the same method applies to χ₋₄ with L-zeros; I do not recall a specific published χ₋₄ computation (from memory, uncertain; not verified). Zero content: none on the off-line side (the off-line case is the trivial branch). Class N; as a computation it is also finite-window (d).

4. **Kaczorowski–Pintz sign-change counts** [CITED: Kaczorowski, Pintz, "Oscillatory properties of arithmetical functions I, II", Acta Math. Hungar. 1986/87; Pintz's effective Ω results; from memory]. The number V(T) of sign changes of (suitably normalised) M(x) or ψ(x)−x in [1,T] satisfies V(T) ≫ log T, with effective constants tied to the ordinate γ₁ of a zero. With an off-line non-real zero ρ₀ = β₀+iγ₀ the dominant term c x^{β₀}cos(γ₀ log x + φ) alone produces ~ (γ₀/π) log T sign changes, so the bound still holds. Class N.
   - Caveat (numerics, §3): it is **not** true that an off-line zero increases the *count* of integer sign changes. In the O8-type model with small γ₀ the count drops (573 vs 1968 up to 10⁷) because a dominant smooth term suppresses local ±1 jitter. What increases is the *amplitude* (Ω size). Known lower bounds on V(T) are log-T strength, which any non-real zero satisfies; a hypothetical lower bound V(T) ≫ T^c would be a statement about local jitter (driven by μ's short-range randomness, the Matomäki–Radziwiłł regime) and would equally hold for O-FE and Beurling controls that share the multiplicative structure; no such result gives zero content. Class N.

5. **Landau's Ω theorem** (one-sided O(x^θ) ⇒ no zeros Re > θ). Closed family; cite only [REFORMULATION of zero-free half-plane; θ = 1/2+ε ≡ GRH].

6. **Mertens conjecture for χ**, |M(x,χ)| ≤ √x [CONJ; expected false by item 2/3 analogues]. Implies GRH for χ + simple zeros [REFORMULATION ≥ GRH].

7. **Weak Mertens for χ**: ∫_1^X (M(x,χ)/x)² dx ≪ log X. [CITED: Titchmarsh, Theory of the Riemann zeta-function, §14.29 (ζ case), from memory]: weak Mertens ⇒ RH, all zeros simple, Σ_ρ 1/|ρ ζ'(ρ)|² < ∞. [CITED: Ng 2004, "The distribution of the summatory function of the Möbius function", from memory]: RH + J_{−1}(T) = Σ_{0<γ≤T} 1/|ζ'(ρ)|² ≪ T ⇒ weak Mertens and a limiting distribution for e^{−y/2}M(e^y). The χ₋₄ analogue is identical in form. Status: [REFORMULATION ≡ GRH + simple zeros + a J_{−1}-type moment bound], strictly stronger than GRH. Rejected.

8. **Pólya / Haselgrove for λχ.** Numerics: L_λ(x) ≥ 1 for all 1 ≤ x ≤ 10⁷ (uncertified; zero sign changes). Explanation: Σλχ n^{-s} = ζ(2s)(1−4^{-s})/L(s,χ) has residue term x^{1/2}/(2L(1/2,χ)) ≈ 0.7488√x (L(1/2,χ₋₄) ≈ 0.66769, mpmath float). The "Pólya conjecture for χ₋₄" (L_λ(x) ≥ 0 ∀x) would imply GRH by Landau [closed one-sided family; REFORMULATION-type, lean/RiemannLab/LandauZeroFree.lean]. Haselgrove 1958 disproved Pólya for λ (Tanaka 1980: first counterexample 906150257) [CITED, from memory]; by the Ingham argument L_λ(x) − 0.7488√x is Ω±(√x) under GRH+LI, so the χ₋₄ Pólya analogue is expected false beyond 10⁷ [COND GRH+LI]. No off-line content. Class N.

9. **Limiting distributions / biases** (Rubinstein–Sarnak-type for M(x,χ), L_λ(x)) [COND GRH+LI]. Not unconditional; rejected.

## 3. Numerics (uncertified floats, exact integer sums)

`m2_check.py 10000000`, sieve of μ, λ to 10⁷ (log: `/workspace/claude-loop/logs/mobliou-m2-check.log`):

| quantity | M(x,χ₋₄) | L_λ(x,χ₋₄) |
|---|---|---|
| sign changes in [1,10⁷] (zeros skipped) | 1968 | 0 |
| per decade 10^{k−1}..10^k, k=1..7 | 0,2,14,31,88,331,1502 | all 0 |
| max S(x)/√x for x ≥ 100 | 0.6556 at x = 629021 | 1.4900 at x = 127479 |
| max / min | 1326 / −936 | 4108 / 1 |
| fraction x with S > 0 | 0.587 | 1.000 |

So |M(x,χ₋₄)| ≤ 0.66√x on [100, 10⁷]: consistent with χ-Mertens in this window (d), no information.

Planted model (O8-type, M + 2Re(c x^{ρ₀}/ρ₀), not an exact Möbius function of O8):

| ρ₀, c | sign changes | max |·|/√x | max |·|/x^{β₀} on [10⁶,10⁷] |
|---|---|---|---|
| 0.75+5i, 0.05 | 573 | 1.10 | 0.025 |
| 0.6+20i, 0.2 | 2118 | 0.67 (0.51 on [10⁶,10⁷]) | 0.115 |
| 0.9+3i, 0.01 | 453 | 3.92 | 0.007 |

Reading: the planted off-line zero raises the Ω size (grows like x^{β₀}, visibly for β₀ = 0.9) and keeps infinitely many sign changes, but may lower the finite sign-change count. Neither observable excludes the planted zero at any finite x; for β₀ close to 1/2 with small c (row 2) the planted term is invisible to 10⁷.

## 4. Controls

- **O8/O8c** (planted off-line zeros, non-real): 1/G has poles off the line; by §1 M_G = Ω±(x^{β₀−ε}), infinitely many sign changes, V(T) ≫ log T. Satisfies every unconditional Ω / sign-change statement. (A planted *real* zero would violate "infinitely many sign changes"; O8 controls plant non-real pairs.)
- **O-FE**: 1/G = 1/L(s,χ) · (1+p^{β₀−s})^{-1}(1+p^{1−β₀−s})^{-1}; real coefficients, multiplicative; zeros of G at s = β₀ + i(2k+1)π/log p (non-real) plus L-zeros; G(σ) > 0 for real σ > 0. Landau applies: M_G = Ω±(x^{β₀−ε}), infinitely many sign changes. Satisfies all items 1, 2 (unconditional form), 4.
- **DH**: coefficients Re χ₅(n) + κ Im χ₅(n) are real; 1/DH has off-line poles; Landau applies to 1/DH (no multiplicativity used). M_DH = Ω±(x^{β−ε}) with β > 1/2. Satisfies the Ω family.
- **Beurling** (Diamond–Montgomery–Vorhauer): Landau's theorem is pure Dirichlet-series (generalised integers), so M_B = Ω±(x^{Θ_B−ε}) with Θ_B possibly near 1. Satisfies.
- **O7** (fake χ): any real-coefficient Dirichlet series with a non-real pole of 1/F satisfies the Ω family.

No control violates any unconditional Ω or sign-change statement. So none of them is a candidate input.

## 5. Answer to the strand question

No. Unconditional Ω± and sign-change results for M(x,χ₋₄), L_λ(x,χ₋₄) are lower bounds on oscillation. By Landau's theorem (contrapositive of the closed one-sided family) they are *implied* by the existence of zeros, and an off-line zero with β₀ > 1/2 only strengthens the Ω exponent. Their proofs split on "GRH false", where the off-line case is trivial. The only zero content they carry is about **real** zeros (a dominant real zero forces eventual constant sign), and for χ₋₄ real zeros in (0,1) are excluded by the alternating series. Sign-change *counts* at integers are driven by local jitter (μ's short-range behaviour, shared by the O-FE and Beurling controls), and the known lower bounds are log T strength, which any non-real zero satisfies. The upper-type statements in this area (χ-Mertens, boundedness of M/√x, weak Mertens, χ-Pólya) are [REFORMULATION ≥ GRH] or conjectures, and some are expected false.

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| M(x,χ) = Ω±(x^{1/2}) (unconditional) | N | all (O8, O8c, O-FE, DH, Beurling, O7) | implied by any zero with β ≥ 1/2 (Landau), off-line zeros strengthen it |
| M(x,χ) = Ω±(x^{Θ−ε}) | N | all | contrapositive of the one-sided Landau family (closed) |
| M(x,χ) changes sign infinitely often | N (real zeros only) | all non-real plantings | excludes only a dominant real zero; for χ₋₄ real zeros are excluded elementarily |
| Kaczorowski–Pintz V(T) ≫ log T | N | all | any non-real zero gives ≫ γ₀ log T sign changes; counts not monotone in zeros but bound is weak |
| Ingham 1942: M/√x one-sided bounded ⇒ GRH + simple + Z-relations | REFORMULATION ≥ GRH (as hypothesis); COND GRH+LI (as unboundedness) | n/a | hypothesis stronger than GRH; unconditional form has trivial off-line branch |
| Odlyzko–te Riele type disproof (χ analogue) | N, (d) | all | case split, off-line branch trivial; finite zero list |
| Landau Ω theorem (one-sided O(x^θ)) | REFORMULATION (closed family) | n/a | cite only |
| χ-Mertens \|M(x,χ)\| ≤ √x | CONJ, REFORMULATION ≥ GRH | O8/O-FE/DH violate it | stronger than GRH, expected false |
| weak Mertens ∫ M²/x² ≪ log X | REFORMULATION ≡ GRH + simple zeros + J_{−1} moment | O8/O-FE/DH violate it | strictly stronger than GRH (Titchmarsh 14.29, Ng 2004) |
| χ-Pólya L_λ(x) ≥ 0 | REFORMULATION (closed one-sided family), CONJ expected false | O8/O-FE violate it | one-sided Landau ⇒ GRH; numerics: true up to 10⁷ (uncertified) |
| Rubinstein–Sarnak limiting distributions | COND GRH+LI | n/a | conditional |
| numerics max\|M\|/√x ≈ 0.656 on [100,10⁷] | (d) | planted model with β₀ near 1/2 also fits | finite window |
