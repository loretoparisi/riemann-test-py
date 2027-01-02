# Strand M4: twisted Liouville sums and partial sums of 1/L(s, χ₋₄)

Scout strand M4 of the Step 5 Möbius / Liouville scout ([BRIEF](BRIEF.md)). χ = χ₋₄ throughout. Numbers are uncertified floats. Script: `m4_check.py` (pytest: `test_m4_fast`, 0.2 s). Log: `/workspace/claude-loop/logs/mobliou-m4-check.log` (N = 10^7, 4 s).

## 0. Setup, and a correction to the brief

For Re s > 1, [PROVED-here, standard Euler-product computation]:

Σ λ(n)χ(n) n^{-s} = Π_p (1 + χ(p)p^{-s})^{-1} = L(2s, χ²)/L(s, χ), with χ² = χ₀ (mod 4),

so F(s) := L(2s, χ₀)/L(s, χ) = (1 − 2^{-2s}) ζ(2s) / L(s, χ).

**Correction.** The brief calls L(2s, χ₀) "pole-free", but it is not: (1 − 2^{-2s})ζ(2s) has a simple pole at s = 1/2 with residue (1/2)(1/2) = 1/4. Since L(1/2, χ) = 0.667691457… > 0 (and L(σ, χ) > 0 for all σ > 0 because the series alternates), F has a pole at s = 1/2. Perron's formula then gives the main term

L(x, χ) = c√x + Σ_ρ x^ρ L(2ρ, χ₀)/(ρ L′(ρ, χ)) + …,  c = 1/(2 L(1/2, χ)) = 0.74885…

This is [PROVED-here] as a residue computation; the sum over zeros is formal and converges only in the usual truncated or averaged sense. It is the χ-analogue of the Pólya main term √x/ζ(1/2) < 0. Here the **bias is positive**. Similarly Σ λχ(n)/n = F(1) = (π²/8)/(π/4) = **π/2** [PROVED-here; convergence from PNT in APs, class (b)], with T(x) − π/2 ≈ −c/√x + (zero terms).

The zeros of F in Re s > 1/2 are exactly the zeros of L(s, χ) there, because L(2s, χ₀) has no zeros for Re 2s > 1. So L(x, χ) sees the same zeros as M(x, χ), plus a √x term.

## 1. Sign of L(x, χ₋₄) (Pólya type) and Turán-type T(x)

**Numerics (uncertified).** Up to 10^7:
- L(x, χ) > 0 for every x (minimum value 1, at x = 1, 2, 5, 6, 17, 18).
- L(x)/√x has mean 0.802 on [10^3, 10^7] (prediction c = 0.749), and ranges over [0.0163, 1.49].
- The closest approach is L(637054) = 13, where L/√x = 0.016. A Haselgrove-type sign change beyond 10^7 is therefore plausible, and it would be a small fluctuation.
- T(x) < π/2 for every x in [10^3, 10^7]; √x (T − π/2) has mean −0.70 (prediction −0.749).
- |M(x, χ)| ≤ 0.66√x on [10^3, 10^7].

**Zero content.**
- If L(x, χ) ≥ 0 for all large x, Landau's theorem applied to ∫ L(x) x^{-s-1} dx = F(s)/s gives analyticity of F for Re s > 1/2, hence GRH [PROVED-here via Landau; this is the closed one-sided Landau/Pólya family, `LandauZeroFree.lean`]. Positivity is *strictly stronger* than GRH: under GRH + LI, a Rubinstein–Sarnak-type argument suggests that {L < 0} has positive but tiny logarithmic density [CONJ / COND GRH+LI, from memory, by analogy with Humphries' work on weighted λ sums]. So positivity is not an unconditional input.
- Conversely, a numerically found sign change (a finite computation) excludes nothing. Every off-line zero ρ with β > 1/2 forces L(x) − c√x = Ω±(x^{β−ε}) (Landau), so off-line zeros *produce* sign changes. (N).
- I do not know whether a sign change of L(x, χ₋₄) has been found in the literature. Borwein–Ferguson–Mossinghoff 2008 treat untwisted λ and weighted sums Σ λ(n)/n^α (from memory). The same analysis applies to T(x) vs π/2. Turán's original problem for ζ (T(x) > 0) was disproved by Haselgrove, and it too is a one-sided criterion (Landau ⇒ RH). Closed family; (N)/REFORMULATION-direction.

## 2. Partial sums D_N(s) = Σ_{n≤N} μχ(n) n^{-s}

**(2a) Abscissa of convergence.** σ_c(Σ μχ n^{-s}) = limsup log|M(x, χ)| / log x. Then σ_c ≤ θ ⟺ M(x, χ) = O(x^{θ+ε}) ⟺ L(s, χ) ≠ 0 for Re s > θ (θ ≥ 1/2). The forward direction of the last equivalence is Landau/Mellin. The backward direction is Littlewood's argument: the zero-free half-plane gives 1/L = O(|t|^ε) in Re s ≥ θ + δ (Borel–Carathéodory plus Hadamard three circles), and then Perron's formula applies [CITED: Titchmarsh, *Theory of the Riemann zeta-function*, §14.25 and the surrounding theorems, for ζ; the χ version is identical; from memory]. This is already recorded by Hexley: [REFORMULATION ≡ zero-free half-plane; θ = 1/2 ≡ GRH].

**Numerics (uncertified):**
- At s = 1, D_N → 4/π, with agreement of 4 × 10^{-5} at N = 10^7.
- At s = 0.75 and 0.6, D_N oscillates around 1/L(s, χ). The relative errors at N = 10^7 are 0.2% and 2%, and the oscillation is not monotone. This is consistent with convergence at a rate x^{1/2−σ} (GRH-type) but proves nothing.
- At the first zero ρ₁ = 1/2 + 6.0209i, D_N grows slowly: |D_N| = 9.1, 11.2, 12.7 at N = 10^5, 10^6, 10^7. This is a log-type growth, as expected at a simple pole on the line.

**(2b) Zeros of partial sums.**
- In any compact K inside the convergence region of the Dirichlet series, D_N → 1/L uniformly. Since 1/L has no zeros, Hurwitz's theorem gives that D_N has no zeros in K for N ≥ N₀(K) [PROVED-here, Hurwitz].
- Unconditionally this is known only on compacts of Re s ≥ 1 (class (b)), and on Re s > θ it is equivalent to (2a).
- Near a zero ρ of L, D_N does not vanish: it blows up (pole of 1/L). So **zeros of D_N carry no information about where L vanishes**. What carries the information is the *divergence* of D_N, which is the abscissa statement again. (N).
- Turán-type criterion: if the partial sums L_N(s, χ) (or ζ_N) have no zeros in σ > 1 for all N ≥ N₀, then GRH (RH) [CITED: Turán 1948, from memory]. This is vacuous: Montgomery showed that ζ_N has zeros in σ > 1 + (4/π − 1 − ε) log log N / log N for large N [CITED: Montgomery 1983, "Zeros of approximations to the zeta function", from memory]. The method (Kronecker + Bohr) does not use ζ specifically, so I expect it to apply to L_N(s, χ) [CONJ, not checked]. No unconditional zero statement follows. (N).

**(2c) Nyman–Beurling–Báez-Duarte for L(s, χ).** The criterion is d_N → 0 ⟺ GRH, where

d_N² = inf over Dirichlet polynomials D of length N of ‖(1 − L(s, χ) D(s))/s‖²_{H²(Re s > 1/2)},

or the dilation / fractional-part form on L²(0, ∞). This is [REFORMULATION ≡ GRH] [CITED: Báez-Duarte 2003 for ζ; de Roton 2007 for the Selberg class, including Dirichlet L; from memory].

*Off-line zeros force a constant lower bound* [PROVED-here, elementary]. Take H² of the half-plane Re s > 1/2 with norm ∫|f(1/2+it)|² dt / 2π. Its reproducing kernel is K(s, w) = 1/(s + w̄ − 1), so |f(ρ)|² ≤ ‖f‖²/(2β − 1). For any zero ρ = β + iγ of L(s, χ) with β > 1/2 and any D, the function f = (1 − L·D)/s satisfies f(ρ) = 1/ρ. Hence

d_N² ≥ (2β − 1)/|ρ|²  for **every** N (no decay in N).

This is the Hilbert-space form of Beurling's classical orthogonality to t^{ρ−1}. On-line zeros (β = 1/2) give unbounded evaluation functionals. They contribute only asymptotically, and Burnol's unconditional lower bound [CITED: Burnol 2002, Adv. Math., from memory] is

liminf_N d_N² log N ≥ Σ_{Re ρ = 1/2} m_ρ²/|ρ|²

(for ζ; extended to L-functions by later work, from memory).

**Answer to the strand question.** Burnol-type bounds and the off-line bound above are **lower bounds**. Off-line zeros make d_N *larger* (a positive constant instead of order 1/log N), so no lower bound can exclude them.
- An exclusion would need an **upper bound** on d_N.
- An upper bound with d_N → 0 is GRH (reformulation). No unconditional upper bound better than the trivial d_N ≤ ‖1/s‖ is known.
- A *computed* upper bound d_N² ≤ η for one N excludes zeros in the bounded set {|ρ|² < (2β − 1)/η}. That is a **finite window (d)**, weaker than existing GRH verification for q = 4: since |γ₁| > 6, it needs η < 1/36 even to reach the first zero.

All controls satisfy the same inequalities:
- DH, O8, O8c, O-FE: d_N ≥ const > 0 because of their off-line zeros.
- Beurling systems: this does not apply directly (no FE / H² setting), but it is an analogous Hilbert-space statement.

So (N).

**(2d) Mollifiers.** Mollified mean values of L·M and Levinson–Conrey proportions give zero-density / on-line proportion statements only: class (c), closed, cited only [CITED: Levinson 1974, Conrey 1989; from memory].

## 3. Multiplicative-function cancellation for λχ and μχ (controls check)

**Statements.** The following hold for λχ and μχ, which are bounded, multiplicative and non-pretentious [CITED, from memory]:
- Halász: Σ_{n≤x} f(n) = o(x).
- Matomäki–Radziwiłł(–Tao): short-interval cancellation o(h) for almost all x.
- Tao's logarithmic two-point Chowla.

**Zero content.** At best o(x) / o(h). This is (b)-strength or weaker, with no statement about zeros at Re s ≤ 1 − δ. These methods use only multiplicativity, bounded values and non-pretentiousness.

**Controls.**
- **O-FE:** 1/G = (1/L) · E_p(s), where E_p = [(1 + p^{β₀−s})(1 + p^{1−β₀−s})]^{-1} has coefficients c_k supported on powers of p, with |c_k| ≍ p^{kβ₀}. The coefficients are unbounded, so the theorems do not apply verbatim. Still, M_G(x) = Σ_k c_k M(x/p^k, χ) and Σ_k |c_k| p^{-k} < ∞ (β₀ < 1), so M_G(x) = o(x) by dominated convergence [PROVED-here]. Short-interval versions transfer the same way. O-FE therefore satisfies every o(x)-type statement while having zeros on Re s = β₀.
- **Beurling (Diamond–Montgomery–Vorhauer):** bounded μ_B, and M_B = o(x) by construction (PNT holds). Halász-type theorems for Beurling integers exist [CITED: W.-B. Zhang, from memory].
- **O8:** fails multiplicativity, so it is not applicable; the failure is not a zero statement.
- **DH:** 1/DH has non-multiplicative coefficients, so it is not applicable.

All (N).

## 4. Verdict table

| candidate | class | controls that satisfy it | reason |
| --- | --- | --- | --- |
| L(x, χ₋₄) ≥ 0 for all large x (Pólya type, positive bias c = 0.749) | REFORMULATION-direction (⇒ GRH via Landau; strictly stronger than GRH; closed one-sided family) | none with off-line zeros (they force Ω±) | one-sided bound; true ≤ 10^7 numerically (min L = 1; near-miss L(637054) = 13), not unconditional |
| a sign change of L(x, χ) or T(x) − π/2 (numerical or Ω±) | N | all (DH, O8, O-FE produce sign changes too) | off-line zeros cause sign changes; a finite computation excludes nothing |
| Σ λχ(n)/n = π/2, Σ μχ/n = 4/π, M, L = o(x) | N, (b) | O-FE, Beurling (o(x) via convolution / PNT) | PNT in APs strength only |
| D_N(s) converges for Re s > θ | REFORMULATION ≡ zero-free Re s > θ (θ = 1/2 ≡ GRH) | — | Landau + Littlewood; already recorded |
| zeros of D_N / Turán no-zeros of L_N in σ > 1 | N (Hurwitz: no zeros ⟺ convergence region); Turán criterion vacuous (Montgomery) | all | D_N blows up (does not vanish) at zeros of L |
| NB–BD distance d_N → 0 | REFORMULATION ≡ GRH | — | Báez-Duarte / de Roton |
| Burnol unconditional lower bound liminf d_N² log N ≥ Σ_{on-line} 1/|ρ|²; off-line bound d_N² ≥ (2β−1)/|ρ|² | N | all (off-line zeros only increase d_N) | lower bounds cannot exclude zeros; only upper bounds could |
| computed upper bound d_N² ≤ η for one N | (d) finite window \|ρ\|² < (2β−1)/η | — | bounded region; weaker than existing GRH verification |
| mollifier / Levinson–Conrey | (c), closed | — | cite only |
| Halász, Matomäki–Radziwiłł, Tao log-Chowla for λχ, μχ | N, (b) or weaker | O-FE (via the p-adic convolution), Beurling | uses only multiplicativity and boundedness; no zero statement |

**Strand verdict: no (Z) candidate.** Every unconditional theorem in this family is a lower bound, a (b)-strength o(x) statement, a density (c), or a finite window (d). The statements with real zero content (positivity, convergence of D_N, d_N → 0) are reformulations of GRH or strictly stronger than GRH.
