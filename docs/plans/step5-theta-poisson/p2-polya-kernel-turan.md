# P2: the Pólya kernel Φ_χ and necessary conditions for real-rootedness

Strand P2 of the Step 5 theta / Poisson scout ([BRIEF](BRIEF.md)). Script: `p2_check.py` (7 checks, about 4 s, pytest-collectable). Logs: `/workspace/claude-loop/logs/theta-p2-*.log`. All numbers are uncertified mpmath floats (dps 30–60), except that the real-root counts of the integer images of the Jensen polynomials are done with Arb (`flint.fmpz_poly.complex_roots`). The coefficients themselves are not certified.

## 1. The kernel

**Theta and normalisation [PROVED-here].** θ(t) = Σ_{n≥1} n χ₋₄(n) e^{−πn²t/4} = Σ_{k≥0} (−1)^k (2k+1) e^{−π(2k+1)²t/4}. Integrating term by term:
∫_0^∞ θ(t) t^{(s+1)/2} dt/t = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s,χ₋₄) = Λ(s).
**There is no factor 1/2 here.** The brief's (1/2) comes from the ζ case, where the sum runs over all n ∈ ℤ. This was checked numerically: b₀ = Ξ(0) = Λ(1/2) = 0.98071361405771… to 60 digits. The inversion formula θ(1/t) = t^{3/2} θ(t) (root number +1) was also checked to 1e−60.

**Kernel [PROVED-here].** Put t = e^{2u} and Ξ(z) := Λ(1/2 + iz). Then
Ξ(z) = ∫_ℝ Φ(u) e^{izu} du,  with Φ(u) = 2 e^{3u/2} θ(e^{2u}).
The inversion formula with t = e^{2u} gives Φ(−u) = Φ(u). So Φ is even and Ξ is real and even on ℝ.

**Positivity [PROVED-here, exact].** By the Jacobi identity with q = e^{−2πt}:
θ(t) = η(it)³ = e^{−πt/4} ∏_{n≥1} (1 − e^{−2πtn})³ > 0.
So Φ(u) > 0 for every u, as a closed-form identity; no computation is needed (the η³ product was checked to 1e−60). Decay: Φ(u) ~ 2 e^{3u/2} exp(−(π/4) e^{2|u|}) as |u| → ∞, which is doubly exponential. For ζ, Pólya had to prove positivity of Φ_ζ separately (it follows from the heat-type structure of Σ(2π²n⁴e^{9u} − 3πn²e^{5u})e^{−πn²e^{4u}}). For χ₋₄ it is immediate.

**Moments.** b_m = ∫_ℝ u^{2m} Φ(u) du, so Ξ(z) = Σ (−1)^m b_m z^{2m}/(2m)!. Put F(x) := Ξ(√−x) = Σ γ_m x^m/m! with γ_m = b_m m!/(2m)!. Ξ has only real zeros exactly when F has only real (negative) zeros. For χ₋₄:
b₀..b₄ = 0.9807136141, 0.1530204018, 0.0606959787, 0.0355140695, 0.0263873181.
Cross-check: the moment series gives Ξ(2) = 0.712141167808…, the same as direct evaluation of Λ(1/2 + 2i) to 60 digits.

**Controls' kernels.**
- **O-FE** (p = 5, β₀ = 0.8, δ = β₀ − 1/2, ℓ = log p). With P(s) = (1 + p^{β₀−s})(1 + p^{1−β₀−s}) we have P(1−s) = p^{2s−1} P(s), so the completed function is Λ_G(s) = p^{s−1/2} P(s) Λ(s) [PROVED-here]. On the line this gives Ξ_G(z) = (2cos(zℓ) + 2cosh(δℓ)) Ξ(z), with off-line zeros at z = (2k+1)π/ℓ ± iδ. The first pair is at z ≈ 1.952 ± 0.3i, below the first zero 6.02 of L(s,χ₋₄). The kernel is
**Φ_G(u) = Φ(u − ℓ) + Φ(u + ℓ) + 2cosh(δℓ) Φ(u)**.
This is positive, even and doubly exponentially decaying, and it is a finite combination of dilates of θ (t ↦ p^{±2} t). Its moments are b^G_m = 2cosh(δℓ) b_m + 2 Σ_j C(2m,2j) ℓ^{2m−2j} b_j. These were checked against QΞ at z = 1.5, and Ξ_G vanishes at 1.952 + 0.3i (up to 1e−17, because the input 0.3 was a float).
- **DH** (mod 5, χ(2) = i, κ = (√(10−2√5) − 2)/(√5 − 1)). θ_DH(t) = Σ n a(n) e^{−πn²t/5}, with a(n) = 1, κ, −κ, −1, 0 for n ≡ 1, 2, 3, 4, 0 (mod 5). It satisfies θ_DH(1/t) = t^{3/2} θ_DH(t) (checked to 1e−60). Φ_DH = 2e^{3u/2} θ_DH(e^{2u}) is positive [PROVED-here, elementary]: for t ≥ 1 the n = 1 term dominates the rest of the series, and the inversion formula covers t ≤ 1. The grid check is in `p2_check.py`. The DH moment series reproduces Λ_DH(1/2) and Λ_DH(1/2 + 2i).

## 2. Known unconditional facts and their status for χ₋₄

1. **Positivity and evenness of Φ.** [CITED: Pólya 1926, for ζ (from memory)]. For χ₋₄ this is [PROVED-here] via η³. The same holds for O-FE and DH, so it is **(N)**.
2. **Turán inequality for the moments (Pólya's conjecture):** b_m² > ((2m−1)/(2m+1)) b_{m−1} b_{m+1} for m ≥ 1. This is the d = 2 Jensen condition γ_m² ≥ γ_{m−1} γ_{m+1}. [CITED: Csordas–Norfolk–Varga, Trans. AMS 296 (1986), unconditional for ζ; Matiyasevich 1982 for related cases (from memory)]. The Cauchy–Schwarz direction b_m² ≤ b_{m−1} b_{m+1} is trivial, so the content is an upper bound on log-convexity. CNV's proof rests on properties of Φ itself, roughly that log Φ(√t) is concave on t > 0 (from memory, flag). For χ₋₄ I know no published statement. Numerically, log Φ_χ(√t) is concave on the grid t ∈ (0, 6] (max second derivative −2.94), so the analogue is **probably provable by the same method** [CONJ]. Numerics: all Turán ratios b_m²/(c_m b_{m−1} b_{m+1}) are > 1 for m = 1..38 (min 1.0145; m = 1: 1.180).
   - **O-FE satisfies the Turán inequalities for every m = 1..38 despite its off-line zeros at height 1.95** (ratios 1.304, 1.377, 1.252, …, min 1.019).
   - O-FE does *not* satisfy the CNV-type sufficient condition: log Φ_G(√t) is not concave (max second derivative +8.99).
   - DH satisfies both the ratios (m = 1: 1.222, min 1.015) and the concavity condition (max −2.54).
   - The sweep over p ∈ {3, 5, 13}, β₀ ∈ {0.6, 0.8, 0.95} found no Turán failure either. The inequality fails (at m = 1 only) when the planted zero is very low: p = 29 with β₀ ≥ 0.95 (z ≈ 0.93 + 0.45i, ratio 0.895), and p ≥ 101 (z ≤ 0.68).
   - Class **(N)/(d)**: DH satisfies the condition and its proof mechanism. Failure of Turán at index m only detects off-line zeros in a bounded window near z = 0, so it is a finite-window statement.
3. **Higher-order Turán (d = 3):** 4(γ_k² − γ_{k−1}γ_{k+1})(γ_{k+1}² − γ_kγ_{k+2}) ≥ (γ_kγ_{k+1} − γ_{k−1}γ_{k+2})². [CITED: Dimitrov–Lucas, Proc. AMS 2011, unconditional for ζ (from memory)]. For χ₋₄ this is not known to me and is plausibly provable by the same method. Numerics: it holds for k = 1..37 for χ₋₄, DH and O-FE(5, 0.8). It fails for O-FE(13, 0.95), whose zeros sit at z ≈ 1.225 + 0.45i. Class **(N)/(d)**.
4. **Jensen polynomials** J^{d,n}(X) = Σ_j C(d,j) γ_{n+j} X^j. [CITED: Griffin–Ono–Rolen–Zagier, PNAS 116 (2019): for ζ, for each fixed d, J^{d,n} is hyperbolic for all sufficiently large n; all n for d ≤ 8; Chasse earlier for d ≤ 2·10^17 at n = 0 (from memory)]. Their theorem needs only the asymptotics of γ(n) as n → ∞, and those depend only on the large-u behaviour of Φ (Hermite limit). For χ₋₄ it is **provable by the same method** [CONJ: not checked]. The large-u shape 2e^{3u/2}exp(−(π/q)e^{2u}) is the same for DH, and the same up to a shift by ℓ for O-FE, so GORZ's fixed-d statement also holds for those controls. Numerics (Arb root count, n ≤ 11):
   - χ₋₄ and DH: J^{d,n} hyperbolic for every d ≤ 39 with n + d ≤ 39.
   - O-FE(5, 0.8): the first failure is **d = 12, n = 0 only**. J^{12,n} is hyperbolic for n = 1..11, and the failures stay at n = 0 up to d = 16. So large n cures the failure, exactly as GORZ predicts for a function with off-line zeros.
   - Fixed-d, large-n is **(N)**. "All d, all n" (equivalently J^{d,0} for all d) is equivalent to Ξ ∈ LP, which is equivalent to GRH for χ₋₄ (Pólya–Jensen; Ξ has genus ≤ 1 and is real and even) → **[REFORMULATION ≡ GRH]**. Finitely many (d, n) form a finite window **(d)**: they see the O-FE zero at height 1.95 only at d = 12, and would need d far larger for DH's first off-line zero (height ≈ 85, from memory).
5. **Laguerre inequalities** Ξ′(z)² − Ξ(z)Ξ″(z) ≥ 0 on ℝ, plus the Csordas–Varga / Patrick generalised family. [CITED: necessary for LP; the whole family is equivalent to LP (from memory)]. For ζ the first inequality on all of ℝ is [COND RH] and not known unconditionally, to my knowledge. It fails for O-FE near Re z = 1.952 (value −0.639), so it is a local detector of off-line zeros. It gives no unconditional constraint, only finite-window checks. Class **(d)**, with the full family a **[REFORMULATION ≡ GRH]**.
6. **Pólya's approximants and universal factors.**
   - [CITED: Pólya 1926/27 (from memory)]. Pólya showed that the truncated kernel Φ*(u) (main term e^{±9u/2}exp(−2π cosh 2u) for ζ) has a transform with only real zeros, via K_{iz}(a) having only real zeros in z. The χ₋₄ analogue 2(e^{3u/2} + e^{−3u/2})·exp(−(π/2) cosh 2u)-type kernels should behave the same way (provable by the same method [CONJ: not checked]). It concerns an approximant, not Ξ_χ: **(N)**.
   - Universal factors. Multiplying Φ by cosh(λu), or by e^{λu²} with λ ≥ 0 (de Bruijn), preserves real-rootedness *if it holds*. These are conditional transfer statements: **(N)** (they are the Λ_dBN mechanism, strand P-dBN).
7. **Laguerre–Pólya membership of Ξ_χ** ≡ GRH for χ₋₄ → **[REFORMULATION ≡ GRH]**.

## 3. Bearing on (Z) and (LC)

Every unconditional statement above is either a property of Φ alone (positivity, evenness, decay, a concavity-type shape) or an asymptotic-in-n statement. These are shared by DH. DH has the same Φ-shape and even satisfies the stronger CNV-type concavity. So none fails for all controls. O-FE shows the gap concretely: an explicit positive, even, theta-built kernel with exact FE and Euler product satisfies all Turán and higher-Turán inequalities up to m ≈ 38 while having off-line zeros below the first true zero. The only things that do detect off-line zeros are finite (d, n) or Laguerre checks at a point, which are finite windows, or the full families, which are equivalent to GRH. Nothing here gives a signed source of positivity for (LC): Φ > 0 is a positivity of the *kernel of Ξ*, not of 1/L′, and O-FE inherits it.

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Φ_χ > 0, even (η³ product) | N | O-FE, DH, O8c (any FE-symmetric positive combination) | kernel property; O-FE kernel Φ(u∓ℓ) + 2cosh(δℓ)Φ(u) > 0 |
| log Φ(√t) concave (CNV-type hypothesis) | N | DH (numerically); fails for O-FE but O-FE still satisfies Turán | sufficient-only condition; DH passes, so it does not separate |
| Turán b_m² ≥ (2m−1)/(2m+1) b_{m−1}b_{m+1}, all m (CNV 1986 for ζ; χ₋₄ likely same method) | N / (d) | DH; O-FE p = 3, 5, 13 (all β₀ tested), m ≤ 38 | fails only for very low planted zeros (p ≥ 29); finite window near z = 0 |
| Higher-order Turán (Dimitrov–Lucas for ζ) | N / (d) | DH, O-FE(5, 0.8) | fails for O-FE(13, 0.95) only: low zero, finite window |
| GORZ: J^{d,n} hyperbolic for fixed d, n ≫ 1 | N | O-FE (numerically n ≥ 1 at d = 12..16), DH | depends only on large-u asymptotics of Φ |
| J^{d,n} hyperbolic for finitely many (d, n) | (d) finite window | DH for d ≤ 39; O-FE(5, 0.8) for d ≤ 11 | sees only zeros of bounded height |
| J^{d,n} hyperbolic for all d, n | REFORMULATION ≡ GRH | — | equivalent to Ξ ∈ LP |
| Laguerre inequality Ξ′² − ΞΞ″ ≥ 0 on ℝ | (d) / [COND GRH] | DH at low height | fails locally near O-FE zero (−0.639 at 1.952); not unconditional |
| Full Laguerre / Csordas–Varga family | REFORMULATION ≡ GRH | — | equivalent to LP |
| Pólya approximant kernels, universal factors | N | all | concern approximants or conditional transfer |
| Ξ_χ ∈ Laguerre–Pólya | REFORMULATION ≡ GRH | — | definition-level equivalence |

**Strand verdict: negative.** No candidate is in class Z or LC.
