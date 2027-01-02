# S1: Speiser's theorem and the Levinson–Montgomery count for L(s, χ₋₄)

Strand S1 of the Step 5 Speiser-type scout ([BRIEF](BRIEF.md)). Script: `s1_check.py`, log
`/workspace/claude-loop/logs/speiser-s1-<stamp>.log`. Every number below is an **uncertified float** (mpmath, dps 15;
zero counts come from argument-principle windings whose boundary samples are adaptively refined, with arg increments under 0.4 rad).
This is research evidence only. It is not progress on `PickHypF` or on GRH.

**Verdict.** Outcome class **[REFORMULATION ≡ GRH]** for Speiser. The Levinson–Montgomery (LM) count is an identity between two unknown counts, accurate to O(log T).
Every unconditional bound on the zeros of L′ in σ < 1/2 is inherited from zero density or positive-proportion results for L (class (c)).
The only Euler-product content, in the left half-plane σ ≤ 0, is class (a).
**No candidate survives.** The strip mechanism uses only the FE, Stirling, the Dirichlet-series normalisation and finite order. So it holds verbatim for DH, O-FE and O8c, and it is confirmed numerically on all three.

## 1. Statements

Notation: ρ = β + iγ are the zeros of F and ρ′ = β′ + iγ′ the zeros of F′. All counts are over 0 < γ ≤ T.
- N⁻(T): zeros of F with β < 1/2.
- N₁⁻(T): non-real zeros of F′ with β′ < 1/2 (restricted to 0 < β′ < 1/2 where stated).

**S1.1 Speiser 1934.** [CITED: A. Speiser, Math. Ann. 110 (1934), from memory]
RH ⇔ ζ′(s) ≠ 0 in 0 < σ < 1/2. The original proof is geometric, via the Riemann surface / the preimage of ℝ under ζ.

**S1.2 Levinson–Montgomery 1974.** [CITED: N. Levinson, H. L. Montgomery, "Zeros of the derivatives of the Riemann zeta-function", Acta Math. 133 (1974) 49–65, from memory]
- (i) An analytic proof of Speiser's theorem.
- (ii) Unconditionally, N₁⁻(T) = N⁻(T) + O(log T).
- (iii) ζ′ has no non-real zeros in σ ≤ 0. On the negative real axis it has exactly one real zero between consecutive trivial zeros (from memory; also attributed to Spira).
- (iv) Σ_{γ′≤T}(β′ − 1/2) ~ (T/2π) log log T. The leading asymptotic is unconditional, since the zero term 2πΣ_{β>1/2}(β − 1/2) ≪ T (Selberg) is of lower order; only the exact lower-order terms need RH (from memory).

**S1.3 Berndt 1970.** [CITED: B. C. Berndt, J. London Math. Soc. (2) 2 (1970), from memory]
N₁(T) = (T/2π) log(T/4π) − T/2π + O(log T).
- Equivalently N₁ = N − (T/2π) log 2 + O(log T).
- The log 2 is log m, where m = 2 is the first n ≥ 2 with a(n) ≠ 0 in ζ′.

**S1.4 Dirichlet L.** [CITED: C. Y. Yıldırım, "Zeros of derivatives of Dirichlet L-functions", Turkish J. Math. 20 (1996), from memory]
- Analogues of S1.2 (ii)/(iii) and S1.3 for primitive χ mod q.
- In the count, log 2 is replaced by log m_χ (m_χ = least n ≥ 2 with χ(n) ≠ 0).
- For χ₋₄, χ(2) = 0, so m = 3 and L′(s) = 3^{−s} log 3 · (1 + o(1)) as σ → ∞.
- Left half-plane caveat (from memory): for complex χ, L is not real on ℝ, so the zeros of L′ near the trivial zeros need not be real. The clean "one real zero between trivial zeros, nothing else in σ ≤ 0" form needs either a real character or |t| ≥ t₀(q).
- χ₋₄ is real and odd, with trivial zeros −1, −3, −5, …. Numerically L′ has the real zeros −2.226137 and −4.400229 in (−5, 5), one between each consecutive pair of trivial zeros, and none in (−1, 5). So L is increasing on (−1, ∞).

**S1.5 Garunkštis–Šimėnas; Garunkštis–Tamošiūnas.** [CITED, from memory; exact statements and attribution uncertain]
- Garunkštis–Šimėnas (Eur. J. Math. ~2015, "On the Speiser equivalent for the Riemann hypothesis") extend the Speiser equivalence to classes of L-functions with a Riemann-type FE (Selberg class / Dirichlet L) and discuss its failure at low height, where Re Δ′/Δ > 0 on the line.
- A paper with Tamošiūnas treats the Lerch / Hurwitz-type analogue, with zeros of the derivative tracking reflected zeros.
- I do not rely on any specific theorem from either paper. §2 is self-contained.

## 2. The mechanism: which input is used [PROVED-here, sketch; standard LM argument]

Let F be entire of finite order and satisfy:
- **(H1) FE.** Λ_F(s) = γ(s)F(s) = \overline{Λ_F(1 − s̄)}, with a degree-1 gamma factor γ(s) = (q/π)^{(s+a)/2}Γ((s+a)/2). So F(s) = Δ(s)\overline{F(1−s̄)} with |Δ(1/2+it)| = 1.
- **(H2) Dirichlet normalisation.** F(s) = 1 + o(1) and F′(s) = −a(m) log m · m^{−s}(1 + o(1)) as σ → +∞.
- **(H3) Growth.** Polynomial growth in vertical strips, which gives Jensen bounds of O(log T) for the arg change along horizontal segments.

Set G = F′/F. Differentiating the FE gives G(s) = Δ′/Δ(s) − \overline{G(1−s̄)}. On σ = 1/2 the two points coincide, so:
- Re G(1/2+it) = ½ Re Δ′/Δ(1/2+it) = −½ log(q/π) − ½ Re ψ((1+2a)/4 + it/2) = −½ log(q|t|/2π) + O(1/t).
- At an on-line zero of F, G has a simple pole with purely imaginary boundary values. This does not change the sign of Re G.

Numerically, Re G < 0 on the line exactly for t > t\*:
- t\* = 1.5639 for q = 4;
- t\* = 1.2116 for q = 5 (DH);
- t\* = 0 for q = 36 (O-FE).

Take the rectangle R = [−A, 1/2] × [t₀, T] with t₀ > t\*.
- **Right edge (σ = 1/2).** Re G < 0, so arg G varies by less than π.
- **Left edge (σ = −A).** G = Δ′/Δ − \overline{G(1−s̄)}. The first term has real part ≈ −log(t) and the second is O(1) for A large by (H2), so the arg change is O(1).
- **Horizontal edges.** O(log T) by (H3).

Hence N_{F′}(R) − N_F(R) = O(log T): **the LM identity in the left half-plane.** Running the same argument on [1/2, σ₁] × [t₀, T] with (H2) at σ₁ gives N_{F′}(σ > 1/2) = N_F(σ ≥ 1/2) − (T/2π) log m + O(log T), which is Berndt's count.

**Inputs actually used:** (H1) + Stirling, (H2) and (H3). **The Euler product is never used.**

The Euler product enters only in the *refinement* S1.2 (iii) / S1.4, which splits σ < 1/2 into 0 < σ < 1/2 and σ ≤ 0.
- For σ ≤ 0 one needs |G(1−s̄)| = o(log t) on Re(1−s) ≥ 1.
- That follows from the absence of zeros of L in σ ≥ 1 together with the standard L′/L ≪ log t there, which is class (a).
- DH has zeros in σ > 1 [CITED: Davenport–Heilbronn 1936, from memory], so its reflected zeros lie in σ < 0. There F′ may vanish, and the count for DH must be taken over all of σ < 1/2.

## 3. Key question: identity or constraint?

**Claim.** [PROVED-here, from §2] The unconditional content of Speiser/LM is exactly the relation N₁⁻(T) = N⁻(T) + O(log T), where:
- N⁻ counts *all* zeros of F with β < 1/2;
- for χ₋₄, N₁⁻ counts the zeros of L′ with 0 < β′ < 1/2, using the class-(a) input of §2.

Both sides are unknown. A bound on either side is therefore equivalent, up to O(log T), to the same bound on the other. This is a **reformulation**, not a constraint.
- Speiser itself, "N₁⁻ ≡ 0 ⇔ N⁻ ≡ 0", is [REFORMULATION ≡ GRH].
- The O(log T) error makes the identity blind to any O(log T) set of off-line zeros. In particular, the O8c planted pair satisfies every LM-type statement trivially.

**Candidates for an unconditional bound on #{L′ = 0, σ < 1/2} that does not come from zero density of L:**

| # | candidate | source | content for L | DH | O-FE | O8/O8c | class |
|---|---|---|---|---|---|---|---|
| C1 | Speiser: L′ ≠ 0 in 0<σ<1/2 | Speiser 1934, LM 1974 | ⇔ GRH | fails (1 zero, §4) | fails (10 zeros) | fails (1 zero) | REFORMULATION ≡ GRH |
| C2 | LM identity N₁⁻ = N⁻ + O(log T) | LM 1974 | identity | holds (same proof) | holds | holds | reformulation, no content |
| C3 | trivial N₁⁻ ≤ N₁ ≪ T log T (Berndt) | Berndt 1970, Yıldırım 1996 | none | holds | holds | holds | no content |
| C4 | N₁⁻ = o(T log T), and "almost all ρ′ within φ(T)/log T of the line" | Ki–Lee (from memory), via LM + Selberg density | = Selberg density for L | holds / open; does not separate (DH has ≫ T, ≪ T log log T off-line zeros, o(T log T)) | holds / open; does not separate (≍ T off-line zeros) | holds (finite) | (c) |
| C5 | N₁⁻ ≤ (1−κ)N₁ with κ the proportion of L's zeros on the line | LM + Levinson–Conrey | positive proportion | holds / open; does not separate | holds / open; does not separate | holds | (c), rejected |
| C6 | no non-real L′ zeros in σ ≤ 0 | LM (iii), Yıldırım, Spira | ⇐ no L zeros in σ ≥ 1 region | can fail (DH zeros in σ>1) | holds (numerics: 0 in σ<0) | holds | (a) |
| C7 | distribution of β′ − 1/2 (Conrey–Ghosh, Soundararajan, Y. Zhang, Garaev–Yıldırım, Ki–Lee small-gap links) | from memory | conditional on RH, or about σ > 1/2 | — | — | — | [COND RH] |
| C8 | Re Λ′/Λ > 0 on σ > 1/2 (Lagarias 1999); horizontal monotonicity of \|Λ\| (Sondow–Dumitrescu 2010; Matiyasevich–Saidak–Zvengrowski 2014) | from memory | ⇔ GRH; the unconditional parts hold only in zero-free regions | fails | fails | fails (near ρ₀) | REFORMULATION ≡ GRH / (a) |
| C9 | S(T), S₁(T) = O(log T) via the argument principle | Littlewood, Backlund (FE + Jensen) | counts all zeros irrespective of β | holds (same proof) | holds | holds | no content |
| C10 | ξ^{(k)}: proportion of zeros on the line → 1 (Conrey 1983) | from memory | Levinson-type | — | — | — | (c) |
| C11 | Speiser at low height (t < t\*, where Re Δ′/Δ > 0 on the line) | §2 | finite window | — | — | — | (d) |

Notes on the table.
- **C4/C5.** The only way to beat the trivial bound on N₁⁻ is through N⁻, that is, zero density or positive proportion of L. This is the brief's rejected class (c).
- **C6.** This is the one place where DH and χ₋₄ can differ and the Euler product is used. Its content, however, is the zero-free half-plane σ ≥ 1 transported by the FE: class (a).
- **C8/C9.** These reduce to the Hadamard sum Σ_ρ Re 1/(s−ρ), where off-line zeros enter with a sign. They are equivalent to GRH, or carry no content.

## 4. Numerics (s1_check.py and s1_check_part4.py; uncertified floats)

Run on 2027-01-02: `s1_check.py` took 4100 s of wall time (log `/workspace/claude-loop/logs/speiser-s1-20270102-0115.log`). `s1_check_part4.py` reruns only section [4] (O-FE, O8c) in 678 s (`speiser-s1-part4-20270102.log`). `s1_check_part4.py --root-only` gives the O8c F′ zero by findroot (`speiser-s1-o8c-root-20270102.log`), because the grid search `locate` misses it. Both runs exited 0.

**FE checks, relative error |Λ(s) − Λ(1−s)|/|Λ(s)|.**
- χ₋₄ and DH: ≤ 2.2·10⁻¹⁵ at s = 0.3+7.1i and 0.9+23.4i (at 0.9+23.4i: 1.5·10⁻¹⁵ for χ₋₄, 2.2·10⁻¹⁵ for DH); 5·10⁻¹⁵ (χ₋₄) and 8·10⁻¹⁵ (DH) at s = −0.4+85i.
- O-FE (q = 36) and O8c: ≤ 2·10⁻¹⁵.
- DH definition: f = ((1−iκ)/2)L(s,χ) + ((1+iκ)/2)L(s,χ̄), with χ mod 5, χ(2) = i and κ = tan θ = 0.284079043840. This is the same as sec θ/2·[e^{−iθ}L(s,χ) + e^{iθ}L(s,χ̄)].

**L(s, χ₋₄), 1 ≤ t ≤ 60.**
- N_L = 25 (winding over [−0.5, 1.5]). There are 0 zeros of L in 0 < σ < 0.49.
- Zeros of L′:
  - 1/2 < σ < 5: **15** (Berndt-type prediction N_L − (T/2π) log 3 = 14.51);
  - 0 < σ < 1/2: **0**;
  - −5 < σ < 0: **0**;
  - low box [−5, 5] × [0.01, 1]: 0.
- The first L′ zero is 1.278926 + 17.360199i.
- The low density of L′ zeros at small height is the log 3 deficit: 3 = m_χ.
- **So the Speiser property holds for χ₋₄ to height 60.** This is consistent with GRH having been verified far beyond that height.

**DH, 1 ≤ t ≤ 90.**
- Off-line zero ρ = 0.808517 + 85.699348i, reflected zero 1 − ρ̄ = 0.191483 + 85.699348i.
- Windings for f: 1 zero in 0 < σ < 0.49 and 1 in 0.51 < σ < 1.
- Windings for f′: **1 zero in 0 < σ < 1/2**, located at **0.405372 + 85.705136i**. It is at distance 0.214 from the reflected zero and lies between it and the line. f′ has 0 zeros in −5 < σ < 0 up to t = 90. The neighbouring f′ zero on the right is 1.241692 + 87.428004i.
- Below t = 85 there are no f′ zeros in the strip. So **Speiser is violated by DH exactly when DH's first off-line pair appears**: the LM identity holds locally, with 1 = 1.

**O-FE, p = 3, β₀ = 0.75, 1 ≤ t ≤ 60.**
- There are 10 planted zeros on σ = 0.25.
- Windings: G has 10 zeros in 0 < σ < 0.49, G′ has **10** in 0 < σ < 1/2, and G′ has 0 in σ < 0.
- The identity holds one-for-one.

**O8c, ρ₀ = 0.75 + 30i, with its images 1−ρ̄₀, ρ̄₀, 1−ρ₀.**
- The true zeros at t = 6.0209 and 10.2438 are removed, so Q is of degree 0 and the FE stays exact.
- F′ has **1** zero in 0 < σ < 0.45 up to t = 60, at **0.392755 + 29.925964i** (uncertified; findroot on F′, |F′| ≈ 2·10⁻²⁴ at dps 20, `s1_check_part4.py --root-only`). It is at distance 0.161 from the reflected zero 0.25+30i and lies between it and the critical line, as for DH and as in S4.

**Reading.** In every FE-control, each left off-line zero of F comes with a left zero of F′. This is exactly what §2 predicts from (H1)–(H3) alone. For χ₋₄ both counts are 0. Nothing in the mechanism can tell "0 because of the Euler product" from "0 by accident".

## 5. Conclusion

- Speiser's theorem and the LM count for L(s, χ₋₄) use the FE, Stirling, the Dirichlet-series leading term and finite order. They do not use the Euler product.
- They hold verbatim for DH, O-FE and O8c, with the control's off-line zeros matched by zeros of F′ left of the line.
- Their unconditional content is the identity N₁⁻ = N⁻ + O(log T), which is a reformulation. Speiser is [REFORMULATION ≡ GRH].
- Every unconditional improvement on N₁⁻ goes through N⁻ and is class (c) (Selberg / Ki–Lee / Levinson–Conrey).
- The left half-plane statement (C6) is the only Euler-product input, and it is class (a).
- **No candidate survives.** O7, O8, O8′ and O8″ without an FE are outside the hypotheses. Speiser/LM say nothing about them, so any criterion built on Speiser/LM that rejected them could only be doing so through the FE, not through zeros.
