# S3: Zeros of L′, L^{(k)}, Ξ′, Λ^{(k)} and what they say about the zeros of L

Strand S3 of the Step 5 Speiser scout. Brief: `BRIEF.md`. No subagents and no Lean. The only numerics is a trivial
sanity check (§0).

**Honesty.** This is research evidence only. It is not progress on `PickHypF`, `ZeroFreeRe` or GRH. Almost every
citation is **from memory**. Exact constants, exponents and summation ranges are flagged where I am unsure. Numbers are
uncertified floats.

**Verdict line: NEGATIVE.** Every known unconditional result on the zeros of derivatives falls into one of four groups:
- a count or mean statistic, which is blind to finitely many zeros: (c) or weaker;
- a transfer in which the zeros of L′ left of the line mirror the off-line zeros of L: [REFORMULATION ≡ GRH];
- a result about the zeros of high derivatives that holds for every real entire function of order 1 whose zeros lie in a
  strip, so it is blind to DH, O8c and O-FE;
- a link with Landau–Siegel zeros, which concerns real zeros with 1 − β ≪ 1/log q, in a family of characters: (b). For
  the fixed χ₋₄ it is empty.

No result constrains complex zeros β + iγ of L(s,χ₋₄) with β ∈ (1/2, 1 − δ] more strongly than zero density.

---

## 0. Common mechanism and the sanity check

**Lemma S3.0 [PROVED-here, elementary].** Let F be meromorphic with an exact FE Λ_F(s) = γ_F(s)F(s) = ε·conj(Λ_F(1 − s̄)),
where |ε| = 1 and γ_F is a Γ-factor times q^{s/2}. Then on σ = 1/2, away from the zeros of F:
- Re Λ_F′/Λ_F = 0;
- hence Re F′/F(1/2+it) = −Re γ_F′/γ_F(1/2+it) = −½ log(q|t|/2π) + O(1/|t|), which is < 0 for |t| ≥ t₀.

In particular, for |t| ≥ t₀ (where Re γ_F′/γ_F(1/2+it) > 0), F′(1/2+it) ≠ 0 unless F(1/2+it) = 0. This is the whole engine behind Speiser and Levinson–Montgomery.

The lemma uses **only the FE**. It therefore holds verbatim for:
- DH;
- O-FE, whose conductor 4p² enters through γ_G = p^{s}γ;
- O8c, the FE-symmetric planted pair.

Sanity check (`s3_sanity_check.py` in this folder, copied from `/workspace/claude-loop/logs/speiser-s3-sanity.py`; log at `/workspace/claude-loop/logs/speiser-s3-sanity.log`; mpmath, 30 digits, uncertified):
- Re L′/L(1/2+it, χ₋₄) = −Re γ′/γ agrees to all printed digits at t = 10, 25.3, 57.1.
- For O-FE (p = 3, β₀ = 0.7), Re G′/G = −Re γ′/γ − log 3 agrees to all printed digits at the same heights.
- L(1/2, χ₋₄) = 0.66769…

**Lemma S3.1 (finite-modification blindness) [PROVED-here, sketch].** Let F = L·R, where R is rational, R → 1 and
R′/R = O(1/|t|). This covers O8, O8′, O8″ and O8c.
- Littlewood's lemma and argument-principle proofs of statements about F′ carry over with an extra O(log T), or even
  O(1), error, because F′ = R(L′ + L·R′/R).
- So a theorem about the zeros of L′ that is an asymptotic with error ≥ O(log T), or an "almost all" statement, is
  identical for L and for the O8-family.
- Such a theorem can only see a single planted zero if it is a **pointwise** statement about the zeros of L′, such as
  Speiser's. Those are reformulations (§2).

---

## 1. Counting and locating zeros of ζ′ and L′ (unconditional)

**1a. Berndt 1970** [CITED: Berndt 1970, from memory]. Let N₁(T) be the number of zeros of ζ′ with 0 < γ′ ≤ T. Then
N₁(T) = (T/2π) log(T/4π) − T/2π + O(log T), unconditionally.
- The analogue for L′(s,χ) is attributed to Yıldırım 1996 and to Garunkštis–Šimėnas (from memory). Its main term is
  (T/2π) log(qT/2π·…) plus a correction from the leading Dirichlet coefficient: for χ₋₄ the leading term of −L′ is
  log 3·3^{−s}.
- Proof ingredients: argument principle, the FE via Lemma S3.0, and the dominance of the first nonzero Dirichlet term
  for σ large. No Euler product is used.
- This is a **count**, so it is blind (S3.1). It holds for DH with its own constants.
- Outcome: no zero content.

**1b. Spira, Levinson–Montgomery: location** [CITED: Spira 1965; Levinson–Montgomery 1974, from memory].
- ζ′(s) ≠ 0 for σ ≥ σ₁, with σ₁ ≈ 3 (the exact constant is from memory).
- In σ ≤ 0, ζ′ has exactly one real zero in each interval (−2n−2, −2n), n ≥ 1, and no non-real zeros (Levinson–Montgomery).
- The Yıldırım analogue for L′(s,χ) allows finitely many exceptional non-real zeros near the real axis, |t| small.
- Proof: Stirling plus the FE. These are regions in which L **itself** has only trivial zeros.
- Outcome: no content about the zeros in the strip. Blind: DH′ has the same left-half-plane behaviour for |t| large.

**1c. Levinson–Montgomery mean** [CITED: Levinson–Montgomery 1974, from memory, unconditional].
- Statement: 2π Σ_{0<γ′≤T} (β′ − ½) = T log log(T/2π) + T(½ log 2 − log log 2) + O(log T).
  I am not sure of the exact lower-order terms, nor whether the sum runs over all β′ or only over β′ > ½.
- So the average of β′ − ½ is ~ log log γ′ / log γ′.
- The proof applies Littlewood's lemma to 2^s ζ′(s)/(−log 2) on [½, b] × [0, T]. The zeros of ζ can enter only
  through ∫₀^T log|ζ(½+it)| dt = 2π Σ_{β>½, 0<γ≤T} (β − ½) + O(log T).
- That sum is the Littlewood–Selberg statistic, ≪ T unconditionally (Selberg). It is a density-type quantity, class (c),
  and blind to finitely many zeros (S3.1).
- For DH the same proof runs with DH's data, and DH's Σ(β − ½)⁺ ≫ T (upper bound ≪ T log log T). This is a
  possible non-blindness at **order T**, but it is a density statement, (c), and it cannot see one zero.
- Outcome: (c) at best.

**1d. Ki–Lee** [CITED: Ki–Lee ≈ 2012, "Zeros of the derivatives of the Riemann zeta function", from memory,
unconditional]. Almost all zeros of ζ^{(k)} with 0 < γ ≤ T lie in |σ − ½| < (log log T)²/log T. The exponent and the
left-side shape are from memory and may be Φ(T)/log T on the left.
- The left side comes from the Levinson–Montgomery transfer (§2) together with Selberg's zero density for ζ, so it
  *inherits* from (c).
- The right side comes from Littlewood's lemma and mean values of log|ζ^{(k)}|.
- This is an "almost all" statement, so it is blind to O8 and O8c (S3.1). It gives nothing about individual zeros of ζ.
- For Dirichlet L the analogue would use Selberg-type density for L(s,χ): again (c).

**1e. Conrey 1983, Conrey–Ghosh** [CITED: Conrey 1983 JNT, from memory]. By Levinson's method, a positive proportion
of the zeros of Ξ^{(k)} lie on the line, and the proportion tends to 1 as k → ∞ (like 1 − O(k^{−2})).
- This is Levinson–Conrey (c), an explicitly rejected outcome.
- Conrey–Ghosh (≈1989, from memory): under RH, liminf (β′ − ½) log γ′ ≤ c for an explicit c < ∞. [COND RH].

---

## 2. Speiser and the Levinson–Montgomery transfer: [REFORMULATION ≡ RH/GRH]

**Speiser 1934** [CITED]. RH ⇔ ζ′(s) ≠ 0 for 0 < σ < ½.

**Levinson–Montgomery 1974** [CITED, unconditional, from memory]. Let N⁻(T) and N₁⁻(T) count the zeros of ζ and of ζ′
in 0 < σ < ½, 0 < t ≤ T. Then N₁⁻(T) = N⁻(T) + O(log T), along suitable T. So ζ and ζ′ have, up to O(log T), the same
number of zeros left of the line.

For Dirichlet L: Yıldırım 1996 and Garunkštis–Šimėnas (≈2015, "On the Speiser equivalent for the Riemann
hypothesis", from memory) give GRH for L(s,χ) ⇔ L′(s,χ) ≠ 0 in 0 < σ < ½, |t| ≥ t₀(χ). I recall, but have not
verified, that Garunkštis–Šimėnas prove Speiser-type equivalences for classes of functions **without an Euler
product**. That would be consistent with Lemma S3.0 showing the mechanism is FE-only.

**Analysis.**
- The mechanism is the argument principle applied to F′/F on the boundary of {0 < σ < ½} together with Lemma S3.0
  (Re F′/F < 0 on the line). It uses only the FE.
- So for DH, O8c and O-FE, F′ has zeros left of ½ exactly matching (up to O(log T)) their off-line zeros.
- The map "zeros of L′ left of ½ ↔ zeros of L left of ½" is a **transfer**. Any unconditional bound on N₁⁻ would be a
  bound of the same strength on N⁻. The known bounds on N₁⁻ are *derived* from zero density for L, not the other way.
- Outcome: [REFORMULATION ≡ GRH] for the pointwise version (Speiser) and (c) for the counting version. Closed.

---

## 3. Small values of β′ − ½ and gaps between zeros: [COND RH] or [CONJ]

- **Soundararajan 1998** [CITED, Duke, from memory]:
  - Under RH, liminf (β′ − ½) log γ′ ≤ c₀, with c₀ ≈ 1.2 or so (from memory).
  - Conjecture [CONJ]: liminf (β′ − ½) log γ′ = 0 ⇔ liminf (γ⁺ − γ) log γ/2π = 0, where γ⁺ is the next ordinate. Also
    conjectured: the set of values (β′ − ½) log γ′ is dense.
- **Y. Zhang 2001** [CITED, Duke, "On the zeros of ζ′(s) near the critical line", from memory]. Assume RH. If γ⁺ − γ
  < α·2π/log γ with α small, then there is ρ′ with |ρ′ − ρ| ≪ α/log γ and β′ − ½ ≪ α²/log γ. So small gaps imply ζ′
  zeros very near the line. Zhang also has a quantitative version under an assumption that Siegel zeros exist. [COND RH].
- **Ki 2006–08** (from memory; I believe it is IMRN): a proof of Soundararajan's equivalence under RH. [COND RH].
- **Garaev–Yıldırım, Radziwiłł** (from memory): refinements of the gaps ↔ ζ′ link. [COND RH].

All of these assume RH for ζ, or GRH for L. In the formulation "β′ − ½ small ⇔ small gaps" they *presuppose* that the
zeros of L lie on the line. They are inadmissible here: the brief requires that no step assume GRH. Their content is about
vertical spacing, not about the horizontal position of the zeros of L. Outcome: conditional, rejected.

---

## 4. The link with Landau–Siegel zeros: what it does and does not give

The chain, from memory, with every step flagged:

1. **Conrey–Iwaniec 2002** [CITED, Acta Arith. 103 (2002), from memory, "Spacing of zeros of Hecke L-functions and the class number problem"]. Suppose
   there is a real primitive χ_D with L(1, χ_D) ≤ (log D)^{−A}, i.e. an exceptional zero β_D with 1 − β_D tiny.
   - Then in a window of heights D^{c} ≤ T ≤ D^{C}, the zeros of ζ(s)L(s,χ_D) (and of ζ alone, under RH for ζ in the
     original) are spaced nearly at half-integer multiples of the mean spacing. This is the "Alternative Hypothesis" shape.
   - Contrapositive: enough small gaps (< ½ of the mean spacing) among the zeros of ζ in those windows exclude
     exceptional zeros.
2. **Zhang 2001 and Farmer–Ki 2012** [CITED: Farmer–Ki, Adv. Math. ≈2012, "Landau–Siegel zeros and zeros of the
   derivative of the Riemann zeta function", from memory]. If ζ′ has sufficiently many zeros with (β′ − ½) log γ′ small,
   then ζ has many small gaps. By step 1 this excludes Landau–Siegel zeros. I am unsure whether RH for ζ is assumed; I
   believe some version of it is needed in the gap ↔ ζ′ step.

**What this constrains.**
- (i) It concerns **real** zeros β_D of L(s, χ_D) with 1 − β_D ≪ 1/log D, **uniformly over a family** of real
  characters as D → ∞. That is region (b) in its sharpest form: the exceptional zero sits at distance ≍ 1/log q from 1.
- (ii) For the single fixed χ₋₄ the Siegel-zero question is empty. L(σ, χ₋₄) = 1 − 3^{−σ} + 5^{−σ} − … > 0 for σ > 0,
  because it is an alternating series with decreasing terms [PROVED-here, elementary; sanity value L(½) = 0.6677…]. So
  L(s,χ₋₄) has no real zero in (0,1), and no family-uniform statement is needed.
- (iii) It says **nothing about complex off-line zeros** β + iγ with β ∈ (½, 1 − δ]. The Conrey–Iwaniec mechanism feeds
  on the Dirichlet-series identity ζ·L(·,χ_D) ≈ Σ (1∗χ_D)(n) n^{−s} with 1∗χ_D sparse. That is a property of *one real
  exceptional zero near 1*, and its effect on the zeros on the line holds only in a D-dependent finite window of heights,
  (d) relative to D.
  - There is no known analogue in which a complex zero at β₀ < 1 − δ forces a rigid spacing pattern. One off-line zero
    changes Σ n^{−s}-type sums only by x^{β₀} in size and does not make the coefficients sparse.
  - A planted off-line pair (O8c) leaves the spacing statistics of ζ′ and L′ unchanged up to O(1) zeros (S3.1).
  - DH has ≍ T off-line zeros in each fixed strip ½ < σ₁ < β < σ₂ (from memory) and no Siegel-type zero. The link is silent there too.
- (iv) Even in the ζ setting the input ("many ζ′ zeros near the line") is **unproved unconditionally**. The proven
  unconditional information on β′ − ½ is only the mean (1c) and "almost all" (1d). Neither gives the required proportion
  of zeros with (β′ − ½) log γ′ < ν for small ν.

Outcome: (b), and for a family only. For χ₋₄: no content.

---

## 5. Entire-function theory: the Laguerre–Pólya class, Pólya–Wiman, high derivatives of Ξ

- **Laguerre–Pólya (LP)** [CITED, classical]. The LP class (uniform limits of real polynomials with only real zeros, i.e.
  real entire functions of genus ≤ 1 times e^{−az²}, a ≥ 0, with only real zeros) is closed under differentiation.
  - Ξ(t) = ξ(½+it) is real and even, of order 1. RH ⇔ Ξ ∈ LP, which implies that every Ξ^{(k)} has only real zeros.
  - The converse (Ξ^{(k)} real-rooted ⇒ Ξ real-rooted) **fails in general**. Example: f = z² + 1 has f′ = 2z real-rooted.
  - More to the point, derivatives of functions with finitely many non-real zeros are eventually real-rooted; see below.
- **Pólya–Wiman / Fourier–Pólya** [CITED: Craven–Csordas–Smith 1987, Annals; Ki–Kim 2000, Duke, from memory].
  - Craven–Csordas–Smith: if f is real entire of order < 2 (genus ≤ 1) with only finitely many non-real zeros, then
    f^{(k)} has only real zeros for all large k.
  - Ki–Kim: an extension to functions whose non-real zeros lie in a horizontal strip, under a growth condition. Then
    f^{(k)} has only finitely many non-real zeros for large k. Applied to Ξ (whose zeros lie in |Im t| ≤ ½
    unconditionally), this gives: for large k, all but finitely many zeros of Ξ^{(k)} are real. [CITED, unconditional;
    the exact hypotheses are from memory.]
  - Related: Conrey 1983 (1e), and the "differentiation evens out zero spacings" results [CITED: Farmer–Rhoades 2005,
    Trans. AMS, from memory]. Repeated differentiation makes the zeros of Ξ^{(k)} tend to an arithmetic progression,
    locally cos-like, **whatever** Ξ's zeros were. Related de Bruijn (1950)–Newman flow: Ki–Kim–Lee 2009 (from memory)
    show H_t has only finitely many non-real zeros for every t > 0. Rodgers–Tao 2018 prove Λ_dBN ≥ 0 [CITED].
- **Does any of this constrain the zeros of Ξ?** No.
  - These theorems state that differentiation or heat flow **destroys** information about non-real zeros: the
    conclusion holds for every f in a class defined only by order, reality and a strip condition.
  - The completed DH function is real on the line after normalisation by its root number. It has order 1 and zeros in a
    bounded horizontal strip. So the same conclusion holds for Ξ_DH, which has ≍ T off-line zeros in each fixed strip ½ < σ₁ < β < σ₂ (from memory).
  - O8c is a rational modification of Ξ inside the strip. O-FE is Ξ times an entire function of order 1 whose zeros lie
    on the two vertical lines Re s = β₀ and 1 − β₀. All of them satisfy the hypotheses.
  - So eventual real-rootedness of the derivatives is **blind** to every control [PROVED-here, by checking the
    hypotheses].
  - "Finitely many non-real zeros of Ξ^{(k)}" is compatible with Ξ having infinitely many non-real zeros, as DH shows.
    The implication runs only in the destructive direction.
- **For Λ(s,χ₋₄).** Ξ_{χ₋₄}(t) = Λ(½+it, χ₋₄) is real (root number 1, χ₋₄ real) and has order 1 with zeros in
  |Im t| < ½. The Ki–Kim-type conclusion therefore applies (from memory, provided the growth hypotheses transfer as I
  believe they do). It carries no information about the zeros of Λ itself, for the reason just given. A quantitative
  version of the form "Ξ^{(k)} is real-rooted on |t| ≤ T for k ≥ k(T)" would at best give a finite window, (d), and
  still be DH-blind.
- **The Duenez–Farmer–Froehlich–Hughes–Mezzadri–Phan model (2010)** [CITED, Nonlinearity, from memory]. It is a random
  matrix model for the distribution of (β′ − ½) log T for zeros of ζ′, via derivatives of characteristic polynomials, and
  it predicts a limiting density. It is [CONJ]/heuristic and conditional on the zeros being on the line (unitary
  eigenvalues). It carries no unconditional content.

---

## 6. Tests against the controls (summary)

| Result | Status | Uses Euler product? | DH | O8/O8c | O-FE | Outcome |
|---|---|---|---|---|---|---|
| Berndt N₁(T) | [CITED] uncond. | no | holds | holds (O(1)) | holds | no zero content |
| Spira / LM location σ ≤ 0, σ ≥ 3 | [CITED] uncond. | no | holds | holds | holds | no zero content |
| LM mean Σ(β′ − ½) | [CITED] uncond. | no | analogue holds | blind | blind | (c) at best |
| Ki–Lee almost all | [CITED] uncond. | only via density | — | blind | blind | (c) |
| Conrey: Ξ^{(k)} proportion on the line | [CITED] uncond. | yes (mollifier) | unknown | blind | blind | (c), rejected |
| Speiser / LM transfer | [CITED] uncond. | no | transfer holds | holds | holds | [REFORMULATION ≡ GRH] |
| Soundararajan, Zhang, Ki gaps | [COND RH] | — | n/a | — | — | rejected |
| Conrey–Iwaniec / Farmer–Ki Siegel link | [CITED], RH for ζ in parts | yes | silent | silent | silent | (b), family; empty for χ₋₄ |
| LP / CCS / Ki–Kim high derivatives | [CITED] uncond. | no | holds | holds | holds | blind, no content |
| DFFHMP | [CONJ] | — | — | — | — | heuristic |

---

## 7. Conclusion

- **Structurally**, the zeros of L′ near and left of the line are controlled by the FE (Lemma S3.0) plus the zeros of L.
  Each unconditional statement about them is one of three things:
  - the FE rewritten, with a transfer to the zeros of L;
  - a mean or "almost all" statistic, which inherits zero density (c);
  - an order-1 entire-function fact that is blind to every control.
- The only non-FE, Euler-product-sensitive link (Conrey–Iwaniec, Zhang, Farmer–Ki) targets real exceptional zeros at
  distance ≪ 1/log q from 1 in a family. That is (b), vacuous for the single χ₋₄.
- No candidate constrains zeros with β ≤ 1 − δ beyond zero density. Those that see individual zeros (Speiser) are
  reformulations of GRH.

**Verdict: NEGATIVE for S3.** No unconditional arithmetic input.
