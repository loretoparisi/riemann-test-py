# S2: the argument of L(s, χ₋₄), Littlewood's lemma, Selberg's moments, monotonicity criteria

Strand S2 of the Step 5 Speiser-type scout (see `BRIEF.md`). Research evidence only. It is not progress on
`PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. Literature is cited from memory and flagged. Numbers are uncertified floats.

**Verdict: NEGATIVE.** Every unconditional statement about S(T,χ), S₁(T,χ), the Littlewood/Jensen integral
of log|L(1/2+it)|, Selberg's moments, or the horizontal monotonicity of |Λ| falls into one of three groups:
- structural counting with no off-line content (S, S₁ = O(log qT); DH, O8 and O-FE all satisfy it);
- class (c), a weighted zero density (Σ(β−1/2) ≪ T);
- (a)/(b) for positivity of Re Λ'/Λ.

Full-strength versions are [REFORMULATION ≡ GRH] (Lagarias, Sondow–Dumitrescu, Balazard–Saias–Yor, exact Littlewood).
Nothing known forces Σ_{β>1/2+δ} to be smaller than o(N(T)), let alone 0.

Notation: χ = χ₋₄ (q = 4, odd, a = 1). Λ(s) = (q/π)^{(s+1)/2} Γ((s+1)/2) L(s,χ), with Λ(s) = Λ(1−s) (root number 1, real χ).
Zeros ρ = β+iγ of L in 0<β<1 are symmetric under ρ ↦ 1−ρ̄ and ρ ↦ ρ̄.

## 1. S(T,χ) and S₁(T,χ): structural, no off-line content

- N(T,χ) := #{ρ : 0<β<1, |γ| ≤ T} = (T/π) log(qT/(2πe)) + O(log qT).
  S(T,χ) := (1/π) arg L(1/2+iT,χ), by continuous variation from σ = +∞.
  Unconditionally S(T,χ) = O(log qT).
  [CITED: Davenport, *Multiplicative Number Theory*, ch. 16, (from memory); Backlund 1914/1918 for ζ, explicit.]
- S₁(T,χ) := ∫_0^T S(t,χ) dt = O(log qT). [CITED: Littlewood 1924 for ζ, (from memory); the χ version follows the same way.]
  Under GRH: S ≪ log T/log log T and S₁ ≪ log T/(log log T)² [COND GRH] (Littlewood; Goldston–Gonek, Carneiro–Chandee–Milinovich constants).
- The horizontal identity. Take the real part of Littlewood's lemma (§2) on [1/2, σ₁] × [0, T]. Then
  π S₁(T,χ) = ∫_{1/2}^{σ₁} log|L(σ+iT,χ)| dσ − ∫_{1/2}^{σ₁} log|L(σ,χ)| dσ + ∫_0^T arg L(σ₁+it,χ) dt.
  This is the branch convention of S [PROVED-here, a one-line consequence of §2]. The last two terms are O(1).
  Zeros do **not** appear: they enter only the imaginary part.
- **Control check [PROVED-here, sketch].** The proofs use only:
  - the FE;
  - finite order;
  - |f(σ+it)| ≍ 1 for σ ≥ σ₁;
  - Jensen's formula or the Backlund counting trick.

  So they hold verbatim for DH (same FE shape, a₁ ≠ 0).
  - For O8/O8′/O8″/O8c, a rational multiplier changes arg by O(1) for |t| ≫ |γ₀|, so S and S₁ move by O(1).
  - For O-FE, the conductor becomes 4p² and the planted line is absorbed by the main term (T/π)log(4p²T/2πe).
    S_G − S_L stays bounded (arg(1+p^{β₀−1/2−it}) + t log p is bounded).
  So S, S₁ = O(log qT) separate nothing. **Class: structural (counting).**
- **Backlund's Lindelöf equivalence.** [CITED: Backlund 1918, (from memory)] LH for ζ ⇔ for every σ>1/2,
  N(σ,T+1) − N(σ,T) = o(log T). The L(s,χ) analogue is the same (from memory).
  - This is open.
  - Even if proved, it is a local density statement, class (c).
  - The O8 family (finitely many planted zeros) and O8c satisfy it.

## 2. Littlewood's lemma and the weighted count Σ(β − 1/2)

**Lemma (Littlewood 1924) [CITED, standard; (from memory)].** Let f be holomorphic and nonzero on σ = σ₁ and on the
boundary of R = [σ₀, σ₁] × [0, T]. Let ν(σ,T) = #{zeros in R with β > σ}, and take log f by continuation from σ₁. Then
  ∮_{∂R} log f(s) ds = −2πi ∫_{σ₀}^{σ₁} ν(σ,T) dσ,  and ∫_{σ₀}^{σ₁} ν dσ = Σ_{ρ∈R} (β − σ₀).

Imaginary part with σ₀ = 1/2, f = L(·,χ), σ₁ = 2:

  (L)  2π Σ_{β>1/2, 0<γ≤T} (β − 1/2) = ∫_0^T log|L(1/2+it,χ)| dt − ∫_0^T log|L(2+it,χ)| dt
                                         + ∫_{1/2}^{2} arg L(σ+iT,χ) dσ − ∫_{1/2}^{2} arg L(σ,χ) dσ.

The second term is O(1): it equals Re of the integral of log L(2+it), which is bounded. The last two terms are O(log qT) by §1.
So:

  **(L′)** 2π Σ_{β>1/2,0<γ≤T}(β−1/2) = ∫_0^T log|L(1/2+it,χ)| dt + O(log qT).  [CITED: folklore; (from memory)]

Consequences:
- The left side is ≥ 0, so **∫_0^T log|L(1/2+it,χ)| dt ≥ −C log qT** [PROVED-here from (L′)].
  This one-sided bound is the unconditional "S₁-type lower bound". It holds for DH and for every control (all have LHS ≥ 0).
- **Jensen/convexity, unmollified.** (1/T)∫log|L| ≤ ½ log((1/T)∫|L|²) = ½ log log T + O(1). This gives Σ ≪ T log log T.
  Only the FE and the mean square are used, so it holds for DH too.
- **Mollified (Selberg; Balasubramanian–Conrey–Heath-Brown).** Apply (L) to L·M, with M a mollifier of length T^θ built from
  μ(n)χ(n). Zeros of M contribute with a nonnegative sign. This gives
  Σ_{β>1/2,0<γ≤T}(β−1/2) ≤ (T/4π) log(1 + 1/θ) + o(T)
  [CITED: BCH 1985, the mollified mean value ∫|ζM|² ~ (1+1/θ)T; θ = 4/7 (Conrey 1989); χ-analogue (from memory)].
  Equivalently, Selberg's density N(σ,T) ≪ T^{1−(σ−1/2)/4} log T integrates to Σ ≪ T [CITED: Selberg 1946, (from memory)].
  Since N(T) ≍ T log T, this says the mean offset is ≪ 1/log T. **Class (c).**
- **Is Σ(β−1/2) = o(T) known? No** (from memory). It is equivalent, by (L′), to ∫_0^T log|L(1/2+it)| dt = o(T).
  Heuristically, via the BCH route it would need a mollified mean value → 1, i.e. θ → ∞. This implies that 100% of zeros would lie within o(1/log T) of the line.
  Selberg gives only "within Φ(T)/log T, Φ → ∞" for 100% of zeros.
  This is open and conjecturally true.

### 2.1 Which controls the weighted count sees [PROVED-here unless marked]

- **O8/O8′/O8″/O8c** (finitely many planted zeros): Σ_planted(β−1/2) = O(1). They satisfy the o(T) statement and even
  O(log T) statements.
  So no bound of the form "Σ ≤ X(T)" with X(T) → ∞ can exclude them. Excluding them needs Σ = 0 exactly, which is
  [REFORMULATION ≡ GRH] (§4).
- **O-FE** G = L(s,χ)(1+p^{β₀−s})(1+p^{1−β₀−s}).
  - Zeros of the first factor lie at β₀ + i(2k+1)π/log p, so about T log p/(2π) of them have 0<γ≤T.
    The zeros on Re s = 1−β₀ contribute nothing.
  - Hence 2π(Σ_G − Σ_L) = T(β₀−½)log p + O(1).
  - Jensen check: the mean over t of log|1+p^{β₀−½−it}| is log max(1, p^{β₀−½}) = (β₀−½) log p, and the mean of
    log|1+p^{½−β₀−it}| is 0. This matches (L′) exactly.
    Tiny float check in `s2_jensen_check.py`, log `/workspace/claude-loop/logs/speiser-s2-jensen.log`:
    agreement to 1e-31 at (p,β₀) = (3,.8), (5,.6), (7,.95).
  - So O-FE has Σ ≍ T. It violates "o(T)" but not "≪ T".
  - Remark: at fixed θ, O-FE with (β₀−½)log p > ½ log(1+1/θ) exceeds the L-constant of BCH. This is no contradiction:
    G's own mollified mean square is larger by the local factor ≈ p^{2β₀−1}. The BCH constant is a property of the
    mollifier, i.e. of (S5), and it is only a density-type bound.
- **DH.** [CITED: Davenport–Heilbronn 1936; Voronin; Bombieri–Ghosh 2011, (from memory)] The DH function has ≍ T zeros
  in σ > 1, and for each 1/2 < σ₁ < σ₂ it has ≍_{σ₁,σ₂} T zeros with σ₁<β<σ₂, |γ|≤T.
  - Hence Σ_DH ≫ T, so DH violates "o(T)".
  - Whether Σ_DH ≪ T is, as far as I recall, not claimed in the literature. The unmollified bound gives ≪ T log log T.
  - [CITED: Bombieri–Hejhal, Duke Math. J. 80 (1995), (from memory)] Under GRH for the components plus a pair-correlation hypothesis, 100% of
    DH zeros lie on the line. So DH, like χ₋₄, has N(σ,T) = o(N(T)) conditionally: zero *proportion* does not separate.
- **Conclusion for the weighted count.** The best conceivable unconditional statement here, Σ(β−½) = o(T), would
  separate DH and O-FE from χ₋₄. But it is (i) open and (ii) a weighted zero density (c), consistent with N(σ,T) ≍ T^{1−ε}
  and with the O8 family. The only statement that excludes O8/O8c is Σ = 0, which is GRH.

## 3. Selberg's moments and distribution of S(t); Fujii; Tsang; Karatsuba–Korolev

All of the following are [CITED, (from memory)]:
- **Selberg 1946** (unconditional; ζ and Dirichlet L):
  ∫_T^{2T} S(t)^{2k} dt = (2k)!/(k!(2π)^{2k}) T (log log T)^k + O(T (log log T)^{k−1/2}).
  S(t)/√(½ log log t)·π is asymptotically standard Gaussian.
  The same holds for log|L(1/2+it)| with variance ½ log log T.
  The unconditional proof replaces RH by the density bound N(σ,T) ≪ T^{1−(σ−½)/4} log T, i.e. by the mollifier/(S5).
- **Fujii (1974–):** unconditional moments of S(t+h)−S(t) in short intervals. Consequences for gaps between zeros
  (positive proportion of small or large normalized gaps).
- **Tsang 1986:** unconditionally S(t) = Ω_±((log t)^{1/3}(log log t)^{−1/3}) and S₁(t) = Ω_±((log t)^{1/2}(log log t)^{−3/2}).
  Under RH the exponents are 1/2 (Montgomery).
- **Karatsuba–Korolev (2000s):** unconditional short-interval results for S(t), including ≫ H log T·(…) sign changes of S
  in [T,T+H] for H ≥ T^{27/82+ε}, and the behaviour of arg ζ on short intervals.

Classification [PROVED-here, elementary]:
- All of these are *statistical* statements: moments, distribution, Ω-bounds, sign-change counts.
- A finite set of planted zeros (O8/O8c) changes S(t) by O(1) on |t| ≫ |γ₀| and by O(1) on average near γ₀.
  So every moment, distribution and Ω statement is unchanged.
- O-FE changes S by a bounded quantity (§1) and changes log|L(½+it)| by a bounded almost-periodic function with nonzero mean
  (β₀−½)log p. That shifts the Gaussian mean by O(1), which is invisible on the scale √(log log T).
- The unconditional proofs' only non-FE ingredient is the density estimate. So the zero content is at most (c).
- Whether DH obeys Selberg's CLT for S is not needed: DH is already excluded from being a counterexample only via density-type
  statements. (From memory: for linear combinations, one component dominates at typical t, so a CLT is expected [CONJ].)
- **Class: (c) at best.**

## 4. Reformulations ≡ GRH (recorded, rejected)

Hadamard with the pairing ρ ↔ 1−ρ̄ gives, for σ not a zero abscissa,

  Re Λ'/Λ(s) = Σ_ρ Re 1/(s−ρ) = ½ Σ_ρ [ (σ−β)/|s−ρ|² + (σ−1+β)/|s−1+ρ̄|² ]   (1)

[CITED: standard; the constant B satisfies Re B = −Σ Re 1/ρ, so it cancels after pairing].

- **Lagarias 1999** [CITED, Acta Arith. 89, (from memory)]: RH ⇔ Re ξ'/ξ(s) > 0 for all Re s > ½.
  The χ analogue: GRH(χ) ⇔ Re Λ'/Λ > 0 on σ > ½ [REFORMULATION ≡ GRH].
- **Sondow–Dumitrescu 2010** [CITED, Period. Math. Hungar., (from memory)]: |ξ| is strictly increasing along horizontal
  half-lines in any open right half-plane free of zeros. RH ⇔ |ξ(σ+it)| is increasing in σ on σ > ½ for every t.
  Since ∂_σ log|Λ| = Re Λ'/Λ, this is the same as Lagarias [REFORMULATION ≡ GRH].
- **Matiyasevich–Saidak–Zvengrowski 2014**, "Horizontal monotonicity of the modulus of the zeta function, L-functions, and related functions", Acta Arith. 166 (2014) [CITED, (from memory), details uncertain]: |ζ(σ+it)| is decreasing in σ on σ < 0
  for |t| ≥ 8, unconditionally (FE plus Stirling; no zero content). The monotonicity on 0 ≤ σ < ½ is ≡ RH.
  The title indicates that the paper also treats L-functions (from memory); I have not checked the exact Dirichlet statement.
- **Balazard–Saias–Yor 1999** [CITED, (from memory)]:
  (1/2π)∫_{Re s=½} log|ζ(s)| |ds|/|s|² = Σ_{β>½} log|ρ/(1−ρ)|, so RH ⇔ the integral is 0.
  This is the weighted Jensen form of (L′). A Dirichlet analogue (Sekatskii–Beltraminelli–Merlini, Volchkov-type criteria,
  (from memory)) is the same [REFORMULATION ≡ GRH].
- **Exact Littlewood:** GRH ⇔ Σ in (L) vanishes for all T ⇔ ∫_0^T log|L(½+it)|dt equals the explicit arg/σ₁ terms exactly
  [REFORMULATION ≡ GRH]. Any O(·) relaxation with an unbounded error is (c) (§2.1).
- **Garunkštis** [CITED, (from memory), details uncertain]: he studies Re ξ'/ξ and the zeros of ξ′ or Λ′.
  - Lagarias-type positivity implies all zeros of ξ′ lie on the line (RH ⇒ this, via Pólya/Lagarias).
  - The counts of ξ′ zeros relate to zeros of ξ via the Levinson–Montgomery identity. That belongs to strand S1.
  - Any restricted version I recall reduces to positivity on a zero-free set (below).

### 4.1 Unconditional partial positivity: which class? [PROVED-here]

**Lemma S2.1.** Let D be an open set. If Re Λ'/Λ > 0 on D minus the zeros of Λ, then Λ has no zeros in D.

Proof. Near a zero ρ of multiplicity m, Λ'/Λ = m/(s−ρ) + h(s) with h holomorphic. On the circle |s−ρ| = r the real part
of m/(s−ρ) ranges over [−m/r, m/r], so for small r it takes values < −sup|h|. ∎

**Lemma S2.2.** If Λ has no zeros with β > θ (θ ≥ ½), then Re Λ'/Λ > 0 on σ > θ.

Proof. By symmetry every zero has β ≤ θ and 1−β ≤ θ. Both terms in (1) are then > 0 for σ > θ, and the series converges
absolutely after pairing. ∎

Hence, for half-planes: **Re Λ'/Λ > 0 on σ > θ ⇔ no zeros with β > θ.** [PROVED-here] This is ZeroFreeRe(θ) itself, so
monotonicity is never stronger than a zero-free region. What is known unconditionally:
- σ ≥ 1, from (1), since 0 < β < 1 gives both terms > 0 at σ ≥ 1 [PROVED-here]. This is class (b): it encodes
  L(1+it) ≠ 0.
- In the classical region σ > 1 − c/log(q(|t|+2)), positivity is at most as strong as the region (Lemma S2.1), so (a).
  I do not claim it holds throughout the region: distant zeros with β > σ contribute negative terms.
- Controls: DH has zeros in σ > 1, so positivity fails for DH even on σ > 1. O8 with β₀ ∈ (½,1) fails positivity exactly on
  σ ≤ β₀ near γ₀. So the criterion "sees" every control, but only through the zero-free region it is equivalent to.
  It carries **no independent input**.

## 5. Answer to the strand question

| Item | Unconditional content | Fails for | Class |
| --- | --- | --- | --- |
| S, S₁ = O(log qT) (Backlund, Littlewood) | counting | none of DH/O8/O-FE | structural |
| Lindelöf ⇔ local N(σ,T+1)−N(σ,T) = o(log T) | open | — | (c) if proved |
| (L′) lower bound ∫log\|L(½+it)\| ≥ −C log T | proved | none | structural |
| Σ_{β>½}(β−½) ≤ (T/4π)log(1+1/θ) (BCH; Selberg ≪ T) | proved (mollifier = S5) | none (DH open at ≪T) | (c) |
| Σ(β−½) = o(T) ⇔ ∫log\|L(½+it)\| = o(T) | **open** | DH, O-FE; not O8/O8c | (c) if proved |
| Selberg moments / CLT, Fujii, Tsang Ω, Karatsuba–Korolev | proved via density | none | (c) |
| Re Λ'/Λ > 0 on σ > ½ (Lagarias), \|ξ\| monotone (Sondow–Dumitrescu), BSY integral, exact (L) | — | all | ≡ GRH |
| Re Λ'/Λ > 0 on σ ≥ 1 / in a zero-free region | proved / ≤ region | DH (σ>1) | (b)/(a) |

- **Does any known inequality force Σ_{β>½+δ, 0<γ≤T} 1 = o(N(T))?** Yes, but that is exactly zero density (c).
  From (L′) and BCH: #{β > ½+δ} ≤ δ^{−1}·(T/4π)log(1+1/θ) = O_δ(T) = o(N(T)). This is weaker than Selberg's density,
  which is already o.
- **Does any known inequality force that count to be 0 or bounded?** No. Every statement above is satisfied by the O8 family
  (finitely many planted off-line zeros) and by O8c. The Littlewood/Jensen, S-type and moment statements lose the planted zeros
  in an O(1) or o(T) error. The only versions without an error term are [REFORMULATION ≡ GRH].
- **DH vs. argument statements.** DH satisfies all the S/S₁ bounds, since they use only the FE and growth.
  DH is separated only by density-type statements. These use the Euler product through the mollifier, and DH has ≍ T off-line
  zeros at each fixed σ∈(½,1) and in σ>1, so there is no positive proportion off-line.
  This confirms F2/L4: the only non-blind input is the mollifier, class (c).

**Verdict line: S2 NEGATIVE.** The argument, Littlewood and monotonicity families are structural, (c), (a)/(b), or
≡ GRH. No candidate constrains zeros with β ≤ 1−δ beyond zero density, and none excludes O8/O8c without being a GRH reformulation.
