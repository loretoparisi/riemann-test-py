# Strand M3: cancellation theorems for bounded multiplicative functions, applied to μχ₋₄ and λχ₋₄

Strand of the Step 5 Möbius/Liouville scout (see [BRIEF](BRIEF.md)). Numerics: `m3_check.py` (fast entry point `run(N=10**4)`, about 0.1 s); log `/workspace/claude-loop/logs/mobliou-m3-run.log` (N = 2·10⁶). All numbers are uncertified floats.

Notation: χ = χ₋₄, D(f,g;x)² = Σ_{p≤x} (1 − Re f(p)ḡ(p))/p (pretentious distance), M_f(x) = Σ_{n≤x} μ(n) f(n).

## 0. Verdict in one line

All theorems in this family use only "multiplicative, |f| ≤ 1 (real-valued for some), non-pretentious", and the conclusions are o(x), o(h), o(log x) or (log x)^{-A} savings. Section 3 builds a ±1-valued completely multiplicative f, at finite pretentious distance from χ₋₄, whose Dirichlet series is F(s) = L(s,χ₋₄)·(s − b)·H(s) with H holomorphic and non-vanishing, and with a prescribed zero b ∈ (1/2, 1). Every theorem below holds for this f word for word, so none of them constrains zeros at Re s ≤ 1 − δ. The whole family is **(N)**. At its strongest (Halász) it is class (b), and it is weaker than the classical region (a).

## 1. The theorems, what they give for μχ₋₄ and λχ₋₄, and their zero content

Citations are **from memory**, and the exact constants and exponents are flagged as such.

### 1.1 Halász, and the Montgomery–Tenenbaum quantitative form
[CITED (from memory): Halász 1968/1971; Montgomery 1978; Tenenbaum, *Introduction to analytic and probabilistic number theory*, III.4; Granville–Soundararajan's formulation.] For multiplicative f with |f| ≤ 1, and M = min_{|t|≤T} D(f, n^{it}; x)²,
  |Σ_{n≤x} f(n)| ≪ (1+M) e^{−M} x + x/T.
- For f = μχ₋₄: D(μχ, n^{it}; x)² = Σ (1 + Re χ(p)p^{−it})/p = log log x + O(1) uniformly for |t| ≤ T. This step needs Σ_p χ(p) p^{−1−it} to be bounded, which is the non-vanishing of L(1+it, χ) and therefore (b) information. It gives M(x,χ₋₄) ≪ x (log log x)/log x. The same holds for λχ₋₄.
- The bound can never beat x/log x for general f: take f = 1 on primes < x^{1/2} and 0 above, or similar extremal examples. So it is strictly weaker than de la Vallée-Poussin's x·exp(−c√log x), which is class (a).
- **Zero content:** it is an o(x) statement with no power saving, so at best (b) near Re s = 1. It says nothing at Re s ≤ 1 − δ. **(N)**.
- **Controls:** it holds for O-BM (Section 3) with the same bound, because D(f,χ;∞) < ∞ moves M by O(1). It also holds for any bounded multiplicative control. It does not apply to O-FE, because its hypothesis |f| ≤ 1 fails (Section 2).

### 1.2 Matomäki–Radziwiłł (MR) short intervals
[CITED (from memory): Matomäki–Radziwiłł, Annals 2016.] For real-valued multiplicative f: ℕ → [−1,1] and 2 ≤ h ≤ X,
  (1/X) ∫_X^{2X} | (1/h) Σ_{x<n≤x+h} f(n) − (1/X) Σ_{X<n≤2X} f(n) | dx ≪ log log h / log h + (log X)^{−1/50}.
The exponent 1/50 is from memory. For complex f there is an n^{it}-corrected version (Matomäki–Radziwiłł–Tao 2015).
- For μχ₋₄ and λχ₋₄ (both real): the long average is o(1) by PNT in APs, so Σ_{x<n≤x+h} μχ(n) = o(h) for almost all x ∈ [X, 2X], as soon as h → ∞.
- **Is it (c) or (N)? It is (N).** The conclusion follows for every real bounded multiplicative f from its long mean alone. No zero information goes in, beyond the (b) fact that the long mean is o(1), and none comes out. The rate is logarithmic, not a power of X. It is not implied by zero-density estimates either. Density (Huxley-type N(σ,T) ≪ T^{(12/5)(1−σ)+ε}) gives almost-all intervals of length h ≥ x^{1/6+ε} with power savings, which is class (c). MR covers much shorter h with no saving, and the two statements are logically independent. (review fix) O-BM shows that MR does not imply any zero-free region at σ ≤ 1 − δ. Because O-BM has only finitely many planted zeros, it does **not** show that MR fails to imply density estimates (density allows finitely many off-line zeros). The claim "MR does not imply density" is therefore not proved here. It is irrelevant to the verdict (N).
- Numerics at h = 50 and x ∈ [10⁶, 2·10⁶]: the mean of |short sum|/h is 0.0718 for μχ₋₄ and 0.0740 for O-BM with b = 0.8. They are indistinguishable, even though M_f(x) ≈ 0.48·x^{0.8} for O-BM.

### 1.3 Matomäki–Radziwiłł–Tao (MRT), averaged Chowla/Elliott
[CITED (from memory): MRT, Algebra & Number Theory 2015.] Σ_{h≤H} |Σ_{n≤X} λ(n)λ(n+h)| = o(HX) as H → ∞ with X. There is also a version for non-pretentious bounded multiplicative g₁, g₂ (averaged Elliott).
- For λχ₋₄: apply it with g = λχ, which is non-pretentious. Note that λχ(n)·λχ(n+h) ≡ 0 for every odd h, because one of n and n+h is even. For h = 2 it equals −λ(n)λ(n+2)·1_{n odd}.
- **Zero content: none.** Correlation sums are not Mellin transforms of L(s,χ) or 1/L(s,χ). **(N)**.

### 1.4 Tao 2016, logarithmic two-point Chowla/Elliott
[CITED (from memory): Tao, Forum Math. Pi 2016.] Σ_{n≤x} λ(n)λ(n+h)/n = o(log x) for h ≠ 0. More generally, the log-averaged correlation of g₁(n)g₂(n+h) is o(log x) when g₁ is bounded multiplicative and non-pretentious in the sense inf_{|t|≤x} D(g₁, ψ n^{it}; x) → ∞ for every fixed Dirichlet character ψ.
- For λχ₋₄: it holds (g₁ = λχ). By the parity remark, the only content is at even h.
- **Zero content: none. (N).**
- **Transfer to O-BM:** by the triangle inequality D(λf, ψn^{it}) ≥ D(λχ, ψn^{it}) − D(f, χ; ∞), and D(f,χ;∞) < ∞ (Section 3). So the hypothesis holds for λf exactly when it holds for λχ₋₄, and the conclusion follows.

### 1.5 Tao–Teräväinen, odd-order logarithmic Chowla
[CITED (from memory): Tao–Teräväinen, "Odd order cases of the logarithmically averaged Chowla conjecture", J. Théor. Nombres Bordeaux 2018; and "The structure of logarithmically averaged correlations of multiplicative functions", Duke 2019.] Σ_{n≤x} λ(n+h₁)⋯λ(n+h_k)/n = o(log x) for every odd k. More generally, log-correlations of bounded multiplicative functions vanish unless the product is (weakly) pretentious. The exact hypothesis is from memory.
- The χ-twisted forms follow for odd-length tuples of λχ₋₄.
- **Zero content: none. (N).** It transfers to λf (O-BM) because the hypotheses are pretentious-distance conditions, and these are stable under a perturbation with D(f,χ;∞) < ∞.

### 1.6 Helfgott–Radziwiłł
[CITED (from memory): Helfgott–Radziwiłł, around 2021, "Expansion, divisibility and parity".] A quantitative improvement of the logarithmic two-point Chowla bound for λ: a saving of about (log log x)^{−1/2}, or of a power of log log in the log-density. The exact form is from memory.
- **(N)**, same reasons as 1.4. The saving is in log log, far below any power of x.

### 1.7 Sarnak's conjecture: known disjointness results
[CITED (from memory):]
- Davenport 1937: Σ_{n≤x} μ(n) e(nα) ≪_A x (log x)^{−A}, uniformly in α.
- Green–Tao 2012: μ is orthogonal to nilsequences with (log x)^{−A}.
- Bourgain–Sarnak–Ziegler: horocycle flows.
- Frantzikinakis–Host 2018: logarithmic Sarnak for zero-entropy systems with countably many ergodic measures.
- Tao 2017: logarithmic Sarnak is equivalent to logarithmic Chowla.
- For μχ₋₄: χ₋₄ is periodic, so multiplying a zero-entropy observable sequence by χ₋₄ gives another zero-entropy sequence (a product with a rotation on ℤ/4). Every known disjointness result for μ therefore transfers to μχ₋₄.
- **Zero content:** the quantitative (log x)^{−A} rates come from Siegel–Walfisz, which is classical-region (a) input. Nothing at Re s ≤ 1 − δ. **(N)**, and at best (a) as an input.
- **Transfer to O-BM (Davenport, [PROVED-here]):** write μf = (μχ) ∗ h, where Σ h(m)m^{−s} = L(s,χ)/F(s) = exp(−Σ_p (f(p)−χ(p))p^{−s} − …). Then Σ_m |h(m)| m^{−σ} < ∞ for σ > b, because the flip set has counting function ≍ x^b/log x (Section 3). So Σ_{n≤x} μf(n)e(nα) = Σ_m h(m) Σ_{k≤x/m} μχ(k) e(kmα) ≪_A x (log x)^{−A} Σ_m |h(m)|/m, by Davenport's bound for μχ, which is uniform in α (review fix: split at m = √x as in M6 Lemma B1; the range m > √x is ≪ x^{(1+σ₁)/2}, σ₁ ∈ (b, 1)). Any uniform linear o(x) statement transfers in the same way.

### 1.8 Elliott-type correlations twisted by χ
[CONJ] Elliott's conjecture, in the Matomäki–Radziwiłł–Tao corrected form, says that correlations of non-pretentious bounded multiplicative g_i are o(x). The proved cases are 1.3–1.6 (log-averaged, or averaged over h). For g_i = μχ₋₄ or λχ₋₄ the twisted cases come from the same theorems. **(N)**: no Dirichlet-series identity links these correlations to the zeros of L(s,χ₋₄), and the hypotheses are invariant under finite-distance perturbations (see O-BM).

## 2. The controls: do these theorems hold for them?

- **O-FE**, G = L(s,χ)(1+p^{β₀−s})(1+p^{1−β₀−s}). The coefficients of 1/G are μχ ∗ c_p, where c_p(p^k) = (−1)^k Σ_{j=0}^{k} p^{jβ₀ + (k−j)(1−β₀)}, so |c_p(p^k)| ≍ p^{kβ₀}. They are **unbounded**. For p = 3 and β₀ = 0.8: 1, −3.65, 10.35, −26.86, 67.10, −164.58 (`m3_check.py`). The hypothesis |f| ≤ 1 fails, so Halász, MR, MRT and Tao do not apply.
  - The condition "the coefficients of 1/L are bounded by 1" is a per-prime local axiom: it is the Ramanujan bound at the inverse, a relative of (S5). The per-prime family is closed, and the local axiom alone carries no zero content. Bounded multiplicative coefficients push the zeros of local factors close to Re s ≤ 0. [PROVED-here: in the completely multiplicative (degree-1) case, if |a| ≤ 1 then 1 − a p^{−s} = 0 forces Re s = log|a|/log p ≤ 0. In the general multiplicative case, a local factor 1 + Σ_{k≥1} c_k z^k with |c_k| ≤ 1 and z = p^{−s} cannot vanish for |z| < 1/2, since the tail is then < 1 in modulus. So its zeros satisfy Re s ≤ log 2/log p, which is < 1/2 for every p ≥ 5 (example with a zero inside: 1 + z − z², zero at z ≈ −0.618).] This rules out the O-FE mechanism, where the local factor at the single prime p has a vertical line of zeros at Re s = β₀ (review fix: removed a duplicated clause and "at every prime"). The rule-out is exact for completely multiplicative f, and holds for p ≥ 5 in the multiplicative case. It says nothing about global zeros.
- **DH (Davenport–Heilbronn):** it has no Euler product, and 1/DH has non-multiplicative coefficients. The theorems do not apply. Nothing follows from that, because the theorems have no zero content anyway.
- **O8 / O8′ / O8″ / O8c (rational planted zeros):** the coefficients of 1/(L·R) with R rational are not multiplicative in general, so the theorems do not apply to them as stated. **O-BM (Section 3) is the multiplicative, ±1-valued version of O8**, and the theorems do hold for it.
- **O7 (fake χ):** if its coefficients are bounded and multiplicative, everything applies. If not, the situation is the same as DH.
- **Beurling systems (Diamond–Montgomery–Vorhauer):** Beurling integers are a multiset of reals, not a subset of ℕ.
  - Halász-type mean-value theorems have Beurling analogues [CITED (from memory, flagged): Zhang Wen-Bin, Halász-type theorems for Beurling generalized integers, around 2019–2021].
  - MR, MRT and Tao use the additive structure of ℕ: shifts n ↦ n+h, the integer spacing in the Dirichlet-polynomial mean-value theorem ∫|Σ a_n n^{−it}|² = (T + O(N))Σ|a_n|², and sieve/Ramaré identities. These statements are undefined for Beurling systems, or their proofs fail there.
  - The right analogue is a function on ℕ whose prime sums imitate a Beurling/DMV prime-counting function that has zeros. That is exactly the O-BM construction: the perturbation is transplanted from the primes to the values f(p).

## 3. The crux: a bounded multiplicative f with an off-line zero (control O-BM)

**Finite perturbations cannot plant zeros.** [PROVED-here] Changing f(p) at finitely many primes multiplies F by Π (1 − a_p p^{−s})/(1 − a′_p p^{−s}) with |a_p|, |a′_p| ≤ 1. Its zeros and poles lie on Re s ≤ 0. For merely multiplicative bounded changes, they lie on Re s ≤ log 2/log p, so they can plant lines of zeros only at p = 2, 3, and those lines sit at Re s ≤ 1 and ≤ 0.631 respectively. These are vertical *lines* of local zeros, the O-FE type, which the closed (S5) family already handles. They are not isolated off-line zeros. The same is true for any perturbation set P with Σ_{p∈P} p^{−σ} < ∞ for every σ > 0. So a thin perturbation set plants nothing.

**Infinite perturbations with counting exponent b can.**

**Construction [PROVED-here, sketch; one cited input].** Fix b ∈ (1/2, 1) and let T(x) = −(x^b − 3^b)/b. Let f be completely multiplicative with f(2) = 0. Go through the odd primes in increasing order and let S(p⁻) = Σ_{q<p} (f(q) − χ(q)) log q. Set f(p) = −χ(p), a *flip* that moves S by −2χ(p) log p, if that brings S closer to T(p). Otherwise set f(p) = χ(p).

Flips at p ≡ 1 (mod 4) lower S, and flips at p ≡ 3 raise it. So one can also track oscillating targets such as T = −Σ_k 2 Re(x^{ρ_k}/ρ_k), which plants finitely many pairs ρ_k, ρ̄_k with β_k ∈ (1/2,1). (review fix) Precise statement [PROVED-here, sketch, same proof as steps 1–4]: since dT = −Σ_k (x^{ρ_k−1} + x^{ρ̄_k−1})dx, step 2 gives Σ_k [log(s − ρ_k) + log(s − ρ̄_k)] + entire, so F = L(s,χ₋₄)·Π_k (s − ρ_k)(s − ρ̄_k)·H(s), H holomorphic non-vanishing on σ > max(σ_E, max_k β_k/3), with f still ±1-valued and F(σ) > 0 on the real axis there. Review numerics (`mobliou_review.py` [7], ρ₀ = 0.8 + 10i, N = 2·10⁶): M_f(x)/x^{0.8} fits a cos(10 log x) + b sin(10 log x) with amplitude 0.047 (relative residual 0.16), versus 0.0028 for μχ₋₄. This non-real version is the one that also defeats hypotheses using real-axis positivity.

1. **Tracking.** |S(x) − T(x)| ≤ 2 log x + g₁(x)·x^{b−1}, where g₁(x) is the largest gap between consecutive primes ≡ 1 (mod 4) near x (review fix: and ≡ 3 (mod 4), which are used when S undershoots T; same bound). [CITED (from memory): Huxley-type zero density for L-functions mod 4 gives g₁(x) ≪ x^{7/12+ε}. Any power bound x^θ with θ < 1, for example a Hoheisel-type one, suffices.] So E := S − T ≪ x^{σ_E} with σ_E = max(0, b − 5/12 + ε) < b. Numerically max|E| is 26.5 up to 2·10⁶ for b = 0.8, so E is of logarithmic size in practice.
2. **Prime part.** Σ_p (f(p)−χ(p)) p^{−s} = ∫ x^{−s}/log x dT + ∫ x^{−s}/log x dE.
   - The first integral is −∫_3^∞ x^{b−1−s}/log x dx = −E₁((s−b) log 3) = log(s − b) + (an entire function). Here E₁ is the exponential integral.
   - The second integral, after integrating by parts, is holomorphic on Re s > σ_E.
3. **Prime powers.** f(p)^k − χ(p)^k = 0 for even k (both are ±1 at odd p). For odd k it equals f(p) − χ(p), which is supported on flips. The flip count is ≪ x^b, so these terms are holomorphic on Re s > b/3.
4. **Conclusion.** F(s) = L(s,χ₋₄) · (s − b) · H(s), with H = exp(holomorphic) non-vanishing on Re s > σ₀ := max(σ_E, b/3), and σ₀ < b.
   - L(b, χ₋₄) > 0 [CITED: L(σ,χ₋₄) > 0 for σ > 0; classical, the series is alternating], so F has a **simple zero at s = b ∈ (1/2,1)**.
   - Hence 1/F = Σ μ(n)f(n) n^{−s}, whose coefficients are multiplicative and bounded by 1, has a simple pole at b. By Mellin/Landau, M_f(x) = Ω(x^{b−ε}).
   - The same holds for λf, since Σ λ(n)f(n) n^{−s} = F(2s)/F(s) and F(2s) is holomorphic and non-zero near s = b.
5. **Finite distance.** The flip set has counting function ≍ x^b/(2b log x). So D(f, χ₋₄; ∞)² = Σ_{flips} 2/p < ∞. Numerically it is 0.686 for b = 0.8 and 0.424 for b = 0.7, at N = 2·10⁶.

**Numerics** (N = 2·10⁶, uncertified floats):

| x | M_f/x^{0.8} (b=0.8) | M_f/x^{0.7} (b=0.7) | M(x,χ₋₄)/x^{1/2} | M_f/x (b=0.8) |
|---|---|---|---|---|
| 10² | 0.477 | 0.597 | 0.300 | 0.190 |
| 10⁴ | 0.468 | 0.514 | −0.240 | 0.074 |
| 10⁵ | 0.477 | 0.534 | −0.060 | 0.048 |
| 10⁶ | 0.482 | 0.560 | 0.416 | 0.030 |

M_f/x^b is stable, as the planted pole predicts, and M_f/x → 0, which matches what Halász and PNT-type results say. There were 5240 flips among 148933 primes for b = 0.8.

**What O-BM satisfies:**
- multiplicativity, in fact complete multiplicativity;
- values in {0, ±1}, exactly like μχ₋₄ and λχ₋₄;
- meromorphic (even holomorphic) continuation of F to Re s > σ₀, beyond b;
- finite pretentious distance to χ₋₄;
- Halász (1.1), MR (1.2), MRT, Tao, Tao–Teräväinen and Helfgott–Radziwiłł, because their hypotheses are invariant under finite-distance perturbation (1.3–1.6);
- Davenport and other uniform linear statements (1.7).

**What it fails:** a functional equation. Any ±1 Euler product that satisfies Ramanujan and a functional equation and has an off-line zero would be a counterexample to GRH in the Selberg class [CONJ: no such object exists]. So it is the global axiom (functional equation / automorphy / periodicity of the coefficients) that separates χ₋₄ from O-BM. No theorem from the multiplicative-function toolbox uses that axiom.

**Answer to the key question.** No. "The coefficients of 1/L are multiplicative and bounded by 1", together with all known cancellation theorems (Halász, MR, MRT, Tao, Tao–Teräväinen, Helfgott–Radziwiłł, Sarnak-type disjointness), is consistent with a simple zero at any prescribed b ∈ (1/2, 1). O-BM witnesses this. The family is therefore not a candidate.

## 4. Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Halász / Montgomery–Tenenbaum for μχ₋₄, λχ₋₄ (≪ x loglog x/log x) | N; (b) at best, weaker than (a) | O-BM, every bounded multiplicative control; not applicable to O-FE, DH, Beurling (only Halász analogues exist there) | o(x) with no power saving; hypotheses are pretentious distances, stable under finite-distance perturbation |
| Matomäki–Radziwiłł, almost-all short intervals o(h) | N (not (c)) | O-BM, proved and numerically indistinguishable; any real bounded multiplicative f | follows from the long mean for every real bounded multiplicative f; log rate; logically independent of density |
| MRT averaged Chowla/Elliott | N | O-BM (λf) | correlations have no Dirichlet-series link to the zeros of L(s,χ) |
| Tao 2016 log two-point Chowla/Elliott (χ-twisted) | N | O-BM, via the triangle inequality on D | same as above; λχ(n)λχ(n+h) ≡ 0 for odd h |
| Tao–Teräväinen odd-order log Chowla | N | O-BM | same as above |
| Helfgott–Radziwiłł quantitative log Chowla | N | O-BM | saving in log log x only |
| Sarnak-type disjointness (Davenport, Green–Tao, Frantzikinakis–Host) for μχ₋₄ | N; input is (a) (Siegel–Walfisz) | O-BM (Davenport transfer proved via μf = μχ ∗ h) | (log x)^{−A} rates come from the classical region; no content at Re s ≤ 1−δ |
| "coefficients of 1/L are bounded by 1 and multiplicative" (local Ramanujan at the inverse) | N (closed per-prime family) | O-BM; excludes O-FE only | forces local-factor zeros onto Re s ≤ 0 (completely multiplicative case) or Re s ≤ log 2/log p (general case); no global constraint |
| bounded multiplicative + all of the above ⇒ no zero at Re s ≤ 1−δ | REFUTED by O-BM [PROVED-here, sketch; gap bound cited] | O-BM has a simple zero at a prescribed b ∈ (1/2,1) | a thin infinite flip set with counting exponent b plants a zero; only the functional equation (global) separates χ₋₄ from O-BM |
