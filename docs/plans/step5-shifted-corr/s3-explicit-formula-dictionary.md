# S3: the explicit-formula / circle-method dictionary for an off-line zero of L(s, χ₋₄)

Strand S3 of the Step 5 shifted-correlation scout. It is theory only: no Lean, no numerics. It works in the converse direction: it
assumes a zero and asks which additive-shift quantities the zero forces to be large. Labels: [PROVED-here] means a derivation with
its steps given here (leading-order major-arc algebra counts as proved where stated); [PROVED-classical]; [COND]; [CONJ];
[from memory].

**Setup.** χ = χ₋₄ (real, so χ̄ = χ). Write f(n) = Λ(n)χ(n), ψ(y,χ) = Σ_{n≤y} f(n), and S(α) = Σ_{n≤x} f(n)e(nα).
- Suppose L(ρ₀,χ) = 0 with ρ₀ = β₀ + iγ₀, 1/2 < β₀ < 1, and γ₀ ≠ 0 (a real zero is excluded classically, since L(σ,χ₋₄) > 0).
- Then ρ̄₀ is also a zero. Put b(y) := −(y^{ρ₀−1} + y^{ρ̄₀−1}) = −2y^{β₀−1} cos(γ₀ log y), the pointwise "bias density" of the pair.

## 1. The one-point sum (type A, recalled)
- [PROVED-classical] Explicit formula: ψ(y,χ) = −Σ_{|γ|≤T} y^ρ/ρ + O(y log²(yT)/T + log y).
- [PROVED-classical] Landau: ψ(y,χ) − (ρ₀-pair term) is not o(y^{β₀}), so ψ(y,χ) = Ω±(y^{β₀−ε}).
- [PROVED-here, from §3 of the candidates note and its G1 lemma] A one-sided bound ψ(y,χ) ≤ C y^β for large y (or ≥ −C y^β)
  already excludes every zero with Re ρ > β.
  - Proof: F(s) = C/(s−β) + L'/L(s,χ)/s is the Mellin transform of C y^β − ψ(y,χ) ≥ 0. It is holomorphic on the real ray (β,∞),
    because L(σ,χ₋₄) > 0 there. Landau then makes F holomorphic on Re s > β.
  - So for a single L(s,χ₋₄), the "type A" input is just this bound. This is the benchmark below.

## 2. Major arcs: where the zero lives [PROVED-here, leading order]
- Characters. For (n,q) = 1, e(an/q) = φ(q)^{-1} Σ_{ψ mod q} ψ̄(an) τ(ψ), with τ(ψ₀) = c_q(1) = μ(q). Hence
  S(a/q + η) ≈ φ(q)^{-1} Σ_ψ ψ̄(a) τ(ψ) Σ_n Λ(n)(χψ̄)(n) e(nη).
- Only two choices of ψ carry χ-relevant singularities:
  - (M) χψ̄ principal. This needs ψ = χ^{(q)}, so 4 | q. It gives the pole, i.e. the main term T(η) = Σ_{n≤x} e(nη), and also the
    zeros of **ζ**.
  - (Z) χψ̄ induced by χ. This needs ψ = ψ₀ mod q. It gives the zeros of **L(s,χ)**, with weight μ(q)/φ(q):
    S(a/q+η) ∋ −(μ(q)/φ(q)) Σ_ρ T_ρ(η), where T_ρ(η) = Σ_{n≤x} n^{ρ−1} e(nη) and |T_{ρ₀}(0)| ≈ x^{β₀}/|ρ₀|.
- **Disjointness lemma.** Type (M) needs 4 | q, and then μ(q) = 0. So the main term and the L(χ)-zeros sit on disjoint sets of arcs.
  - Consequence: in any quadratic statistic ∫|S|²K, the zero ρ₀ **never pairs linearly with a main term**. It enters only
    quadratically, through |T_{ρ₀}|².
  - The zeros of ζ, by contrast, do pair linearly, on the 4 | q arcs. Indeed Λχ₋₄(n)Λχ₋₄(n+h) = ε(h)Λ(n)Λ(n+h) for odd n, where
    ε(h) = +1 if 4 | h and −1 if h ≡ 2 (mod 4). So the correlations of Λχ₋₄ are the twin-type correlations of Λ with a sign.
- **Minor-arc blindness.** [PROVED-here from the Vinogradov bound, PROVED-classical] For every q, the ρ₀-contribution at a/q is
  ≪ x^{β₀}/φ(q). Vinogradov gives S(a/q) ≪ (x q^{−1/2} + x^{4/5} + (xq)^{1/2}) log⁴x, which is ≥ x^{β₀}/φ(q) for all q once x is
  large, since β₀ < 1.
  - So every unconditional power-saving exponential-sum bound (these are minor-arc bounds) is automatically consistent with ρ₀.
  - Zeros are major-arc objects, and no unconditional estimate saves a power of x on major arcs with q small.

## 3. Pair correlations C(h) = Σ_{n≤x} f(n)f(n+h)
**Heuristic model** [CONJ, Hardy–Littlewood style]. Λχ(n) ≈ Λ(n)(χ(n) + b(n)) on odd n. Expanding:
- C(h) ≈ ε(h)𝔖(h)x + 𝔖(h) Σ_{n≤x} b(n)b(n+h) + (linear cross terms).
- The cross terms Σ χ(n)Λ(n)Λ(n+h)b(n+h) cancel, because χ equidistributes on prime pairs. This is the §2 disjointness again.
- Here 𝔖(h) is the twin singular series, and 𝔖(h) = 0 for odd h.

**Zero term per shift** [PROVED-here as a computation inside the model]. For h ≪ x/|ρ₀|:
Σ_{n≤x} b(n)b(n+h) ≈ 4∫_1^x y^{2β₀−2}cos²(γ₀ log y) dy = 2x^{2β₀−1}/(2β₀−1) + 2 Re(x^{2ρ₀−1}/(2ρ₀−1)) =: Z₁(x).
- It is **positive** and independent of h mod 4.
- The main term ε(h)𝔖(h)x alternates in sign.

**Visibility for an individual h.** The zero term is x^{2β₀−1} against a main term x, so one needs a power saving x^{2−2β₀}.
- C(h) is not even known asymptotically (the parity barrier), so nothing unconditional applies.
- Even the conjectural square-root error O(x^{1/2+ε}) [CONJ] would only see β₀ > 3/4.
- So an individual-h correlation estimate is **strictly harder to prove** than type A, and at the conjectured accuracy it sees only
  part of the strip.

**Averaged, with a Fejér weight.** Take K_H(α) = Σ_{|h|<H}(H−|h|)e(hα) = |Σ_{m≤H}e(mα)|² ≥ 0. Then (Gallagher/Selberg identity,
[PROVED-classical], exact for integer y):
V(x,H) := Σ_{|h|<H}(H−|h|)C(h) = ∫_0^1 |S(α)|²K_H(α) dα = Σ_y |A(y)|² (up to edge terms), where A(y) = Σ_{y<n≤y+H} f(n).
So items 2 (averaged) and 3 are the **same object**.

## 4. Short intervals and zero density [PROVED-here from the explicit formula]
- A(y) = −Σ_ρ((y+H)^ρ − y^ρ)/ρ + O(log²). For H|ρ₀| ≤ y/10, the ρ₀-pair gives A_{ρ₀}(y) = 2H y^{β₀−1}cos(γ₀ log y)(1 + O(H|ρ₀|/y)).
- Its mean square over y ≤ x is Z(x,H) = H²·Z₁(x) ≈ 2H² x^{2β₀−1}/(2β₀−1).
- Expected background [COND on GRH; with a Goldston–Montgomery-type asymptotic, CONJ]:
  - the diagonal is exactly H Σ_{n≤x} Λ(n)² ~ Hx log x [PROVED-classical];
  - the off-diagonal Σ(H−|h|)ε(h)𝔖(h)x is lower order, since ε𝔖 has mean 0 over h;
  - so V_GRH(x,H) ≍ Hx log(x/H).
- **Visibility threshold.** The zero term exceeds the background iff H ≳ H*(β₀) := ((2β₀−1)/2) x^{2−2β₀} log(x/H*).
  - This needs H ≤ x/|ρ₀|, so the zero is visible only for β₀ > 1/2 + O(log log x/log x).
  - At β₀ = 3/4, H* ≈ x^{1/2}.
- [PROVED-classical] Selberg/Saffari–Vaughan plus Huxley's zero density give V(x,H) = o(H²x) for H ≥ x^{1/6+ε}. This is fully
  consistent with ρ₀, because Z = H²x^{2β₀−1} = o(H²x) for every β₀ < 1.
  - Power savings in that error are exactly zero-free strips. With N(σ,T) ≪ T^{c(1−σ)}log^B T, the zero sum is
    ≤ H²x·max_σ (x^{−2}(x/H)^c)^{1−σ}.
  - Near σ = 1 this saves only exp(−c(log x)^{1/3−ε}) (the Vinogradov–Korobov region). That is outcome (b)/(c), never a power.
- **Exact converse (Plancherel)** [PROVED-here; Paley–Wiener in H² of a half-plane is PROVED-classical]. Fix δ > 0 and put
  g(y) = ψ((1+δ)y,χ) − ψ(y,χ). For σ > 1 its Mellin transform is G(s) = −((1+δ)^s − 1)L'/L(s,χ)/s. Suppose
  ∫_x^{2x}|g(y)|² dy ≤ C x^{2β+1} for large x. Then:
  1. ∫_1^∞ |g|² y^{−2σ−1} dy < ∞ for every σ > β.
  2. By Paley–Wiener, G extends to an H² function on Re s > β, in particular holomorphically.
  3. The factor (1+δ)^s − 1 vanishes only on Re s = 0, so L'/L(s,χ) is holomorphic on Re s > β.
  4. Hence L(s,χ) has no zeros with Re s > β.
  - Conversely, the zero-free half-plane Re s > β gives |g| ≪ y^{β+ε} pointwise by the explicit formula.
  - **The mean square in multiplicative intervals is equivalent to ZeroFreeRe(χ, β) up to ε.**
  - For H = x^θ the same holds heuristically: each zero with |γ| ≤ x^{1−θ} enters as H²x^{2β−1}, and x → ∞ reaches every height.

## 5. Positivity (item 4): no Weil/Li-type sign mechanism
- For every K = Σ w(h)e(hα) ≥ 0, the form Σ_h w(h)C(h) = ∫|S|²K ≥ 0 holds **trivially**.
- **The off-line zero adds a positive term** (+H²x^{2β₀−1}); it never produces a negative one. [PROVED-here: by §2 it enters only
  through |T_{ρ₀}|², with weight μ(q)²/φ(q)² ≥ 0 on every arc.]
- Contrast with Weil/Li. There the zeros enter **linearly**: Σ_ρ ĝ(γ_ρ) with g = φ*φ̃. An off-line zero makes ĝ(γ) = |φ̂(γ)|²
  fail, because γ is not real, so the sign carries the information and positivity is equivalent to GRH.
  - Here the zeros are already squared by Plancherel. So the information is in the **size**, not the sign.
  - The only criterion is an *upper* bound ∫|S|²K ≤ (GRH prediction) + O(H²x^{2β−1}). By §4 that is equivalent to ZeroFreeRe β,
    i.e. outcome (e): a reformulation.
- To get a linear (sign-carrying) appearance of ρ₀, one must pair S with something that has a main term on the μ(q) ≠ 0 arcs.
  For χ₋₄ itself nothing does (§2). Twisting by ψ₀ brings back the one-point sum ψ(x,χ), which is §1, type A.
- **General weights.** A K with mass at a/q, q ≥ 2 (for example w(h) = 1_{q|h}) adds the arcs a/q, which carry L(s,χψ̄) for all
  ψ mod q with nonnegative weights |τ(ψ)|²/φ(q)². This diagonalisation needs K(a/q+η) to be independent of a (a coprime to
  q), which holds e.g. for w = 1_{q|h}; for general K the weights are a Hermitian form in ψ, not a diagonal one.
  - So weighted correlations are nonnegative mixtures of mean squares of L'/L over a family, and bounding them requires
    quasi-GRH for the **whole family**.
  - That is stronger, not weaker: the "fixed nonnegative mixtures" loophole, dead in §8.1 of the candidates note.
  - [PROVED-classical] The unconditional large-sieve, Bombieri–Vinogradov and Matomäki–Radziwiłł–Tao-type averaged-correlation
    results [from memory: MRT 2019 gives log savings for H ≥ x^{8/33+ε}] save only powers of log. The term x^{2β₀−1}/x is
    invisible to them.

## 6. The minimal estimate that would exclude β₀ > β
Fix β ∈ (1/2, 1). The weakest correlation-type statement that this dictionary shows sufficient is
  (MS_β): ∫_x^{2x}|ψ((1+δ)y,χ) − ψ(y,χ)|² dy ≪ x^{2β+1}
for one fixed δ > 0 and all large x (multiplicative windows). Expanding the square, this is a correlation sum of Λχ with
shifts 0 < h ≤ δn (shift length proportional to n). **The Plancherel proof of §4 is for this multiplicative form.**
- It is *not* identical to the Fejér fixed-window form Σ_{|h|<δx}(δx−|h|) Σ_{n≤x} Λχ(n)Λχ(n+h) (S1 3.1(ii)), which is
  Σ_m|ψ(m+δx,χ) − ψ(m,χ)|² for the sequence truncated at x: constant windows H = δx, plus the diagonal HΣΛ². The Fejér
  form ≈ the multiplicative form up to ε via Saffari–Vaughan averaging over δ [COND].
- With shift length H = x^θ, the analogue is V(x,H) ≪ Hx^{1+ε} + H²x^{2β−1+ε} [heuristic form].
- Comparison with type A, (A_β): ψ(y,χ) ≤ C y^β.
  - (A_β) ⇒ ZeroFreeRe β ⇒ (MS_{β+ε}), and (MS_β) ⇒ ZeroFreeRe β ⇒ (A_{β+ε}). **They are equivalent up to ε.**
  - Formally, the two-sided pointwise bound implies both. Neither one-sided (A_β) nor (MS_β) implies the other without an ε loss
    [COND: not proved here].
  - An individual-h asymptotic C(h) = ε(h)𝔖(h)x + O(x^{2β−1}) is **strictly stronger** (it contains a twin-prime asymptotic),
    and it needs a power saving x^{2−2β} ≥ x^{1/2} for β ≤ 3/4.
- Controls:
  - (MS_β) fails for DH, whose zeros have Re > 1/2, and for the O7 fake χ, whose branch zeros sit at β. Both are as required, but
    only because (MS_β) is equivalent to zero-freeness.
  - With H ≍ δx the Fejér kernel localises at α ∈ ℤ, so it sees only the q = 1 arc: **no additive structure is used**. The O7
    objection therefore applies verbatim to any proof that bounds only this arc.
  - Beurling systems have no shifts, so the statement is undefined there. That escape is formal only: the content is multiplicative.

## 7. Falsifiable numerical predictions (χ₋₄, x ≤ 10⁷; planted zero ρ₀ = β₀ + 6.0209i)
Planted ("prime-planted") model: f̃(n) = Λχ₋₄(n) + Λ(n)1_{n odd}·b(n), with b as in the Setup. Then Σ_{n≤y} f̃ ≈ ψ(y,χ) + ∫^y b.
- **P1 (variance threshold).** V_planted(x,H) − V_true(x,H) = H²Z₁(x)(1 ± 10%) for H ≤ x/60.
  - Z₁ is the closed form in §3; its oscillating part has relative size (2β₀−1)/|2ρ₀−1| ≈ 4% at β₀ = 3/4.
  - The cross term 2Σ A_true·A_b is ≤ 10% of it.
  - Crossover at x = 10⁷, where V_planted = 2V_true: H* ≈ 10² (β₀ = 0.9), H* ≈ 5·10³ (β₀ = 0.75), H* ≈ 1.5·10⁵ (β₀ = 0.6).
  - V_true/(Hx log(x/H)) should stay in a band of width < 2× for 10² ≤ H ≤ 10⁵ [CONJ].
- **P2 (sign pattern of individual shifts).** At x = 10⁷, β₀ = 0.9: ΔC(h) := C_planted(h) − C_true(h) ≈ 𝔖(h)Z₁(x) ≈ 𝔖(h)·1.0·10⁶.
  - It is positive for every even h, ≈ 0 for odd h, and ΔC(2) : ΔC(4) : ΔC(6) ≈ 1 : 1 : 2, following 𝔖.
  - C_true(h) ≈ ε(h)𝔖(h)x alternates in sign, with C_true(2)/C_true(4) ≈ −1.
  - Linear cross terms ≲ x^{β₀−1/2+ε} ≈ 10³.
  - A failure of the ratio pattern or of the sign independence would falsify the §2 disjointness lemma.
- **Erratum (after the S3 prediction checks, S5 "## S3 prediction checks").** The P1/P2 constants above are corrected by S5
  and should not be used as stated: the "±10% for H ≤ x/60", "cross term ≤ 10% at β₀ = 0.6", "linear cross terms ≲ 10³" and
  "H* ≈ 1.5·10⁵" figures were refuted. The corrections are: (i) the h = 0 diagonal contributes (log x − 1)HZ₁, which was
  missing from P1; (ii) the H²Z₁ form fails at large H (window failure), so P1 holds only for small H; (iii) the cross term
  carries a missing log x factor. Moreover **γ₀ = 6.0209 is the first true ordinate of L(s,χ₋₄)**, so the planted zero at
  β₀ = 0.6 interferes with a true zero and spoils the β₀ = 0.6 test; it should be rerun with a non-coincident ordinate,
  e.g. γ₀ = 8.
- **P3 (no power growth in the true data; Plancherel criterion).** Let R(x) = ∫_x^{2x}|ψ(1.1y,χ) − ψ(y,χ)|² dy / x².
  - On true data, R should show no power trend for x ∈ [10⁵, 10⁷]: a log-log slope |s| < 0.1 (GRH level ≍ const·log²-type).
  - The planted data should show slope ≈ 2β₀ − 1 (0.5 at β₀ = 0.75; 0.8 at β₀ = 0.9).
  - A fit that cannot distinguish the slopes 0 and 2β₀−1 at x = 10⁷ means the finite range is too short, and that should be
    reported as such.

## VERDICT
**Negative: correlations are a reformulation, not an input.** Through the circle method, an off-line zero ρ₀ of L(s,χ₋₄) lives only
on the major arcs a/q with μ(q) ≠ 0, with weight μ(q)/φ(q). Those arcs are disjoint from the main-term arcs (4 | q), so the zero
enters every shifted-correlation statistic quadratically and positively. Its size is x^{2β₀−1} per shift and H²x^{2β₀−1} in the
Fejér average, against the backgrounds x and Hx log x respectively.
- Consequently:
  - positivity of ∫|S|²K is automatic, so there is no Weil/Li-type sign criterion;
  - every usable statement is an upper bound with power saving x^{2−2β} on major-arc quantities;
  - by Plancherel–Paley–Wiener, the minimal such bound (MS_β) is equivalent, up to ε, to ZeroFreeRe(χ, β), and hence to the
    closed type A one-sided bound ψ(y,χ) ≤ Cy^β;
  - individual-h asymptotics are strictly stronger still (parity barrier, and blind to β₀ ≤ 3/4 at the square-root error);
  - nonnegative weights at other rationals only add twists, so they are stronger, not weaker.
- The unconditional power savings that exist are minor-arc bounds, which are provably blind to ρ₀ (§2). The major-arc results save
  only powers of log (outcomes (b)/(c)).
- The route fails for DH and O7 only because it is equivalent to zero-freeness, not through any additive mechanism: the Fejér
  kernel sees only the q = 1 arc.
- **Status:** correlation estimates with power savings are not a genuinely new input. They are equivalent to type A/E (outcome (e)),
  or stronger.
