# V5 (adversarial, "best shot"): value-distribution mechanisms that might constrain zeros of L(s, χ₋₄)

Strand V5 ([BRIEF](BRIEF.md)); no Lean, no subagents, light numerics. Script: `v5_check.py` (same directory). Log: `/workspace/claude-loop/logs/valdist-v5-littlewood.log`.
All numbers are uncertified floats (python-flint `acb.dirichlet_l`, midpoints only). Literature is cited
from memory unless stated otherwise, and is flagged "(fm)".

**Goal.** Find a value-distribution statement for L = L(s, χ₋₄) that is a genuine zero constraint (Z), is stronger than
zero density (c), and is not ≡ GRH. Try four mechanisms, (a)–(d).

**Verdict (short).** Every mechanism lands in (c), (d) or ≡ GRH; the single obstruction is stated in §0.

## 0. The common obstruction (conclusion-level O8 invariance) [PROVED-here, elementary]

Let R(s) = (s−ρ₀)(s−1+ρ̄₀)/((s−ρ₁)(s−1+ρ̄₁)) be the O8 rational factor. Then R(s+iτ) → 1 uniformly on compact sets
K ⊂ {1/2 < σ < 1} as |τ| → ∞, with R(s+iτ) − 1 = O_K(1/|τ|).

So for f = L·R (O8), the following differ from their L-versions by O(1) in T (O(1/T) for means): the limit law of
log f in ℂ and in H(K); every discrepancy with error ≫ 1/T; universality shift sets (up to a bounded τ-set); a-point
counts N_a(σ₁, σ₂, T); the means (1/T)∫ log|f|.

**Consequence.** Any asymptotic value-distribution conclusion whose error term is not o(1) in absolute count also
holds for an L-like function with one extra planted zero. Such a conclusion cannot exclude any single zero.

A single zero occupies a τ-set of measure ≍ r in every "shift-frequency" statement (r is the disk radius). So a bound
meas{τ ≤ T : bad} ≤ E(T) with E(T) → ∞ is consistent with ≍ E(T)/r zeros. To exclude one zero you need a bounded
exceptional set containing no neighbourhood of τ = 0. That is strong recurrence at τ = 0, which is ≡ GRH (Bagchi; §1).
The only escape is to be non-asymptotic, i.e. an exact identity at finite T: (d).

## 1. Mechanism (a): recurrence plus Rouché

**Attempt.** Suppose ρ₀ = β₀ + iγ₀ with β₀ ∈ (1/2, 1) is a zero. Take a disk D = D(ρ₀, r) ⊂ strip. Suppose there were
≫ T shifts τ ≤ T with max_D |L(s+iτ) − L(s)| < min_{∂D'} |L| for a slightly smaller circle ∂D'. Rouché would then
give a zero in D+iτ for each such τ, hence N(β₀−r, T) ≫ T. That contradicts N(σ, T) = o(T) (Bohr–Landau 1914 (fm)).

**What is unconditional.**
- [CITED: Bohr–Landau / Carlson (fm)] For fixed σ > 1/2, L(σ+it) is B²-almost periodic:
  limsup_T (1/T)∫_0^T |L(σ+it) − D_N(σ+it)|² dt ≪ N^{1−2σ} → 0, with D_N = Σ_{n≤N} χ(n) n^{−s}.
  This follows from the mean-value theorem (Montgomery–Vaughan (fm)).
- Integrate over σ ∈ [β₀−2r, β₀+2r] and use the sub-mean-value property |g(z)|² ≤ (πr²)^{−1}∫_{D(z,r)} |g|² dA. Then
  an area-L² bound becomes a uniform bound on D: for every η > 0,
  meas{τ ≤ T : max_{D+iτ} |L − P_N| ≥ η} ≤ C_r N^{1−2(β₀−2r)} T / η² + o(T).
  Here P_N is the truncated Euler product, which has no zeros. (One can pass from D_N to P_N by a mollifier or by a
  log-mean-square bound; a routine step, (fm).)
- [CITED: Bohr–Jessen, Bagchi 1981 (fm)] log P_N(·+iτ) on D converges in law, over τ, to the random Euler product.
  The law puts little mass on {min_D |P_N| < 2η}; call that mass Φ_N(η) → 0 as η → 0, uniformly in N.

**What this gives.** Combine the two bounds with Rouché (|L − P_N| < |P_N| on ∂D ⇒ L has no zero in D):
  meas{τ ≤ T : L has a zero in D+iτ} ≤ T (C N^{1−2σ}/η² + Φ(η)) + o(T).
Let N → ∞, then η → 0: o(T), i.e. N(β₀−r, T) = o(T). Exactly (c) (Bohr–Landau via B²); Jensen in the disk
controls zeros in D+iτ in mean over τ only.

**Where the single zero escapes.** B² closeness is a statement in measure over τ. The good set {τ : L(·+iτ) ≈ P_N(·+iτ)
on D} has density 1 − δ(N, η) but is not known to contain τ = 0 or any neighbourhood of 0.
- The step "L(·) ≈ P_N(·) at the base window" is missing. It is precisely the statement that L|_D is in the support of
  the random model, i.e. zero-free on D.
- [CITED: Bagchi 1981/82 (fm)] L(s,χ) is strongly recurrent (for all K, ε: lower density of
  {τ : max_K |L(s+iτ) − L(s)| < ε} > 0) ⟺ GRH for χ. **[REFORMULATION ≡ GRH].**
- [CITED: Voronin 1975 (fm)] Universality approximates only non-vanishing targets f. The non-vanishing hypothesis is
  forced: approximating a target with a zero on a positive-density τ-set would contradict (c) by the same Rouché
  argument. Universality and density are therefore the same theorem read in two directions, and neither reaches τ = 0.

**Effective versions.** With Montgomery–Vaughan and Selberg-type mollifiers the exceptional τ-measure becomes
≪ T^{1−c(σ−1/2)} log T (Selberg 1946 (fm)). It never becomes O(1). Class (c). (Z): yes, but density only.

## 2. Mechanism (b): frequency of small values vs zeros

**Attempt.** A zero ρ with |β − σ| ≤ η forces |L(σ+it)| ≤ M_T(|t−γ| + η) for |t−γ| ≤ h, where
M_T = max |L′| on a disk of radius 2h. Unconditionally M_T ≪ T^{(1−σ)/2+ε} by convexity (fm).

So each such zero contributes measure ≥ ε/M_T − η to the set {t ≤ T : |L(σ+it)| < ε}.

**Frequency.** [CITED: Jessen–Wintner 1935, Bohr–Jessen (fm)] (1/T) meas{t ≤ T : |L(σ+it)| < ε} → Φ_σ(ε) = P(|L_rand(σ)| < ε).

The random Euler product never vanishes, and the small-value tail is doubly exponential:
Φ_σ(ε) = exp(−c (log 1/ε)^{1/(1−σ)} (log log 1/ε)^{σ/(1−σ)}(1+o(1))) (Lamzouri-type tails (fm)). Hence Φ_σ(ε) = o(ε^A)
for every A.

**What it gives.**
- Qualitatively: #{ρ : |β−σ| ≤ η, γ ≤ T, well spaced} · ε/M ≤ T Φ(ε) + o(T). This again yields o(T), i.e. (c).
  The qualitative version needs a bounded M, i.e. an average bound on L′, which holds in mean square.
- Effectively, use the LLR discrepancy [CITED: Lamzouri–Lester–Radziwiłł 2019, D_σ(T) ≪ (log T)^{−σ} for the law of
  log ζ(σ+it), 1/2 < σ < 1 fixed (fm)]. The count is then ≲ T (log T)^{−σ} M_T / ε.
  - This is worse than the trivial N(T) ≪ T log T once M_T grows polynomially.
  - Even with M = O(1) it is T/(log T)^σ, far weaker than Ingham's bound T^{3(1−σ)/(2−σ)} log⁵T, Huxley's
    T^{12(1−σ)/5+ε} and Guth–Maynard's T^{30(1−σ)/13+ε} (fm).
- **Circularity.** The LLR and Lamzouri proofs approximate log L by a short Dirichlet polynomial off an exceptional set
  of t. They bound that set with a zero-density estimate N(σ,T) ≪ T^{1−c(σ−1/2)} log T (fm). So the effective version
  consumes a density theorem to output a weaker one.

Verdict: (c), strictly weaker than known density; (N) for a single zero (§0).

## 3. Mechanism (c): Littlewood's lemma and the Bohr–Jessen mean of log|L|

**Identity** [CITED: Littlewood 1924 / Titchmarsh §9.9 (fm); the sign conventions were re-derived here]. For f
holomorphic with f(u) > 0 on the real axis, s₁ large and T not an ordinate:

  ∫_0^T log|f(σ+it)| dt − ∫_0^T log|f(s₁+it)| dt + ∫_σ^{s₁} arg f(u+iT) du = 2π Σ_{β>σ, 0<γ≤T} (β − σ).

For L, the s₁-integral is O(1) and the horizontal integral is O(log T) (fm). Hence
(1/T)∫_0^T log|L(σ+it)| dt = 2π Σ(β−σ)/T + O(log T / T).

**Is "mean of log|L| → 0 for every σ > 1/2" unconditional?** Yes. [CITED: Bohr–Jessen 1932; Borchsenius–Jessen 1948 (fm)]
- The random model has E log|L_rand(σ)| = 0. Each term −log(1 − χ(p)X_p p^{−σ}) has mean 0, and the series
  converges in L¹.
- But weak convergence of the law does not give the mean of the unbounded function log|·|. Uniform integrability
  near the zeros is needed, and Bohr–Jessen supply it with Carlson's density theorem (fm).
- By the identity, the statement is equivalent to Σ_{β>σ,γ≤T}(β−σ) = ∫_σ^1 N(u,T) du = o(T) for all σ > 1/2. That in
  turn is equivalent to N(σ,T) = o(T) for all σ > 1/2.
- So it is **exactly class (c)**. It is the same as row B2 ("Jensen mean of log|F|") of
  `step5-local-s5/l1-majorant-turan.md` §3. Borchsenius–Jessen a-point asymptotics N_a ~ c_a T with c_0 = 0 are the
  same statement for a = 0.

**Best effective rate.** Integrating the density bounds gives
  Σ(β−σ) ≪ ∫_σ^1 T^{A(1−u)+ε} du ≪ T^{A(1−σ)+ε},
with A = 12/5 (Huxley) or A = 30/13 (Guth–Maynard) (fm). An effective Bohr–Jessen mean via LLR gives at best
O(T (log T)^{−σ}), which is weaker, and it is circular (§2).

No rate beats the density estimates, because the identity is two-way: any rate for the mean *is* a rate for
Σ(β−σ), and conversely.

**Single-zero resolution.** One zero at distance β₀−σ changes the mean by 2π(β₀−σ)/T. The error terms are
O(log T / T). So the asymptotic statement, even with a perfect O(log T / T) remainder, allows ≍ log T/(β₀−σ) zeros.

Only evaluating all three integrals *exactly at a given T* detects the zero. That is a finite-window computation
(d), and the numerics below do exactly this.

**Numerics** (`v5_check.py`; T = 100, 300, 500; 16-point Gauss–Legendre on panels of width 0.5; s₁ = 3;
horizontal arg unwrapped from s₁; 58 s CPU). M = (1/T)∫ log|f|. "inferred" = (V − V₁ + H)/2π, the Σ(β−σ)
recovered from the identity.

| f | σ | T | M | BJ-mean prediction | H | inferred Σ(β−σ) | planted Σ(β−σ) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L | 0.60 | 100 / 300 / 500 | −8.9e−4 / −1.9e−4 / +2.0e−4 | 0 | +0.083 / +0.043 / −0.110 | 0.00000 (all) | 0 |
| L | 0.65 | 100 / 300 / 500 | −1.05e−3 / −2.4e−4 / +1.6e−4 | 0 | +0.098 / +0.058 / −0.091 | 0.00000 (all) | 0 |
| L | 0.75 | 100 / 300 / 500 | −1.16e−3 / −3.0e−4 / +1.0e−4 | 0 | +0.109 / +0.078 / −0.060 | 0.00000 (all) | 0 |
| G | 0.60 | 100 / 300 / 500 | 0.15193 / 0.15870 / 0.16177 | (β₀−σ) log 5 = 0.16094 | +1.12 / +0.74 / −0.46 | 2.60000 / 7.70000 / 12.80000 | 2.6 / 7.7 / 12.8 |
| G | 0.65 | 100 / 300 / 500 | 0.07108 / 0.07816 / 0.08127 | 0.08047 | +1.04 / +0.71 / −0.42 | 1.30000 / 3.85001 / 6.40001 | 1.3 / 3.85 / 6.4 |
| G | 0.75 | 100 / 300 / 500 | −8.98e−3 / −2.27e−3 / +7.0e−4 | 0 | +0.88 / +0.65 / −0.35 | 0.00000 / 0.00001 / 0.00001 | 0 |

G = O-FE (p = 5, β₀ = 0.7): planted zeros 0.7 + iπ(2k+1)/log 5; FE partners on Re s = 0.3 do not count.

Observations:
1. The identity closes to about 1e−5 in every row.
   - For L: no zeros with β > 0.6 below T = 500, a finite-window check (d), consistent with verification tables (fm).
   - For G it recovers the planted count (β₀−σ)·#{k : π(2k+1)/log 5 ≤ T} exactly.
2. M_L → 0 like O(1/T). Here |T·M_L| ≤ 0.11 is dominated by the horizontal term H, as Littlewood predicts.
3. M_G → (β₀−σ) log 5 for σ < β₀: linear-in-T growth of ∫ log|G|. This is Jensen's formula for the local factor
   1 + 5^{β₀−s}, whose mean of log|·| is log max(1, 5^{β₀−σ}). So G violates "mean = 0" (and density) through its
   non-Ramanujan local factor alone (the (S5) failure).
   - G satisfies the Bohr–Jessen law *of its own random model*, E log|G_rand(σ)| = (β₀−σ) log 5. So "mean = 0" is a
     local-axiom test, not a global one.
4. A single O8 zero at σ = 0.6 would shift T·M by 2π(β₀−σ) ≈ 0.63 (for β₀ = 0.7). This is comparable to the
   fluctuation of T·M_L (≈ 0.1) plus H. It is visible only because H is computed exactly at the same T: (d).

**Verdict (c):** (Z), exactly density; not stronger, not ≡ GRH.

**Reviewer addition (weighted log|L| integrals on σ = 1/2).** Balazard–Saias–Yor (1999) and Volchkov-type identities (from memory) express a weighted integral of log|L(1/2+it)| as Σ_{β>1/2} log|ρ/(1−ρ)| (up to normalisation), so its vanishing is [REFORMULATION ≡ GRH]; evaluating it numerically gives only a finite window (d).

## 4. Mechanism (d): value distribution on σ = 1/2, and the Pick / Landau positivity input

The missing input (`lessons/step5-lessons-from-published-proof.md` §1–2) is one of the following:
- (i) a nonnegative-coefficient Dirichlet series with a one-sided upper bound ≤ x^{β−1} on its prime sum (Landau's
  one-sided criterion);
- (ii) a positivity source for the Pick form. PickHypF asks for log-convexity of 𝓒ᴱ(α) = (1/2π)∫ |H(1−α+iy)|² dy,
  where H = Γ(s+1)·dslope(1/L(1−2s)), i.e. 1/L on Re = 2α−1 with Gamma weight e^{−π|y|}.

Candidates:
- **Selberg CLT** [CITED: Selberg 1946; for L(s,χ) (fm)]. log L(1/2+it)/√(½ log log T) → a standard complex Gaussian.
  - Symmetric law: no one-sided bias, no pointwise-in-x statement. Via Plancherel, vertical laws translate into laws for prime sums averaged in x. The full mean square of ψ(x,χ) is
    already ≡ "no zeros with β > θ" (F4.3, (e)); laws without rate are weaker. (N).
- **Positive proportion of sign changes of Z / zeros on the line** (Selberg, Levinson–Conrey). This is rejected
  outcome (c); cite F2.
- **Bohr–Jessen law of 1/L on σ' = 2α−1.** E|1/L_rand(σ')|² = Σ |μχ(n)|² n^{−2σ'} < ∞.
  - But 𝓒ᴱ is a Gamma-weighted, essentially *local* (|y| ≲ 1) integral. The contribution of |y| > Y is
    ≤ e^{−πY} × (mean square), and a limit law in t says nothing about the finite window where the weight lives.
  - Conversely, at a zero the Pick defect comes from residues 1/L′(ρ) with no sign (`transfer_assessment.md` §1).
    A limit law cannot give a sign to an individual residue (§0).
- **B²/Bochner positive-definiteness** of the vertical autocorrelation. This is already BLIND (`bochner_pd.md`; cite
  only).
  - The only positivity value distribution supplies is |·|² (mean squares, Parseval). That is exactly the positivity
    `CountertermPickZeroFree.lean` already uses to the right of a zero-free abscissa. It is a *symptom* of a zero-free
    region, not a source of one.
- **One-sided large-value results** (resonance method: Montgomery, Soundararajan, Aistleitner, Bondarenko–Seip (fm)).
  They give lower bounds max|L| ≥ exp(c√(log T/log log T)) on σ = 1/2, or ≥ exp(c (log T)^{1−σ}/log log T) on
  σ ∈ (1/2, 1).
  - Large values only. Zeros make |L| small, and large-value theorems are consistent with any zero set (O8, O-FE, DH all have the same
    large values up to constants). (N).

Verdict (d): (N). No value-distribution theorem supplies nonnegative weights or a one-sided pointwise bound of the
Landau type. All its positivity is quadratic and in mean.

## 5. Control table

"holds" = the statement is true for the control, so it cannot separate it. "fails" = the statement is violated by the
control.

| Mechanism / statement | DH | O7 | O8 / O8′ / O8c | O8″ (line) | O-FE | Beurling (DMV/BDV) | Class |
| --- | --- | --- | --- | --- | --- | --- | --- |
| (a) B² + Rouché: meas{τ : zero in D+iτ} = o(T) | fails (≍ T zeros) | n/a (no continuation/growth) | **holds** (§0) | fails | fails (line Re = β₀) | holds (zeros sparse, near 1) (fm) | (c) |
| (a′) strong recurrence at τ = 0 (Bagchi) | holds (DH strongly universal, V1 T3) | n/a | fails (via BL) | ⟺ GRH(χ₋₄) (planted line recurs, V1 §2) | ⟺ GRH(χ₋₄) (V1 §2) | fails iff a zero lies in S | ≡ GRH |
| (a″) Voronin universality (non-vanishing targets) | holds? (DH is universal (fm)) | n/a | holds | holds | holds (non-vanishing targets) | n/a | (N) |
| (b) small-value frequency Φ_σ(ε), LLR discrepancy | fails (random model vanishes) | n/a | **holds** | fails | fails at σ = β₀ (local factor 1+X) | n/a | (c), weaker than density |
| (c) mean (1/T)∫log\|f\| → 0 (⟺ Σ(β−σ) = o(T)) | fails | n/a | **holds** (shift 2π(β₀−σ)/T) | fails | **fails, numerically**: M_G → (β₀−σ) log 5, e.g. 0.1618 vs 0.1609 | holds | (c) = row B2 |
| (c′) exact Littlewood identity at a given T | detects | detects | **detects** (inferred Σ jumps by β₀−σ) | detects | detects (inferred = planted to 1e−5) | detects | (d) |
| (d) Selberg CLT, Z-sign proportion, large values | holds / (c) | n/a | holds | holds | holds | n/a | (N) or (c) |
| (d′) quadratic/B² positivity for Pick | — | — | holds | — | holds | — | BLIND (cite) |

No row both fails for O8/O8′/O8c and is asymptotic. The only rows that see a single planted zero are (a′) (≡ GRH)
and (c′) (finite window, (d)).

## 6. Verdict

**NEGATIVE.** Every value-distribution mechanism tried adversarially falls into one of three classes:
- (c) zero density: B² recurrence + Rouché, small-value frequency, and the Bohr–Jessen mean via Littlewood's lemma.
  These are strictly no stronger than Ingham/Huxley/Guth–Maynard, and their effective forms use density as input.
- (d) finite window: the exact Littlewood identity at fixed T.
- ≡ GRH: Bagchi strong recurrence.
- (d) of the brief (critical line and positivity) is (N).
The exact escape point is §0. All value-distribution theorems are statements in measure over shifts τ with an
exceptional set of unbounded measure, and a single zero needs only a τ-set of measure ≍ r. Closing the gap requires
the base window τ = 0 to be "typical", and that is GRH.
No hold is needed; stop as instructed.
