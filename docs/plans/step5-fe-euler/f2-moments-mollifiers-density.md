# Step 5 scout F2: moments, mollifiers and zero density (approximate FE × Euler product)

Research-scout note, 1 Jan 2027. Theory only: no Lean change, no numerics, no PR. Citations are **from memory** unless
stated otherwise; exponents and years were not re-checked against the sources.

**Question.** Is there a known unconditional estimate that uses both the Euler product, with unitary local factors at
every prime, and the functional equation (FE) of `L(s,χ)` itself, and that gives a power saving on the Λ/μ side which
constrains zeros with `Re s` bounded away from 1? To count, it must not be a closed type A/B/E one-sided prime-sum bound.
It must also fail for the controls:
- DH (O6): FE, no Euler product;
- O7 (fake χ): Euler product, no FE;
- O8/O8′/O8″/O8c: planted zeros at `β₀ ∈ (1/2,1)`, `|f| ≤ 1`;
- Beurling systems (DMV, BDV).

Strand F2 covers the analytic estimates that pair the approximate FE with the Euler product.

Consequence classes:
- (a) the classical region;
- (b) regions near `Re s = 1` (Vinogradov–Korobov, Deuring–Heilbronn, Halász–Turán);
- (c) zero density;
- (d) a finite certified window;
- (e) equivalent to GRH up to ε, or type A.

"Existence" marks results that produce zeros and exclude none.

## 0. The structural obstruction, stated once

Every theorem in this strand is an **integral over `t ∈ [0,T]`**, or over a family, of a quantity built from `L`: a
power `|L|^{2k}`, `|LM|²` with a mollifier `M`, `log|L|` through Littlewood's lemma, or a count of large values of a
Dirichlet polynomial. It reaches zeros through one of two doors.

1. **Littlewood/Jensen.** `2π ∫_σ^{σ₀} N(u,T) du = ∫_0^T log|L(σ+it)| dt − ∫_0^T log|L(σ₀+it)| dt + O(log T)`.
   A single zero `ρ₀ = β₀ + iγ₀` contributes exactly `2π(β₀ − σ)` to the left side, which is `O(1)`. The right side is
   controlled, at best, to within `T^θ` for some `θ > 0`, or `≍ T/log T` near `σ = 1/2`. So one zero is invisible
   unless the log-integral is known to `O(1)` on a window of bounded height, which is a pointwise statement.
2. **Zero detection.** At a zero, `L·M_X = 1 − Σ_{n>X} b(n) n^{-ρ}`, with `b = (χ) * (μχ·1_{≤X})`, forces a Dirichlet
   polynomial to be `≥ 1/2` at `ρ`. The large-values machinery (Montgomery's method, Huxley, Heath-Brown, Guth–Maynard)
   bounds **how many** well-spaced points can carry such a value. It rests on the mean-value theorem
   `∫_0^T |Σ_{n≤N} a_n n^{-it}|² dt = (T + O(N)) Σ|a_n|²` (Montgomery–Vaughan), whose diagonal term `T·Σ|a_n|²` is
   sharp. The resulting count is `≥ T^{positive}` for every `σ < 1`. To make the count `< 1`, one would need
   `|Σ_{X<n≤Y} b(n)χ(n) n^{-ρ}| < 1/2` **pointwise** at `ρ`. That is square-root cancellation in a μχ-type sum at
   `Re s = β₀`, so it is type A, or (e).

**Monotonicity remark** [PROVED-here, trivial]. `N(σ,T)` is a nondecreasing integer-valued function of `T`. A bound
`N(σ,T) ≤ B(T)` excludes the zero `ρ₀` only if `B(T) < 1` for some `T ≥ |γ₀|`. Every density bound in the literature
has `B(T) → ∞` (it is `≥ T^{c(1−σ)}`). So none of them, however small `c` is, excludes the first, or any single, zero
with `β > 1/2 + δ`: the statement `N(σ,T) = 1` for all `T ≥ T₀` is consistent with all of them. The same holds for
"positive proportion" and "100%" results, since `1/N(T) → 0`.

## 1. Moments and twisted moments (FE through the approximate FE; Euler product only through `d_k`)

| Result | Status | Class |
| --- | --- | --- |
| Hardy–Littlewood (1918): `∫_0^T |ζ(½+it)|² = T log T + (2γ−1−log 2π)T + E(T)`, with `E(T) ≪ T^{1/2} log T` classically, later `T^{27/82+ε}` (Balasubramanian) and `T^{131/416+ε}` (Huxley) [from memory], and the analogue for fixed `χ` mod `q` | [PROVED-lit] | no zero information; (c) via Littlewood's lemma: Bohr–Landau `N(σ,T) = O(T)` |
| Ingham (1926) 4th moment `~ T log⁴T/(2π²)`; Heath-Brown (1979) full main term, `E₂(T) ≪ T^{7/8+ε}`, then Ivić–Motohashi `T^{2/3}`; Motohashi's spectral formula | [PROVED-lit] | (c): it feeds Ingham's density `3(1−σ)/(2−σ)` |
| Heath-Brown (1978) `∫_0^T |ζ(½+it)|^{12} ≪ T² log^{17} T` | [PROVED-lit] | (c): Huxley-type density near `σ = 3/4`; its Dirichlet-L analogue via Huxley's large values |
| Twisted moments: Balasubramanian–Conrey–Heath-Brown (1985) `∫|ζ|²|A|²`, Conrey's mollifier length `θ = 4/7`; twisted 4th moment (Hughes–Young 2010; Bettin–Bui–Li–Radziwiłł 2020) | [PROVED-lit] | input to §2 (existence) and to (c) |
| Conrey–Iwaniec–Soundararajan (2012–13): asymptotic large sieve; 6th moment averaged over `q ≤ Q`, primitive `χ` and `|t| ≤ T`; more than 56% of zeros on the line in the family | [PROVED-lit] | family averages; nothing for a fixed `χ` beyond "exceptions are rare", i.e. (c) in the family |
| Sharp conjectural moments `~ c_k T(log T)^{k²}` (Keating–Snaith, CFKRS) | [CONJ] | — |
| Soundararajan (2009) `≪ T(log T)^{k²+ε}`, Harper (2013) `≪ T(log T)^{k²}` | [COND] on RH | circular |
| Radziwiłł–Soundararajan (2013), Heap–Radziwiłł–Soundararajan (2019) sharp upper bounds for `0 ≤ k ≤ 2`; Heap–Soundararajan (2022) lower bounds for all `k > 0` | [PROVED-lit] unconditional | no zero information |

**Why moments are blind.** On `σ > 1/2`, Carlson's mean-value theorem gives, for any Dirichlet series with polynomial
growth whose mean square is controlled,

`(1/T) ∫_0^T |F(σ+it)|² dt → Σ |f(n)|² n^{-2σ}`.

This is insensitive to the zeros of `F`: it holds for O8′ on `σ > β₀`, and for DH. Moments see zeros only through
`log|L|`, which is door 1, hence only (c).

**Controls.**
- **DH.** It satisfies every moment statement, up to constants. It is a fixed combination of `L(s,χ₅)` and
  `L(s,χ̄₅)`, so upper bounds follow by the triangle inequality. The second moment asymptotic holds with main term
  `((1+κ²)/2)·(4/5)·T log T` [PROVED-here, sketch: the cross terms `∫ L(χ₅) L̄(χ̄₅)` have diagonal `T·Σ χ₅²(n)/n`, which is `O(T)`
  because `χ₅² ≠ χ₀`, so it does not reach the `T log T` main term]. So **moments fail the DH test**: they cannot separate a function with off-line zeros.
- **O8′.** Its moments on `σ > β₀` are as above, and the planted zero is invisible. Moments on `σ = 1/2` are not
  unconditionally available, because `1/ζ_K(3/2 − β₀ + it)` is in the strip. That is a failure of the method, not a
  contradiction.

## 2. Mollified moments and positive proportion on the line (Selberg, Levinson, Conrey)

| Result | Status |
| --- | --- |
| Hardy (1914): infinitely many zeros on the line; Hardy–Littlewood (1921): `N₀(T) ≫ T` | [PROVED-lit] |
| Selberg (1942): `N₀(T) ≫ T log T` (positive proportion), mollifier `Σ_{n≤X} α(n) n^{-s}` with `α` a smoothed μ, i.e. the Euler product; FE through Hardy's `Z` being real | [PROVED-lit] |
| Levinson (1974) `≥ 1/3`; Conrey (1989) `≥ 2/5`; Bui–Conrey–Young (2011) `≥ 41.05%`; Feng; Pratt–Robles–Zaharescu–Zeindler (2020) `> 5/12` | [PROVED-lit] |
| Fixed Dirichlet `L`: positive proportion (Selberg's method; Levinson-type constants for fixed `χ`, various authors) | [PROVED-lit, from memory] |
| 100% on the line | [CONJ]; Bombieri–Hejhal-type arguments are [COND] |

This is the one strand where **both** structures enter essentially:
- the FE makes `Z(t)` (or `e^{iθ}L` for fixed `χ`) real on the line, so sign changes count zeros on the line; Levinson
  uses the FE to write `L = (stuff)·(G + Ḡ)`, with `G` built from `L + L'/(log)` terms;
- the Euler product makes the mollifier `M ≈ 1/L` have bounded, μ-type coefficients, so `∫|LM|² ≈ T` and not `T log T`.

**Consequence: "existence".** The conclusion is a **lower bound on zeros on the line**. Since
`N(T) = N₀(T) + N_off(T)`, it gives `N_off(T) ≤ (1 − κ) N(T)`, where `κ` is the proportion. That is weaker than
Bohr–Landau/Selberg density (§3), because it does not even force `N_off = o(N)`. It never excludes a single zero
(monotonicity remark). A Levinson-type argument that reaches 100% would still allow `N_off(T) = o(T log T)`.

**Controls.**
- **DH.** Selberg announced (Amalfi 1989, from memory) that linear combinations with a common FE, DH included, have
  a positive proportion of zeros on the line. His method mollifies each constituent separately. So the conclusion
  holds for DH, which has `≫ T` zeros with `σ > 1` (Davenport–Heilbronn 1936) and, from memory, `≫ T` zeros in every
  strip `1/2 < σ₁ < σ < σ₂ < 1` (Voronin; Karatsuba). So **positive proportion fails the DH test**.
- **O7 and O8′.** They have no FE, so "the critical line" and `Z(t)` are undefined. The method does not apply, and
  the conclusion is vacuous. Nothing transfers to a single planted zero.

## 3. Zero-density theorems

| Result | Status | Class |
| --- | --- | --- |
| Bohr–Landau (1914): `N(σ,T) = O(T)` for `σ > 1/2`, so almost all zeros lie in `|β − 1/2| < ε` | [PROVED-lit] | (c) |
| Carlson (1920): `N(σ,T) ≪ T^{4σ(1−σ)+ε}`; Ingham (1940): `≪ T^{3(1−σ)/(2−σ)} log⁵T` (2nd and 4th moments + mollifier) | [PROVED-lit] | (c) |
| Selberg (1946): `N(σ,T) ≪ T^{1 − (σ−1/2)/4} log T`, uniformly for `σ ≥ 1/2` (mollified, near the line) | [PROVED-lit] | (c); gives `N_off(σ = 1/2 + Φ/log T) = o(N(T))` |
| Montgomery (1969, 1971): large-values method; Halász–Turán (1969): density hypothesis (DH-exp) near `σ = 1`, `N ≪ T^{c(1−σ)^{3/2}}` | [PROVED-lit] | (c), (b) |
| Huxley (1972): `N(σ,T) ≪ T^{12(1−σ)/5+ε}`; Jutila (1977): the density hypothesis `N ≪ T^{2(1−σ)+ε}` for `σ ≥ 11/14`; Heath-Brown (1979) also `σ ≥ 11/14`; Bourgain (2000) `σ ≥ 25/32` | [PROVED-lit] | (c) |
| Guth–Maynard (2024): `N(σ,T) ≪ T^{30(1−σ)/13+ε}` (new large-values estimate) | [PROVED-lit] | (c) |
| Hybrid and family versions: `Σ_{q≤Q} Σ_χ N(σ,T,χ) ≪ (Q²T)^{c(1−σ)+ε}` (Montgomery, Huxley, Jutila, Guth–Maynard extensions) | [PROVED-lit] | (c) in the family |
| Density hypothesis `N(σ,T) ≪ T^{2(1−σ)+ε}` for all `σ` | [CONJ] (it follows from Lindelöf) | (c) |

**Where the two structures enter.**
- FE: the approximate FE, or convexity and subconvexity, bounds `|L(1/2+it)|` and its moments. This supplies the
  `T`-aspect input on the left line of the rectangle, or the `ζ`-value large-values estimates (the `|ζ|^{12}` route
  of Huxley).
- Euler product: the mollifier `M_X = Σ_{n≤X} μχ(n) n^{-s}` has bounded coefficients, and `L M_X − 1` has no
  coefficients below `X`. This is exactly the μ-side.

**DH test: passed, a genuine discrimination** [PROVED-here from the listed facts]. For fixed `σ ∈ (1/2, 1)`,
`N_DH(σ,T) ≍ T`:
- the lower bound is the `≫ T` result of §2, from memory;
- the upper bound follows from Littlewood's lemma and the mean square, which is Bohr–Landau. Bohr–Landau uses only
  mean values, so it holds for DH.

So DH **violates** Selberg's `T^{1−(σ−1/2)/4}`, Carlson/Ingham/Huxley/Guth–Maynard and the density hypothesis, each on
the range of `σ` where its bound is `o(T)`: for every `σ ∈ (1/2, 1)` for Selberg and the density hypothesis, but only for
`σ > 7/12` for Huxley (`12(1−σ)/5 < 1` exactly when `σ > 7/12`) and `σ > 17/30` for Guth–Maynard. These theorems really use the
Euler product: the mollifier fails for DH, because `μ_DH` is not bounded (`σ*(1/DH) > 1`). **Bohr–Landau does not
discriminate**, because it holds for DH.

**O7/O8′/O8c/Beurling test: not passed.**
- O8′ and O8c add one planted real zero, or a planted pair, to the zeros of `L(s,χ₋₄)`. So
  `N_F(σ,T) = N_L(σ,T) + O(1)`, and every density **conclusion** holds for them.
- O7 has three branch-type zeros on slit neighbourhoods, so the same is true.
- DMV/BDV Beurling zeta functions have zeros with `β_k → 1` at very sparse heights. That is consistent with any
  `T^{c(1−σ)}` bound. Density theorems of Carlson type for Beurling zeta, under mean-square hypotheses, are in the
  literature (from memory: Révész, Pintz–Révész, around 2021–22), so the conclusion class is not even specific to
  genuine L-functions.
- Consequence: density theorems are (c). They pass DH but fail the planted-zero controls, exactly as required by the
  monotonicity remark.

**Strongest conceivable member.** Take `N(σ,T) ≪_ε T^{ε}` for `σ ≥ 1/2 + δ`, which is stronger than the density
hypothesis. Even this allows one zero, and `T^ε` of them. To exclude a zero, one needs `N(σ,T) = 0`. Via door 2,
that is a pointwise square-root-cancellation bound for a μχ-polynomial at `β₀`, which is type A, or (e).

## 4. Selberg's CLT, the value distribution and `log|L|` near `1/2`

- Selberg (1946; Tsang 1984 for details): `log ζ(1/2+it)/√(½ log log T)` is asymptotically complex Gaussian for
  `t ∈ [T, 2T]`, **unconditionally** [PROVED-lit]. The proof uses:
  - Selberg's approximation `log L(σ+it) ≈ Σ_{p≤x} χ(p)p^{-σ-it}`, which is the Euler product;
  - the FE, for the density near `1/2`;
  - the density theorem of §3, to show that zeros near `σ = 1/2 + 1/log T` are rare.
- Radziwiłł–Soundararajan (2017) gave a short unconditional proof for `log|ζ|`. Fixed-`χ` and family analogues exist.
- Consequence: a distribution in measure over `t`. A zero with `β₀ > 1/2 + δ` changes `log|L|` on a `t`-set of
  measure `O(1)`, which has density 0 in `[T, 2T]`. So the result is (c) at best. It uses a density theorem as
  **input**, so it inherits the DH discrimination but not the single-zero sensitivity.
- Soundararajan's and Harper's moment upper bounds (§1) are [COND] on RH. The unconditional versions for `k ≤ 2`
  are blind, as in §1.

## 5. Zeros of `ζ′` and `L′` (Speiser, Levinson–Montgomery)

- Speiser (1934): RH `⟺` `ζ′` has no zeros in `0 < σ < 1/2` [PROVED-lit].
- Levinson–Montgomery (1974): unconditionally, `N₁⁻(T) = N⁻(T) + O(log T)`, where `N₁⁻` counts zeros of `ζ′` with
  `β′ < 1/2` and `N⁻` counts zeros of `ζ` with `β < 1/2`. Also
  `Σ_{0<γ′≤T} (β′ − 1/2) = (T/2π) log log T + O(T)` [PROVED-lit]. For Dirichlet L, a Speiser-type equivalence
  (Yıldırım, 1990s) is from memory.
- Consequence:
  - the equivalence is a reformulation of RH, so it is (e);
  - the quantitative statements are averaged, (c);
  - Levinson's method uses `ζ′` zeros to lower-bound `N₀`, which is existence.
- Nothing here excludes a single zero. Speiser's proof also uses only the FE, Stirling and the argument principle,
  not the Euler product, so it holds verbatim for DH (from memory; Speiser's argument needs no Euler product). It
  therefore fails the DH test: DH has off-line zeros, so `DH′` has zeros left of `1/2`, consistently.

## 6. Zero-detection polynomials and the explicit-formula view

- Montgomery's zero detector, Huxley's refinement, Heath-Brown's and Jutila's `|ζ|^{12}` and `|ζ|^4` large values,
  Guth–Maynard large values, Halász–Turán power sums: all are door 2, hence (c) and, near 1, (b).
- The Vinogradov–Korobov region uses exponential sums `Σ n^{-it}` and the Euler product near `σ = 1`. It is (b).
- The Turing/Backlund method with Hardy's `Z` and certified computation (Platt for Dirichlet L) is (d).
- The **Weil explicit formula** is *the* exact identity that uses both structures:
  - prime side: `Σ Λχ(n) g(log n)/√n`, the Euler product;
  - archimedean side: the Γ-factor, the FE;
  - zero side: `Σ_ρ ĝ(γ_ρ)`.

  Weil positivity is GRH, so (e). Any unconditional power-saving bound on its prime side for a fixed `χ` is type A.
  FE reflection and theta-kernel positivity are already closed. Every estimate in §§1–5 is, in effect, an averaged
  instance of this identity with a non-sharp prime side.

## 7. The undecided window `[x^{2β₀−1}, x^{β₀})` (from S4 §4)

In S4, the controls disturb `Λχ`/`μχ` correlations **linearly**, by `≍ x^{β₀}`. A genuine zero would do so
**quadratically**, by `≍ x^{2β₀−1}`, in correlation sums. So an unconditional error `E(x)` with
`x^{2β₀−1} ≤ E < x^{β₀}` for the correlations of a fixed `χ` would separate the controls from a genuine off-line zero.

Does any F2 estimate supply such an error?
- **Pointwise prime sums** `ψ(x,χ) − 0`: a zero `ρ₀` gives `Ω±(x^{β₀−ε})` (Landau). So the window is empty for linear
  sums, and any `O(x^θ)` with `θ < 1` is (e) (S4 class 5, §8.1 of the taxonomy). The best unconditional bound is VK:
  `ψ(x,χ) ≪ x·exp(−c(log x)^{3/5}(log log x)^{-1/5})`, which is above every `x^{β₀}`.
- **Short intervals and averages.** Density theorems give the PNT in intervals `[x, x + x^{θ}]` (Huxley
  `θ > 7/12`, Guth–Maynard `θ > 17/30`), and the mean square over `x` in almost all intervals `θ > 1/6` (Selberg and
  Huxley type). In every case the error is `h·exp(−c(log x)^{1/3})`, with `h = x^{θ}`, or a log-power saving relative to the main
  term `h`, **never a power saving**, because the zeros near `Re s = 1` permitted by (b) dominate. A zero at `β₀` shifts
  the count in `[x, x+h]` by only `≍ h·x^{β₀−1}`, far below these errors.
- **Averaged binary correlations** `Σ_{h≤H} |Σ_{n≤x} Λ(n)Λ(n+h) − 𝔖(h)x|²`, for `H ≥ x^{1/3+ε}` (Mikawa;
  Matomäki–Radziwiłł–Tao 2019 for `H ≥ x^{8/33+ε}`): log-power savings only [PROVED-lit, from memory]. Power savings here are
  known only under density-type or GRH-type hypotheses [COND].
- **Mean square of `ψ(x,χ)` over `x`.** By Plancherel, `∫_1^∞ |ψ(x,χ)|² x^{-2σ-1} dx < ∞` holds for every `σ > θ`
  if and only if `L` has no zero with `Re s > θ`. At the boundary `σ = θ` itself it can fail (for example at `σ = 1/2`
  under GRH, since then the mean square of `ψ` is `≍ x`). That is (e).
- Verdict for the window: **no F2 estimate gives an unconditional error inside `[x^{2β₀−1}, x^{β₀})` for the prime sums
  or correlations of a fixed `χ`**. All unconditional errors are the main term times `x^{−o(1)}` (so `x^{1−o(1)}` for the long sums). The window stays undecided, and no
  known technique enters it.

## 8. Control matrix

| Estimate | DH | O7 | O8′ / O8c | Beurling | Class |
| --- | --- | --- | --- | --- | --- |
| Moments, twisted moments, CIS (unconditional) | holds (fails test) | n/a or holds | holds on `σ > β₀` | holds (mean values) | blind; (c) via Littlewood |
| Positive proportion (Selberg/Levinson/Conrey) | holds (Selberg, from memory) | vacuous (no line) | vacuous | vacuous | existence |
| Bohr–Landau `O(T)` | holds | holds | holds | holds | (c) |
| Selberg 1946, Carlson, Ingham, Huxley, Guth–Maynard, density hypothesis ranges | **fails** (`N_DH ≍ T`) | holds (finitely many planted zeros) | **holds** (`+O(1)` zeros) | holds (Révész-type, from memory) | (c) |
| Selberg CLT | holds in spirit (Bombieri–Hejhal framework) | — | — | — | (c) |
| Speiser / Levinson–Montgomery | holds | n/a | n/a | n/a | (e) / (c) |
| Large values, Halász–Turán, VK | — | — | holds | holds | (b), (c) |
| Weil explicit-formula positivity | n/a (no prime side) | n/a (no FE) | n/a | n/a | (e) |

## VERDICT

**NEGATIVE for F2.**

**Consequence classes.**
- Moment and twisted-moment theorems (Hardy–Littlewood, Ingham, Heath-Brown's 12th, BCHB, Hughes–Young, CIS, and the
  unconditional `k ≤ 2` sharp bounds) see zeros only through Littlewood's lemma. That makes them (c), and they are
  satisfied by DH.
- Mollified moments give **existence** (positive proportion on the line) and exclude nothing.
- Zero-density theorems are (c). Near `σ = 1` they are, with Halász–Turán and VK, (b).
- Selberg's CLT is (c). Levinson–Montgomery is (c), and Speiser's equivalence is (e).
- The Soundararajan/Harper bounds are [COND] on RH.
- Turing-type verification with Hardy's `Z` is (d).

**Best partial escape.** The Euler-product-genuine density theorems (Selberg 1946 `T^{1−(σ−1/2)/4}`, Carlson, Ingham,
Huxley, Guth–Maynard) are the only F2 estimates that really use both structures and **fail for DH**, since
`N_DH(σ,T) ≍ T` for `σ ∈ (1/2, 1)`. They are therefore the best candidates so far against O6. But they **hold for O8′,
O8c, O7 and the Beurling systems**, because their conclusions allow any `O(1)`, indeed any `T^{c(1−σ)}`, number of
off-line zeros.

**Why no estimate in this strand can exclude one zero.** `N(σ,T)` is nondecreasing and integer-valued, and every
bound grows with `T`. The large-values mean-value theorem has a sharp diagonal term, so excluding one point needs
pointwise square-root cancellation of a μχ-polynomial at `Re s = β₀`, which is type A, or (e). On the Littlewood
route, one zero weighs `O(1)` against errors of `T^θ`.

**The window.** No F2 estimate gives an unconditional error inside `[x^{2β₀−1}, x^{β₀})` for fixed-`χ` prime sums or
correlations. All known unconditional errors are `x^{1−o(1)}`.

**Candidate that might escape: none.** The only structural lead is negative information: F2 confirms that "Euler
product + FE" is used in the literature **only in averaged (density) form**. An escaping input would have to be a
*localised* density statement, with zero count `< 1` in a box of bounded height at a fixed `σ > 1/2`. That is
pointwise zero-freeness, i.e. type A/(e). Stop; not a hold.
