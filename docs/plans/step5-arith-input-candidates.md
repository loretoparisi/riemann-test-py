# Step 5: the arithmetic input of the published endgame, and candidate inequalities for us

Date: 2026-12-31 (Europe/Rome). Read-only study of `grh-compact/src` (`New/Endgame/*`,
`New/Main.lean`, `Lib/Analytic/Landau/PolarLandau.lean`,
`Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`, `Lib/General/NumberTheory/QuadField.lean`).
I took ideas and structure only. No code was copied.
Labels: **[PROVED]** = proved unconditionally (in Mathlib, our repo, or classically);
**[THEIRS]** = unconditional inside the published proof, not checked by us;
**[COND]** = conditional; **[OPEN]** = open problem, GRH strength.

## 1. Their one-sided criterion (`entireL_ne_zero_of_primeError_le`)

Notation. `L~(s,ξ)` (`entireL`) is `L(s,ξ)` for ξ ≠ 1, and the entire function `(s-1)L(s,1)` for
ξ = 1 (Mathlib `LFunctionTrivChar₁`). For a prime d, `χ_d(n) = (n/d)` is the Legendre symbol
(`chiK`). For d ≡ 7 mod 8 and odd n, reciprocity gives `(n/d) = (-d/n)`, and `(2/d) = 1`. So χ_d
is the Kronecker character of Q(√-d), i.e. it is -1 on inert primes. `ξχ_d` (`quadTwist`) is a
character mod Md.

- Coefficients (`lambdaClass`): λ(ν) = 1_{ν≡1 (M)} · Λ(ν) · (1 − χ_d(ν)), with 0 ≤ λ(ν) ≤ 2 log ν.
  - The weight is 2Λ on inert prime powers ≡ 1 mod M, Λ(d) on the ramified prime, and 0 on split
    primes. It is a weighted count of **non-split** primes ≡ 1 mod M in Q(√-d).
- Dirichlet series: Σ λ(ν)ν^{-s} = φ(M)^{-1} Σ_{ξ mod M} ( −L'/L(s,ξ) + L'/L(s,ξχ_d) ).
- Normalisation (`primeError`):
  R(x) = Σ_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − κ, where κ = Re 𝓛(1) and
  𝓛(s) = (Σ_ξ (L~'/L~(s,ξχ_d) − L~'/L~(s,ξ)) − 1)/φ(M) (`logDerivMean`).
  Write S(t) = Σ_{ν≤t} λ(ν) and e(t) = S(t) − t/φ(M). Then exactly
  R(x) = ∫_1^x e(t) t^{-2} dt − κ, and κ is the constant for which R → 0. So
  **R(x) = −∫_x^∞ e(t) t^{-2} dt**: R is minus a smoothed *tail* of the error term.
- Laplace form (`isPolar_primeError`, needs d ≡ 7 mod 8 and gcd(M,d) = 1): E(v) = R(e^v) has
  Φ(s) = ∫_0^∞ E(v)e^{(1−s)v} dv = (𝓛(s)/s − κ)/(s − 1) for Re s > 2.
  - Φ has no pole at 1 and has simple poles in Re > 0.
  - The residue at ρ is r(ρ) = Σ_ξ (ord_ρ L~(ξ) − ord_ρ L~(ξχ_d)) / (φ(M) ρ(1−ρ)).
- Landau lemma used (`IsPolar.landau`, Widder / Montgomery–Vaughan Lemma 15.1): suppose E is
  polar, β > 0, Re r(x) ≥ 0 for all real x > β, and E(v) ≤ e^{(β−1)v} for large v. Then
  r(ρ) = 0 whenever Re ρ > β.
  - Proof idea: K e^{βv} − E(v)e^v ≥ 0, so it is a nonnegative measure, and its transform has a
    real singularity at its abscissa.
  - The positivity comes from the **one-sided bound itself**, not from λ ≥ 0. The bound λ ≥ 0 only
    gives the growth bound |E| ≤ C e^v.
- **Criterion.** Let β > 1/2, and let a be a unit mod M such that every prime d ≡ a (M) is
  ≡ 7 mod 8 and coprime to M. Suppose that **for every such d**, R_{d,M}(x) ≤ x^{β−1} for all
  large x. Then L~(ρ,χ) ≠ 0 for every χ mod M and every Re ρ > β.
  - In count language: ∫_x^∞ (S(t) − t/φ(M)) t^{-2} dt ≥ −x^{β−1}. This is a smoothed **lower**
    bound on non-split primes ≡ 1 mod M.
- Proof:
  1. Fix ρ. Pick d ≡ a such that **every twist L~(s,ξχ_d), ξ mod M, is zero-free on the half-strip
     Re s ≥ β, |Im s| ≤ |Im ρ|**. This is the "twist" lemma of §4.
  2. Real points x > β: for x ≥ 1, no L vanishes, so r(x) = 0. For x ∈ (β,1), the twists have no
     real zeros, so r(x) = Σ ord_x L~(ξ)/(φ x(1−x)) ≥ 0. So Landau applies.
  3. Landau gives r(ρ) = 0, i.e. Σ_ξ ord_ρ L(ξ) = Σ_ξ ord_ρ L(ξχ_d). The right side is 0 by step 1,
     so the left side is 0 and L(ρ,χ) ≠ 0.
- Hypotheses about zeros of the twist:
  - real zeros in (β,1), which have the wrong sign for Landau;
  - the point ρ itself, which is needed to break the cancellation in "net order = 0".
- Consumption (`New/Main.lean`):
  - Take M = N₀ = 18480·q and a = 9240q − 1 (a² ≡ 1, a ≡ 7 mod 8). Inducing χ mod q to mod N₀ keeps
    its zeros.
  - `eventually_primeError_le_rpow` gives R_{d,N₀}(x) ≤ x^{8ε−1/2}, so β = 1/2 + 8ε. That bound comes
    from (⋆) `m·rem ≤ log²b·budget` together with `remainder_eq`:
    rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R_1(x₁)).
  - `IsPolar.exists_window_sub_mul_le` (§2) picks log x₁ ∈ [t,t²], t = 10⁶ log x, with
    R_{N₀}(x₁) − (#tops/#thick)·R_1(x₁) ≤ e^{−t}. This kills the second scale.
  - So the endgame consumes **only an upper bound on R**. The saving x^{-1/2} is 1/m with m ≈ √x
    theta lifts.

## 2. What is elementary or unconditional, and our cost to formalise it

Effort is for our style (not golfed), in our setting (`DirichletCharacter ℂ N`, Mathlib
`LFunction`).

| Ingredient | Status | Our effort |
|---|---|---|
| λ ≥ 0, λ ≤ 2 log ν; exact identity R = finite sum (`primeError_eq_sum`) | [PROVED], trivial | < 100 lines |
| Dirichlet series of λ via `LSeries_twist_vonMangoldt_eq` and orthogonality of characters | [PROVED] (Mathlib) | about 150 lines |
| Landau for Laplace transforms of a one-signed function, with simple poles of nonneg residue (`IsPolar.landau`) | [PROVED] classical; theirs is 136 dense lines on Mathlib `complexMGF` / `integrableExpSet` | 300–500 lines. **Feasible, and the most useful next piece** (see §3, gap G1) |
| Polarity of R (`isPolar_primeError`): Laplace transform equals (𝓛/s − κ)/(s−1), meromorphic, residue = orders | [PROVED] classical | 400–700 lines (logDeriv residue = `analyticOrderNatAt`, Laplace of a step sum). Borderline |
| Two-scale window (`exists_window_sub_mul_le`, a moment method with k ≈ t²/9) | [PROVED] elementary | 250–400 lines. Only needed to consume (⋆), not for the criterion |
| Twist zero-free half-strip for some d ≡ a (`exists_entireL_quadTwist_ne_zero`, Jutila zero density) | [PROVED] classical (Jutila 1975); [THEIRS] in Lean | Not < 500 lines. It needs Pólya–Vinogradov, Mellin of Gaussian theta, three lines (Mathlib has `Hadamard`), a mean square of Jacobi sums, and Σ_{p≡a} 1/p = ∞ (Mathlib `PrimesInAP`). Theirs is about 650 dense lines; for us 2000+ |
| (⋆), i.e. R ≤ x^{8ε−1/2}: theta lifts, heights, product formula, Selmer, Katz | [THEIRS], about 100k LOC | Out of scope; this is the whole proof |

Conclusion: the full analytic criterion ("upper bound on R for all d in class ⇒ GRH mod M") is
classical and formalisable. The Jutila step is the expensive one. None of it supplies the
arithmetic input. The only source of the input is (⋆).

## 3. Candidate inequalities S(x) := Σ_{n≤x} c_n ≤ M(x) + C x^β, with c ≥ 0

**Gap G1 in our tooling.** Our Landau theorems (`LandauZeroFree`, `LandauPartialSum`) need
coefficientwise one-sidedness: a ≥ 0, or b ≤ h. A bound S(x) ≤ M(x) + Cx^β makes the *summatory
function* f(x) = M(x) + Cx^β − S(x) ≥ 0, not the coefficients.
- What we need is the Mellin version: f ≥ 0 measurable with polynomial growth, and
  F(s) = ∫_1^∞ f(x)x^{−s−1} dx = C/(s−β) + M̂(s) − LSeries c(s)/s continues holomorphically along
  the real ray (β,∞). Then F is holomorphic on Re > β.
- Every candidate below needs this lemma (or the version with poles). It is [PROVED] classically,
  for about 300–500 lines.

Sign rule (from F above). Zeros of a factor whose log-derivative enters LSeries c with a minus
sign are **detected**. Zeros of a factor with a plus sign give poles of F with negative residue.
- On the real axis these are automatically impossible.
- Off the axis they can **cancel** detected zeros.
- Real zeros of detected factors must be excluded by hypothesis: an upper bound cannot see them,
  since −x^{β₀}/β₀ < 0.

**A. Split primes, real χ** (our setting; the best fit for χ₋₄).
- c_n = Λ(n)(1 + χ(n)) ≥ 0, M(x) = x, Σ c_n n^{-s} = −ζ'/ζ − L'/L(χ) = −ζ_K'/ζ_K.
- Statement: ψ(x) + ψ(x,χ) ≤ x + C x^β.
- [COND] Suppose ζ(σ)L(σ,χ) ≠ 0 on (β,1). Then the bound implies that ζ(s)L(s,χ) has no zero on
  Re > β, so ZeroFreeRe χ β. Conversely, zero-freeness on Re > β gives the bound for every β' > β.
- For χ = χ₋₄ the real-zero hypothesis is [PROVED] classically (§4): L(σ,χ₋₄) > 0, and ζ(σ) < 0
  on (0,1) by η(σ) = (1 − 2^{1−σ})ζ(σ) > 0.
- Equivalent to quasi-RH for ζ_{Q(i)} at β. [OPEN] for every β < 1. Only zero-free *regions*
  near σ = 1 are known.

**A'. Complex χ.**
- c_n = Λ(n)(2 + χ(n) + χ̄(n)) = Λ(n)·2(1 + Re χ(n)) ≥ 0, M(x) = 2x, F = −(ζ²L(χ)L(χ̄))'/(·).
- [COND] Given no real zeros of L(·,χ) in (β,1), the bound implies ZeroFreeRe χ β. [OPEN].

**B. Non-split primes.**
- c_n = Λ(n)(1 − χ(n)) (χ real), Σ c_n n^{-s} = −ζ'/ζ + L'/L(χ).
- Upper bound ψ(x) − ψ(x,χ) ≤ x + Cx^β, plus ζ(σ) ≠ 0 on (β,1), implies only
  **ord_ρ ζ = ord_ρ L(χ) for all Re ρ > β**: the zeros coincide with multiplicity. Real zeros of
  L(χ) are excluded automatically, so this kills Siegel zeros.
- It does **not** give zero-freeness. Breaking the cancellation needs a zero-free twist at ρ,
  which is exactly why the published proof varies d and uses Jutila. [OPEN].
- The lower bound ψ(x) − ψ(x,χ) ≥ x − Cx^β with L(σ,χ) ≠ 0 on (β,1) gives the same conclusion.
  This is their sign with M = 1.

**B-mult. Multiplicative non-split weights.**
- c = 1 * (μχ), real χ. Then c(p^k) = 1 − χ(p) ∈ {0,1,2}, so c ≥ 0, and LSeries c = ζ(s)/L(s,χ).
  Here c(n) = 2^{#inert p | n} if no split prime divides n, else 0.
- This fits our existing `LFunction · LSeries c = G` with G = ζ (times (s−1) to remove the pole).
- [COND] S(x) ≤ x/L(1,χ) + Cx^β implies that ζ/L(χ) is holomorphic on Re > β, i.e. the zeros of
  L(χ) are contained in the zeros of ζ (with multiplicity). It does not give ZeroFreeRe on its own.
  [OPEN].

**C. One residue class 1 mod q** (cyclotomic Dedekind zeta).
- c_n = Λ(n) 1_{n≡1 (q)}, M(x) = x/φ(q), series = −φ(q)^{-1} Σ_ξ L'/L(ξ).
- Given no real zeros of any real ξ mod q on (β,1), the bound implies that every L(·,ξ) mod q is
  zero-free on Re > β. [OPEN].
- Real zeros are [PROVED] absent only for small q, by computation or alternating series. Siegel
  zeros are not excluded in general.
- For other classes a ≢ 1 the residues carry the weights ξ̄(a), which have no fixed sign. A
  one-sided bound then gives nothing in general.

**D. Trivial and unconditional ones** (useless).
- c = 1 * χ₋₄ = r₂(n)/4 gives S(x) = (π/4)x + O(x^{131/416+ε}) (Gauss circle / Huxley). This is
  [PROVED] with β < 1/2.
- Landau then only gives "ζ(s)L(s,χ₋₄) is holomorphic on Re > β apart from s = 1", which we
  already know. It carries no information about zeros: no log-derivative, no division by L.
- Any c whose LSeries is a *product* of L-functions behaves the same way.
- A bound that does carry information about zeros needs L in a denominator or in a
  log-derivative. For those, every known bound is [OPEN] for β < 1.

**E. Theirs, translated.**
- The criterion is: for all d ≡ a, −∫_x^∞ (S_d(t) − t/φ(M)) t^{-2} dt ≤ x^{β−1}, with
  S_d = Σ_{ν≤t, ν≡1 (M)} Λ(ν)(1 − (−d/ν)).
- With Jutila this is equivalent to GRH mod M on Re > β, up to ε. It is [OPEN] classically.
- The published proof claims it for β = 1/2 + 8ε via (⋆) [THEIRS, not verified by us].

## 4. The "quadratic twist with no zeros" input, and where L(σ,χ₋₄) > 0 plugs in

- Their input is **not** a real-zero lemma for a fixed character.
  - It is `exists_entireL_quadTwist_ne_zero`: given β > 1/2, y ≥ 0 and a unit class a mod N whose
    primes are all ≡ 7 mod 8 and coprime to N, **some prime d ≡ a** makes all L~(s, ξ·(·/d)), ξ mod N,
    zero-free on Re s ≥ β, |Im s| ≤ y.
  - Proof: Jutila zero density. At most O(x^{1−η/2}) such d ≤ x have a zero in the box (three
    lines plus the Jacobi-sum mean square). Since Σ_{p≡a} 1/p diverges, not every d ≡ a can be
    exceptional.
  - It is uniform in ρ only through y = |Im ρ|. That is why the criterion asks for the bound for
    **every** d ≡ a.
- The twisting characters are (·/d) with d ≡ 7 mod 8, so of conductor d (−d ≡ 1 mod 8). χ₋₄ never
  occurs, so **L(σ,χ₋₄) > 0 does not plug into their endgame**.
- Where it does plug in, for us [PROVED classically; our current formalisation target]. For
  σ > 0, L(σ,χ₋₄) = Σ_{k≥0} (−1)^k (2k+1)^{−σ} > 0, by an alternating series with decreasing
  terms (the first partial sum gives ≥ 1 − 3^{−σ} > 0). It plugs in three ways:
  1. `hreal` in `zeroFreeRe_of_nonneg_LSeries` / `partialSums_isBigO_of_nonneg_LSeries` for
     χ = χ₋₄, for every β ≥ 0. This discharges that hypothesis outright.
  2. Candidate A: the real-zero hypothesis for the χ₋₄ factor. Pair it with ζ(σ) ≠ 0 on (0,1)
     (same technique, via η(σ) > 0) to make A fully unconditional apart from the bound itself.
  3. The M = 1, "d = 4" analogue of their criterion: the lower bound
     Σ_{n≤x} Λ(n)(1 − χ₋₄(n)) ≥ x − Cx^β with L(σ,χ₋₄) > 0 gives ord_ρ ζ = ord_ρ L(χ₋₄) on Re > β.
     In their notation this is the real-point positivity hypothesis `hr`. Without a second zero-free
     twist at ρ, it still does not give zero-freeness.
- Honest bottom line:
  - The χ₋₄ lemma closes a *hypothesis* of our criterion, not the gap.
  - The missing piece is still an unconditional one-sided bound of type A, B or E with β < 1. No
    such bound is known classically.
  - The published proof's only source for it is the (⋆) machinery, about 100k LOC [THEIRS].

## 5. Recommended next Lean steps (all unconditional, each < 500 lines)

1. A Mellin/Laplace Landau lemma for one-signed summatory functions (closes G1), optionally with
   simple poles of nonneg residue.
2. `L(σ,χ₋₄) > 0` for σ > 0, and `ζ(σ) < 0` on (0,1) via η.
3. Candidate A as a conditional theorem: "ψ(x) + ψ(x,χ₋₄) ≤ x + Cx^β ⇒ ZeroFreeRe χ₋₄ β", with
   every hypothesis except the bound discharged. This is a falsifiable reduction; Python can
   check the inequality numerically up to 10^8 for β ≈ 0.6.

## 6. Status update, 31 Dec 2026: G1 closed, candidate A stated with one hypothesis

All three steps of §5 are now formalised with 0 `sorry`/`admit`/new `axiom`/`native_decide`.
Axioms are `propext`, `Classical.choice` and `Quot.sound` only.

1. **G1, discrete Mellin form of Landau** (`lean/RiemannLab/LandauMellin.lean`,
   `ne_zero_of_partialSum_le`):
   - Hypotheses: a ≥ 0, S(n) ≤ n + C n^β for every n ≥ 1 (0 < β < 1, C ≥ 0), and
     LSeries a = 1/(s−1) − E'/E on Re s > 1, with E holomorphic on Re s > β and nonzero on the
     real ray (β, ∞).
   - Conclusion: E is zero-free on Re s > β.
   - Route: no Laplace integrals are needed. Landau's theorem (`LandauNonneg.lean`) is applied
     to the Dirichlet series D(s) = Σ T(n) n^{−1−s}, whose coefficients are the nonnegative
     defect T(n) = n + C n^β − S(n).
   - D is continued through
     D = ζ(s) + C ζ(s+1−β) − LSeries a(s)/s − Σ S(n) g_n(s), using the second-order Abel kernel
     g_n(s) = n^{−s−1} − (n^{−s} − (n+1)^{−s})/s = O(|s+1| n^{−σ−2}) from `MellinKernels.lean`.
   - Then Abel summation gives LSeries a = 1/(s−1) + G with G holomorphic on Re s > β.
   - Finally, E' + G E = 0 forces E to be zero-free (`LogDerivZeroFree.lean`).
2. **ζ(σ) < 0 on (0, 1)** (`ZetaRealNeg.lean`, `riemannZeta_real_neg`), via η, as planned.
3. **Candidate A** (`LandauMellinPrimes.lean`, `zeroFree_chi4_of_psi_le`):
   - If ψ(n) + ψ(n, χ₋₄) ≤ n + C n^β for all n ≥ 1 (0 < β < 1), then
     `ZeroFreeRe chi4 β` holds and ζ(s) ≠ 0 on Re s > β.
   - Every other hypothesis is discharged: L(σ,χ₋₄) > 0 (`Chi4RealPos`), ζ(σ) < 0, and the
     nonnegativity of Λ(n)(1 + χ₋₄(n)).
   - Corollaries:
     - `riemannZeta_ne_zero_of_psi_le`: ψ(n) ≤ n + C n^β ⇒ ζ is zero-free on Re s > β.
     - `zeroFree_of_psi_twist_le`: the same statement for any character χ ≠ 1 with
       1 + χ ≥ 0 and no real zeros of L(·, χ) on (β, 1).
     - `counterterm_pick_psd_chi4_of_psi_le`: Pick positivity for β ∈ [1/2, 1).

**Honesty label.** These are conditional bridges. The only remaining hypothesis is the one-sided
prime-sum bound, and it is open for every β < 1. For β > 1/2 it is implied by the zero-free
half-plane Re s > β − ε, so the theorem is again a reformulation up to ε. Its content is that
only an *upper* bound is needed.
- The bound is now a single falsifiable number-theoretic inequality.
- The numerics in `tests/test_step5_mellin.py` are evidence on n ≤ 10^6, not a proof.
- Nothing here proves RH, GRH for χ₋₄, or `PickHypF`.

## 7. Status update, 31 Dec 2026: pole variant of Landau, candidate B formalised

New Lean modules, 0 `sorry`/`admit`/new `axiom`/`native_decide`; all 8 registered theorems depend
only on `propext`, `Classical.choice`, `Quot.sound`.

| File | Result |
|---|---|
| `LandauMellinDefect.lean` | `defect_setup`: the defect-series machinery of `ne_zero_of_partialSum_le`, extracted for reuse. |
| `LandauMellinPoles.lean` | `analyticOrderAt_eq_of_partialSum_le` (**Landau with poles**): a ≥ 0, S(n) ≤ n + Cn^β, LSeries a = 1/(s−1) − E₁'/E₁ + E₂'/E₂, E₁ ≠ 0 on (β,∞), E₂(2) ≠ 0 ⇒ ord_s E₁ = ord_s E₂ on Re s > β. Helpers: the sign lemma `not_eventually_nonneg_sub_logDeriv` (a real zero of E₂ gives D a pole of negative residue, impossible for D ≥ 0) and `analyticOrderAt_eq_of_wronskian`. |
| `LandauMellinNonsplit.lean` | **Candidate B**: for real χ ≠ 1, Σ_{k≤n} Λ(k)(1 − χ(k)) ≤ n + Cn^β ⇒ ord_s((s−1)ζ) = ord_s L(·,χ) on Re s > β, so ζ(s) = 0 ⇔ L(s,χ) = 0 there, and L(x,χ) ≠ 0 for real x > β (no Siegel zero, with no real-zero hypothesis on L). χ₋₄ instance. |

Gap G1 is now closed in the pole form too (the "optionally with simple poles" item of §5.1). The
"[COND]" entry of candidate B in §3 is now [PROVED, conditional bridge].

Numerics (`riemann_lab/step5_poles.py`, `tests/test_step5_poles.py`; evidence only): sup over
n ≤ 10^6 of (S(n) − n)/n^β for the non-split sum:

| χ | β = 0.5 | β = 0.6 | β = 0.75 |
|---|---|---|---|
| χ₋₄ | 1.5788 | 0.7873 | 0.4058 |
| χ₋₃ | 1.2800 | 0.5978 | 0.3286 |
| χ₅ | 1.5267 | 0.9342 | 0.5195 |
| χ₈ | 1.8072 | 1.1868 | 0.6458 |
| χ₋₈ | 1.7832 | 0.8291 | 0.3867 |

A planted real zero at x₀ makes the sup grow like N^{x₀−β} (slope checked to 0.03), which is the
mechanism by which the bound excludes Siegel zeros.

**Honesty.** The one-sided non-split bound is open for every β < 1. The conclusion is a
coincidence of zeros of ζ and L(·,χ), not zero-freeness; a second input is still needed to break
the cancellation. Nothing here proves RH, GRH or `PickHypF`.

## 8. Status update, 31 Dec 2026: combining A and B (negative), unconditional Ω theorems, truncated Pick

### 8.1 Combining candidates A and B: no one-sided input closes without a GRH-strength bound

Meta-theorem (what the Landau tooling of §6–§7 can and cannot give). Fix entire `L₁, …, L_k` of
finite order (with `(s−1)ζ` in place of `ζ`), integers `m_i`, and real `a_n` with
`LSeries a = m₀/(s−1) − Σ m_i L_i'/L_i + H`, `H` holomorphic on `Re s > β`. Put
`D(ρ) = Σ m_i ord_ρ L_i` and `Θ_D = sup{Re ρ : D(ρ) ≠ 0}`.

1. **One-sided bound ⇒ `D ≡ 0`.** If `S(x) ≤ m₀x + O(x^β)` (or `≥`) and `D` has the right sign
   on the real ray `(β, ∞)`, then `D ≡ 0` on `Re s > β` (this is `analyticOrderAt_eq_of_partialSum_le`
   in general form). The conclusion is never a sign pattern: a non-real singularity of the defect
   series can have a residue of either sign, so only exact cancellation survives.
2. **Converse (classical, not formalised).** If `Θ_D ≤ β`, the explicit formula gives the two-sided
   bound `S(x) = m₀x + O(x^{β+ε})`.
3. Hence an unconditional one-sided bound at `β < 1` is, up to `ε`, the same as an unconditional
   proof of `Θ_D ≤ β`. If `D` is a genuine combination this is a quasi-GRH zero-free or
   zero-coincidence statement, open for every `β < 1`. If `D ≡ 0` is already known (Dedekind or
   Artin factorisations), the bound carries no information.

Loopholes checked, each dead:
- product series (Gauss circle, divisor problems): no log-derivative, so `D ≡ 0` trivially;
- Selberg sieve and Brun–Titchmarsh: the main term is not exact, so effectively `β = 1`;
- Bombieri–Vinogradov and the large sieve: log-power savings only, so `β = 1` for fixed moduli;
- fixed nonnegative mixtures over moduli: they force quasi-GRH for every modulus involved, which is
  stronger, not weaker;
- zero-density theorems: they are quantitative, while Landau's output is qualitative;
- mixing upper and lower bounds or several characters: this only adds cancellation;
- multiplicative weights `1 * μχ`: `D = ord L(χ) − ord ζ`, the same equivalence.

**Verdict:** the combination of A and B cannot close without a two-sided or GRH-strength input.
Per Hexley's instruction (31 Dec, 12:18) the work moves to target (3).

### 8.2 The unconditional side: the bridges are sharp at `β = 1/2`

The tooling does give unconditional theorems *below* `1/2`. A one-sided bound at `β < 1/2` would
make `ζ` zero-free on `Re s > β`. This is false, by the first certified zero
`ζ(1/2 + iγ₁) = 0`, `14.134 < γ₁ < 14.135` (`Cert/M2.lean`). Hence (`OmegaPsi.lean`, `OmegaPsiLower.lean`):
- `ψ(n) − n = Ω₊(n^β)` for every `β < 1/2`, and `ψ(n) − n ≠ O(n^β)` (Schmidt 1903). The
  `Ω₋` form comes from a lower-bound form of the Landau bridge.
- The same `Ω₊` holds for the split sum `Σ Λ(k)(1 + χ₋₄(k))`.
- The same `Ω₊` holds for the non-split sum `Σ Λ(k)(1 − χ₋₄(k))`. Here candidate B would force
  `ζ = 0 ⇔ L(·, χ₋₄) = 0` on `Re s > β`, and `L(1/2 + iγ₁, χ₋₄) ≠ 0` by `Cert/M3.lean`.

So the one-sided bounds of candidates A and B are *false* for `β < 1/2`. They remain open for
`β ∈ [1/2, 1)`. These are classical theorems, newly formalised and unconditional.

### 8.3 Target (3): truncated Pick positivity on certified windows

`𝓒_Y(α) = (1/2π) ∫_{−Y}^{Y} |H(1−α+iy)|² dy` (`countertermTrunc`).

- **General result** (`CountertermPickTrunc.lean`, `countertermTrunc_pick_ge`). Hypotheses:
  - `L(w, χ) ≠ 0` on the box `lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`, with `2a_j − 1 ∈ [lo, hi]`;
  - `‖1/L‖ ≤ M` on the edges `|Im w| = 2Y`.

  Conclusion:
  `Σ ξ_j ξ_k 𝓒_Y((a_j+a_k)/2) ≥ −(1/π) Γ(σ₀)² (M + |C_χ|)² e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k|`,
  with `0 < σ₀ ≤ 1 − a_j`.
- **Proof.** Cauchy's theorem on a rectangle (`pair_shift_bound`) is applied to
  `G(s) = H(s) · conj H(conj(σ_j+σ_k−s))`. A Gram argument then gives `∫ |Σ ξ_j H(σ_j+iy)|² ≥ 0`.
- **Detector form** (`zero_or_edge_of_countertermTrunc_pick_lt`). A truncated Pick value below the
  edge bound gives one of two things: a zero of `L` in the box, or an edge point where `‖1/L‖ > M`.
- **χ₋₄, box discharged by the certificates** (`Chi4BoxZeroFree.lean`).
  - `LFunction_chi4_ne_zero_box_91` comes from `Cert/M22.lean`, and `countertermTrunc_pick_ge_chi4`
    holds for `2Y ≤ 91`.
  - `Chi4BoxZeroFree153.lean` gives the height-153 versions from `Cert/M41.lean`
    (`…_box_153`, `countertermTrunc_pick_ge_chi4_153`, `2Y ≤ 153`).
  - Detector for the full counterterm: a negative Pick value for `χ₋₄` on nodes in
    `((1+θ)/2, 1)`, `θ ∈ [1/2, 1)`, forces zeros `ρ` and `1 − conj ρ` with `Re ρ > θ` and
    `|Im ρ| > 91` (resp. `> 153`).
- **Numerics** (`riemann_lab/step5_omega.py`; evidence). Setup: `Y = 20`, nodes
  `3/4+e^{−4}, 3/4+e^{−2.5}, 0.88, 0.93, 0.968, 0.99`.
  - The `χ₋₄` truncated Pick matrix is positive definite: `λ_min = 2.13e−10`, `λ_max = 0.550`.
  - The edge bound is `6.65e−23`, using the sampled `M = 2.344`.
  - A planted zero at `w₀ = 0.9 + 5i` makes it indefinite: `λ_min = −0.185`, two negative
    eigenvalues. This happens only for node sets that straddle `α* = 0.95`.

**Honesty label.** These statements are effective and finite-height. They are unconditional given
the box, which the certificates supply for `χ₋₄`. They are reformulation-style checks, not progress
toward `PickHypF`. They say nothing about `𝓒` above height `Y`.

### 8.4 Numbers for §8.2 (evidence)

Sup over `n ≤ N` of `(S(n) − n)/n^{0.3}`:

| sum | N = 10⁵ | N = 10⁶ | N = 10⁷ |
|---|---|---|---|
| ψ | 6.40 | 8.77 | 13.71 |
| split | 12.82 | 24.95 | 25.19 |
| non-split | 11.48 | 20.39 | 28.87 |

Smallest `n` with `ψ(n) > n + C n^{0.3}`: 113 (`C = 1`), 1621 (`C = 2`), 24113 (`C = 5`).
`|L(1/2 + iγ₁, χ₋₄)| = 2.2285`.

## 9. Status update, 31 Dec 2026: the endpoint `β = 1/2` (Schmidt `Ω±(√n)`)

§8.2 showed the bounds of candidates A and B are false for every `β < 1/2`. This step settles the endpoint
`β = 1/2` itself, with an explicit constant. The qualitative Landau bridge cannot do this, because it only
sees zeros strictly to the right of `β`.

- **Landau at the boundary** (`LandauMellinLimit.lean`, `inv_norm_le_of_partialSum_defect`; a conditional
  bridge). Assume `ε(n − S(n)) + C n^β + K ≥ 0` for all `n ≥ 1` (`ε = ±1`, `K ≥ 0`), that
  `LSeries a = 1/(s−1) − E'/E` with `E` entire and `E ≠ 0` on `[β, ∞)`, and that `E(ρ) = 0` with `Re ρ = β`.
  Then `1/|ρ| ≤ C`.
  - The proof uses the defect series `D`, which has nonnegative coefficients and converges absolutely on
    `Re s > β` by Landau's theorem. It satisfies `|D(σ+iγ)| ≤ D(σ)`.
  - As `h → 0⁺`, `h·D(β+h) → C` (the pole of `Cζ(s+1−β)`), while `h·D(ρ+h) → ε m/ρ`, where `m ≥ 1` is the
    order of the zero (`LogDerivOrder.lean`).
- **Unconditional applications** (`OmegaPsiHalf.lean`):
  - `frequently_psi_sqrt_of_zero`: for any zero `ρ` of `ζ` with `Re ρ = 1/2` and any `C < 1/|ρ|`,
    `ψ(n) > n + C√n` and `ψ(n) < n − C√n` each hold infinitely often.
  - `psi_sub_omega_pm_sqrt`: the same with `C = 1/15`, from the first certified zero (`|ρ₁| < 15`).
  - `not_isLittleO_psi_sub_sqrt`: `ψ(n) − n ≠ o(√n)`.
  - `split_chi4_omega_pm_sqrt`: `Σ Λ(k)(1+χ₋₄(k)) − n = Ω±(√n)` with `C = 1/15`. This uses `L(1/2, χ₋₄) > 0`.
- **Consequence for Step 5.** Candidate A's one-sided bound is false at `β = 1/2` for every
  `C < 1/|ρ₁| ≈ 0.0707`, even with an additive constant `K`. Any arithmetic input for `PickHypF` through the
  Landau route must therefore have `β > 1/2`. There, such an input is equivalent, up to `ε`, to an open
  zero-free half-plane.
- **Honesty.** These are classical results (Schmidt 1903, Landau, Ingham Ch. V), newly formalised. They say
  nothing about `β ∈ (1/2, 1)`. Nothing here proves RH, GRH or `PickHypF`.
- **Numbers** (`riemann_lab/step5_omega_half.py`, N = 10^7):
  - `1/|ρ₁|` = 0.0707035.
  - The extremes of `(ψ(n)−n)/√n` over 100 ≤ n ≤ 10^7 are +0.71016 (n = 24137) and −0.77700 (n = 1422).
  - `ψ(n) > n + √n/15` holds for 4,000,672 values of n and `ψ(n) < n − √n/15` for 3,782,795.
  - For the split sum, the extremes are +1.73346 and −1.46926.
  - The Landau quantity `h|ζ'/ζ(ρ₁+h)|/|ρ₁+h|` is 0.06786, 0.06984 and 0.07042 at h = 0.1, 0.03 and 0.01.

## 10. Status update, 31 Dec 2026: effective de la Vallée Poussin region, uniform in `N` (target 5)

New Lean files (0 sorry/admit/new axiom/native_decide; axioms propext, Classical.choice, Quot.sound):

* `ZFRExplicitDirichlet.lean`
  * `norm_LFunction_strip_le_explicit`: `|L(s, ψ)| ≤ (11N + 1)(|Im s| + 3)` on `1/4 ≤ Re s ≤ 4`,
    `|Im s| ≥ 1/4`, every `ψ` mod `N` (uses `2^ω(N) ≤ N`, `two_pow_card_primeFactors_le`).
  * `LFunction_zeroFree_explicit`: every zero of `L(s, χ)`, `χ` mod `N` (any `χ`), with
    `|Im ρ| ≥ 1/2` has `Re ρ ≤ 1 − 13/(87 D_N log(|Im ρ| + 3))`, `D_N = 400(log(11N + 1) + 10)`.
* `Chi4ZFRExplicit.lean`
  * `LFunction_chi4_zeroFree_explicit`: `c = 1/40000` for `χ₋₄` (`D_4 = 5522.66… ≤ 5600`).
  * `LFunction_chi4_ne_zero_of_explicit_region`: `L(s, χ₋₄) ≠ 0` for
    `Re s > 1 − 1/(40000 log(|Im s| + 3))` at every height (certified box `|Im s| ≤ 91` for low
    heights, including the real axis neighbourhood).

The earlier region `exists_zeroFree_LFunction` was ineffective; `riemannZeta_zeroFree_explicit`
covered `ζ` only. The 3-4-1 / Landau-lemma helpers of `ZetaZFRExplicit.lean` (`zzfrx_landau`,
`zzfrx_ball_bound`) are now public and reused unchanged.

**Honesty.** Classical (de la Vallée Poussin 1899; Landau, Gronwall for `L(s, χ)`), new in
formalisation here with an explicit constant; far from the best known (`≈ 1/9.6`, McCurley,
Kadiri). The region shrinks to `Re s = 1` as `|Im s| → ∞`, so it gives no zero-free half-plane:
it is **not** an input for `PickHypF`, `ZeroFreeRe` or the one-sided Landau criterion (§8–9: those
are equivalent to zero-free half-planes, and no unconditional candidate survived).

Numerics: `tests/test_step5_zfr_explicit.py` (strip bound on characters mod 3, 4, 5, 7, worst ratio < 0.1;
`2^ω(N) ≤ N` for `N ≤ 20000`; the arithmetic step `hW` has relative slack ≥ 0.476 for
`N ∈ {1, …, 10^12}`, `ℓ ∈ [1, 10^4]`).

## 11. Status update, 31 Dec 2026: Landau–Ingham at the real part of every zero; closed-line bridge (gap `β ∈ (1/2, 1)`)

New Lean module `OmegaPsiZero.lean` (0 sorry/admit/new axiom/native_decide; all 15 registered
theorems depend only on propext, Classical.choice, Quot.sound).

**Observation.** The boundary Landau theorem `inv_norm_le_of_partialSum_defect` (§9) needs `E ≠ 0`
only on the *real ray* `[β, ∞)`, not on a half-plane. For `(s−1)ζ(s)` this is `ζ(σ) < 0` on `(0,1)`;
for `(s−1)ζ(s)L(s,χ₋₄)` it is in addition `L(σ,χ₋₄) > 0`. Both are proved. So §9 extends from
`Re ρ = 1/2` to every zero, and in particular speaks about zeros in the gap.

| Theorem | Statement |
|---|---|
| `frequently_psi_rpow_of_zero` | **Unconditional.** `ζ(ρ) = 0`, `Re ρ > 0`, `C < 1/‖ρ‖` ⇒ `ψ(n) > n + C n^{Re ρ}` and `ψ(n) < n − C n^{Re ρ}` infinitely often. |
| `not_isLittleO_psi_sub_rpow_of_zero` | **Unconditional.** `ψ(n) − n ≠ o(n^{Re ρ})` for every such zero. |
| `zeroFree_or_omega_pm` | **Unconditional dichotomy.** For every `β ≥ 0`: `ζ ≠ 0` on `Re s > β`, or some `β' ∈ (β, 1)` has `ψ(n) − n = Ω±(n^{β'})` with an explicit constant. |
| `re_eq_and_inv_norm_le_of_psi_le` / `_ge` | **Closed-line bridge** (conditional on the one-sided bound). `ψ(n) ≤ n + C n^β + K` (resp. `≥ n − C n^β − K`) for large `n`, `β > 0` ⇒ every zero `ρ` with `Re ρ ≥ β` has `Re ρ = β` and `‖ρ‖ ≥ 1/C`. |
| `riemannZeta_ne_zero_closed_of_psi_le` | Candidate A on the closed half-plane: under the same bound, `ζ(s) ≠ 0` for `Re s ≥ β`, `C‖s‖ < 1`. |
| `frequently_split_chi4_rpow_of_zero`, `re_eq_and_inv_norm_le_of_split_chi4_le` / `_ge` | The same for the split-prime sum `Σ Λ(k)(1 + χ₋₄(k))` and the zeros of `ζ · L(·, χ₋₄)`. |

Compared with candidate A (§6) the bridge is strengthened in three ways: the bound need only hold
eventually, an additive constant `K` is allowed, and the conclusion covers the closed half-plane
`Re s ≥ β` except the disc `‖s‖ < 1/C` (zeros on the line `Re s = β` itself must have
`‖ρ‖ ≥ 1/C`).

**Numerics** (`riemann_lab/step5_omega_zero.py`, `tests/test_step5_omega_zero.py`; evidence only).
Truncated explicit formula with the first 30 zeros of ζ plus a planted pair `β₀ ± iγ₀`; ratio
`(ψ_model(x) − x)/x^{β₀}` divided by the Lean level `1/|ρ₀|`:

| `β₀ + iγ₀` | `x ∈ [10^10, 10^14]` max / min | `x ∈ [10^18, 10^22]` max / min |
|---|---|---|
| 0.75 + 25i | +2.0183 / −2.0183 | +2.0002 / −2.0002 |
| 0.6 + 40i | +3.1598 / −2.8461 | +2.2368 / −2.1855 |
| 0.9 + 100i | +2.0030 / −2.0024 | +2.0000 / −2.0000 |

The true amplitude of a conjugate pair is `2/|ρ₀|`, so the Lean constant `1/|ρ₀|` is half of it
(the one-sided Landau argument sees a single zero). Without a planted zero the ratio at `β = 3/4`
is below `10^{-2}` on `[10^12, 10^20]`.

**Honesty.** Classical in substance (Landau 1905; Ingham, Thm. 33 and Ch. V), newly formalised
with the explicit constant `1/|ρ|`. The Ω theorems are conditional on the existence of a zero, and
the bridges on the one-sided bound, which is open for every `β < 1`. None of this gives a
zero-free half-plane, `ZeroFreeRe`, `PickHypF`, RH or GRH. What it adds on the gap: a single
off-line zero at `β' ∈ (1/2, 1)` would force two-sided oscillation of explicit size `n^{β'}/|ρ|`,
and the one-sided bound at `β` controls the closed line `Re s = β` up to height about `1/C`.

## 12. Status update, 31 Dec 2026: multiplicity in the boundary Landau theorem

`LandauMellinLimit.lean` now proves the boundary theorem with the order of the zero:
`order_div_norm_le_of_partialSum_defect` gives `m/‖ρ‖ ≤ C` with `m = analyticOrderNatAt E ρ`
(Mathlib's analytic order). The older `1/‖ρ‖ ≤ C` (`inv_norm_le_of_partialSum_defect`) is now a
corollary, and its statement is unchanged. The new `OmegaPsiOrder.lean` transfers the result to
`ζ` and to `ζ · L(·, χ₋₄)`. All 20 new declarations are 0 sorry/admit/new axiom/native_decide and
depend only on `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `frequently_psi_rpow_of_zero_order` | **Unconditional.** `ζ(ρ) = 0`, `Re ρ > 0`, order `m`, `C < m/‖ρ‖` ⇒ `ψ(n) > n + C n^{Re ρ}` and `ψ(n) < n − C n^{Re ρ}` infinitely often. |
| `re_eq_and_order_le_of_psi_le` / `_ge` | **Closed-line bridge with multiplicity** (conditional on the one-sided bound). `ψ(n) ≤ n + C n^β + K` (resp. `≥ n − C n^β − K`) for large `n`, `β > 0` ⇒ every zero with `Re ρ ≥ β` has `Re ρ = β` and `m(ρ) ≤ C‖ρ‖`. |
| `analyticOrderNatAt_riemannZeta_eq_one_of_psi_le` | Under the upper bound, every zero with `Re ρ ≥ β` and `C‖ρ‖ < 2` is **simple**. |
| `frequently_split_chi4_rpow_of_zero_order`, `re_eq_and_order_le_of_split_chi4_le` / `_ge` | The same for the split-prime sum, with the total order `m_ζ(ρ) + m_L(ρ)` of `ζ · L(·, χ₋₄)`. |
| `not_common_zero_of_split_chi4_le` | Under the split-prime upper bound, `ζ` and `L(·, χ₋₄)` have no common zero with `Re ρ ≥ β` and `C‖ρ‖ < 2`. |
| `analyticOrderNatAt_zetaMulSub`, `analyticOrderNatAt_split_chi4`, `tendsto_sub_mul_logDeriv_analyticOrderNatAt` | Helper lemmas: the order of `(s − 1)ζ(s)` and of `(s − 1)ζ(s)L(s, χ₋₄)` at `ρ ≠ 1`, and the log-derivative limit `(z − ρ)E'/E → analyticOrderNatAt E ρ`. |

**What this adds on the gap `β ∈ (1/2, 1)`.** The one-sided bound at level `β` now controls the
*multiplicity* of zeros on the line `Re s = β`, not only where they lie. The zero count up to
height `T` therefore cannot be concentrated in a few high-order zeros: each zero `ρ` uses up at
most `C‖ρ‖` of the multiplicity. Conversely, a hypothetical off-line zero of order `m` forces an
`Ω±` oscillation `m` times larger.

**Numerics** (`riemann_lab/step5_omega_order.py`, `tests/test_step5_omega_order.py`; evidence
only). With a planted pair of order `m` in the truncated explicit formula (residue `m x^ρ/ρ`), on
`x ∈ [10^18, 10^22]` the ratio `(ψ_model(x) − x)/x^{β₀}` divided by the Lean level `m/|ρ₀|` has
max/min:

| `β₀ + iγ₀` | m = 1 | m = 2 | m = 3 |
|---|---|---|---|
| 0.75 + 25i | ±2.0002 | ±2.0001 | ±2.0001 |
| 0.9 + 100i | ±2.0000 | ±2.0000 | ±2.0000 |

So the amplitude tracks `2m/|ρ₀|`, twice the Lean level, for every `m`. The order-free theorem
sees only `1/|ρ₀|`, which falls short by a factor of `4` when `m = 2`. The first 20 zeros of `ζ`
have `min |ζ'(ρ_k)| = 0.79316`, so they are simple, consistent with the conditional statement
(it does not imply this).

**Honesty.** Classical in substance (Landau 1905; Ingham, Ch. V; the multiplicity form is the
same argument), newly formalised. The Ω statements are conditional on the existence of a zero,
and the bridges on the one-sided bound, which is open for every `β < 1`. No zero-free half-plane,
`ZeroFreeRe`, `PickHypF`, RH or GRH follows from these statements.

## 13. Status update, 31 Dec 2026: truncated Pick positivity for `χ₋₄` at every height (CLASSICAL batch)

New Lean file `Chi4PickTruncAllHeights.lean` (0 sorry/admit/new axiom/native_decide; axioms
propext, Classical.choice, Quot.sound):

* `countertermTrunc_pick_ge_chi4_all_heights`: for every `Y₀ ≥ 1/4` there is `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]`
  such that for all nodes `a_j ∈ (3/4, 1)` with `2a_j − 1 > 1 − 1/(40000 log(2Y + 3))` and
  `0 < σ₀ ≤ 1 − a_j`,
  `−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`,
  `K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`.
  No zero-free box and no edge bound are assumed (compare `countertermTrunc_pick_ge_chi4_153`,
  limited to `2Y ≤ 153` with the edge bound `M` as a hypothesis).
* Helpers: `LFunction_chi4_ne_zero_box_of_explicit` (the explicit region on a closed box),
  `explicit_threshold_gt_quarter`, `chi4_edge_bound_of_good_height` (both edges by conjugate
  symmetry).

Inputs: `LFunction_chi4_ne_zero_of_explicit_region` (§10), `exists_good_height` (`ZeroCount.lean`),
`countertermTrunc_pick_ge` (§8.3).

**Honesty.** Classical inputs, combined; unconditional. The node window `a > 1 − 1/(80000 log(2Y + 3))`
shrinks to `α = 1` as `Y → ∞`, and `Γ(σ₀)² ≥ (1 − a)^{-2}`-size constants make the error large
unless `Y` is large, so this is **not** `PickHypF`, not `ZeroFreeRe`, not GRH.

Numbers (`tests/test_step5_pick_all_heights.py`, evidence): window `w(4) = 5.21·10⁻⁶`,
`w(8) = 4.25·10⁻⁶`; three nodes inside the window give `λ_min(P_Y)` of size `10⁻¹⁷`
(float noise: the matrix is numerically rank one) against edge bounds `528` (`Y = 4`) and
`2.4·10⁻³` (`Y = 8`), so the inequality is numerically non-binding at these heights; sampled
`max |1/L|` on the edges `|Im w| = 10, 50, 200`, `σ ∈ [1/4, 3]`: `2.25, 1.14, 2.02`, equal on
both edges to `10⁻⁹`.

**Breakthrough search, same day (negative).** Four further nonnegative-coefficient candidates
(3-4-1 at a shift; `√(ζ L(χ₋₄))`; `ζ²/L(χ₋₄)`; Selberg square times `ζ`), tested to `x = 10⁷`:
none falsified, fitted `β ≈ 0.50–0.53` where stable. But each one either has an elementary bound
and no zero information (Selberg square), or its one-sided bound with `β < 1` would itself imply a
quasi-RH/GRH statement through Landau. This agrees with §8.1.

## 14. Status update, 31 Dec 2026: local zero counts and `Σ m(ρ)/(1 + γ²) < ∞` (CLASSICAL batch)

New Lean file `ZeroCountRect.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound):

* `sum_order_le_of_jensen`, `card_le_of_jensen`: Jensen's inequality with multiplicity
  (`analyticOrderNatAt`) for any `f` analytic on `closedBall c (39/10)` with `|f| ≤ M` on the sphere,
  `|f(c)| ≤ M`, `1 ≤ |f(c)| Z₀`: zeros in `closedBall c (77/20)` number at most `log(M Z₀)/log(78/77)`.
* `LFunction_rect_sum_order_le`, `LFunction_rect_card_le`: for `χ ≠ 1` mod `N` and **every** real `T`,
  the zeros of `L(s, χ)` in `1/4 ≤ Re s ≤ 1`, `T ≤ Im s ≤ T + 1`, with multiplicity, number at most
  `log(10 N (|T + 1/2| + 8) Z(3/2)) / log(78/77)` (`N(T + 1) − N(T) = O(log T)`, rectangle form).
* `riemannZeta_rect_sum_order_le`, `riemannZeta_rect_card_le`: the same for `ζ` when `|T + 1/2| ≥ 8`,
  bound `log(11 (|T + 1/2| + 8) Z(3/2)) / log(78/77)` (the low window around the pole is not covered).
* `sum_weight_le_tsum`, `summable_of_le_sqrt`: grouping by unit windows and summability over `ℤ`
  (`log x ≤ 2√x`, comparison with `|k|^{−3/2}`).
* `LFunction_sum_order_weight_bdd`, `riemannZeta_sum_order_weight_bdd`: there is `C` with
  `Σ_{u ∈ s} m(u)/(1 + (Im u)²) ≤ C` for every finite set `s` in `1/4 ≤ Re u ≤ 1` (for `ζ`, with
  `|Im u| ≥ 9`). This is the classical convergence of `Σ m(ρ)/|ρ|²`, restricted to the strip right of `1/4`.
* `sum_order_le_of_windows`, `LFunction_strip_sum_order_le`, `riemannZeta_strip_sum_order_le`
  (added 18:10): summing the unit windows gives the global count `N(T) = O(T log T)`: for `T ≥ 0`
  the zeros of `L(s, χ)`, `χ ≠ 1`, in `1/4 ≤ Re s ≤ 1`, `|Im s| ≤ T`, with multiplicity, number at
  most `(2T + 2) log(10 N (T + 10) Z(3/2)) / log(78/77)`; for `ζ`, `T ≥ 9`, `9 ≤ |Im s| ≤ T`,
  constant `11`. Evidence: the actual ζ count `2N(T)` at `T = 20, …, 268` matches
  Riemann–von Mangoldt to within 2 and lies more than 100 times below the Lean bound; the
  bound divided by `T log T` decreases to `2/log(78/77) ≈ 155`.

**Honesty.** Classical (Riemann–von Mangoldt local count, Jensen; Davenport Ch. 15–16), newly
formalised, unconditional. No statement about the real parts of the zeros: not `ZeroFreeRe`,
`PickHypF`, RH or GRH.

Numbers (`tests/test_step5_zero_count_rect.py`, evidence): first 120 zeros of `ζ` (heights to 268):
at most 2 per unit window, Lean bound 409 (`T = 8`) to 628 (`T = 268`); 44 zeros of `L(s, χ₋₄)` with
`0 < γ ≤ 90` (both signs): at most 1 per unit window, bound 458–647; `2 Σ_{γ ≥ 9} 1/(1 + γ²) = 0.0405`
over those ζ zeros against the truncated Lean constants `3532` (`ζ`) and `4479` (`χ₋₄`).

**Breakthrough search, same day (negative).** Lower side of the shifted 3-4-1 combination
`Σ Λ(n)(3 + 4 cos(t log n) + cos(2t log n))` and of `Λ(n)(1 + χ₋₄(n))`, to `x = 10⁷`: the
lower envelope exponent is `0.44–0.57` (consistent with RH/GRH), and the zero at `1/2 + iγ₁` is
visible as an extra `≈ −8√x` term. But an unconditional lower bound `E ≥ −C x^β` with `β < 1` is
equivalent, through Landau and the non-cancelling residues, to a zero-free half-plane `Re s > β` for
`ζ` (resp. `ζ L(χ₋₄)`): quasi-RH/GRH strength, out of reach of known inputs (de la Vallée Poussin
gives only `−x exp(−c√log x)`). Verdict (b), as in §8.1.

## 15. Status update, 31 Dec 2026: short boxes at the edge of the strip (CLASSICAL batch)

New Lean file `EdgeBoxCount.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound):

* `LFunction_edgeBox_card_le`: for every Dirichlet character `χ` mod `N` (trivial included), every
  `T` with `1/2 ≤ |T|` and every `0 < r ≤ 1/18`, the zeros of `L(s, χ)` in the box
  `Re s ≥ 1 − r`, `|Im s − T| ≤ r` number at most
  `5 + 5r + (640/7) r (log(11N + 1) + log 2 + log(|T| + 3) + log(1 + 1/r) + 1)`.
  At `r = 1/log(|T| + 3)` this is `O(1)` (an absolute constant plus `O(r log N)`).
* `riemannZeta_edgeBox_card_le`: the case `N = 1` for `ζ`.

Proof: Landau's lemma at the centre `1 + r + iT` (`landau_logDeriv_center`), nonnegativity of
`Re 1/(z₀ − ρ)` for all zeros (`Re ρ < 1`), the contribution `≥ 1/(5r)` of each box zero, and
`|L'/L(1 + r + iT)| ≤ Σ Λ(n) n^{−1−r} ≤ 1/r + 1`. The growth input on the radius-`1/4` disc is a
local variant of `zzfrx_ball_bound` with `log(1 + 1/r)` in place of the `D ℓ` form.

**Honesty.** Classical (Landau; the same mechanism as de la Vallée Poussin), newly formalised,
unconditional. It is a statement about real parts (few zeros near `Re s = 1` in short boxes), but
it gives no zero-free half-plane: not `ZeroFreeRe`, not `PickHypF`, not RH or GRH.

Numbers (`tests/test_step5_edge_box.py`, evidence): the bound at `r = min(1/18, 1/log(T + 3))` is
`65.0, 111.6, 121.5, 100.3` at `T = 10², 10⁶, 10¹², 10¹⁰⁰`, against the unit-window bound
`≈ 77 log T` (more than 100 times larger at `10¹⁰⁰`); `|ζ'/ζ(1 + 1/18 + iT)| = 1.37, 1.12, 0.60`
at `T = 14, 50, 100`, against the Lean centre bound `19`; the first 50 zeros lie on `Re = 1/2`, so
the boxes are empty.

## 16. Status update, 1 Jan 2027: convergence of `∑ m(ρ)/|ρ|^{1+ε}` (CLASSICAL batch)

New Lean file `ZeroSumRpow.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound):

* `LFunction_sum_order_rpow_bdd`, `LFunction_sum_order_norm_rpow_bdd`: for `χ ≠ 1` mod `N` and
  every `ε > 0` there is `C` with `∑_{u ∈ s} m(u) (1 + |Im u|)^{−1−ε} ≤ C` (resp. with weight
  `|u|^{−1−ε}`, constant `5^{1+ε} C`) for every finite set `s` in `1/4 ≤ Re u ≤ 1`.
* `riemannZeta_sum_order_rpow_bdd`, `riemannZeta_sum_order_norm_rpow_bdd`: the same for `ζ`
  (zeros with `1/4 ≤ Re u ≤ 1`, `|Im u| ≥ 9`).
* `sum_order_mul_weight_le_tsum`: grouping by unit windows for a general weight.

Proof: the unit-window Jensen counts `B(k) = O(log |k|)` of `ZeroCountRect.lean`,
`log x ≤ x^{ε/2}/(ε/2)`, `(1 + |t|)^{−p} ≤ 2^p (1 + |k|)^{−p}` on `[k, k + 1]`, and
`∑_k (1 + |k|)^{−1−ε/2} < ∞`. This sharpens §15's predecessor `∑ m(ρ)/(1 + γ²) < ∞` to the
classical statement that the convergence exponent of the zeros is at most 1.

**Honesty.** Classical (Hadamard / Riemann–von Mangoldt), newly formalised, unconditional. It is a
density statement and says nothing about the location of the zeros (not RH or GRH).

Numbers (`tests/test_step5_zero_sum_rpow.py`, evidence): over the first 200 zeros of `ζ` and their
conjugates, `∑ (1 + |γ|)^{−1−ε} = 0.289` (`ε = 1/2`) and `0.039` (`ε = 1`), against the Lean
constants `≈ 5018` and `≈ 3432` (truncated at `|k| ≤ 2·10⁶`).

## 17. Status update, 1 Jan 2027: `Summable` zero sums and the Hadamard sum `∑ m(ρ)/|ρ|²` (CLASSICAL batch)

New Lean file `ZeroSumSummable.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound):

* `summable_subtype_of_finset_bdd`: uniform bounds on finite sums of a nonnegative weight over
  points with property `P` give `Summable` over the subtype `{u // P u}`.
* `LFunction_summable_order_rpow`, `LFunction_summable_order_norm_rpow`: for `χ ≠ 1` mod `N`
  and every `ε > 0`, `u ↦ m(u) (1 + |Im u|)^{−1−ε}` and `u ↦ m(u) |u|^{−1−ε}` are `Summable` over
  the strip `1/4 ≤ Re u ≤ 1` (`m(u)` the order of the zero, `0` off the zeros).
* `LFunction_summable_order_div_norm_sq`: the Hadamard sum `∑ m(ρ)/|ρ|²` converges.
* `LFunction_summable_zeros_norm_rpow`, `LFunction_summable_zeros_div_norm_sq`: the same without
  multiplicity, over the distinct zeros in `1/4 ≤ Re ρ ≤ 1` (uses `m(ρ) ≥ 1`, `ZeroMult.lean`).
* `riemannZeta_summable_order_rpow`, `riemannZeta_summable_order_norm_rpow`,
  `riemannZeta_summable_order_div_norm_sq`: the same for `ζ` over `1/4 ≤ Re u ≤ 1`, `|Im u| ≥ 9`.

Proof: the finite-set bounds of §16 (`ZeroSumRpow.lean`) and `summable_of_sum_le`; `ε = 1` gives
the exponent 2.

**Honesty.** Classical (Hadamard; the convergence exponent of the zeros is at most 1), newly
formalised, unconditional. A packaging of §16 as genuine `Summable` statements; a density
statement that says nothing about the location of the zeros. Not RH or GRH, not `PickHypF`.

Numbers (`tests/test_step5_zero_sum_summable.py`, evidence): over the first 200 zeros of `ζ` and
their conjugates, `∑ 1/|ρ|² = 0.04207`; adding the Riemann–von Mangoldt tail estimate `0.00413`
gives `0.04620`, against the classical value `2 + γ − log 4π = 0.046191…`; the Lean constant is
`≈ 85793`.

## 18. Status update, 1 Jan 2027: the positive zero sum `∑ m(ρ) Re 1/(s − ρ)` and the Hadamard sum `∑ m(ρ)(1/(s − ρ) + 1/ρ)` (CLASSICAL batch)

New Lean file `ZeroSumHadamard.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound):

* `re_inv_sub_le`: for `σ = Re s > 1`, `1/4 ≤ Re u ≤ 1`,
  `0 ≤ Re 1/(s − u) ≤ (σ − 1/4)(1 + |s|/(σ − 1))²/|u|²`; `norm_inv_sub_add_inv_le`:
  `|1/(s − u) + 1/u| ≤ |s|(1 + |s|/δ)/|u|²` when `|s − u| ≥ δ > 0`.
* `LFunction_summable_order_re_inv_sub`, `LFunction_order_re_inv_sub_le_tsum`: for `χ ≠ 1` and
  `Re s > 1`, `u ↦ m(u) Re 1/(s − u)` is `Summable` over `1/4 ≤ Re u ≤ 1`, its sum is `≥ 0` and
  `≥ m(ρ)(σ − β)/|s − ρ|²` for every `ρ` (the positive zero sum of de la Vallée Poussin).
* `LFunction_summable_norm_order_inv_sub_add_inv`, `LFunction_summable_order_inv_sub_add_inv`:
  for `Re s > 1` or `Re s < 1/4`, `∑ m(ρ)(1/(s − ρ) + 1/ρ)` converges absolutely in `ℂ`.
* `riemannZeta_…`: the same four for `ζ` over `1/4 ≤ Re u ≤ 1`, `|Im u| ≥ 9`; general forms
  `summable_order_re_inv_sub_of`, `order_re_inv_sub_le_tsum_of`,
  `summable_norm_order_inv_sub_add_inv_of` for any zero set with `∑ m(u)/|u|² < ∞`.

Proof: comparison with the Hadamard sum `∑ m(ρ)/|ρ|²` of §17, using `|u| ≤ (1 + |s|/δ)|s − u|`.

**Honesty.** Classical, newly formalised, unconditional. Convergence statements only; nothing
about the location of the zeros. Not RH or GRH, not `PickHypF`.

Numbers (`tests/test_step5_zero_sum_hadamard.py`, evidence, `s = 2`): over the first 200 zeros of
`ζ` and their conjugates, `∑ Re 1/(s − ρ) = 0.06288` (+ tail `0.00620` = `0.06908`) against the
Hadamard-product value `0.069066`; `∑ (1/(s − ρ) + 1/ρ) = 0.07972` (100 zeros), `0.08392` (200
zeros), + tail `0.00826` = `0.09218`, against `0.092162`.

## 19. Status update, 1 Jan 2027: coefficient bounds for nonnegative cosine polynomials, `|a_j| ≤ 2 a₀` (CLASSICAL batch)

New Lean file `CosPolyCoeff.lean` (0 sorry/admit/new axiom/native_decide; axioms propext,
Classical.choice, Quot.sound), for `P(θ) = ∑_{k=0}^{n} a_k cos(kθ)` (`cosPoly a n`):

* `cosPoly_integral_cos_int`, `cosPoly_integral_cos_mul_cos`: `∫₀^{2π} cos(mx) dx = 2π [m = 0]`
  (`m ∈ ℤ`) and `∫₀^{2π} cos(kx) cos(jx) dx = π [k = j]` for `j ≥ 1`.
* `cosPoly_integral`, `cosPoly_integral_mul_cos`: `∫₀^{2π} P = 2π a₀`, and
  `∫₀^{2π} P(x) cos(jx) dx = π a_j` for `1 ≤ j ≤ n`.
* `cosPoly_coeff_zero_nonneg`, `cosPoly_abs_coeff_le`: if `P(θ) ≥ 0` for every real `θ`, then
  `a₀ ≥ 0` and `|a_j| ≤ 2 a₀` for every `1 ≤ j ≤ n`.
* `cosPoly_width_num_le`: if moreover `n ≥ 1` and `a₀ ≤ a₁`, then
  `(√a₁ − √a₀)² ≤ (√2 − 1)² a₀`. With `A = a₀`, `B = a₁` in `posWidth_width` (§ on
  `PositivityWidth.lean`), no nonnegative cosine polynomial of any degree gives a width constant
  above `(3 − 2√2) a₀ / C ≈ 0.1716 a₀ / C`.

Proof: integrate `P(θ)(1 ± cos jθ) ≥ 0` over `[0, 2π]` and use orthogonality.

**Honesty.** Classical, newly formalised, unconditional, elementary real analysis. It is the easy
bound; the sharp Fejér–Egerváry–Szász bound `a₁ ≤ 2 a₀ cos(π/(n+2))` is not formalised. Nothing
about zeros of `ζ` or `L(s, χ)`: it only bounds what the positivity-polynomial step of de la Vallée
Poussin's method can give. Not RH or GRH, not `PickHypF`.

Numbers (`tests/test_step5_cos_poly_coeff.py`, evidence): `a₁/a₀ = 4/3` (3-4-1) and `8/5` (`P₂`);
the normalised width numerators `(√a₁ − √a₀)²/a₀` are `0.0239` and `0.0702`, below the Lean bound
`0.1716`. A grid LP for `max a₁/a₀` at degree `n = 1, 2, 3, 4, 6` gives `1, 1.41421, 1.61803,
1.73205, 1.84776`, matching `2 cos(π/(n+2))` to `10⁻⁵`; the Fejér kernel has `a₁/a₀ = 2n/(n+1) → 2`,
so the constant `2` of `cosPoly_abs_coeff_le` cannot be lowered uniformly in `n`.
