# L4: per-prime unitarity on the explicit-formula side, and a local–global blindness lemma (scout, NEGATIVE)

Research-scout note, 2 Jan 2027, strand L4 of `step5-local-s5`. This is theory plus float checks (uncertified) in
`l4_check.py`, which runs in about 2 s. No Lean change and no PR.

Labels:
- [PROVED-lit]: with a reference; "from memory" means the reference was not re-checked.
- [PROVED-here]: the proof is given in this note.
- [HEURISTIC] and [CONJ].

Classes (a)–(e) and the controls are as in `step5-fe-euler/README.md`, with O-FE from `f1-selberg-class-converse.md` §2.

## 0. Question
Is there a known unconditional estimate that meets all three conditions below?
- It uses the quantitative unitary local axiom (S5) at **every individual prime**: every local factor is
  `1/∏(1 − α_j(p)p^{-s})` with `|α_j| ≤ 1`, or equivalently `|Λ_F(p^m)| ≤ d·log p` for all `p` and all `m`.
- It uses the functional equation (FE) together with it.
- It constrains zeros with `Re s ≤ 1 − δ` more strongly than zero density (c)?

Strand L4 looks at the explicit-formula and local-distribution side of this question.

**Answer: no.**
- The local axiom is *exactly* what separates `L(s,χ₋₄)` from a whole family of FE-compatible fakes (Lemma 1.1). All of
  those fakes are **line-type**: their off-line zeros come in vertical arithmetic progressions, `≍ T` of them up to height `T`.
- Every criterion of types (i), (ii) or (iii) below is blind to the fakes. The only non-blind unconditional estimates
  known are zero-density theorems, whose mollifier uses `μ_F ≪ n^ε` at every prime power. They kill the fakes, but the output
  is (c).
- Once (S5) holds at every prime, the degree-1 classification leaves exactly one function, `L(s,χ₋₄)` itself. No
  control exists in that class, and any further zero constraint *is* GRH for `χ₋₄`, which is (e).
- On Weil's side, the per-prime unitary bound plus the archimedean term is numerically positive (float Rayleigh–Ritz, not a
  proof) only up to support `a ≈ 0.58`, where the Weil form is already prime-free or nearly so. Beyond that the deficit
  grows like `e^a`.

## 1. The blindness lemma
### 1.1 The FE-compatible local modifications
Fix `χ = χ₋₄` (`q = 4`, odd, root number 1), a finite set of odd primes `S`, and for each `p ∈ S` a polynomial
`P_p(X) = ∏_{j≤k_p}(1 − α_{p,j}X)` with `P_p(0) = 1`. We say `P_p` is **reflexive** if

  (R) `P_p(X) = ω_p p^{k_p/2} X^{k_p} \bar P_p(1/(pX))`, with `|ω_p| = 1`.

Equivalently, the multiset `{α_{p,j}}` is invariant under `α ↦ p/ᾱ`. So each root either lies on `|α| = √p`, or
comes in a pair `(α, p/ᾱ)` with `|α| = p^{β}` and `|p/ᾱ| = p^{1−β}`. O-FE is the case `S = {p}`, `α = −p^{β₀}`,
`p/ᾱ = −p^{1−β₀}`.

**Lemma 1.1 (local blindness)** [PROVED-here]. Put `G(s) = L(s,χ) ∏_{p∈S} P_p(p^{-s})` and `N = ∏_{p∈S} p^{k_p}`.

(1) **Every axiom except (S5) at the primes in S holds.**
- `G` is entire of order 1.
- Its coefficients `g = χ * c`, where `c` is the multiplicative function with local factors `P_p`, are multiplicative,
  periodic mod `4N`, and bounded. So (S1), (S2) and (S4) hold.
- `Λ_G(s) := (4N/π)^{(s+1)/2} Γ((s+1)/2) G(s)` satisfies `Λ_G(s) = (∏ω_p) \bar Λ_G(1 − s)`, which is (S3) with the same
  gamma factor and conductor `4N`.
- The Euler factor at `p ∉ S` is that of `L(s,χ)`, so it is unitary.
- At `p ∈ S` the Euler factor is `P_p(p^{-s})/(1 − χ(p)p^{-s})`, and
  `Λ_G(p^m) = log p · (χ(p)^m − Σ_j α_{p,j}^m)`.

(2) **The local factor at p satisfies (S5) exactly when it is trivial.** More precisely, (S5) at `p` with some `θ < 1/2`
holds iff `P_p ≡ 1`. The weak form `θ ≤ 1/2` holds iff every root of `P_p` lies on `|α| = √p`, and in that case the new zeros
lie on `Re s = 1/2`.

(3) **The new zeros are line-type.**
- Each root `α = p^{β}e^{iφ}` contributes the zeros `s = β + i(φ + 2πk)/log p`, `k ∈ ℤ`: a full vertical arithmetic progression.
- So `G` has `≍ T log p/π` zeros with `|γ| ≤ T` off the line whenever some `β ≠ 1/2`.
- The Riemann–von Mangoldt count for `G` exceeds that for `L` by exactly `(T/π) log N + O(1)`, the conductor increase.
  (All counts here are over `|γ| ≤ T`, both signs of the height, hence `T/π` rather than `T/2π`.)

(4) **The explicit formula splits locally.** For every even `f ∈ C_c^∞` (or Gaussian), the zeros of `P_p(p^{-s})`
satisfy their own **local explicit formula**:

  `Σ_{P_p(p^{-ρ})=0} f̂(γ_ρ) = k_p log p · f(0) − 2 Σ_{m≥1} log p · (−Σ_j α_{p,j}^m) p^{−m/2} f(m log p)`.

Hence `W_G(f) = W_L(f) + Σ_{p∈S}(local identity at p)`, exactly. The conductor term `log(4N/π)f(0)` absorbs the `j = 0`
Poisson terms, and the `Λ_G − Λ_χ` terms absorb the rest.

*Proof.*
- (1) **Periodicity.** `g(n) = Σ_{p^j‖…} c(p^j) χ(n/p^j)` over divisors `p^j | n` with `j ≤ k_p`. If `n' = n + 4Nt`, then
  `p^j | n` iff `p^j | n'`, and `n'/p^j ≡ n/p^j (mod 4)`. So `g` is periodic mod `4N`. Boundedness follows. `g` is a Dirichlet
  convolution of multiplicative functions, hence multiplicative.
- (1) **FE.** With `X = p^{-s}`, write `R_p(s) = p^{k_p s/2} P_p(p^{-s})`. Then (R) is equivalent to `R_p(s) = ω_p \bar R_p(1−s)`.
  Multiply over `p ∈ S` and by the FE of `L(s,χ)`, whose completed form has conductor 4 and root number 1. The formula for `Λ_G(p^m)`
  is `−d/ds log` of the local factor.
- (2) **Forward direction.** `Σ_j α_j^m` is a power sum. If some `|α_j| > √p`, then `limsup_m |Σ_j α_j^m|^{1/m} = max|α_j| > √p`.
  This is Newton/Cauchy–Hadamard: the generating function `Σ_m (Σ_j α_j^m) X^m = Σ_j α_jX/(1 − α_jX)` has a genuine pole at
  `1/α_max`, and poles do not cancel because the multiplicities are positive. So `|b(p^m)| = |Λ_G(p^m)|/(m log p)` is not
  `O(p^{mθ})` for any `θ < log_p max|α_j|`.
- (2) **Converse.** By (R), roots off `|α| = √p` come in pairs `(α, p/ᾱ)`, and one member of each pair has modulus `> √p`.
  So every root of a reflexive `P_p` satisfies `max|α| ≥ √p`, with equality iff all roots lie on `|α| = √p`. Then (S5) with
  `θ < 1/2` forces `k_p = 0`, i.e. `P_p ≡ 1`. (The factor `1/(1 − χ(p)X)` contributes a power sum of modulus ≤ 1, which cannot
  cancel a pole at radius `< 1`.)
- (3) Solve `p^{s} = α`. Riemann–von Mangoldt for `G` follows from the FE with conductor `4N`.
- (4) Poisson summation. Take a root `α = p^{1/2+τ}e^{iφ}` and write `ρ = 1/2 + iγ`, `γ = (φ+2πk)/L − iτ` with `L = log p`. Then
  `Σ_k e^{iγ_k u} = e^{τu}e^{iφu/L} · L Σ_j δ(u − jL)`, so `Σ_k f̂(γ_k) = L Σ_{j∈ℤ} f(jL) e^{ijφ} p^{jτ}`.
  - The term `j = 0` gives `L f(0)`; summing over the `k_p` roots gives `k_p log p · f(0)`.
  - The term `j ≥ 1` plus the term `−j` (f even, and the root set is closed under `α ↦ p/ᾱ`, which maps `(τ, φ)` to `(−τ, φ)`)
    gives `L f(jL) p^{−j/2}(α^j + (p/ᾱ)^j)` summed over pairs. Summing over all roots gives `log p · p^{−j/2} f(jL) · 2 Re Σ_j α^j`
    for real `f` and Hermitian data. This is the displayed right-hand side.
  - Check (float): `l4_check.py` §A, O-FE with `p = 3`, `β₀ = 0.8`, Gaussian width 0.6. Both sides equal `1.336730825384`; the
    difference is `2·10⁻¹⁶`. ∎

**Remark (exhaustiveness)** [PROVED-lit from memory + HEURISTIC].
- Kaczorowski–Perelli (Acta Math. 182, 1999) [from memory]: every `F ∈ S#_1` is `Σ_j P_j(s)L(s+iθ,χ_j)`, with Dirichlet
  polynomials `P_j` and characters of conductor dividing `q_F`.
- If in addition the coefficients are multiplicative, then [HEURISTIC, not checked] only one `χ_j` survives, and `P` is a
  multiplicative Dirichlet polynomial `∏_{p∈S} P_p(p^{-s})` over finitely many primes.
- Then (R) holds prime by prime [PROVED-here given the factorisation]:
  - The FE of `G` is equivalent to `∏_p R_p(s) = ω ∏_p \bar R_p(1−s)`, an identity between polynomials in `X_p = p^{-s}` and
    `p^{k_p/2}/(…)`.
  - By Kronecker (the `log p` are ℚ-independent), it holds on the torus `(X_p)` with independent variables.
  - So it factorises prime by prime up to unimodular constants.
- So, modulo the HEURISTIC step, the family of Lemma 1.1 is **the complete list** of degree-1 FE + multiplicative fakes.
  Its members with (S5) at every prime reduce to `L(s+iθ, χ)`, which is the Selberg-class classification
  `S_1 = {ζ(s+iθ), L(s+iθ,χ)}` [PROVED-lit, KP 1999].

### 1.2 Consequences: three kinds of blind criterion
Let `𝒢` be the set of all `G` in Lemma 1.1. Some `G ∈ 𝒢` has zeros on `Re s = β₀` for every `β₀ ∈ (1/2, 1)`. Let Π be
a property that `L(s,χ₋₄)` has.

**Corollary 1.2** [PROVED-here, immediate]. In each of the following cases, "Π(F) ⇒ F has no zeros with `Re s > 1/2`" is
false, because the implication fails for a suitable `G ∈ 𝒢`:
- (i) **Local invariance.** Π is invariant under `F ↦ F·P_p(p^{-s})` for reflexive `P_p` with the matching conductor change,
  so Π(G) holds.
- (ii) **Finite Λ-exception.** Π depends only on the gamma factor, on the existence of some FE, and on `(Λ_F(n))_{n ∉ E}`,
  where `E` is the set of powers of a finite set of primes. Take `S ⊂ E`.
- (iii) **Prime averages.** Π depends only on averages over primes in which each fixed prime has weight `→ 0`. Examples are
  distribution laws of `a(p)` (Sato–Tate, Chebotarev), the Selberg orthonormality conjecture
  `Σ_{p≤x}|a(p)|²/p = log log x + O(1)`, prime-only sums `Σ_{p≤x} a(p)w(p)` with error `≥ O(1)`, and bounds
  `Σ_{n≤x}Λ_F(n)… = main + O(x^{θ})` with `θ ≥ β₀`.
  - In every such statement the `p ∈ S` contribution is `O(1)` at `m = 1`, or `O(x^{β₀})` from the high powers `p^m ≤ x`.

  A slightly stronger form of (iii) holds [PROVED-here].
  - On `Re s ≥ β₀ + ε`, `log P_p(p^{-s})` is holomorphic and bounded by `C_ε`, because the roots of `P_p(X)` satisfy
    `|X| ≥ p^{-β₀}`.
  - So every argument that works on a half-plane `σ ≥ σ₁ > max_{p,j} log_p|α_{p,j}|` is blind, provided its
    constants tolerate a bounded, zero-free multiplicative perturbation. This covers every `σ > 1` Euler-product
    positivity argument (dlVP, Stechkin, Landau–Page, Goldfeld at real points) at a fixed distance from `σ = 1`.
  - Non-blindness requires working on `σ ≤ β₀`, where the Euler product of `L` does not converge.

**Literature classification** (citations from memory):

| Estimate | Type | Why it is blind / what it sees | Class |
| --- | --- | --- | --- |
| Weil / Guinand explicit formula, fixed `f` with support `[−2a, 2a]` (Weil 1952; IK Thm 5.12) | (ii) with `E ⊇ {p > e^{2a}}`; (i) by Lemma 1.1(4) | for `p ∈ S` with `log p > 2a`, the local identity is `k_p log p f(0)`, absorbed by the conductor; `W_G = W_L` on the relevant forms | (d) |
| Weil positivity for all `f` | sees `G` only through `j ≥ 1` terms, i.e. support `≥ log p/2` | it is GRH | (e) |
| Guinand / Odlyzko–Poitou–Serre positivity | (i): `f̂ ≥ 0` on the strip absorbs all zeros, local or not | constrains the conductor | none |
| Montgomery pair correlation, one-level density (ILS, Özlük–Snyder) | (iii) (zero statistics at scale `1/log T`; planted lines have spacing `2π/log p`, a fixed scale) and [COND GRH] | unconditional forms are densities | (c) |
| Selberg CLT for `log L(1/2+it)`, `S(t)` moments | (iii): the planted factor adds an almost-periodic bounded-variance term, invisible after normalising by `√(log log T)` | distribution, not location | (c) |
| Bombieri–Vinogradov, large sieve, BDH | (iii) over moduli, and (ii) for fixed `q`, since the error `x(log x)^{-A}` exceeds `x^{β₀}` | the `p ∈ S` powers contribute `O(x^{β₀})` | (a) |
| Linnik density, Deuring–Heilbronn repulsion | mixed: density uses mollifiers (non-blind, §2); repulsion works near `σ = 1` (blind, (iii)+) | — | (b)/(c) |
| dlVP, Stechkin, Siegel, Goldfeld | blind by the strengthened (iii) (bounded perturbation on `σ > 1`) | — | (a) |
| Degree classification (KP), converse theorems | non-blind: they *identify* `F` | no zero content | structural |

## 2. Non-blind candidates
An estimate is non-blind only if its constants are uniform over every prime, including the small ones, and at every power
`p^m` with `m → ∞`. In practice this means pointwise `|Λ_F(n)| ≤ Λ(n)`, or `μ_F ≪ n^ε`, used *in the strip*.

### 2.1 Zero density: non-blind, but (c) [PROVED-lit + PROVED-here]
- Mollifier and zero-detector proofs (Ingham, Montgomery, Huxley, Guth–Maynard; in `S`, Kaczorowski–Perelli [from memory])
  need `M(s) = Σ_{n≤X} μ_F(n) n^{-s}` with `μ_F ≪ n^ε`.
- For `G ∈ 𝒢`: `1/P_p(X)` has radius of convergence `1/max|α| = p^{-β₀}`, so `μ_G(p^m) ≍ p^{mβ₀}`, and the hypothesis fails
  at the single prime `p` [PROVED-here].
- Correspondingly, `G` has `≍ T` zeros at `σ = β₀`, violating `N(σ,T) ≪ T^{A(1−σ)+ε}` for `σ > 1 − 1/A`.
- So density theorems are the **one** unconditional estimate that genuinely uses per-prime unitarity and excludes `𝒢`.
- But they are blind to any `o(T)`-sized, and in particular finite, off-line set. That is exactly the residual GRH question
  once `𝒢` is gone. Outcome (c).

### 2.2 Weil's criterion with per-prime unitary bounds [PROVED-here + float]
Weil's positivity is global: the local terms `−2 Σ_m Λ_χ(p^m) p^{−m/2} f(m log p)` have no sign. The best that unitarity at
every `p` gives, for `f = g * g̃` with `supp g ⊂ [−a, a]`, is

  `W(f) ≥ W_arch(f) − 2 Σ_{p^m ≤ e^{2a}} log p · p^{−m/2}|f(m log p)|`   (unitary worst case).

Here `W_arch(f) = (log(q/π) + ψ(b))f(0) + ∫_0^∞ K(f(0) − f)`. The right-hand side is concave in the coefficient vector
`c(n) ∈ [−1, 1]`, so its infimum over the box is attained at a sign vertex.

Numerics (`l4_check.py` §B): piecewise-constant `g` on `N` cells, tent kernels, float, uncertified.
- **What `λ_min` is.** `λ_min` is the smallest eigenvalue of the Gram matrix of the form on the `N`-dimensional subspace of
  step functions. By Rayleigh–Ritz it is an **upper bound** on the infimum of the (normalised) form over all `g` with
  `supp g ⊂ [−a, a]`. A negative `λ_min` is therefore a genuine (float) witness of negativity, but a positive `λ_min` is only
  numerical evidence of positivity, not a proof. Correspondingly `a*` (the first `a` with `λ_min < 0`) is an **upper
  estimate** of the true threshold; it decreases slightly as `N` grows.
- Thresholds: `a*(A1) = 0.4645` (N = 60) and `0.4643` (N = 90); `a*(A3) = 0.5822` (N = 60) and `0.5819` (N = 90).
- **`a*` is not the F4 constant.** F4.1 gives a *provable* lower bound `c(a)` for the form, positive only for
  `a ≤ a₀ = 0.22414`. `a*` is the discretised eigenvalue threshold under worst-case unitary signs. The two are different
  quantities; on `(0.22414, a*)` positivity is only float evidence.

| model | prime data | `a*` (first `a` with `inf λ < 0`) |
| --- | --- | --- |
| true `χ₋₄` | exact | none found up to `a = 1`; `λ_min ≈ 1.4·10⁻³` at `a = 1` (N = 60) and `7.8·10⁻⁴` (N = 90). This is the discretisation floor falling with `N`; F4's `3·10⁻⁴` is the same floor at a finer grid |
| A1 | `c(n) ∈ [−1,1]` independently for every prime power, `p = 2` free (O7-like) | **0.4645** (N = 60), 0.4643 (N = 90) (prime-free up to `log 2/2 = 0.3466`) |
| A2 | multiplicative unitary `c(p^m) = cos(mθ_p)`, `p = 2` free | = A1, since A2 = A1 for `a < log 4/2` |
| A3 | as A2 with `c(2^m) = 0` (conductor 4 forces ramification at 2) | **0.5822** (N = 60), 0.5819 (N = 90) (prime-free up to `log 3/2 = 0.5493`) |

- So per-prime unitarity keeps the form numerically positive (float Rayleigh–Ritz) only slightly beyond the prime-free
  range: up to `a ≈ 0.58` with the conductor constraint at 2.
- That range contains one prime (3). Below `a = log 3/2 = 0.5493` the A3 form is prime-free, i.e. the FE alone determines
  it (F4.2, blocked by DH). But a *proof* of positivity from the FE is known only for `a ≤ 0.22414` (F4.1); on
  `(0.22414, 0.5493)` the FE-only form is only numerically positive.
- The numerical value `λ(A3, 0.55) = 0.0691` vs `λ(χ, 0.55) = 0.0698` shows that the adversary's sign at 3 barely matters at
  the edge. The positive margin comes from the FE.

**Large support** [PROVED-here].
- Take `g = 1_{[−a,a]}`, so `f` is the tent `(2a − |u|)_+`.
  - The archimedean part is `W_arch(f) = −1.69a + O(1)` (float: −0.46, −2.11, −3.80, −5.48, −7.17 at `a = 1…5`). Its absolute
    value is `O(a)`, since `K(u) ≤ 1/u + O(1)` near 0 and `K` decays exponentially.
  - The worst-case unitary odd-prime side is `2Σ_{odd p^m ≤ e^{2a}} log p · p^{−m/2}(2a − m log p) ≫ e^a` by Chebyshev
    (float: 1.8, 23.6, 108, 367, 1100 at `a = 1…5`).
  - So the unitary lower bound is `≤ −c e^a` for large `a`.
- The true `W(χ₋₄)` of the tent stays at `0.2…0.39`.
- Positivity therefore requires cancellation in `Σ χ(n)Λ(n)n^{−1/2}f(log n)` of relative size `e^{−a}`: square-root
  cancellation, i.e. GRH-type input (e).
- Per-prime unitarity is exactly the trivial bound on this sum.

### 2.3 Is the worst case realised by a fake with an FE?
- **Without an FE.** The worst-case sign vector is unitary local data of O7/O8′ type: `|Λ_F| ≤ Λ` at every prime power
  (O8′ realises it exactly, `s4-additive-controls.md` §3).
  - Such data has no FE, so the Weil form is not `Σ_ρ f̂(γ_ρ)`: there is no zero side, and negativity of the form means nothing
    about zeros.
  - This is why O8′/O8c block every "unitarity-only" argument.
- **With the FE (conductor 4, odd gamma factor).** By the degree-1 classification [PROVED-lit, KP 1999], (S5) at every prime leaves
  exactly `L(s,χ₋₄)` (and no `θ`-shift, since the conductor is fixed and the real-axis data is fixed).
  - So the adversary's sign patterns are not realisable, and the FE cannot be imposed on fake unitary data.
- **Relaxing unitarity at finitely many primes** to keep the FE gives exactly `𝒢` (Lemma 1.1 and the Remark).
  - There the Weil form splits as `W_L +` local identities, and the local identity at `p` becomes negative only at
    support `≥ log p/2`.
  - So the fakes are invisible at small support for large `p`, and visible to full Weil positivity, which is (e).
- Result: in the FE world the only fakes are `𝒢` (line-type, killed by density). In the unitary-but-no-FE world the fakes
  are O7/O8 (the explicit formula is unavailable). Their intersection is `{L(s,χ₋₄)}`: there is no control, and no proof.

## 3. Numerics summary (`l4_check.py`, about 2.5 s, float, uncertified)
- §A: the local explicit formula for O-FE (`p = 3`, `β₀ = 0.8`) holds to `2·10⁻¹⁶`.
- §B: the unitary-worst-case Weil thresholds (discretised Rayleigh–Ritz, so upper estimates of the true thresholds) are
  `a*(A1) = 0.4645`, `a*(A3) = 0.5822` at `N = 60`, and `a*(A1) = 0.4643`, `a*(A3) = 0.5819` at `N = 90`.
  `λ_min(χ₋₄)` at `a = 1` is `1.4·10⁻³` (N = 60) and `7.8·10⁻⁴` (N = 90), the discretisation floor.
- §C: for the tent, the worst-case deficit grows like `e^a` (`−2.2, −25.7, −112, −373, −1108` at `a = 1…5`), while the true
  `W` stays at `0.2…0.39`.

## 4. Control checks
| statement | DH | O7 / O8 / O8′ / O8c | O-FE, `𝒢` | Beurling | outcome |
| --- | --- | --- | --- | --- | --- |
| Lemma 1.1 criteria of types (i)/(ii)/(iii) | (ii) at small support: DH has the same `W` (F4.2) | mostly n/a (no FE); (iii) statements hold | hold (by construction) | hold | blind |
| per-prime unitary Weil bound, support `≤ 0.58` | — (DH has no Euler product, but the prime-free part holds) | n/a | fails only for `p ∈ S` with `log p < 2a`, i.e. `p ≤ 3` | n/a | (d), essentially FE-only |
| unitary Weil bound, large support | — | the sign vertex is O7-realisable, with no FE | — | — | negative, `−e^a`: needs (e) |
| zero density with mollifier `μ_F ≪ n^ε` | fails (`≍T` zeros) | holds (finitely many or `o(T)` zeros) | **fails** (`μ_G(p^m) ≍ p^{mβ₀}`) | holds | (c); non-blind, but blind to single zeros |
| Weil positivity for all `f` | fails | n/a | fails at support `≥ log p/2` | n/a | (e) |
| (S5) at every prime + FE (degree 1) | excluded | excluded (no FE) | excluded | excluded | identifies `L(s,χ₋₄)`: no control, no content |

## 5. VERDICT
**NEGATIVE.** Per-prime quantitative unitarity (S5) together with the FE gives no zero constraint stronger than (c).
1. **Blindness lemma** (Lemma 1.1, [PROVED-here]).
   - The FE-compatible violations of (S5) are exactly the reflexive local numerators `P_p` at finitely many primes. This is
     complete modulo a [HEURISTIC] step on top of KP's `S#_1` classification.
   - (S5) at `p` holds iff `P_p ≡ 1`.
   - Their off-line zeros are line-type (`≍ T`).
   - Their explicit formula splits as `W_L +` an exact local identity (Poisson; checked to `2·10⁻¹⁶`).
   - Hence criteria that are local-invariant (i), finite-exception (ii), or prime-averaged or bounded-perturbation on `σ > β₀`
     (iii) are blind. That covers Weil with fixed support, Guinand/OPS, pair correlation and one-level density, Selberg CLT,
     BV/large sieve/BDH, and dlVP/Stechkin/Siegel/Goldfeld/Deuring–Heilbronn.
2. **The only non-blind unconditional input is zero density** (mollifier `μ_F ≪ n^ε` at every prime power). It kills every
   FE-compatible fake, because they are all line-type. Its output is (c) and it is blind to `o(T)` off-line zeros.
3. **Weil's side.** The pointwise unitary bound at every `p` plus the archimedean term is numerically positive (float
   Rayleigh–Ritz, an upper estimate, not a proof) only for support `a < a*`, with `a* = 0.5822` (N = 60) / `0.5819` (N = 90)
   when `p = 2` is ramified, and `0.4645` / `0.4643` if it is not. The prime-free, FE-only range ends at `0.5493`, and
   provable positivity (F4.1) is known only for `a ≤ 0.22414`, a different quantity. At large support the deficit is
   `≍ −e^a` [PROVED-here]. The worst case is realised only by no-FE (O7/O8-type) data. With FE + (S5) at every
   prime the function *is* `L(s,χ₋₄)`, so the fake data cannot carry an FE.
4. **Landing class.** What per-prime unitarity adds beyond the FE is exactly (c): it excludes the line-type fakes `𝒢`.
   Anything stronger concerns a set of zeros that no local datum can plant or detect. For fixed support that is (d), and for
   full support or square-root cancellation it is (e).
   - Stated structurally: under FE + (S5) everywhere, the axioms determine `L(s,χ₋₄)` uniquely. So "axioms ⇒ zero-free
     strip" is literally quasi-GRH for `χ₋₄`, and no local-to-global leverage remains.
5. **Two further families, neither escapes** [PROVED-lit, from memory].
   - **Levinson–Conrey positive proportion** (mollifier + approximate FE; Levinson 1974, Conrey 1989, and the
     Dirichlet-L analogues). It uses `μ_F ≪ n^ε` at every prime power and the FE, so it is non-blind in the sense of §2.1,
     but it produces a positive proportion of zeros **on** the line. It excludes no off-line zero: class (c).
   - **Platt-type GRH verification to finite height** (rigorous interval-arithmetic zero counting for Dirichlet
     L-functions, Platt 2013/2016). It confirms all zeros with `|γ| ≤ T₀` lie on the line for each fixed `T₀`. That is a
     finite-height statement: class (d), silent beyond `T₀`, and it uses the specific function, not (S5).
