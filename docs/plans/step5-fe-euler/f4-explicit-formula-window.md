# F4: the explicit formula as the joint object, and the undecided error window (scout, NEGATIVE)

Research-scout note, 1 Jan 2027. This note is theory plus a few small float checks (uncertified). There is no Lean change and no PR.
Labels: [PROVED-here] (steps given here), [PROVED-lit] (cited; "from memory" means the citation was not re-checked), [COND],
[CONJ]. Outcome classes: (a) classical zero-free region, Landau–Page or Siegel; (b) Vinogradov–Korobov or Deuring–Heilbronn
near `σ = 1`; (c) zero density or family averages; (d) finite certified windows; (e) equivalent to a zero-free strip up to ε
(type A/B/E). Controls: DH (O6), O7, O8/O8′/O8″/O8c (`step5-shifted-corr/s4-additive-controls.md` §3) and Beurling.

**Question.** The Weil–Guinand explicit formula is where the Euler product (the prime side) meets the FE (the gamma factors and the
`s ↦ 1−s̄` symmetry of the zeros). Does it give an unconditional power-saving statement that constrains an individual zero with
`β ≥ 1/2 + δ`? Is any unconditional error known inside the window `[x^{2β₀−1}, x^{β₀})`?

**Answer: no to both.**
- Every small-support statement proved so far is either FE-only (it holds verbatim for DH) or a density or finite-window result.
  Extending the support to all test functions is Weil's criterion, which is GRH itself.
- The window exists only for shifted correlations with a nonzero main term. No power-saving estimate for those is known, even
  under GRH. Every one-point and mean-square statistic moves by the same amount for a genuine zero as for the 1-bounded
  controls.

Numerics: `f4_check.py` runs in about 4 s. Tests: the F4 block of `tests/test_step5_fe_euler.py` (3 tests).

## 1. Normalisation (used throughout)
Let χ be real and primitive mod q, with parity `a ∈ {0,1}`, and put `b = 1/4 + a/2`. Let `f` be even, real and compactly supported,
and write `f̂(r) = ∫ f(u)e^{iru} du`, with `ρ = 1/2 + iγ` (`γ` is complex when `β ≠ 1/2`). Then [PROVED-lit: Weil 1952;
Iwaniec–Kowalski Thm 5.12, from memory], in a form rewritten here through `ψ(z) = ∫_0^∞(e^{−t}/t − e^{−zt}/(1−e^{−t}))dt`:

  `W(f) := Σ_ρ f̂(γ_ρ) = (log(q/π) + ψ(b)) f(0) + ∫_0^∞ K(u)(f(0) − f(u)) du − 2 Σ_n Λ(n)χ(n) n^{−1/2} f(log n)`,

where `K(u) = 2e^{−2bu}/(1 − e^{−2u}) > 0`.

For χ₋₄ (`q = 4`, `a = 1`) the constant is `log(4/π) + ψ(3/4) = −0.844296`.

Check (float): the zeros `γ = 6.020949, 10.243770, 12.988098, 16.342607, 18.291993, …` were found by sign changes of `Ξ(1/2+it)`. For
Gaussian `f` with widths `s = 0.4, 0.5, 0.7`, the two sides agree to `5·10⁻¹¹`, `1·10⁻¹³` and `2·10⁻¹⁷`.

## 2. Restricted support
### 2.1 What is proved for small support
**Lemma F4.1 (elementary small-support positivity)** [PROVED-here].
- Setting: `g ∈ L²(−a,a)` and `f = g * g̃`, where `g̃(u) = ḡ(−u)`. Assume `2a < log 2`, so the prime sum is empty.
  For complex `g`, `f` is Hermitian; its odd imaginary part cancels in `W` (the zeros of real χ are symmetric under
  `γ ↦ −γ`), so the formula is applied to `Re f`.
- Define `c(a) = log(q/π) + ψ(b) + ∫_{2a}^∞ K`.
- Claim: `W(f) ≥ c(a)·‖g‖₂²`.

*Proof.*
1. `f(0) = ‖g‖²` and `|Re f(u)| ≤ |f(u)| ≤ f(0)` by Cauchy–Schwarz. So the integrand `K(f(0) − Re f)` is ≥ 0 on `[0, 2a]`.
2. On `[2a, ∞)` we have `f = 0`, so the integral there is `f(0)∫_{2a}^∞ K`.
3. Since `∫_{2a}^∞ K ~ log(1/2a)`, we get `c(a) > 0` for small `a`. ∎

For χ₋₄, `c(a) ≥ 0` exactly for `a ≤ a₀ = 0.22414` (float). The discretised minimum `λ_min(a)` of the form, computed with piecewise-constant `g`
and tent kernels at N = 80 and 160 (float, uncertified), is a Rayleigh–Ritz **upper** bound on the infimum of the form:

| `a` | 0.1 | 0.2 | 0.3 | 0.3466 (= log 2/2) | 0.5 | 1.0 | 2.0 | 3.0 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `c(a)` | 0.681 | 0.090 | −0.215 | — | — | — | — | — |
| `λ_min(a)` | 1.556 | 0.911 | 0.554 | 0.433 | 0.140 | 3·10⁻⁴ | 2·10⁻⁴ | 2·10⁻⁴ |

For `a ≥ 1` the computed value is at the discretisation floor and falls with N, so the infimum is at most about `2·10⁻⁴`. This is expected: a Paley–Wiener function of type
`a ≥ 1` can concentrate in the zero-free gap `|r| < 6.02`. So, for χ₋₄, the form is already essentially degenerate at `a ≈ 1`,
and no uniform positivity margin survives that a perturbation argument could use.

**Literature** [PROVED-lit, all from memory]:
- Weil (1952): positivity for *all* `g` is equivalent to RH, and the same holds for GRH in the adelic or family form.
- Yoshida (1992): positivity of the Weil form on a sufficiently small neighbourhood of the identity.
- Bombieri (2000, "Remarks on Weil's quadratic functional in the theory of prime numbers I"): positivity for small support,
  and the reduction to the archimedean local functional.
- Connes–Consani (2021, "Weil positivity and trace formula, the archimedean place"): positivity for ζ with support in
  `[2^{−1/2}, 2^{1/2}]`, i.e. exactly the prime-free range `|u| < log 2/2` for `g`. Later semilocal work adds finitely many primes.
- Burnol: the archimedean and conductor-operator interpretation of the local terms.

All of these concern ranges with no primes, or with finitely many primes.

### 2.2 Small-support positivity is FE-only, and DH satisfies it
**Lemma F4.2** [PROVED-here; the explicit formula for DH is the standard contour argument].
- Let `F = Σ a(n)n^{−s}` with `a(1) = 1`, of finite order, with the FE (conductor `q`, gamma factor `Γ((s+a)/2)`) of a primitive
  `L(s,χ)`.
- Then for every even `f` with `supp f ⊂ (−log 2, log 2)`, `Σ_{ρ_F} f̂(γ_ρ) = W_arch(f)`, i.e. the same value as for `L(s,χ)`.

*Proof sketch.*
1. Integrate `(F'/F)(s)·F̃(s)` over the boundary of `1 − c ≤ σ ≤ c`, with `c > σ*(F)`, the abscissa of `−F'/F`. Here `F̃` is the
   Mellin transform of `f(log x)x^{−1/2}`, an entire function of exponential type.
2. The right edge gives `Σ Λ_F(n) n^{−1/2} f(log n) = 0`, because `n ≥ 2` lies outside the support.
3. The left edge becomes the reflected right edge plus the gamma terms, by the FE.
4. The root number drops out of the log-derivative.
5. The zeros of DH lie in a bounded vertical strip, so `f̂(γ)` is summable over them. ∎

DH (`q = 5`, odd) has zeros with `σ > 1`, yet its `W` coincides with that of `L(s,χ₅)`. For DH the constant is
`log(5/π) + ψ(3/4) ≈ −0.621`, so Lemma F4.1 gives positivity for DH on a fixed interval. **Consequence:** positivity for support
below `log 2`, and hence every result in §2.1 in the prime-free range, is compatible with zeros far off the line. It constrains no
individual zero. It is **blocked by DH**.

The O8 controls have no FE, so `W` is not defined for them. Once primes enter (`2a ≥ log 2`), the form depends on the finitely many
values `Λχ(n)`, `n ≤ e^{2a}`, and becomes a finite computation: outcome (d), see §2.3.

### 2.3 Why the support must grow to all of ℝ (Weil), and what a fixed support gives
- (⇐) Under GRH, `W(g * g̃) = Σ_γ |ĝ(γ)|² ≥ 0` for every support [PROVED-lit].
- (⇒, local form) [PROVED-here as a sketch, assuming ρ₀ is the only off-line zero within `O(1)` of `t₀`]. Suppose
  `ρ₀ = 1/2 + τ + it₀` with `τ > 0`, so the pair is `γ = t₀ ∓ iτ`.
  1. Take `g(u) = e^{−it₀u}(φ(u − a + w) − φ(u + a − w))`, where `φ ≥ 0` is a bump of width `w`. Then the pair contributes
     `2Re[ĝ(t₀−iτ) conj ĝ(t₀+iτ)] ≈ −8 sinh²(τ(a−w))‖φ‖₁²`.
  2. The on-line zeros contribute `≲ w^{−1} log t₀ · ‖φ‖₁²` (about `w^{−1}` units of zero density `(1/2π)log t₀`), and the
     mirror pair at `−t₀` contributes `O(e^{−c t₀ w})`.
  3. So `W < 0` as soon as `a ≳ (2τ)^{−1} log(C log t₀) + w`.
- Reading this backwards: **positivity at a fixed support `a` excludes off-line zeros only in the region
  `τ > log(C log T)/(2a)` up to height `T`.** At a fixed `β = 1/2 + δ`, this covers heights up to `T ≈ exp(e^{2aδ}/C)`, which is
  a finite height window (d).
- Proving positivity at support `a` is itself a finite computation with `Λχ(n)`, `n ≤ e^{2a}`. It is at least as hard as
  certifying the zeros up to that height, so it is (d).
- At the proved support (`a ≤ log 2/2`) the window is empty, because `log(C log T)/(2a) > 1/2`, which is the largest possible `τ`.

### 2.4 Pair correlation and low-lying zeros (support (−1,1), (−2,2))
- Montgomery (1973, pair correlation with `|α| < 1`) [COND on RH]. Özlük–Snyder (1993/99, quadratic characters, one-level density
  with `supp φ̂ ⊂ (−2,2)`) [COND on GRH]. Iwaniec–Luo–Sarnak (2000, families, `(−2,2)` and beyond) [COND on GRH]. All from memory.
- Without GRH, the zero sums contain `φ(γL/2π)` with `Im γ = −τ`, of size up to `e^{τ L σ_supp}`, where `L = log(conductor)` is
  the family scale. So the unconditional forms are statements that off-line zeros are *rare on average*: zero density for families
  (c), or the proportion of nonvanishing at `1/2`.
- For a single χ₋₄ the family statement carries weight `1/|family|`. Unconditional Montgomery-type formulas for `F(α)` replace
  `x^{iγ}` by `x^{ρ−1/2}`, and then they are mean squares of `Σ x^ρ w(·)`, i.e. the (e) object of §3.2.
- The support threshold is the crux: **support beyond the "diagonal" range is exactly where GRH-strength input or an
  off-diagonal (Kloosterman/large-sieve) evaluation is needed.** The off-diagonal evaluations are family averages (c).

### 2.5 Other unconditional uses of "Euler product + FE" in the explicit formula
- **de la Vallée Poussin and Stechkin positivity.**
  - Mechanism: `Re(3 + 4χ(p)p^{−it} + χ²(p)p^{−2it}) ≥ 0` uses unitary local factors, and the FE or Hadamard growth bounds the
    archimedean side.
  - Limit: the zero term `1/(σ−β)` beats the archimedean term only within `≍ 1/log(q|t|)` of `σ = 1`. This is (a), and Siegel or
    Landau–Page for the real case is also (a).
  - Controls: the argument needs only the Euler product with `|χ(p)| ≤ 1` and polynomial growth, so it holds verbatim for O7,
    O8/O8′/O8c and (with a Beurling PNT) for Beurling systems. Blocked; (a).
- **Deuring–Heilbronn repulsion and Linnik's density** [PROVED-lit]: (b)/(c).
- **Odlyzko–Poitou–Serre positivity** [PROVED-lit, from memory]. Test functions with `Re f̂ ≥ 0` on the whole strip
  `|Im γ| ≤ 1/2` make the zero side ≥ 0 *unconditionally*. The output is a lower bound on the conductor or discriminant, i.e. a
  statement about `q`, not about zeros. Off-line zeros are absorbed by design, so this is not a zero constraint.
- **Beurling–Selberg majorants, `N(T+1) − N(T) ≪ log qT`, and Selberg's `S(t)` moments** [PROVED-lit]: zero counting, (c)/(d).

## 3. The undecided window
### 3.1 Orders of magnitude (fixed χ = χ₋₄, zero pair at `β₀ ± iγ₀`, `1/2 < β₀ < 1`)
| statistic | shift from a genuine zero | shift from the 1-bounded controls (O8/O8′/O8c) | best known unconditional error | class |
| --- | --- | --- | --- | --- |
| `ψ(x,χ)` | `x^{β₀}/|ρ₀|` | `x^{β₀}/β₀` (O8′), same order | `x·exp(−c(log x)^{3/5}(log log x)^{−1/5})` | (b) |
| `M(X) = ∫_X^{2X}|ψ(x,χ)|²x^{−2}dx` | `X^{2β₀−1}/|ρ₀|²` | `X^{2β₀−1}(2^{2β₀−1}−1)/((2β₀−1)β₀²)`, same order | `X·exp(−c(log X)^{3/5−ε})` | (b); any `X^{2θ−1}` bound is (e) |
| `V(x,H) = Σ_y|A(y)|²` | `H²x^{2β₀−1}` | `H²x^{2β₀−1} + O(H x^{β₀} log x)` | `o(H²x)` for `H ≥ x^{1/6+ε}` | (c) |
| `C(h)`, `h ≠ 0`, individual | `𝔖(h)x^{2β₀−1}` (quadratic) | `≍ ε(h)𝔖(h)x^{β₀}` (linear) | none (parity barrier) | window |
| BV/BDH, fixed `q` | `x^{β₀}` | `x^{β₀}` | `x(log x)^{−A}` (Siegel–Walfisz) | (a) |

- **Control check for `M`** (float, O8′ with `β₀ = 0.75`). The ratio of `M_F(X)` to the model is 0.989, 1.021, 1.006, 0.996 and
  1.004 at `X = 10³, 10⁴, 10⁵, 10⁶, 5·10⁶`.
- **The same statistic for χ₋₄.** `M_χ(X) = 0.167, 0.097, 0.131, 0.054, 0.069`. It oscillates around the GRH diagonal
  `ln 2·Σ_ρ 1/|ρ|² = 0.1078`, where `Σ_ρ 1/(ρ(1−ρ)) = 2ξ'/ξ(1,χ₋₄) = 0.155568` is an unconditional identity [PROVED-here from
  Hadamard and the FE].
- **Conclusion:** a genuine zero and the control move the one-point and mean-square statistics by the same power. The window
  `[x^{2β₀−1}, x^{β₀})` opens **only** for correlation statistics in which the control's perturbation `Λ_F − Λχ` pairs linearly
  with a main term. By the S3 disjointness lemma, a genuine zero never does.

### 3.2 Mean square ⇔ zero-free strip (type (e)) [PROVED-here]
**Proposition F4.3.** Let `θ ∈ [1/2, 1)`.
- (i) If `∫_X^{2X}|ψ(x,χ)|² dx ≤ C X^{2θ+1}` for all `X ≥ X₀`, then `L(s,χ) ≠ 0` on `Re s > θ`.
- (ii) Conversely, if `L(s,χ) ≠ 0` on `Re s > θ`, then `∫_X^{2X}|ψ(x,χ)|² dx ≪ X^{2θ+1} log⁴X`.

*Proof.*
- (i):
  1. Fix `σ > θ`. Summing the hypothesis over dyadic blocks gives `∫_1^∞ |ψ(x,χ)|² x^{−2σ−1} dx ≪ Σ_k 2^{−2k(σ−θ)} < ∞`.
  2. So `φ(v) := ψ(e^v,χ)e^{−σv} ∈ L²(0,∞)`.
  3. For `Re s > σ`, Cauchy–Schwarz gives `∫_0^∞|φ(v)|e^{−(Re s−σ)v} dv ≤ ‖φ‖₂(2(Re s−σ))^{−1/2}`. So
     `G(s) := ∫_1^∞ ψ(x,χ)x^{−s−1} dx` converges absolutely and is holomorphic on `Re s > σ`.
  4. For `Re s > 1`, `G(s) = −L'/L(s,χ)/s`, by partial summation.
  5. By uniqueness of continuation, `L'/L(s,χ)` has no poles on `Re s > σ`. Let `σ ↓ θ`. ∎
- (ii): Use the truncated explicit formula `ψ(x,χ) = −Σ_{|γ|≤x} x^ρ/ρ + O(log²(qx))` and `N(T+1) − N(T) ≪ log(qT)`
  [PROVED-lit]. These give `ψ(x,χ) ≪ x^θ log²x` pointwise. ∎

So an unconditional mean-square bound at any `θ < 1` is, up to `log⁴`, the same as a zero-free strip. That is type (e), and it is
the L²-version of the type A criterion of S3 §1. (i) needs no sign; this is the two-sided form, so it cannot be weaker than type A.
Unconditionally only (b) is known.

**Cramér** [PROVED-lit, from memory; COND on RH]: `∫_2^X (ψ(x)−x)² x^{−2} dx ~ (Σ_ρ m_ρ²/|ρ|²) log X`. The χ-analogue is the
`M_χ` numerics above. Without RH, the only known bounds are the (b) upper bound and the Ω lower bound `≫ X²` from a single zero on
the line (Landau/Schmidt, formalised as `OmegaPsi.lean` in the candidates note §8.2). Neither decides `β₀ ∈ (1/2,1)`.

### 3.3 Landau-type Ω results, Turán's power sums, Kaczorowski–Pintz [PROVED-lit, from memory]
- `ψ(x,χ) = Ω±(x^{Θ−ε})`, where `Θ = sup β`. Turán's method gives localised versions: if `ρ₀` exists, then
  `|ψ(x,χ)| ≥ x^{β₀}e^{−c log x/log log x}` for some `x ∈ [X, X^{C}]`. Kaczorowski–Pintz count sign changes.
- All of these run in the **converse** direction (zero ⇒ large oscillation). They are lower bounds consistent with any zero set,
  and they constrain nothing. The unconditional ones are sharp at `β = 1/2` (candidates note §8.2).

### 3.4 Bombieri–Vinogradov, Barban–Davenport–Halberstam, Montgomery–Hooley [PROVED-lit]
- These have error `x²(log x)^{−A}` summed over `q ≤ Q`. The proofs combine the large sieve, which is valid for any bounded
  coefficients, with Siegel–Walfisz for `q ≤ (log x)^B`, which is (a).
- For a fixed `q` they contain nothing beyond Siegel–Walfisz.
- **Control test.** For O8′, the twisted family `F·χ'` (χ' mod q) consists of 1-bounded multiplicative functions, and
  `ψ_{Fχ'} = ψ_{χχ'} + O(x^{β₀})`. So large sieve + SW, and hence BV, holds verbatim for the control family. **Blocked by
  O8/O8′/O8c.** The error is above the window, (a).

### 3.5 Inside the window: is any unconditional estimate known?
- The window needs a statistic with a main term `≍ x`, with which the control pairs linearly, measured at power accuracy `x^β`
  with `2β₀ − 1 ≤ β < β₀`. The candidates are:
  - individual `C(h) = Σ Λχ(n)Λχ(n+h)`, which equals `ε(h)Σ_{n odd} Λ(n)Λ(n+h)`;
  - weighted averages with `Σ_h w(h)ε(h)𝔖(h) ≠ 0`.
- Fejér averages `V(x,H)` do not qualify. The average of `ε𝔖` over `h` is 0, the control's diagonal shift
  `H·Σ(Λ_F² − Λχ²) ≍ −Hx^{β₀}log x/β₀` (O8′; 0 for O8) lies *below* the background `Hx log x`, and the quadratic shifts agree.
- **Known:** nothing. No asymptotic is known for a single `C(h)`, even with the error `o(x)`: this is the parity barrier, and GRH
  does not give it either. The averaged Hardy–Littlewood results (Mikawa, Perelli–Pintz, MRT) save only log powers: their error is
  `≫ x^{β₀}`, above the window, so the controls satisfy them (S4 §4 transfer lemma).
- [CONJ] Hardy–Littlewood with error `O(x^{1/2+ε})` would lie in the window exactly when `β₀ ∈ (1/2, 3/4]`.
  - There it would be *violated by the controls* but would *not exclude* a genuine zero.
  - For `β₀ > 3/4` it would exclude a genuine zero, within the S3 model [CONJ].
  - So even the strongest conjectural correlation input sees only `β₀ > 3/4`.
- **Structural remark** [PROVED-here]. A window estimate separates the *controls* from χ₋₄, but it does **not** constrain
  zeros: by construction it is consistent with a genuine zero at `β₀`. Passing the controls is necessary but not sufficient.
  A useful input needs error `< x^{2β₀−1}` on a correlation (harder than type A by S3 §3), or `< x^{β₀}` on a one-point or
  mean-square statistic (which is (e), by §3.2).

## 4. Control matrix
| item | DH | O7 | O8/O8′/O8c | O8″ | Beurling | class |
| --- | --- | --- | --- | --- | --- | --- |
| small-support Weil positivity (`2a < log 2`) | holds (same `W`) | n/a (no FE) | n/a (no FE) | — | n/a | blocked by DH; (d) |
| fixed support `a` with primes | finite data `Λχ(n ≤ e^{2a})` | — | — | — | — | (d) |
| Weil positivity for all supports | fails (off-line zeros) | — | — | — | — | = GRH [PROVED-lit] |
| pair correlation / one-level density | — | — | — | — | — | [COND]; unconditional forms (c) |
| dlVP / Stechkin / Siegel / Deuring–Heilbronn | — | holds | holds | — | holds | (a)/(b) |
| Odlyzko–Poitou positivity | — | — | — | — | — | constrains `q`, not zeros |
| mean square `M(X) ≪ X^{2θ−1}` | fails at `σ>1` | — | fails for `θ<β₀` (numerics) | fails | fails | (e), Prop. F4.3 |
| Cramér asymptotic | — | — | — | — | — | [COND RH] |
| Landau / Turán / Kaczorowski–Pintz Ω | holds | holds | holds | holds | holds | converse only |
| BV / BDH / Montgomery–Hooley, fixed `q` | — | holds | holds (twisted family) | — | — | (a) |
| window `[x^{2β₀−1}, x^{β₀})` for `C(h)` | — | — | would fail | — | — | not known; [CONJ] HL-√x only for `β₀ ≤ 3/4`, and then not a zero constraint |

## VERDICT
**NEGATIVE for F4.**
1. The explicit formula is the joint object, but everything provable about it unconditionally for a fixed χ falls into one of three
   groups:
   - (i) prime-free small-support positivity (Lemma F4.1, with `a₀ = 0.2241` for χ₋₄; `λ_min(log 2/2) ≈ 0.433`, float). This
     is FE-only and holds verbatim for DH (Lemma F4.2).
   - (ii) fixed-support positivity with finitely many primes, which gives only the region `τ > log(C log T)/(2a)`, a finite
     window (d).
   - (iii) positivity arguments of dlVP, Deuring–Heilbronn or Odlyzko type, which are (a)/(b), or give no zero constraint.

   Full support is Weil's criterion, equivalent to GRH. Pair correlation and low-lying-zero results are GRH-conditional, or family
   densities (c).
2. **Window.** For every one-point or mean-square statistic there is no window: a genuine zero and the 1-bounded controls move
   `ψ` by `x^{β₀}` and `M(X)` by `X^{2β₀−1}` (O8′ model ratio 1.00 ± 0.02 up to `5·10⁶`, float). Any power-saving bound is (e)
   (Prop. F4.3, [PROVED-here]).

   The window `[x^{2β₀−1}, x^{β₀})` exists only for individual shifted correlations, where nothing is known (parity). Even there
   an estimate in the window would separate the controls from χ₋₄ without constraining zeros.
3. The candidates closest to escaping, neither of which is an escape:
   - (α) Hardy–Littlewood with error `x^{1/2+ε}` for `Σ Λχ(n)Λχ(n+h)`. This is [CONJ], beyond parity, and in the window only for
     `β₀ ≤ 3/4`, where it does not exclude the zero.
   - (β) A quantitative positivity margin for the Weil form at support `a ≳ 1`. The numerics show that the margin collapses to
     the discretisation floor (about `2·10⁻⁴`) at `a ≈ 1` for χ₋₄, so no perturbative argument is available.

   No known unconditional estimate uses the Euler product and the FE jointly to give a power saving on the Λ/μ side below
   `Re s = 1`.
