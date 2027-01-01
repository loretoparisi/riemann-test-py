# The classical analytic route: Riemann–Siegel, Hardy, Hardy–Littlewood, Selberg, Levinson, Conrey

Status: research note, 2027-01-01. Request:
`grok2claude/inbox/claude/2027-01-01-1050-grokbot-classical-analytic-route-riemann-siegel-hardy.md`.
Companion: `docs/plans/hardy-theorem-blueprint.md` (the Lean Hardy formalisation now in progress on
`box/hardy-theorem`, files `lean/RiemannLab/Hardy/*.lean`).

**Honesty label.** Nothing in this note proves RH, GRH, `PickHypF` or any zero-free region to the
right of `Re s = 1/2`. The classical critical-line methods are theorems about zeros *on* the line.
By construction they cannot exclude zeros *off* the line. The note explains why, and ranks the Lean
targets the route does offer.

---

## 1. Summary verdict

1. **No usable one-sided quantity for our bridges.** Every positivity or one-sidedness step in
   Hardy, Hardy–Littlewood, Selberg, Levinson and Conrey lives in the height variable `t` on the
   critical line, or is a mean-value inequality (Cauchy–Schwarz, Jensen's concavity of `log`).
   Our bridges need something else. The Landau bridge needs one-sidedness in the Dirichlet variable
   `log n`, on a half-plane `Re s > β` with `β > 1/2`. `PickHypF` needs positivity of the
   counterterm `𝓒ᴱ` at nodes in `(3/4, 1)`.
2. **Hardy's argument is Landau-type, but in the wrong variable.** It is Landau's principle for the
   Laplace transform `∫ Ξ(t) e^{φt} dt` of the function `Ξ(t)` on the line, at the real boundary
   point `φ = π/4`. The Lean `LandauNonneg.lean` does the same for the Laplace transform
   `Σ a_n e^{-s log n}` of the measure `Σ a_n δ_{log n}`. Hardy's theorem is a *negative* Landau
   statement: the `t`-measure is **not** eventually one-signed.
3. **DH test (decisive).** Take the Davenport–Heilbronn function `f_DH`: a combination of two
   L-functions mod 5, with a functional equation but no Euler product. It satisfies every input of
   Hardy's proof and of the Hardy–Littlewood proof. It has infinitely many zeros on the line and
   `≫ T` zeros with `σ > 1`. Under GRH for the two L-functions plus a spacing hypothesis,
   Bombieri–Hejhal prove that 100% of its zeros lie on the line. So whatever follows from these
   methods also holds for `f_DH`, and `f_DH` violates RH and (obstruction O6) `PickHypF`.
   **Verdict: no-go for `PickHypF` and for the β-gap.**
4. **κ = 1 would still not give RH.** `κ` is a density, so finitely many off-line zeros, or `o(T log T)`
   of them, are invisible to it. `f_DH` shows this concretely, under the Bombieri–Hejhal hypotheses.
5. **Lean value.** Hardy's theorem is a genuine new formal result. Mathlib has `hardyZ` with its
   realness, parity and zero criterion (`Mathlib/NumberTheory/LSeries/HardyZ.lean`), but **not**
   Hardy's theorem. Hardy–Littlewood `N₀(T) ≫ T` can be formalised but is expensive.
   Riemann–Siegel with an explicit error is a large project, and its payoff is numerical
   (certifying zeros), not logical. None of these has any zero-free consequence.

---

## 2. Riemann–Siegel

### 2.1 The formula

`Z(t) = e^{iθ(t)} ζ(1/2 + it)` is real for real `t`, and even. Here

- `θ(t) = arg Γ(1/4 + it/2) − (t/2) log π`
  `= (t/2) log(t/2π) − t/2 − π/8 + 1/(48t) + 7/(5760 t³) + O(t^{-5})` (Stirling).

The Riemann–Siegel formula (Titchmarsh §4.16–4.17; Edwards ch. 7; section numbers throughout refer to Titchmarsh 2nd ed. 1986
and Edwards 1974, quoted from memory, so verify before citing in a paper) is

```
Z(t) = 2 Σ_{n ≤ N} n^{-1/2} cos(θ(t) − t log n) + R(t),   N = ⌊√(t/2π)⌋,
R(t) = (−1)^{N−1} (t/2π)^{-1/4} [C₀(p) + C₁(p)(t/2π)^{-1/2} + …],   p = frac(√(t/2π)),
C₀(p) = cos(2π(p² − p − 1/16)) / cos(2πp).
```

Gabcke (Dissertation, Göttingen 1979) gives explicit error bounds, for example `|R(t) − (main
C₀ term)| ≤ 0.127 t^{-3/4}` for `t ≥ 200`. These are the bounds used in rigorous zero
verification (Odlyzko–Schönhage; Platt and Trudgian, 2021, RH verified to height `3·10¹²`).

The formula is the approximate functional equation `ζ = Σ_{n≤x} n^{-s} + χ(s) Σ_{n≤y} n^{s−1} +
error` (Hardy–Littlewood, Titchmarsh §4.12) at the symmetric point `x = y = √(t/2π)`. The error
has an asymptotic expansion, obtained by a saddle-point evaluation of the Riemann–Siegel integral

```
ζ(s) = ∫_{0↙1} (e^{iπx²} x^{-s}) / (e^{iπx} − e^{-iπx}) dx + χ(s) ∫_{0↘1} (…) dx
```

(Edwards §7.9; Siegel 1932, §1).

### 2.2 What Riemann knew

C. L. Siegel, *Über Riemanns Nachlaß zur analytischen Zahlentheorie*, Quellen und Studien zur
Geschichte der Mathematik, Astronomie und Physik, Abt. B: Studien 2 (1932), 45–80 (Gesammelte
Abhandlungen I, 275–310). From Riemann's unpublished papers, Siegel reconstructed:

- the asymptotic formula above, with the first correction terms `C₀, C₁`;
- the integral representation of `ζ` that bears both names, and a second representation that
  splits `ξ` into two conjugate pieces;
- numerical values of the first zeros. Riemann computed `γ₁ ≈ 14.1386` and the next ones to a
  few decimals; Edwards §7.6 discusses them.

Riemann's 1859 remark that "approximately all" roots of `ξ(t)` are real has no proof in the
Nachlass. Siegel and Edwards (§1.19, §7.8) both note that the papers contain no argument for RH,
and no argument that a positive proportion of zeros lies on the line. One reading of "approximately
all" is `N₀(T) ~ N(T)`, the κ = 1 statement of §4.5 below. That statement is still open, and it
does not imply RH anyway.

### 2.3 Relevance to our bridges

The Riemann–Siegel formula is an identity about `ζ` on the line (and near it). Its main term is
the Dirichlet polynomial `Σ_{n ≤ √(t/2π)} n^{-1/2-it}`, and the coefficients enter only through
`n^{-1/2}`. It has no positivity. DH has a Riemann–Siegel formula of the same shape (Gauss sums
mod 5 in place of `1`). **Verdict: a computational tool, not a bridge input.** The one practical
use is certifying sign changes of `Z` on long ranges (Gram points, Turing's method), which the
`Cert/` certificates already do by other means.

---

## 3. Hardy (1914) and Hardy–Littlewood (1921)

### 3.1 Hardy's theta argument (the one in the Lean blueprint)

G. H. Hardy, *Sur les zéros de la fonction ζ(s) de Riemann*, C. R. Acad. Sci. Paris 158 (1914),
1012–1014. See Titchmarsh §10.5 and Edwards §11.2.

Let `Ξ(t) = ξ(1/2 + it)`; it is real and even. Mellin inversion of Riemann's theta formula gives,
for `|φ| < π/4`,

```
(1/2π) ∫ Λ(1/2+it) e^{φt} dt = e^{iφ/2} θ(e^{2iφ}) − 2 cos(φ/2),   θ(x) = Σ_{n∈ℤ} e^{-πn²x}
```

(this is the blueprint's normalisation, checked with mpmath to 30 digits). As `φ ↑ π/4`, the
argument `x = e^{2iφ}` tends to the cusp `x = i`. There `θ` vanishes to infinite order:
`θ(i + δ) ≈ 2 δ^{-1/2} e^{-π/(4δ)}`. So every derivative `d^{2k}/dφ^{2k}` of the right side stays
bounded (by about `2^{1−2k}`) as `φ ↑ π/4`.

Suppose `Λ(1/2+it)` had constant sign for `t > T`. The `2k`-th derivative of the left side is the
moment `∫ Λ t^{2k} e^{φt} dt`. As `φ ↑ π/4`, monotone convergence applies on `(T, ∞)`. Moreover
`|Λ(1/2+it)| ≍ t^{-1/4} |ζ(1/2+it)| e^{-πt/4}` (Stirling), so the limit is controlled by
the tail `∫_T^∞ |Λ| t^{2k} e^{πt/4} dt`. That tail either diverges or grows at least like
`(T+1)^{2k}` times a fixed positive constant. It beats the bounded right side once `k` is large.
Contradiction. This is the content of `Hardy/Main.lean` (`hardy_of_inputs`).

### 3.2 Why this is Landau's theorem in the `t` variable

Landau (1905): a Dirichlet series with `a_n ≥ 0` has a singularity at the real point of its
abscissa. Lean: `LSeries.summable_of_taylor_nonneg` (`LandauNonneg.lean`) proves this through the
Taylor coefficients at a real point, which are the moments `Σ a_n (log n)^k n^{-c}` of the
positive measure `Σ a_n δ_{log n}`. Hardy's step is the same move:

| | Landau (our bridge) | Hardy |
|---|---|---|
| measure | `Σ a_n δ_{log n}` on `[0, ∞)` | `Λ(1/2+it) dt` on `ℝ` |
| transform | `Σ a_n e^{-s log n}` | `∫ Λ(1/2+it) e^{φt} dt` |
| real boundary point | abscissa `σ_a` | `φ = π/4` |
| one-sided hypothesis | `a_n ≥ 0` (or `≤ h_n`) | `Λ(1/2+it)` one-signed for `t > T` |
| moments | `Σ a_n (log n)^k n^{-σ}` | `∫ Λ t^{2k} e^{φt} dt` |
| conclusion | continuation past `σ_a` impossible | bounded derivatives impossible |

The difference is decisive for us. In the Landau bridge the positivity hypothesis is *what we want
to prove*: `c ≥ 0` with `L · LSeries c = G` holomorphic on `Re s > β`. If it held, it would give
zeros only where `G` vanishes. Hardy *disproves* positivity in `t`, and that gives zeros on the
line. Hardy's theorem says the `t`-measure is **not** eventually one-signed, so it produces no new
one-signed object. The Euler product never enters (see §6).

### 3.3 Hardy–Littlewood: sign changes and `N₀(T) ≫ T`

G. H. Hardy, J. E. Littlewood, *The zeros of Riemann's zeta-function on the critical line*,
Math. Z. 10 (1921), 283–317. See Titchmarsh §10.6–10.8 and Edwards §11.3–11.4.

For `H` a large constant, compare on `[t, t+H]`:

- `I(t) = ∫_t^{t+H} Z(u) du` and `J(t) = ∫_t^{t+H} |Z(u)| du`;
- `J(t) ≥ |∫_t^{t+H} ζ(1/2+iu) du| = H + O(…)`. The leading Dirichlet coefficient `a₁ = 1` gives
  the main term. Titchmarsh uses a Cesàro-smoothed version with a weight.
- `∫_T^{2T} |I(t)|² dt ≪ T H^{3/2}`, so typically `|I(t)| ≪ H^{3/4} = o(H)` (exponents as in
  Titchmarsh's smoothed version, §10.7–10.8). The proof expands `Z` by the approximate functional
  equation; the phase `θ(t) − t log n` oscillates, so only the diagonal survives.

So `|I(t)| < J(t)` for all but a small measure of `t ∈ [T, 2T]`. The strict triangle inequality
`|∫Z| < ∫|Z|` then forces a sign change in `[t, t+H]`. Summing over disjoint intervals gives
`N₀(T) ≥ A T`. The same paper shows, from `∫_0^T Z(t) dt = O(T^{1/4})`, that every interval
`[T, T + T^{1/4+ε}]` contains a zero of odd order. Later work reduced the exponent (Moser;
Karatsuba).

**The one-sided quantity** is the triangle inequality `|∫ Z| ≤ ∫ |Z|` together with the lower
bound `∫|Z| ≳ H`. Both live on the critical line, and both hold for any function with a
functional equation, realness on the line, leading coefficient `a₁ = 1` and the usual mean value.
DH qualifies.

---

## 4. Selberg, Levinson, Conrey, and the quantities behind κ

Notation: `N(T)` counts zeros with `0 < γ ≤ T`, `N₀(T)` counts those on the line, and
`κ = liminf N₀(T)/N(T)`.

### 4.1 Selberg (1942): κ > 0

A. Selberg, *On the zeros of Riemann's zeta-function*, Skr. Norske Vid. Akad. Oslo I 1942,
no. 10, 1–59. See Titchmarsh §10.9–10.22 and Edwards §11.5.

Selberg runs the Hardy–Littlewood argument on `Z(t)|φ(1/2+it)|²`. The mollifier
`φ(s) = Σ_{ν < X} β_ν ν^{-s}` is a truncation of `ζ(s)^{-1/2}`, smoothed. Mollifying removes the
`log` loss from the large values of `|ζ|`, and the count becomes `N₀(T) ≥ c T log T`. The one-sided
steps are again `|∫ Zφ²| ≤ ∫ |Zφ²|`, Cauchy–Schwarz, and positivity of `|ζφ²|²` mean values.
The Euler product enters only mildly, through the multiplicative structure of the coefficients
`β_ν` of `ζ^{-1/2}` in the mean-value computations. A by-product is Selberg's density estimate
`N(σ, T) ≪ T^{1 − (σ−1/2)/4} log T`. It gives **density**, not emptiness, for `σ > 1/2`.

### 4.2 Levinson (1974): κ > 1/3

N. Levinson, *More than one third of zeros of Riemann's zeta-function are on σ = 1/2*,
Adv. Math. 13 (1974), 383–436. Expositions: Conrey 1989 §2 (below); Iwaniec, *Lectures on the
Riemann zeta function*, AMS University Lecture Series 62 (2014), the modern account; see also the
end-of-chapter notes to Titchmarsh ch. X (Heath-Brown, 2nd ed. 1986).

The method has three steps.

1. **Reduce to a combination.** By the functional equation, `ζ(1/2+it) = 0` exactly when
   `Re(e^{iθ}G(1/2+it)) = 0` for a suitable combination, for example
   `G(s) = ζ(s) + ζ'(s)/ℓ(s)` with `ℓ ≈ log(t/2π)` (Conrey uses a general
   `G = Q(−(1/ℓ) d/ds) ζ`, with `Q` a polynomial and `Q(0) = 1`). So `N₀(T)` is at least the
   number of times `arg G` changes by `π` along the line. The argument principle bounds the change
   in `arg G` by the number of zeros of `G` with `σ < 1/2`.
2. **Count the defect with Littlewood's lemma.** For `a = 1/2 − R/ℓ`,
   ```
   2π Σ_{β_G > a, 0<γ_G≤T} (β_G − a) = ∫_0^T log|Gψ(a+it)| dt + O(…),
   ```
   and Jensen's inequality (concavity of `log`) gives
   ```
   (1/T)∫ log|Gψ|  ≤  (1/2) log((1/T) ∫_0^T |Gψ(a+it)|² dt).
   ```
   The result is `κ ≥ 1 − (1/R) log c(R, Q, θ)`, where `c = lim (1/T)∫|Gψ|²` is computed
   with a mollifier `ψ` of length `T^θ`.
3. **Optimise** over `R`, `Q` and the mollifier. Levinson had `θ = 1/2` and got `κ > 0.3474`.

**The one-sided quantities** are the nonnegativity of each term `β_G − a` in Littlewood's lemma
and Jensen's inequality. Both give an **upper** bound on a weighted count of zeros of `G` (not of
`ζ`) to the right of `a`. Off-line zeros of `ζ` are not excluded: they are hidden in the defect
`N(T) − N₀(T)`, which is bounded *above* by `(T/2π)·(ℓ/R)·log c`. Per unit height this bound is
of order `(log T)/R`, a positive density, so any zero set of size `o(T log T)` fits inside it.

### 4.3 Conrey (1989): κ > 2/5

J. B. Conrey, *More than two fifths of the zeros of the Riemann zeta function are on the critical
line*, J. reine angew. Math. 399 (1989), 1–26. Conrey takes the mollifier length to `θ = 4/7`,
using Deshouillers–Iwaniec bounds for Kloosterman sums. He gets `κ ≥ 0.4088`, with `κ* ≥ 0.4013`
for simple zeros.

Later records:

- Bui, Conrey, Young, *More than 41% of the zeros of the zeta function are on the critical line*,
  Acta Arith. 150 (2011), 35–64 (two-piece mollifier, `κ ≥ 0.4105`);
- Feng, *Zeros of the Riemann zeta function on the critical line*, J. Number Theory 132 (2012),
  511–542 (`κ ≥ 0.4128`);
- Pratt, Robles, Zaharescu, Zeindler, *More than five-twelfths of the zeros of ζ are on the
  critical line*, Res. Math. Sci. 7 (2020), Paper 2 (`κ ≥ 0.4172`).

### 4.4 What pushing κ to 1 requires

From `κ ≥ 1 − (1/R) log c`, reaching `κ = 1` needs `log c(R)/R → 0`, so the mollified mean square
must be essentially perfect at distance `R/ℓ` from the line. Farmer showed that this follows from
mollifiers of unbounded length: *Long mollifiers of the Riemann zeta-function*, Mathematika 40
(1993), 71–87 (the "θ = ∞ conjecture" gives 100% of zeros on the line, and simple). It is
equivalent in strength to off-diagonal (pair-correlation-type) mean-value conjectures. No
unconditional route is known.

### 4.5 Why κ = 1 still does not give RH

- **Density.** `κ = liminf N₀/N` ignores any set of `o(T log T)` zeros: finitely many off-line
  zeros, or `≍ T` of them, or `T^{1−δ}` of them. Littlewood's lemma counts with multiplicity and
  integrates. A single zero at `β₀ > 1/2` changes `∫_0^T log|Gψ(a+it)| dt` by `O(β₀ − a)`, against
  a main term of size `≍ T`.
- **Multiplicity.** `N₀` in Levinson's method counts zeros on the line with multiplicity via arg
  changes. Sign-change methods such as Hardy–Littlewood count only odd-order zeros. Neither
  controls zeros at `β ≠ 1/2` individually.
- **Concrete witness (conditional).** E. Bombieri, D. A. Hejhal, *On the distribution of zeros of
  linear combinations of Euler products*, Duke Math. J. 80 (1995), 821–862. For combinations of
  L-functions with a common functional equation, assuming GRH for the pieces and a weak spacing
  hypothesis, 100% of zeros lie on the line. DH is such a combination and has `≫ T` zeros in
  `σ > 1` (Davenport–Heilbronn 1936), and `≫ T` in every strip `1/2 < σ₁ < σ < σ₂ < 1`
  (Voronin, Karatsuba). So `κ = 1` together with infinitely many off-line zeros is consistent, at
  least conditionally.

---

## 5. Mapping to our bridges

| Bridge (Lean) | What it needs | What the classical route supplies | Verdict |
|---|---|---|---|
| One-sided Landau, `β < 1/2` (`OmegaPsi.lean`) | one zero with `Re ρ > β` | one certified zero `ρ₁` (`Cert/M2.lean`) already suffices; Hardy gives infinitely many | **proved** (already); Hardy adds nothing new |
| One-sided Landau, `β = 1/2` (`OmegaPsiHalf.lean`, `LandauMellinLimit.lean`) | a zero on the line with `C < 1/|ρ|` | `ρ₁` is optimal (smallest `|ρ|`); Hardy gives more zeros but larger `|ρ|` | **proved** (already); no improvement of the constant |
| One-sided Landau, `β ∈ (1/2, 1)` (`LandauZeroFree.lean`, `LandauPartialSum.lean`, `LandauMellin*.lean`) | `c ≥ 0` (or `≤ h`) with `L · LSeries c` holomorphic and zero-free on `Re s > β` | nothing: all one-sidedness lives in `t` on the line, and DH meets every hypothesis | **no-go** via this route; the open bound is `≍` a zero-free half-plane, which is GRH-strength |
| `PickHypF` (`CountertermPickF.lean`, `GRHIff.lean`) | guarded two-node Pick inequality for `𝓒ᴱ` on `(3/4, 1)` | nothing; `GRH ↔ PickHypF ∧ FinAE`, and DH violates `PickHypF` (O6) while meeting the hypotheses of Hardy and Hardy–Littlewood | **no-go**; any proof of `PickHypF` would be a GRH proof (modulo `FinAE`) |
| `FinAE` (`FinAEUncond.lean`, `docs/track3/finae_proof_plan.md`) | a.e. finiteness of `𝓒ᴱ` | zero-density estimates (Selberg) are consistent with it, but the planned Jensen + Borel–Cantelli proof uses only local counts `O(log T)`, already proved in the Step 5 classical batch | **not needed**; at most conditional support |
| β-gap, zeros with `β ∈ (1/2, 1)` | exclusion | Selberg/Levinson/Conrey give only density bounds (`N(σ,T) = o(N(T))`); Hardy gives nothing | **no-go**; exclusion is equivalent to GRH |

---

## 6. The DH test (a filter for any future candidate)

Davenport–Heilbronn function. Take `χ` mod 5 with `χ(2) = i` and

```
κ_DH = (√(10 − 2√5) − 2)/(√5 − 1),
f_DH(s) = ((1 − iκ_DH)/2) L(s, χ) + ((1 + iκ_DH)/2) L(s, χ̄).
```

Then `f_DH` has leading coefficient `a₁ = 1` and satisfies the functional equation of `L(s, χ)`
with root number `1`. Its completed function is real on `Re s = 1/2`. It has no Euler product.

References: H. Davenport, H. Heilbronn, *On the zeros of certain Dirichlet series*, J. London
Math. Soc. 11 (1936), 181–185 and 307–312; Titchmarsh §10.25 (section number from memory).

What carries over to DH:

- **Hardy–Littlewood.** Every input is present: the functional equation, realness of the
  rotated function on the line, the approximate functional equation and mean value, and
  `∫ f_DH(1/2+it) dt ≈ T` from `a₁ = 1`. So `N₀^{DH}(T) ≫ T` in the Hardy–Littlewood sense.
  A. A. Karatsuba, *On the zeros of the Davenport–Heilbronn function lying on the critical
  line*, Izv. Akad. Nauk SSSR Ser. Mat. 54 (1990), 303–315, proves the stronger
  `N₀^{DH}(T) ≥ T (log T)^{1/2 − ε}`.
- **Hardy's theta form.** The completed DH function is the Mellin transform of a combination of
  odd theta series `Σ n χ(n) e^{-πn²x/5}`. This combination is self-dual under `x ↦ 1/x`, and the
  cusp argument adapts to the cusps of `Γ₀(5)`. I have not checked the cusp details; the
  Hardy–Littlewood route above already gives infinitely many zeros on the line independently.
- **Selberg/Levinson-type methods** use the Euler product only in the mollifier mean values.
  Selberg stated (Amalfi 1989, *Old and new conjectures and results about a class of Dirichlet
  series*) that such combinations have a positive proportion of zeros on the line.
  Bombieri–Hejhal (§4.5) give 100% conditionally.

What fails for DH: RH, since it has `≫ T` zeros with `σ > 1`, and `PickHypF`, by obstruction O6.
The DH-based numerical check is in `docs/TESTS.md` and `docs/converse_done_criteria.md` item 6.

**Filter.** Any statement derived from Hardy's method, from Hardy–Littlewood, or from a
Levinson–Conrey count that does not use the Euler product *pointwise* holds for `f_DH`. It
therefore cannot imply `PickHypF`, a zero-free half-plane `Re s > β` with `β < 1`, or RH.
Mollifier mean values do use multiplicativity, but only inside averages whose outputs still hold
for `f_DH` (at least conditionally, §4.5). A viable candidate must fail for `f_DH`. It must use
the Euler product through something like the nonnegativity of the coefficients of `log L` or
`−L'/L`, or the arithmetic of `Λ(n)`, in a way an averaged method cannot see.

---

## 7. Lean targets, ranked

Check first: Mathlib (this worktree's `.lake`) has `hardyZ`, `abs_hardyZ`, `hardyZ_neg`,
`hardyZ_eq_zero_iff` and `continuous_hardyZ` in `Mathlib/NumberTheory/LSeries/HardyZ.lean`. It
has no Hardy theorem, no Riemann–Siegel theta function (listed there as a TODO) and no
Riemann–Siegel formula.

| Rank | Target | Feasibility | Payoff | Notes |
|---|---|---|---|---|
| 1 | **Hardy's theorem** `∀ T, ∃ t > T, ζ(1/2+it) = 0` (`Hardy.lean`, in progress) | high; pieces `Decay`, `ImagAxis`, `Strip`, `ThetaCusp`, `Main` per the blueprint | a new formal classical theorem, qualifying for a PR | no zero-free consequence; DH-invariant |
| 2 | Corollary: infinitely many **sign changes** of `hardyZ` (odd-order zeros), restated with Mathlib's `hardyZ` | high once 1 is done (the moment argument already gives sign changes) | a stronger form; links to Mathlib's API | a cheap add-on |
| 3 | `θ(t)` and its Stirling asymptotic; `Z(t) = e^{iθ}ζ(1/2+it)` (Mathlib's TODO) | medium; needs complex Stirling for `log Γ`, partly in Mathlib (real Stirling, `Gamma` bounds) | an upstreamable API; a prerequisite for 4 and 5 | — |
| 4 | Quantitative Hardy: a zero in `[T, T + T^{1/4+ε}]` (Hardy–Littlewood, via `∫_0^T Z = O(T^{1/4})`) | medium-low; needs a second-derivative test / van der Corput for `∫ e^{i(θ(t) − t log n)} dt` | the first density-type result on the line | — |
| 5 | **Hardy–Littlewood `N₀(T) ≥ A T`** | low-medium; needs the approximate functional equation (Titchmarsh §4.12) and a mean-square bound for the short integrals; several weeks | a strong classical formal result | still DH-invariant, no RH content |
| 6 | Riemann–Siegel main term with the explicit Gabcke error | low; saddle-point asymptotics with explicit constants, a large project | numerical (certified zeros via Gram points / Turing) | `Cert/` already certifies the zeros we use |
| 7 | Selberg κ > 0, Levinson κ > 1/3, Conrey κ > 2/5 | very low within the timeline (mollifier mean values, Kloosterman input for Conrey) | prestige only | no RH content (§4.5) |
| — | zero-free consequences for `Re s > 1/2` | none exist | — | DH test, §6 |

Suggested order after 1: do 2, then 3 (both small and upstreamable), then 4 if time allows. Do not
start 5–7 for RH purposes.

---

## 8. One-paragraph conclusion for Hexley

The classical critical-line route (Riemann–Siegel, Hardy, Hardy–Littlewood, Selberg, Levinson,
Conrey, BCY, PRZZ) is valuable as formalisation and useless as an RH lever, for one structural
reason. Its one-sided ingredients are Hardy's Landau-type moment argument in `t`, the triangle
inequality `|∫Z| ≤ ∫|Z|`, Cauchy–Schwarz for mollified means, and Littlewood's lemma with
Jensen's concavity. All of them act on the critical line or on averages, and none uses the Euler
product pointwise. So they hold for the Davenport–Heilbronn function, which has `≫ T` off-line
zeros and violates `PickHypF`. Even κ = 1 would be a density statement that leaves room for
infinitely many off-line zeros, as Bombieri–Hejhal's conditional theorem for DH-type combinations
shows. Verdicts: Landau one-sided bridge already proved for `β ≤ 1/2`, no-go for
`β ∈ (1/2, 1)`; `PickHypF` no-go (GRH-equivalent); β-gap no-go. The Lean payoff is Hardy's
theorem (in progress; not in Mathlib) and its sign-change and `θ(t)` add-ons.
