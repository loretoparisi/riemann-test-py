# Track 3: can arithmetic positivity give Pick positivity of `C(α)` without GRH?

Status: short assessment for task 4 of Hexley's G1 review (`grok2claude/docs/reviews/g1-review-2026-12-25.md`, §4 item 2).
Written 2026-12-26. Builds on `docs/track3/literature_review.md` (cited as LR §n) and `docs/track3/g1_report.md`.
This document does not repeat them.

**Nothing here proves RH or GRH.** Labels as in LR: **[proved]**, **[proved, sketch]**, **[conditional on GRH]**,
**[equivalent to GRH]**, **[conjectural/open]**.

**Conclusion: no transfer found.** None of the three frameworks (Weil, de Branges, Bernstein–Widder/moment problems)
gives Pick positivity of `C` on `(3/4,1)` from arithmetic input without GRH. In all three the same thing happens:
positivity is free at every *finite* level (fixed `α`, fixed cutoff, finite Dirichlet truncation, small support), and
what is missing is a limit or cross-line statement. The limit statements involved are equivalent to GRH (for `C_N → C`, using `FinAE`, which is proved in Lean: `finAE_of_ne_one`); the other missing objects do not exist or would already imply Pick PSD (§5). §4 states this
obstruction precisely.

Notation as in LR §0: `H(s) = Γ(s)(1/L(1−2s) − 1/L(1))`, `w = 1−2s`, the line `Re s = 1−α` is `Re w = σ := 2α−1`,
`f(x) = Σ_{n≥1} a_n e^{−x/n²}` with `a_n = μ(n)χ(n)/n` for `n ≥ 2` and `a_1 = 1 − 1/L(1)`. This series converges for
every `x > 0` unconditionally, by partial summation from `Σ μχ(n)/n = 1/L(1)` (the prime number theorem in progressions).
`C(α) ∈ [0,∞]` is the lower integral. The honest norm is `N(α) := ∫₀^∞ |f|² x^{1−2α} dx ∈ [0,∞]`.

---

## 1. Weil positivity (question (a))

**1.1 Why `W(g * g̃)` cannot be specialised to `C`.** Weil's functional is *linear* in the zero measure
`Z = Σ_ρ m_ρ δ_{γ_ρ}`. On the prime side it is linear in `Λχ`, because it comes from the logarithmic derivative `L'/L`.
`C(α)` is *quadratic* in `1/L`, i.e. in `μχ`. Two structural facts separate them.

- *Residues.* `L'/L` has a simple pole at each zero `ρ` with residue `m_ρ ∈ ℕ_{≥1}`. This is the only reason the zero
  side of the explicit formula is a **positive** measure: `Z ≥ 0` holds unconditionally, and RH/GRH is a statement
  about its *support*. `1/L` has a pole at a simple `ρ` with residue `1/L'(ρ) ∈ ℂ`, and this residue has no sign or phase
  constraint. Under contour shifts `C` picks up the weights `R_ρ = Γ(s_ρ)/(2L'(ρ))` (LR §6.2, §6.3; A3 in the G1 report).
  These weights are not linear functionals of `Z`. They depend on `L'(ρ)`, a nonlinear global function of all the zeros
  (through the Hadamard product). [proved]
- *No test function realises `C`.* An identity `C(α) = W(h_α)` would make `α ↦ C(α)` a linear image of `Z`. But a
  planted zero changes `C` by `|R|²/(2|α−α*|) + O(1)` (LR §6.3), which depends on `|L'(ρ_0)|^{−2}`, not on `ρ_0` alone.
  So no family `h_α` exists, even formally. [proved, sketch]

**1.2 What the explicit-formula toolbox *can* say about `|1/L|²`, and why it has the wrong sign.** The explicit-formula
toolbox controls `log|L|` linearly, through Jensen's formula or Littlewood's lemma (Titchmarsh §9.9). Let
`J_T(σ) = ∫_0^T log|L(σ+it)| dt`. Littlewood's lemma gives `J_T'(σ) = −2π N(σ,T) + (horizontal terms)`, with
`N(σ,T) = #{ρ : β > σ, 0 < γ ≤ T}`. Hence

```
J_T''(σ) = 2π Σ_{0<γ≤T} δ_{β}(σ)  ≥ 0     (up to the derivative of the horizontal boundary terms, which has no fixed sign).
```

This is the unconditional positivity that Weil's side encodes (`Δ log|L| = 2π Σ δ_ρ ≥ 0`). [proved; Littlewood]

For `C`, take logarithms of the integrand: `log|1/L|² = −2 log|L|`. So the "geometric-mean" analogue of `C`,
`G(α) = exp((1/T)∫_0^T log(|Γ|²|1/L(σ+it)|²) dt)`, satisfies `(log G)'' = (Γ part) − (4π/T) Σ δ_β`. Each zero gives
a **concave** kink in `log G`. Two consequences:

1. The explicit-formula positivity (`Z ≥ 0`) yields *concavity* of `log G` at zeros, which is the opposite of the
   log-convexity that Pick needs. Under GRH there are no kinks in `(1/2,1)`, and `log G` is smooth there.
   Even so, `log G` need not be convex: the horizontal term of Littlewood's lemma has no sign. For `χ₋₄`, with
   `(log G)''` taken in `σ` at `σ = 3/4` (`α = 7/8`), it is `−0.086` at `T = 21` and `−0.046` at `T = 40` [numerical], although
   all zeros up to height 60 are on the line. (An earlier version called this convexity equivalent to GRH; that was wrong.)
2. AM–GM (Jensen) gives only `C ≥ c·G`, a *lower* bound on `C`. The two-node inequality `C(m)² ≤ C(a)C(b)` needs an
   *upper* bound at the midpoint. No inequality in the other direction holds in general. [proved]

**1.3 Restricted supports.** The provable Weil statements (Yoshida 1992, Bombieri 2000, Connes–Consani 2021) are
those where the support is too small for primes to enter. The exact analogues on our side are already in hand and
are empty:

- the fixed cutoff `N_T` (LR §7.3, `truncF_integrable`);
- the finite Dirichlet truncation `C_N` of §4 below.

**Verdict (a): no transfer.** Weil positivity for *all* `g` is GRH, so "Weil ⇒ Pick" holds only through GRH. That is
not a transfer. The parts of Weil positivity that are provable carry no zero information, and the unconditional
positivity of `Z` has the wrong sign for `|1/L|²`.

---

## 2. de Branges spaces (question (b))

**2.1 `C(α)` is formally a de Branges norm, and that is the circularity.** Write `ξ(w,χ) = γ_χ(w) L(w,χ)` for the
completed L-function and `E_h(z) = ξ(1/2 + h − iz, χ)` (Lagarias 2005, 2006). On `Re w = σ = 1/2 + h`,
`|1/L(w)|² = |γ_χ(w)|²/|E_h(t)|²` with `t = 2y`. So

```
C(α) = (1/4π) ∫_ℝ |F_α(t)|² / |E_h(t)|² dt,    F_α = Γ(s) γ_χ(w) (1 − L(w)/L(1)),    h = 2α − 3/2 ∈ (0, 1/2).
```

This is the norm of the ambient space `L²(|E_h|^{−2} dt)` of `H(E_h)`. [proved, elementary]

Lagarias: `E_h` is Hermite–Biehler unconditionally for `h ≥ 1/2` (our `α ≥ 1`), and for `0 < h < 1/2` it is
Hermite–Biehler iff no zero has `β > 1/2 + h` (LR §4.3). **"`E_h` is Hermite–Biehler for every `h ∈ (0,1/2)`" is
[equivalent to GRH].** The `α`-range of `C` is exactly Lagarias' conditional `h`-range. So any argument that uses
`H(E_h)` structure on `(3/4,1)` starts from GRH.

**2.2 The Pick kernel of `C` is not a de Branges reproducing kernel.** Under GRH, `K(a,b) = C((a + b̄)/2)` is the
reproducing kernel of the space of transforms `Φ(a) = ∫_ℝ φ(u) e^{−a u} w(u) du`, `w(u) = |f(e^u)|² e^{2u}`.
With `a = iz`, `K` depends only on `z − w̄`, like the Paley–Wiener kernel `sin τ(z−w̄)/π(z−w̄)`. But:

- a de Branges space consists of **entire** functions, and a kernel `k(z − w̄) = ∫ e^{it(z−w̄)} dμ(t)` gives entire
  functions only when `∫ e^{c|t|} dμ(t) < ∞` for every `c` (compact support, the Paley–Wiener case, is an example);
- here `w ≥ 0` has exponential moments only in a bounded range (LR §6.5). So `Φ` is analytic only in the strip, and the
  space is a weighted strip (Hardy/Paley–Wiener-of-a-strip) space, not `H(E)` for any `E`. [proved, sketch]

Truncating `w` to compact `u`-support does give genuine de Branges/Paley–Wiener structure. That truncation is
`x ∈ [1/T, T]`, i.e. the fixed-cutoff barrier again.

**2.3 Per-line de Branges structure is free but carries no information across lines.** For each fixed `α` with
`C(α) < ∞`, the measure `μ_α = |Γ γ_χ|² |E_h|^{−2} dt` is a positive measure on `ℝ`. By the Krein–de Branges existence
theory (de Branges 1968, Ch. 2), `L²(μ_α)` contains a chain of de Branges spaces, unconditionally. But these spaces are
abstract: their `E` is not `ξ`, and chains for different `α` are unrelated. Pick positivity is a statement *across*
`α` (exponential convexity), so no single space or single chain encodes it. Within one de Branges chain the norms are
isometric along the chain, not exponentially convex in a parameter.

**2.4 de Branges' own positivity route is closed.** de Branges' sufficient condition (1986, 1992) is **false** for ζ
and for Dirichlet L (Conrey–Li 2000; LR §4.2). Burnol's Sonine spaces (2001, 2002) are unconditional because they are
archimedean, i.e. Fourier/Gamma only. They are the de Branges counterpart of Connes–Consani's archimedean positivity
and say nothing about zeros.

**Verdict (b): no transfer.** The only de Branges function attached to `1/L` on our strip is `E_h`, and its
Hermite–Biehler property on `(0,1/2)` is GRH. The Pick kernel of `C` lives in a strip space, not in a de Branges space.

---

## 3. Bernstein, Stieltjes, Hamburger (question (c))

**3.1 Correction to the question's premise.** "Laplace transform of a positive measure ⇔ completely monotone" is
Bernstein's theorem for *one-sided* transforms on a half-line. `C` is (under GRH) a **two-sided** Laplace transform with
density `w > 0` on both half-lines. The right characterisation is **exponential convexity** (Bernstein–Widder,
LR §3.3), which is exactly Pick PSD. CM is not known to follow from GRH (LR §6.5). On equally spaced nodes the moment-problem
form is Hamburger (Hankel PSD). Stieltjes positivity of the variable is automatic.

**3.2 The arithmetic density is signed at the linear level.**
`1/L(w) = Σ μχ(n) n^{−w} = ∫ e^{−wu} dM(u)`, with `M = Σ μχ(n) δ_{log n}`. This is a signed atomic measure (complex
for nonreal `χ`). The abscissa of convergence is `≤ 1` unconditionally. Convergence on all of `Re w > 1/2` is
[equivalent to GRH] (Littlewood's criterion and its analogue for `χ`). Bernstein–Widder, Hausdorff, Stieltjes and
Hamburger all need a **positive** measure. A Laplace transform of a signed measure has no PSD or CM structure.
[proved]

**3.3 At the quadratic level the density is positive only on the diagonal.** Expanding `|f|²` and integrating term
by term (formally):

```
C(α) "=" Γ(t) Σ_{m,n} a_m ā_n e^{t λ_{mn}},    t = 2 − 2α ∈ (0, 1/2),    λ_{mn} = log(m²n²/(m²+n²))  (≥ 0 for m, n ≥ 2).
```

- *Diagonal* (`m = n`): `D(α) = Γ(t) 2^{−t} Σ_n |a_n|² n^{2t}`. It is positive, and
  `Σ_{n squarefree, (n,q)=1} n^{2t−2}` converges **iff `t < 1/2`, i.e. `α > 3/4`**. So the endpoint `3/4` is the
  convergence abscissa of the positive diagonal. `D` is exponentially convex on `(3/4,1)` unconditionally: `Γ(t)` is a
  two-sided Laplace transform of a positive measure, and products of exponentially convex functions are exponentially
  convex. [proved, sketch]
- *Off-diagonal* (`m ≠ n`): the coefficients `μχ(m) μχ̄(n)/(mn)` have no sign. The double series is **nowhere
  absolutely convergent**: for fixed `m`, `e^{tλ_{mn}} ≍ m^{2t}` while `Σ_n 1/n` diverges. [proved]

So Pick PSD of `C` would follow from exponential convexity of the formal, not absolutely convergent and sign-indefinite,
correction `C − D` (the converse is not claimed). Nothing in the arithmetic of `μχ` gives that positivity except
cancellation of size `x^{1/2+ε}` in `Σ_{n≤x} μχ(n)`, which is GRH.

**3.4 Herglotz/Nevanlinna–Pick.** The genuine Nevanlinna–Pick criterion (Lagarias 1999: `Re ξ'/ξ > 0` on
`Re s > 1/2`, LR §3.1) is again about a log-derivative, whose residues are positive multiplicities. `Re(1/L)` has no
sign on any half-plane inside the strip. No Herglotz function built from `1/L` is known.

**Verdict (c): no transfer.** The arithmetic measure is signed (`μχ`). The positive measure `|f|²` is available but
represents `C` only where its transform converges, and that is GRH (§4).

---

## 4. The precise obstruction (common to (a)–(c))

Let `f_N = Σ_{n≤N} a_n e^{−x/n²}` and `C_N(α) = ∫₀^∞ |f_N|² x^{1−2α} dx`.

1. **[proved]** Each `C_N` is finite and exponentially convex on `(−∞, 1)`, unconditionally. `f_N` decays
   exponentially at `∞` and is bounded at `0`. `C_N` is a Laplace transform in `α` of the positive density
   `|f_N(e^u)|² e^{2u}`. So every Pick matrix of `C_N` is PSD for every `χ`. The same holds for any positive-weight
   smoothing of the truncation (Riesz or Cesàro means), and for the `x`-cutoff `N_T`.
2. **[proved]** Pick PSD is closed under pointwise limits. Hence `C_N(α) → C(α)` on `(3/4,1)` (or on a full-measure
   set, with `FinAE` and the guarded form) would give `PickHypF`.
3. **[conditional on GRH, sketch]** Under GRH, `Σ_{n≤x} μχ(n) ≪ x^{1/2+ε}`. Partial summation then bounds the tail of
   `Σ μχ(n) n^{−w}` on `Re w = σ > 1/2` by `≪ |w| N^{1/2−σ+ε}`. The factor `|Γ|²` absorbs `|w|²`, so `f_N → f` in
   `L²(x^{1−2α} dx)` and `C_N(α) → C(α) = N(α)`.
4. **[proved, sketch; uses `FinAE`, now a Lean theorem: `finAE_of_ne_one`]** If `L` has a zero with `β_0 > 1/2` (so `α* = (1+β_0)/2 ∈ (3/4,1)`), then for `α < α*` the honest
   norm is `N(α) = ∞` (LR §6.2). Fatou gives `liminf C_N(α) ≥ N(α) = ∞`, whereas `C(α) < ∞` for a.e. such `α` (FinAE).
   So `C_N → C` **fails** on a set of positive measure.

Hence **`C_N → C` a.e. on `(3/4,1)` is [equivalent to GRH]** (via `FinAE`, proved in Lean: `finAE_of_ne_one`). The positivity coming from arithmetic is always that of
the *honest* norm `N = lim C_N`. `N` is exponentially convex on its finiteness interval unconditionally, and that
interval contains `(3/4,1)` iff GRH (`grh_iff_finite_norm`). `C` extends `N` to the left of `α*` through the line
integrals of `|H|²`; this is not analytic continuation. It coincides with `N` to the right of every `α*` and differs from it (by residue terms `R_ρ x^{−s_ρ}`)
to the left. **Arithmetic positivity transfers to `N`, never to `C`. The identification `N = C` is the whole of GRH.**
This is the `μχ`-side version of the fixed-cutoff barrier (LR §7.3) and of Weil's small-support barrier.

A genuine transfer would have to supply one of the following:

- a positive representation of `C` that is valid across `α*` and does not come from `|f|²`;
- an inequality bounding the signed off-diagonal of §3.3 below by `−D`.

No such object appears in Weil (1952), Bombieri (2000, 2003), de Branges (1968, 1986, 1992), Lagarias (1999, 2005,
2006) or Burnol (2001, 2002). Searching further for one is a search for a proof of GRH. Per the G1 review, we stop here.

## 5. Summary table

| Route | Unconditional content | Missing step | Status of missing step |
|---|---|---|---|
| Weil `W(g*g̃) ≥ 0` | `Z ≥ 0` (positive multiplicities); small-support positivity | a linear identity `C = W(h_α)` (does not exist: weights `1/L'(ρ)`); right sign of the convexity | Weil for all `g` is [equivalent to GRH]; Littlewood gives concave kinks (wrong sign) |
| de Branges `H(E_h)` | `E_h` Hermite–Biehler for `h ≥ 1/2` (`α ≥ 1`); per-line chains in `L²(μ_α)` | Hermite–Biehler for `h ∈ (0,1/2)`; a de Branges kernel equal to `C((a+b̄)/2)` (none: strip space, not entire) | [equivalent to GRH] / structurally impossible |
| Bernstein–Widder / Hamburger | `C_N`, `N_T`, diagonal `D` exponentially convex; `N` exponentially convex where finite | `C_N → C` a.e., or positivity of the signed off-diagonal | the first is [equivalent to GRH] (via `FinAE`, proved: `finAE_of_ne_one`); the second would imply Pick PSD |

## References (beyond LR §8)

- J. E. Littlewood's lemma: E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford 1986, §9.9.
- J. C. Lagarias, "Zero spacing distributions for differenced L-functions", Acta Arith. 120 (2005) 159–184,
  arXiv math/0601653 (de Branges interpretation, §§ on Dirichlet L-functions); and "Hilbert spaces of entire
  functions and Dirichlet L-functions", in *Frontiers in Number Theory, Physics, and Geometry I*, Springer 2006,
  365–377 (no arXiv version found).
- L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice-Hall 1968, Ch. 2 (existence of de Branges spaces in
  `L²(μ)`; chapter reference from memory, *unverified detail*).
- All other references (Weil 1952, Yoshida 1992, Bombieri 2000/2003, Connes–Consani 2021, de Branges 1986/1992,
  Conrey–Li 2000, Burnol 2001/2002, Lagarias 1999, Bernstein 1929, Widder 1934/1941, Paley–Wiener 1934): LR §8.
