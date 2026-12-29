# Track 3 literature review: positivity criteria and the counterterm `C(α)`

Status: literature review for Step 4, Track 3 (structural attack via positivity). Written 2026-12-25.

**Nothing in this document proves RH or GRH.** Every mathematical statement carries one label:

- **[proved]**: a theorem, in the literature or proved here with a complete (if short) argument.
  "[proved, sketch]" means the argument is given only in outline and has not been formalised.
- **[conditional on GRH]**: proved assuming GRH (or RH for ζ).
- **[equivalent to GRH]**: proved to be equivalent to GRH (or to RH). Both sides are open.
- **[conjectural/open]**: not proved, or supported only by numerics.

Vault sources are cited by their file name in `grok2claude/docs/literature/notes/` (for example
`conrey-2000-positivity-conditions-zeta-l-functions.md`). Full references are in §8.

---

## 0. The object and what the repo already proves

Let `χ` be a primitive nontrivial Dirichlet character, `L(w) = L(w, χ)`, and put

```
H(s) = Γ(s) (1/L(1−2s) − 1/L(1)),          w = 1 − 2s,
C(α) = (1/2π) ∫_ℝ |H(1−α+iy)|² dy,          α ∈ (3/4, 1).
```

The line `Re s = 1−α` is the line `Re w = 2α−1 ∈ (1/2, 1)`. Write `f = f_χ = fM`:
`f(x) = M_χ(x) − e^{−x}/L(1)`, `M_χ(x) = Σ μ(n)χ(n) n^{−1} e^{−x/n²}`. On `−1 < Re s < 0` the Mellin
transform of `f` is `H(s)` (`riemann_lab/hlr.py` docstring; `H_eq` in `Counterterm.lean`), and `H` is
regular at `s = 0`.

The poles of `H` in `0 < Re s < 1/2` are the points `s_ρ = (1−ρ)/2` for zeros `ρ = β+iγ` of `L`
(the trivial zero `w = 0` of an even `χ` gives `s = 1/2`, outside the range used here). For
`α ∈ (3/4,1)` the line `Re s = 1−α` meets `s_ρ` exactly when `α = α*(ρ) := (1+β)/2`. Hence only zeros
with `β ∈ (1/2, 1)` matter, and each such zero has `α* ∈ (3/4, 1)`.

What Lean has (no `sorry`), in `lean/RiemannLab/`:

| Lean name | File | Content | Label |
|---|---|---|---|
| `normF_eq_counterterm` | `Counterterm.lean` | GRH ⇒ `∫₀^∞ |f|² x^{1−2α} dx = C(α)` on `(3/4,1)` (Plancherel on the line) | [conditional on GRH] |
| `grh_iff_counterterm` | `Counterterm.lean` | GRH ⇔ `N_T(α) ≤ C(α)` for all `α ∈ (3/4,1)`, `T ≥ 0` | [equivalent to GRH] |
| `truncF_le_counterterm_of_GRH`, `not_grh_of_cutoff_excess` | `Counterterm.lean` | the two directions, with one-point disproof certificate | [conditional on GRH] / [proved] |
| `grh_iff_finite_norm`, `grh_of_finiteNorms'` | `GRHIff.lean` | GRH ⇔ `∫|M_χ|² x^{1−2α} < ∞` for every `α ∈ (3/4,1)` | [equivalent to GRH] |
| `counterterm_pick_psd_of_grh` | `CountertermPick.lean` | GRH ⇒ `Σ ξ_j ξ_k C((a_j+a_k)/2) ≥ 0` | [conditional on GRH] |
| `counterterm_midpoint_sq_le_of_grh` | `CountertermPick.lean` | GRH ⇒ `C((a+b)/2)² ≤ C(a)C(b)` | [conditional on GRH] |
| `not_grh_of_counterterm_pick_neg`, `not_grh_of_counterterm_midpoint` | `CountertermPick.lean` | a negative Pick form (or a failed midpoint inequality) ⇒ ¬GRH | [proved] |

When this was written the converse "Pick PSD ⇒ GRH" was not in Lean; the guarded form, with `FinAE` as a hypothesis, now is (`grh_iff_pickHypF_finAE`), and since `FinAE` is now proved in Lean (`finAE_of_ne_one`), so is `grh_iff_pickHypF : GRH χ ↔ PickHypF χ` for primitive `χ ≠ 1`. §6 analyses which forms of it are meaningful.

**Lean caveat.** `counterterm` is a Bochner integral. In Mathlib the Bochner integral of a
non-integrable function is `0` (`MeasureTheory.integral_undef`). So on a line through a zero,
`counterterm χ α* = 0`, not `+∞`. Every converse must use the `[0,∞]`-valued lower integral
(`lintegral`) or carry explicit integrability hypotheses (§6.6).

---

## 1. Weil positivity

### 1.1 The explicit formula and Weil's criterion

Weil (1952) wrote the explicit formula as an identity of distributions. For an even test function
`g` on ℝ with Fourier transform `ĝ(t) = ∫ g(u) e^{itu} du`, sufficiently regular and decaying:

```
Σ_ρ ĝ(γ_ρ) = ĝ(i/2) + ĝ(−i/2) − Σ_n Λ(n) n^{−1/2} (g(log n) + g(−log n)) + W_∞(g),
```

with `ρ = 1/2 + iγ_ρ` and an archimedean term `W_∞`. The same holds for Hecke L-functions, with
`χ(n)Λ(n)` on `g(log n)`, `χ̄(n)Λ(n)` on `g(−log n)`, the matching archimedean term, and no `ĝ(±i/2)` terms when `χ` is nontrivial. Call the right-hand side `W(g)`, the "Weil functional".

**Weil's criterion [equivalent to RH; equivalent to GRH for `L(s,χ)`].** RH holds iff
`W(g * g̃) ≥ 0` for every `g ∈ C_c^∞(ℝ)`, where `g̃(u) = \overline{g(−u)}`.

*Why.* For `h = g * g̃`, `ĥ(t) = |ĝ(t)|²` on ℝ, so the zero side is `Σ |ĝ(γ)|² ≥ 0` when every `γ` is
real. If `γ` is not real, then `γ̄` is also a zero ordinate (the zero set is invariant under
`ρ ↦ 1−ρ̄`, also for complex `χ`), and the pair contributes `2 Re(ĝ(γ) \overline{ĝ(γ̄)})`. One can make
this negative and dominant with `g` concentrated near `γ` in frequency. Source:
`weil-1952-sur-les-formules-explicites-de-la-theorie-de.md`. The repo tests it on Gaussian families
(`riemann_lab/weil.py`).

In the language of positive-definite distributions (Bochner–Schwartz), RH says that the distribution
`W` is positive definite. Equivalently, its "spectral measure" `Σ_ρ δ_{γ_ρ}` is a positive measure
carried by ℝ.

### 1.2 Restricted support: Yoshida, Bombieri, Connes–Consani

- **Yoshida (1992) [proved].** The Weil quadratic form is positive definite on test functions `g`
  supported in a sufficiently small interval `[−t, t]` (`yoshida-1992-on-hermitian-forms-attached-to-zeta-function.md`).
- **Bombieri (2000) [proved].** For the functional restricted to `L²` functions supported in
  `[−t, t]`, the minimum on the unit ball is attained. This gives a new proof of Yoshida's
  small-support positivity and an analysis of the extremal functions as `t` grows
  (`bombieri-2000-remarks-weil-quadratic-functional-i.md`). Bombieri (2003, CPAM) gives the
  variational approach to the explicit formula: positivity for supports up to a given size is a
  finite-dimensional eigenvalue problem, and off-line zeros would show up as negative eigenvalues
  for large supports.
- **Connes–Consani (2021) [proved].** The archimedean part satisfies `W_∞(f) ≥ 0` for smooth
  positive-definite `f` supported in `(1/2, 2)` (multiplicative notation) whose Fourier transform
  vanishes at `±i/2`; this was known. They strengthen it to `W_∞(g * g^*) ≥ Tr(ϑ(g) S ϑ(g)^*)` when the transform of `g` also
  vanishes at `0`; without that the bound loses a term `c|ĝ(0)|²`, `13 < c < 17`. Here `f = g * g^*` with
  `g` supported in `[2^{−1/2}, 2^{1/2}]` (`connes-2021-weil-positivity-trace-formula-archimedean.md`).
  On this support no prime power contributes (`log n ≥ log 2`), so the statement has no arithmetic
  content beyond the archimedean place. That is exactly why it can be proved.
- **Connes' trace formula (1999) and later work [equivalent to RH / conjectural/open].** Connes
  reformulates RH as a trace formula, equivalently Weil positivity, on the adèle class space
  (`connes-1998-trace-formula-noncommutative-geometry-zeros-zeta.md`). The program of the 2020s
  (Connes–Consani "Spectral triples and ζ-cycles" 2023, Connes–Consani–Moscovici "Zeta zeros and
  prolate wave operators" 2024) approximates low zeros by spectra of explicit operators on finite
  support `[λ^{−1}, λ]`. The vault also lists `connes-2026-eigenvalues-weil-quadratic-form.md`
  (arXiv 2612.11934), which bounds the smallest eigenvalue `ε_λ` of the restricted Weil form. I took
  that summary from the vault note. The paper is by A. Connes and D. Kastoris; it proves an upper bound for `ε_λ`.
- **Burnol [proved].** Burnol studied the Weil/explicit-formula positivity through co-Poisson
  formulas and Sonine spaces (§4.3). The result most relevant here is his lower bound in the
  Nyman–Beurling problem (§5.1).

### 1.3 Map to the Pick form of `C(α)`

Under GRH, `C(α) = ∫₀^∞ |f(x)|² x^{1−2α} dx` (`normF_eq_counterterm`), so for nodes `a_j ∈ (3/4,1)`

```
Q(ξ) := Σ_{j,k} ξ_j ξ_k C((a_j+a_k)/2) = ∫₀^∞ |Σ_j ξ_j x^{(1−2a_j)/2}|² |f(x)|² dx  ≥ 0.
```

Both `Q` and Weil's `W(g * g̃)` are "positivity of a quadratic form on a cone of test functions".
That is where the analogy ends.

| | Weil | Pick form of `C` |
|---|---|---|
| test functions | `g ∈ C_c^∞(ℝ)`, an infinite-dimensional, translation-invariant family | finite real-exponential sums `φ_ξ(u) = Σ ξ_j e^{(1/2−a_j)u}`, `u = log x`, with `a_j` in a 1-parameter family |
| kernel | `W` is a distribution in the convolution variable (Fourier/Bochner) | `C` is a function of `α`; PSD of `C((a_j+a_k)/2)` is exponential convexity (Laplace/Bernstein, §3.3) |
| where zeros sit | the zeros **are** the spectral measure `Σ δ_γ` | a representing measure `|f_J(e^u)|² e^{2u} du` exists on every zero-free open strip (`f_J` = residue-corrected `f`, §6.2). Zeros appear as **singularities of `C`** (boundaries of strips of convergence), not as atoms |
| arithmetic side | prime sum, with signs: positivity is a non-trivial arithmetic statement | `C` is computed from `L` inside the critical strip. There is no prime-side expression with a sign structure |
| fixed-support barrier | small support ⇒ no primes ⇒ positivity unconditional (Yoshida, Connes–Consani) | fixed cutoff `T` ⇒ `N_T(α)` is a Laplace transform of a positive density for **every** `χ` ⇒ Pick PSD unconditional (§7) |

The precise analogue of Weil's criterion is the pair (Bochner–Schwartz on the Weil side,
Bernstein–Widder on ours). Weil: positive definiteness of `W` ⇔ positive spectral measure on ℝ ⇔ RH.
Ours: exponential convexity of `C` on `(3/4,1)` ⇔ `C` is a two-sided Laplace transform of a positive
measure on the whole interval ⇔ (given finiteness) `H` is analytic in the strip ⇔ GRH (§6).

---

## 2. Li's criterion

### 2.1 Statements

- **Li (1997) [equivalent to RH].** `λ_n = Σ_ρ [1 − (1 − 1/ρ)^n]`, summed over the zeros in symmetric
  order, equals `(1/(n−1)!) dⁿ/dsⁿ [s^{n−1} log ξ(s)]` at `s = 1`. RH ⇔ `λ_n ≥ 0` for all `n ≥ 1`
  (`li-1997-positivity-of-a-sequence-of-numbers-and-riemann-hypothesis.md`).
- **Bombieri–Lagarias (1999) [proved].** Let `R` be any multiset of complex numbers, not containing
  1, with `Σ (1+|Re ρ|)/(1+|ρ|²) < ∞`. Then `Re ρ ≤ 1/2` for all `ρ ∈ R` iff
  `Σ_ρ Re[1 − (1−1/ρ)^{−n}] ≥ 0` for all `n ≥ 1`. (With exponent `+n` and `0 ∉ R` the conclusion is
  `Re ρ ≥ 1/2`; for `R` invariant under `ρ ↦ 1−ρ̄` the two conditions coincide.) This is a statement about multisets, with no arithmetic.
  They also give an arithmetic formula for `λ_n` and relate it to Weil positivity
  (`bombieri-1999-complements-li-criterion-preprint.md`).
- **Dirichlet and automorphic L-functions [equivalent to GRH].** The zeros of `ξ(s,χ)` are invariant
  under `ρ ↦ 1−ρ̄`. So the Bombieri–Lagarias theorem applied to them gives GRH for `χ` ⇔
  `Re λ_n(χ) ≥ 0` for all `n`. Lagarias (2007) treats principal `GL(m)` automorphic L-functions,
  including `m = 1`, and proves under GRH `λ_n(π) = (m/2) n log n + c_π n + O(√n log n)`, with a
  constant `c_π` that depends on the conductor (`lagarias-2007-li-coefficients-automorphic-l-functions.md`).
- **Sekatskii (2013/14) [equivalent to RH].** Generalised Li coefficients
  `k_{n,a} = Σ_ρ [1 − ((ρ−a)/(ρ+a−1))^n]`, for any fixed real `a ≠ 1/2`: RH ⇔ `k_{n,a} ≥ 0` for all `n`
  (`sekatskii-2013-generalized-bombieri-lagarias-li.md`).

### 2.2 Asymptotics and numerics

- Under RH: `λ_n = (n/2)(log n − 1 + γ − log 2π) + O(√n log n)` **[conditional on RH]**. Keiper
  (1992) found this numerically and conjectured it; Oesterlé had an unpublished proof (2000), Voros (2004, 2006) derived it by a saddle-point argument and Lagarias (2007) proved it, all under RH, and
  Arias de Reyna (2011) gave further asymptotics. If RH fails, a zero with `|1 − 1/ρ| > 1` makes
  `λ_n` oscillate with amplitude growing like `|1−1/ρ|^n`, so infinitely many `λ_n < 0` [proved].
  Since `|1−1/ρ|² = 1 + (1−2β)/|ρ|²`, the growth becomes visible only for `n ≳ |γ|²/|1−2β|`. Li's
  criterion detects a zero at height `γ` only at index `n ~ γ²`.
- Numerics: Keiper (1992); Maślanka (2004, `n ≤ 3300`); Coffey (2005); Johansson (2015) computed
  `λ_n` rigorously with Arb for `n ≤ 10^5`, all positive. The repo certifies `λ_n > 0` to `n ~ 10^4`
  in ball arithmetic (`riemann_lab/li_rigorous.py`). These are **[proved]** for each certified `n`.
  It is often stated that RH verified up to height `T` implies `λ_n ≥ 0` for `n ≲ T²` (attributed to
  Oesterlé, unpublished). I have not checked this attribution.

### 2.3 Relation to the Pick/Hankel form

Li's criterion is a **linear** positivity condition on a sequence. The Pick form is **quadratic**
(PSD of a matrix). The two are related through moment problems.

- **Pick on equally spaced nodes = Stieltjes moments.** For `a_l = a_0 + l h`, the Pick matrix is the
  Hankel matrix `(s_{j+k})` with `s_m = C(a_0 + m h/2)`. Under GRH, `s_m = ∫ t^m dν(t)` with
  `t = e^{−hu} ∈ (0,∞)` and `dν = e^{−2a_0 u}|f(e^u)|² e^{2u} du` pushed forward. So `(s_m)` is a
  **Stieltjes** moment sequence (`(s_{j+k})` and `(s_{j+k+1})` both PSD, Stieltjes 1894), not a
  Hausdorff one, because `t` ranges over `(0,∞)` and not `[0,1]` (§6.5). This is
  `riemann_lab/s33_gram.py`, candidate (A).
- **Li as Toeplitz positivity (elementary remark; I did not find it stated this way in the vault
  sources).** Put `z_ρ = 1 − 1/ρ`. The map `ρ ↦ 1−ρ` sends `z_ρ ↦ 1/z_ρ`, so
  `λ_{−n} := Σ(1 − z_ρ^{−n}) = λ_n`. Under RH, `|z_ρ| = 1`. For `ξ ∈ ℂ^n` with `Σ ξ_j = 0`, the sum
  `Σ_ρ |Σ_j ξ_j z_ρ^j|²` converges absolutely (each term is `O(|ρ|^{−2})`) and equals
  `−Σ_{j,k} ξ_j ξ̄_k λ_{|j−k|}`. So **under RH** the symmetric Toeplitz matrix `(λ_{|j−k|})` is
  conditionally negative definite **[conditional on RH, elementary]**. I have not examined whether the
  converse holds. Li's linear criterion is the diagonal part of this Toeplitz (circle) structure. Our
  Pick form is a Hankel (line) structure.
- **Detection thresholds.** Li detects a zero at height `γ` at `n ~ γ²` (polynomial). The Pick form of
  `C` detects it only with nodes within distance `~|R_ρ|²/K` of `α*` (§6.3). Here
  `|R_ρ| ≈ |Γ(s_ρ)/(2L'(ρ))|` contains `e^{−π|γ|/4}`, so the threshold is exponential in `γ`.

---

## 3. Pick, Nevanlinna, Herglotz and Bernstein–Widder

### 3.1 Nevanlinna–Pick and Herglotz (the "other" Pick matrix)

- **Pick (1915), Nevanlinna (1920) [proved].** Given `z_1..z_n` in the unit disc `D` and
  `w_1..w_n ∈ D`, there is an analytic `F : D → D̄` with `F(z_j) = w_j` iff the matrix
  `[(1 − w_j w̄_k)/(1 − z_j z̄_k)]` is PSD. Modern treatment: Agler–McCarthy (2002).
- **Herglotz (1911), Riesz [proved].** `F` analytic on `D` with `Re F ≥ 0` iff
  `F(z) = i Im F(0) + ∫ (e^{iθ}+z)/(e^{iθ}−z) dμ(θ)` with `μ ≥ 0`. Equivalently, the
  Carathéodory–Toeplitz matrices of its Taylor coefficients are PSD. On a half-plane,
  `Re F ≥ 0` on `Re s > 1/2` iff the Nevanlinna–Pick kernel `(F(s_j) + \overline{F(s_k)})/(s_j + s̄_k − 1)`
  is PSD for every finite point set.
- **Lagarias (1999, Acta Arith.) [equivalent to RH].** RH ⇔ `Re ξ'(s)/ξ(s) > 0` for `Re s > 1/2`.
  Easy direction: `ξ'/ξ = Σ_ρ 1/(s−ρ)` in symmetric order, and `Re 1/(s−ρ) = (σ−β)/|s−ρ|² > 0` when
  `β = 1/2`. Combined with the half-plane Herglotz–Pick theorem, RH ⇔ every Nevanlinna–Pick matrix of
  `ξ'/ξ` on `Re s > 1/2` is PSD. This is a genuine "Pick criterion" for RH. For `L(s,χ)` the analogous
  statement for `ξ(s,χ)` uses the symmetry `ρ ↦ 1−ρ̄`. I expect the proof to carry over, but I have not
  checked the literature for it.
- **Monotonicity variants [equivalent to RH].** Sondow–Dumitrescu (2010): RH ⇔ `|ξ(σ+it)|` is
  increasing in `σ` on `σ > 1/2` for each `t`.
- **Pustyl'nikov (1999)** proved positivity and sign results for the Taylor coefficients of `ξ` at
  `s = 1/2` connected with RH. I am not confident of the exact statement and do not rely on it.
- **Lagarias, Morse potential (2009) [proved].** A Schrödinger operator with Morse potential on a half
  line whose Weyl–Titchmarsh `m`-function, a Herglotz function, is, up to an additive constant, a ratio of Whittaker functions.
  It is a toy model for operators whose eigenvalues mimic zeta zeros, not an RH criterion
  (`lagarias-2009-schrodinger-operator-morse-potential.md`).

**Name clash.** The matrix `C((a_j+a_k)/2)` in `CountertermPick.lean` is **not** a Nevanlinna–Pick
matrix. It is a Hankel/"positive definite on the semigroup `(ℝ,+)`" kernel, i.e. Bernstein's
exponential convexity. The closest Nevanlinna–Pick-type criterion is Lagarias' `Re ξ'/ξ > 0`. Its
kernel involves a function analytic **on the whole half-plane**, which is exactly what fails at an
off-line zero.

### 3.2 Completely monotone functions (Bernstein, Hausdorff)

- **Bernstein (1929) [proved].** `F : (0,∞) → ℝ` is completely monotone (CM:
  `(−1)^n F^{(n)} ≥ 0` for all `n`) iff `F(α) = ∫_{[0,∞)} e^{−αt} dμ(t)` for a positive measure `μ`
  (Widder 1941, Ch. IV; Schilling–Song–Vondraček 2012, Thm 1.4).
- **Hausdorff (1921) [proved].** `(s_m)` is a moment sequence of a positive measure on `[0,1]` iff it
  is a completely monotone sequence.
- **Caution on finite intervals [proved].** CM on a **bounded** interval `(a,b)` does not imply a
  Laplace representation. Example: `−log α` is CM on `(0,1)` but negative for `α > 1`. Bernstein's
  theorem on a finite interval gives only analyticity in a disc. So "CM on `(3/4,1)`" and "one-sided
  Laplace transform on `(3/4,1)`" are different conditions.

### 3.3 Exponentially convex functions (Bernstein–Widder): the key tool

**Definition.** A function `F : (a,b) → ℝ` is *exponentially convex* if for every `n`, all real `ξ_j`
and all `y_j ∈ (a,b)`: `Σ_{j,k} ξ_j ξ_k F((y_j+y_k)/2) ≥ 0`. Bernstein's normalisation uses
`F(x_j + x_k)`. The two are the same after `x ↦ 2x`.

**Theorem (Bernstein 1929; Widder 1934; Widder 1941, Ch. VI on the bilateral Laplace transform;
Akhiezer 1965) [proved].** A *continuous* `F` on `(a,b)` is exponentially convex iff

```
F(α) = ∫_ℝ e^{−α t} dμ(t),   μ ≥ 0, the integral converging for every α ∈ (a,b).
```

The measure `μ` is unique. An exponentially convex function extends analytically to the strip
`a < Re α < b`.

Remarks used below.

1. **Two nodes = log-convexity.** The `2×2` minors give `F((y+z)/2)² ≤ F(y)F(z)`, i.e. midpoint
   log-convexity. A *measurable* midpoint-convex function is convex (Sierpiński 1920). So measurable
   + midpoint log-convex ⇒ log-convex ⇒ continuous on the open interval where it is finite. This
   removes the continuity hypothesis in the Lean setting, where `α ↦ C(α)` is measurable by Tonelli.
2. **Landau-type theorem (Widder 1941, Ch. II) [proved].** A Laplace transform of a positive measure
   is singular at the real endpoint of its interval of convergence. A log-convex function cannot tend
   to `+∞` at an **interior** point of an interval where it is finite on both sides.
3. **Hamburger/Stieltjes/Hausdorff on a grid.** On equally spaced nodes, exponential convexity becomes
   a Hamburger condition (Hankel PSD). Positivity of the representing variable `t = e^{−hu} > 0`
   automatically gives Stieltjes (§2.3). Hausdorff, i.e. CM, needs `μ` on `u ≥ 0`.
4. **Paley–Wiener for strips / Doetsch [proved].** If `G` is analytic in a strip `c_1 < Re s < c_2`
   and in `L²` on vertical lines, locally uniformly, then `G` is the Mellin (two-sided Laplace)
   transform of a `φ` with `∫|φ(u)|² e^{2cu} du = (1/2π)∫|G(c+iy)|² dy` for every `c` in the strip
   (Paley–Wiener 1934). Hence `c ↦ ∫|G(c+iy)|² dy` is exponentially convex, and in particular
   log-convex: the `L²`-mean analogue (Hardy–Ingham–Pólya 1927) of Doetsch's three-lines theorem for
   suprema (1920); I have checked the bibliographic data, not the text, of both. **This is the whole content of `counterterm_pick_psd_of_grh`**: Plancherel
   on each line, plus analyticity of `H` in the strip `0 < Re s < 1/4`, which GRH supplies.

---

## 4. de Branges spaces

### 4.1 Setup

A Hermite–Biehler function `E` (entire, `|E(z̄)| < |E(z)|` for `Im z > 0`) defines the de Branges space
`H(E)`: entire `F` with `F/E` and `F^#/E` in `H²` of the upper half-plane, `F^#(z) = \overline{F(z̄)}`,
and norm `∫ |F(t)/E(t)|² dt`. Its reproducing kernel is
`K(w,z) = [E(z)\overline{E(w)} − E^#(z)\overline{E^#(w)}] / [2πi(\bar w − z)]` (de Branges 1968).

### 4.2 de Branges' positivity conditions and the Conrey–Li counterexample

- **de Branges (1986, 1992).** de Branges proposed a sufficient condition for RH: a positivity property
  of a Hermitian form on a suitable `H(E)` evaluated on vertically shifted functions, for `E` built from
  the Gamma factor and the Euler product. If it held, a related entire function would have only real
  zeros. I do not reproduce the exact formulation of the 1986 Bull. AMS and 1992 J. Funct. Anal.
  conditions, because I am not certain of the details.
- **Conrey–Li (2000) [proved]: the condition is false.** Conrey and Li showed that de Branges'
  positivity condition fails for ζ and for L(s, χ₄), with explicit counterexamples (for general χ they
  only report an argument of Sarnak, for the second condition)
  (`conrey-2000-positivity-conditions-zeta-l-functions.md`, arXiv math/9812166). **Warning:** this is
  the standard example of a natural-looking positivity condition that implies RH but is **false**. Any
  new positivity hypothesis must first be tested against the true `L` (here: χ₋₄ numerics in
  `s33_gram.py`), not only against planted models.

### 4.3 Lagarias and Burnol

- **Lagarias (2005, 2006) [proved / conditional].** With `E_h(z) = ξ(1/2 + h − iz)`, the zeros of `E_h`
  lie in the lower half-plane iff all zeros of `ξ` have `β < 1/2 + h`. Lagarias shows `E_h` is a de
  Branges structure function unconditionally for `h > 1/2` (more precisely `h ≥ 1/2`, per the vault
  summary), and for all `h > 0` under RH. The associated `A_h, B_h` have only real simple zeros in
  those ranges (`lagarias-2005-zero-spacing-differenced-l-functions.md`,
  `lagarias-2006-hilbert-spaces-of-entire-functions-and-diric.md`). The Dirichlet L-function analogue
  is in the 2006 chapter.
- **Burnol (2001–2002) [proved].** Burnol computed the structure functions `E` of de Branges' "Sonine
  spaces" (functions vanishing with their Fourier transform on `(−a,a)`), viewed through the Mellin
  transform, and built analogous Hilbert spaces for Dirichlet L-functions
  (`burnol-2002-espaces-de-sonine.md`, `burnol-2001-espaces-hilbert-fonctions-l-dirichlet.md`).

### 4.4 Map to `C(α)`

The line `Re w = 2α − 1 = 1/2 + h` gives `h = 2α − 3/2 ∈ (0, 1/2)` for `α ∈ (3/4,1)`. This is
**exactly** Lagarias' conditional range: unconditional for `h ≥ 1/2` (our `α ≥ 1`, where `L` has no zeros and `1/L` grows at most like a power of `log|t|`, and everything is unconditional), and RH-dependent for `0 < h < 1/2`. The repo's `α`-range is
the de Branges `h`-range in disguise. Positivity statements:

| Condition | Status | Relevance |
|---|---|---|
| de Branges 1986/1992 positivity | **false** for ζ and `L(s,χ₄)` (Conrey–Li) | warning: do not build on it |
| `E_h` Hermite–Biehler for all `h ∈ (0,1/2)` | [equivalent to RH] | same strip as `C` on `(3/4,1)` |
| `H(s)` analytic in `0 < Re s < 1/4` | [equivalent to GRH] for primitive `χ`, elementary (functional equation); its `L²` form is `grh_iff_finite_norm` | the Paley–Wiener form of Pick PSD |

---

## 5. Other Laplace/Mellin positivity criteria

### 5.1 Nyman–Beurling, Báez-Duarte, Burnol

- **Nyman (1950), Beurling (1955) [equivalent to RH].** RH ⇔ `χ_{(0,1]}` lies in the `L²(0,1)` closure of
  `span{ρ(θ/x) : 0 < θ ≤ 1}`, with `ρ` the fractional part.
- **Báez-Duarte (2003) [equivalent to RH].** It suffices to take `θ = 1/k`. Equivalently `d_N → 0`
  (`baez-duarte-2003-strengthening-nyman-beurling.md`; repo `riemann_lab/nyman_beurling.py`).
- **Burnol (2002) [proved].** `liminf d_N² log N ≥ Σ_ρ m_ρ²/|ρ|²`
  (`burnol-2002-lower-bound-approximation-zeros.md`).
- Relation: this is also a Mellin–Plancherel `L²` statement, but on the **critical line** `Re s = 1/2`.
  Ours lives on lines to the right of it, `Re w ∈ (1/2,1)`.

### 5.2 Riesz, Hardy–Littlewood, and the repo's finite-norm criterion

- **Riesz (1916) [equivalent to RH].** `Σ_{k≥1} (−1)^{k+1} x^k/((k−1)! ζ(2k)) = O(x^{1/4+ε})`.
- **Hardy–Littlewood (1916) [equivalent to RH].** `Σ μ(n) n^{−1} e^{−x/n²} = O(x^{−1/4+ε})`.
  Garg–Maji (2023, arXiv 2208.07596) give the χ-twisted version [equivalent to GRH]. Dixit–Roy–Zaharescu
  (2016) give one-parameter deformations.
- **Repo [equivalent to GRH, Lean].** `grh_iff_finite_norm`: GRH ⇔ `∫₀^∞ |M_χ|² x^{1−2α} dx < ∞` for all
  `α ∈ (3/4,1)`. This is the `L²` form of Hardy–Littlewood–Riesz. `C(α)` is its Plancherel value, and
  `grh_iff_counterterm` and `grh_iff_tower` are fixed-cutoff and Laguerre-tower reformulations of it.
  The repo docstrings already say this explicitly.

### 5.3 Pólya and de Bruijn–Newman

- **Pólya (1927) [equivalent to RH]:** RH ⇔ all Jensen polynomials of `Ξ` are hyperbolic.
  Griffin–Ono–Rolen–Zagier (2019) [proved]: for each degree `d` they are hyperbolic for all large shifts.
  Csordas–Norfolk–Varga (1986) [proved]: Turán inequalities for the Taylor coefficients of `Ξ`.
- **de Bruijn (1950), Newman (1976).** There is `Λ` with `H_t` having only real zeros iff `t ≥ Λ`
  [proved], and RH ⇔ `Λ ≤ 0` [equivalent to RH].
- **Rodgers–Tao (2020) [proved]:** `Λ ≥ 0` (Newman's conjecture), so RH ⇔ `Λ = 0`: RH is "barely true".
  **Polymath 15 (2019) [proved]:** `Λ ≤ 0.22`. **Platt–Trudgian (2021) [proved]:** `Λ ≤ 0.2`, and RH holds
  for `0 < γ ≤ 3·10^{12}` (`rodgers-2020-de-bruijn-newman-nonnegative.md`,
  `polymath-2019-heat-flow-de-bruijn-newman.md`, `platt-2021-rh-true-up-to-3e12.md`; repo
  `riemann_lab/dbn.py`).
- Analogue for `C`: under GRH, `C(α) → ∞` as `α ↓ 3/4` (§6.3 applied to the zeros on the critical line),
  so there is no slack below `3/4`. That is the same "edge" phenomenon.

### 5.4 Integral equalities: Volchkov, Balazard–Saias–Yor, Sekatskii

- **Balazard–Saias–Yor (1999) [proved; corollary equivalent to RH].**
  `(1/2π) ∫_{Re s=1/2} log|ζ(s)| |s|^{−2} |ds| = Σ_{β>1/2} log|ρ/(1−ρ)|`. The right side is `≥ 0`, and it is
  `0` iff RH holds (`balazard-1999-notes-sur-la-fonction-zeta-de-riemann-2.md`).
- **Volchkov (1995) [equivalent to RH].** An explicit double integral of `log|ζ(σ+it)|` against
  `(1−12t²)/(1+4t²)³` equals `π(3−γ)/32` iff RH holds. I quote the form as cited by Sekatskii et al. and
  have not checked the original journal details.
- **Sekatskii–Beltraminelli–Merlini (2009/2012) [equivalent to RH].** A family of such equalities via a
  generalised Littlewood lemma (`sekatskii-2008-integrals-log-zeta-equivalent-rh.md`).
- Contrast: `log|L|` is locally integrable even at zeros. These criteria are **finite equalities** that
  count zeros with weights. Our `|1/L|²` is **not** locally integrable at a zero, so our criteria come as
  **blow-ups**. That explains why finiteness hypotheses can make our converses vacuous (§6.1).

### 5.5 Summary table for §§1–5

| Criterion | Statement | Status | Source |
|---|---|---|---|
| Weil | `W(g*g̃) ≥ 0` ∀`g` | [equivalent to RH/GRH] | Weil 1952 |
| Yoshida/Bombieri | positivity for small support | [proved] | Yoshida 1992, Bombieri 2000 |
| Connes–Consani | archimedean positivity on `(1/2,2)`, for `f̂(±i/2) = 0` | [proved] | Connes–Consani 2021 |
| Li / Bombieri–Lagarias | `λ_n ≥ 0` ∀`n` | [equivalent to RH/GRH] | Li 1997, B–L 1999, Lagarias 2007 |
| Li asymptotic | `(n/2) log n + c n + O(√n log n)` | [conditional on RH] | Lagarias 2007 |
| Lagarias `Re ξ'/ξ > 0` | Herglotz on `Re s > 1/2` | [equivalent to RH] | Lagarias 1999 |
| de Branges positivity | Hermitian form on `H(E)` | **false** (Conrey–Li) | de Branges 1986/92, Conrey–Li 2000 |
| `E_h` Hermite–Biehler | `h ∈ (0,1/2)` | [equivalent to RH]; [proved] for `h ≥ 1/2` | Lagarias 2005/06 |
| Nyman–Beurling–Báez-Duarte | `d_N → 0` | [equivalent to RH] | Báez-Duarte 2003 |
| Burnol lower bound | `liminf d_N² log N ≥ Σ m²/|ρ|²` | [proved] | Burnol 2002 |
| Riesz / Hardy–Littlewood | `O(x^{1/4+ε})`, `O(x^{−1/4+ε})` | [equivalent to RH/GRH] | Riesz 1916, H–L 1916, Garg–Maji 2023 |
| `L²` finite norms | `∫|M_χ|² x^{1−2α} < ∞` ∀α | [equivalent to GRH], Lean | `GRHIff.lean` |
| de Bruijn–Newman | `Λ = 0` | [equivalent to RH]; `0 ≤ Λ ≤ 0.2` [proved] | Rodgers–Tao 2020, Platt–Trudgian 2021 |
| Balazard–Saias–Yor | `log|ζ|` integral = 0 | [equivalent to RH] | BSY 1999 |
| Volchkov, Sekatskii | integral equalities | [equivalent to RH] | Volchkov 1995, Sekatskii et al. |

---

## 6. Mapping to `C(α)`: the core section

Notation: `ρ_0 = β_0 + iγ_0` is a hypothetical zero with `β_0 ∈ (1/2,1)`,
`α* = (1+β_0)/2 ∈ (3/4,1)`, `s_0 = (1−ρ_0)/2`, and `1 − α* = Re s_0`. For `α` near `α*` the distance
from the line `Re s = 1−α` to `s_0` is `δ = |α − α*|`. `C(α) ∈ [0,∞]` denotes the **lower integral**
`(1/2π)∫⁻ |H(1−α+iy)|² dy`. The Lean `counterterm` agrees with it whenever the integrand is integrable.

### 6.1 (a) Integrability on every line is already GRH: the naive converse is vacuous

**Claim [proved, elementary].** If `|H|²` is integrable on `Re s = 1−α`, then `L` has no zero on
`Re w = 2α−1`.

*Proof.* Let `L(w_0) = 0` with `Re w_0 = 2α−1`, multiplicity `m ≥ 1`, and `s_0 = (1−w_0)/2`. Then
`Γ(s_0) ≠ 0` because `Re s_0 ∈ (0,1/4)`, and `1/L(1)` is a constant. So
`|H(s_0 + iy')| ≥ c|y'|^{−m}` for `0 < |y'| < ε`, and `∫_{|y'|<ε} |y'|^{−2m} dy' = ∞`. ∎

Consequently "the integral defining `C(a)` converges for every `a ∈ (3/4,1)`" alone gives
`L(w) ≠ 0` on `1/2 < Re w < 1`. With the functional equation for primitive `χ` (zeros with
`0 < β < 1/2` reflect to zeros of `L(·, χ̄)` with real part in `(1/2,1)`, and `L(·,χ̄)(w) = \overline{L(\bar w, χ)}`)
and non-vanishing on `Re w = 1`, this is GRH. This is the same chain as `grh_of_finiteNorms'`.

**Verdict: correct.** "Pick PSD on all node sets + integrability at every node ⇒ GRH" is **true but
vacuous**: integrability on all lines is itself equivalent to GRH (the converse direction is
`H_line_mem`), and the Pick hypothesis is never used. A meaningful converse must not assume
integrability on every line.

*Lean-specific addendum (new).* With the real-valued `counterterm`, the junk value is `0`, not "some
finite number". So on a line through a zero, `counterterm χ α* = 0`. Then the node set `{α*, b}` has
Pick matrix `[[0, C(m)], [C(m), C(b)]]`, `m = (α*+b)/2`, with determinant `−C(m)² < 0` whenever
`C(m) > 0`. A Lean statement "∀ node sets, Pick form of `counterterm` ≥ 0 ⇒ GRH" would therefore also be
provable **through the junk value**: again true and vacuous. The ML review §5 caution is confirmed and
sharpened.

### 6.2 (b) Away from zeros, `C` is exponentially convex unconditionally: one-sided blindness

**Claim [proved, sketch].** Let `J ⊂ (3/4,1)` be an **open** interval such that the strip
`{Re w ∈ 2J − 1}` contains no zero of `L`. Then on `J`

```
C(α) = ∫₀^∞ |f_J(x)|² x^{1−2α} dx,   f_J(x) = f(x) − Σ_{ρ : α*(ρ) ≥ sup J} R_ρ x^{−s_ρ},
```

with `R_ρ = Γ(s_ρ)/(2L'(ρ))` for simple zeros, i.e. `−Res_{s_ρ} H`. Multiple zeros give polynomial-in-`log x`
terms. Hence Pick PSD and midpoint log-convexity hold for node sets in `J`, unconditionally.

*Proof sketch.*
1. *Bounds on `J`.* For `α` in a compact `K ⊂ J`, the line `Re w = 2α−1` has distance `≥ δ_K > 0` from
   every zero. The standard local formula
   `log|L(w)| = Σ_{|γ−t|<1} log|w−ρ| + O(log q(|t|+2))` for `1/2 ≤ Re w ≤ 2` (Davenport, Ch. 16;
   Titchmarsh §9.6 for ζ), with `≪ log q|t|` zeros in each window, gives
   `|1/L(w)| ≪ (q|t|)^{A(δ_K)}`. Since `|Γ(s)| ≍ |y|^{c−1/2} e^{−π|y|/2}`, `H ∈ L¹ ∩ L²` on each line,
   uniformly on `K`.
2. *Contour shift.* `f` is the Mellin inverse of `H` along a line in `(−1,0)`. Move the contour to
   `Re s = 1−α`. The poles crossed are the `s_ρ` with `Re s_ρ < 1−α`, i.e. `α*(ρ) > α`. The set of such
   `ρ` is the same for all `α ∈ J`. The horizontal segments vanish along heights `T_n` chosen away from
   zeros, again because the factor `e^{−π T/2}` beats `e^{O(log² T)}`. This gives
   `f_J = (1/2πi)∫_{(1−α)} H(s) x^{−s} ds`.
3. *Plancherel* on the line (`weighted_norm_eq_of_mellinInv`) gives the formula.
   `u = log x` turns it into `∫ e^{−2αu} w_J(u) du` with `w_J = |f_J(e^u)|² e^{2u} ≥ 0`, so §3.3 applies. ∎

Consequences.
- To the **right** of all `α*` (`α > α*_max`), `f_J = f`, and `C` is the honest norm of `f`. To the
  **left** of an `α*`, the honest norm of `f` is `+∞`: `|f|² x^{1−2α} ~ x^{β_0 − 2α}` at `∞`, with
  `β_0 − 2α > −1` iff `α < α*`. Yet `C` is finite there and equals the norm of `f` corrected by the
  residue terms. The residue term `x^{−s_0}` moves the mass to `x → 0`.
- **One-sided blindness [proved, sketch].** If all pairwise midpoints `(a_j+a_k)/2` (in particular all nodes) lie
  in one zero-free open interval, the Pick matrix is PSD. A negative Pick form requires
  `[min a_j, max a_j]` to contain some `α*` or a limit point of the `α*`.
- This is consistent with Hexley's numerics (ML review §5): 8 nodes on `[0.755, 0.985]` give scaled
  `λ_min = +6.2·10^{−11}` for χ₋₄, and `−32.2, −11.5, −3.88` for the planted models with
  `β_0 = 0.8, 0.6, 0.55`. Node sets entirely to the right of `α*` stay PSD for the planted models.
  (The planted model `L(w)(1 − 2^{β_0−w})` has infinitely many zeros on `Re w = β_0`. It is a test bed,
  not an L-function.)

**Verdict: correct, with two precisions.** `J` must be open (or at positive distance from zeros), not
merely "every line in `J` is zero-free": real parts of zeros might accumulate at an endpoint, and
nothing unconditional excludes that. And with `f_J = f + Σ Res(H x^{−s})`, the correction is "minus
`R_ρ x^{−s_ρ}`" for `R_ρ = Γ(s_ρ)/(2L'(ρ))`, so the sign depends on the convention for `R_ρ`.

### 6.3 (c) Blow-up at `α*`

**Claim [proved; item 1 in Lean: `countertermE_eq_top_of_zero`].**
1. `C(α*) = +∞` (lower integral). This follows directly from the local bound in §6.1. Fatou is not
   needed for this part.
2. `C(α) → +∞` as `α → α*` from either side, through all `α` (finite or not). *Proof:* for `y ≠ γ`-type
   pole heights (a countable set), `|H(1−α+iy)|² → |H(1−α*+iy)|²`. Fatou gives
   `liminf_{α→α*} C(α) ≥ C(α*) = ∞`. ∎
3. **Rate [proved for a simple zero, assuming the line `Re s = 1−α*` carries no other pole and the zero
   real parts do not accumulate at `β_0`; sketch].** Near `s_0`, `H(s) = −R/(s−s_0) + g(s)` with `g`
   regular and `R = Γ(s_0)/(2L'(ρ_0))`. Since `∫ dy/(δ² + y²) = π/δ`,

   ```
   C(α) = (1/2π)·|R|²·π/δ + O(1) = |Γ(s_0)|² / (8 |L'(ρ_0)|² |α − α*|) + O(1),
   ```

   on both sides of `α*`. The cross term stays bounded: it tends to a principal value. Several zeros on
   the same line add their `|R|²`. A zero of multiplicity `m` gives `≍ |α−α*|^{1−2m}`.

**Correction to the constant.** The draft formula `C_reg + |R_ρ|²·π/(2π·2|α−α*|) = C_reg + |R_ρ|²/(4|α−α*|)`
matches neither normalisation. With `R = Res_{s_0} H` (the `s`-residue) the coefficient is `|R|²/(2δ)`,
which is the formula in the `s33_gram.py` docstring. With `R_ρ := Γ(s_0)/L'(ρ_0)` it is `|R_ρ|²/(8δ)`.
The draft's `4` corresponds to neither.

**Decay.** `|Γ(s_0)| ≍ |γ_0/2|^{−β_0/2} e^{−π|γ_0|/4}`, so `|R|` contains `e^{−π|γ_0|/4}`, as stated in
the draft. But `R` also contains `1/|L'(ρ_0)|`, for which only the convexity **upper** bound
`|L'(ρ_0)| ≪ |γ_0|^A` is known unconditionally. So `|R| ≫ |γ_0|^{−A} e^{−π|γ_0|/4}` (a lower bound on the
signal, which is what detection needs), but no unconditional upper bound. Consequence for numerics: a
zero at height `γ_0` lifts `C` above a level `K` only on a window of width `≈ |R|²/(2K) ~ e^{−π|γ_0|/2}`.
Since GRH is verified numerically to substantial heights for small moduli (Platt 2016;
`platt-2016-numerical-computations-grh.md`), finite Pick certificates on true `L`-functions can only
confirm the machinery. They cannot be expected to find new zeros.

### 6.4 (d) Named hypotheses for the Lean reduction (28–29 Dec)

Let `Fin(χ)`: `C(α) < ∞` for almost every `α ∈ (3/4,1)`.

**Draft hypothesis Hyp_PickE(χ):** for all `a, b ∈ (3/4,1)` with `C(a), C(b) < ∞`:
`C((a+b)/2)² ≤ C(a) C(b)` in `[0,∞]`.

**Claim (draft) [proved; in Lean with `Fin` as a hypothesis: `grh_of_finPropHypE_finAE`; `Fin` is now proved, `finAE_of_ne_one`].** `Hyp_PickE ∧ Fin ⇒ GRH`. *Proof.* Given `α*`, the set `Fin ∩ (2α* − Fin)` has
full measure near `α*`, so it contains some `a`. Then `C(α*)² ≤ C(a) C(2α*−a) < ∞`, contradicting
`C(α*) = ∞` (§6.3.1). Then the functional equation finishes as in §6.1. ∎ **Correct.**

**Correction: Hyp_PickE uses no log-convexity, only finiteness.** The proof uses only the qualitative
consequence "`C(a), C(b) < ∞ ⇒ C((a+b)/2) < ∞`", i.e. that the finiteness domain
`D = {C < ∞}` is midpoint-convex. A midpoint-convex set of full measure in an interval is the whole
interval: for any `x`, `D ∩ (2x − D) ≠ ∅`, so `x ∈ D`. Then §6.1 gives GRH. Neither the blow-up rate nor
even `C(α) → ∞` near `α*` is used. So Hyp_PickE is "GRH via integrability" again, phrased through
midpoints. It is not vacuous in the §6.1 sense, but its Pick content is idle.

**Proposed replacement: Hyp_PickF(χ)** (all three values finite): for all `a, b ∈ (3/4,1)` with
`C(a), C(b), C((a+b)/2) < ∞`: `C((a+b)/2)² ≤ C(a) C(b)`.

**Claim [proved; in Lean with `Fin` as a hypothesis: `grh_of_pickHypF_finAE`; `Fin` is now proved, `finAE_of_ne_one`].** `Hyp_PickF ∧ Fin ⇒ GRH`, and this uses the quantitative inequality together
with the blow-up §6.3.2.

*Proof.* Take an off-line zero with `α*`. Fix `r_0 > 0` with `[α*−2r_0, α*+2r_0] ⊂ (3/4,1)`, and put
`E_K = {α : C(α) ≤ K}`. By `Fin`, `|(3/4,1) \ E_K| → 0` as `K → ∞`. Choose `K_0` with
`|(3/4,1) \ E_{K_0}| < r_0/2`. Then for every `m` with `|m − α*| < r_0` there is `h ∈ (0, r_0)` with
`m ± h ∈ E_{K_0}`: each of the two bad sets of `h` has measure `< r_0/2`. By §6.3.2 and `Fin` there is
`m ∈ Fin` with `|m−α*| < r_0` and `K_0 < C(m) < ∞`. Then `C(m)² > K_0² ≥ C(m−h) C(m+h)`, with all three
values finite, contradicting Hyp_PickF. ∎

Conversely GRH ⇒ `C < ∞` on `(3/4,1)` ⇒ Hyp_PickF (`pickHypF_of_grh`; for primitive `χ` the equivalence is `grh_iff_pickHypF_finAE`, and `grh_iff_pickHypF` once `Fin` is discharged by `finAE_of_ne_one`). Conceptually
the proof says: a log-convex function cannot spike to `+∞` at an interior point (§3.3, remark 2).

**Is `Fin` weaker than GRH? Yes. I claim it is unconditional [proved, sketch; now proved in Lean by another route: `finAE_of_ne_one`, see `finae_proof_plan.md`].**
- GRH ⇒ `C < ∞` everywhere on `(3/4,1)` (`H_line_mem`).
- *Unconditionally.* Zeros are countable, so all but countably many lines avoid them. That alone is not
  enough: as the draft notes, `1/L(σ+it)` has no unconditional polynomial bound on a fixed line, because
  zeros could approach the line arbitrarily fast at large heights. A Borel–Cantelli argument closes the
  gap because `|Γ|²` decays exponentially. Order the zeros by `|γ_n|`. The set of `σ` with
  `|σ − β_n| < e^{−√|γ_n|}` has measure `≤ 2e^{−√|γ_n|}`, and `Σ_n e^{−√|γ_n|} < ∞` because
  `N(T) ≪ T log qT`. So for a.e. `σ ∈ (1/2,1)` the line `Re w = σ` avoids every zero and has distance
  `≥ e^{−√|γ_n|}` from all but finitely many of them. The local formula of §6.2 then gives
  `|1/L(σ+it)| ≤ (q|t|)^{A} exp(O(√|t| · log q|t|))` for large `|t|`. That is sub-exponential, so it is
  integrable against `|Γ(s)|² ≍ e^{−π|t|/2}` in `w`-height. Finitely many exceptional zeros are at
  positive distance from the line. Hence `C(α) < ∞` for a.e. `α`.
- So **Hyp_PickF alone ⇔ GRH** and **Hyp_PickE alone ⇔ GRH** (in Lean: `grh_iff_pickHypF`, `grh_iff_finPropHypE`). Both are
  **[equivalent to GRH]**.
- *For Lean*, `Fin` should still be stated as an explicit named hypothesis. The local zero-sum formula
  for `log|L|` is not in Mathlib, and formalising it is a project of its own. (Superseded: the Lean proof `finAE_of_ne_one`
  avoids that formula; it uses Jensen and Borel–Carathéodory on unit windows, `finae_proof_plan.md`.)

**Variant with two symmetric nodes.** Replace `Fin` by `Sym`: for every `α ∈ (3/4,1)` there is `h > 0`
with `C(α ± h) < ∞`. Then `Hyp_PickE ∧ Sym ⇒ C < ∞` everywhere ⇒ GRH by §6.1. This again uses only
finiteness.

**Honest status.** All of these **rename the gap; they do not close it.** Hyp_PickF is a clean,
nontrivially-used positivity hypothesis that is equivalent to GRH. It is a good target for the Lean
reduction ("one named hypothesis ⇒ GRH"), and it should be labelled as an equivalence-type reduction
in the paper.

### 6.5 (e) Complete monotonicity as a second kernel

**Correction 1: GRH does not imply CM (by any argument we have).** Under GRH,
`C(α) = ∫_ℝ e^{−2αu} w(u) du`, with `w(u) = |f(e^u)|² e^{2u} > 0` on **both** half-lines. `f(x) = O(x)` as
`x → 0` but `f ≢ 0` on `(0,1)`. So `C = C_+ + C_−`, where `C_+` (from `u > 0`, `x > 1`) is CM and `C_−`
(from `u < 0`) is absolutely monotone (all derivatives `≥ 0`). By uniqueness of the representing
measure (§3.3), `C` is **not** a one-sided Laplace transform. Whether `(−1)^n C^{(n)} ≥ 0` holds on
`(3/4,1)` depends on the relative sizes of `C_±`. The draft line "under GRH … C completely monotone" and
the ML review's "`C` is a Laplace transform of a positive density exactly when it is CM" should read:
GRH ⇒ **exponentially convex** (two-sided Laplace, Bernstein–Widder). CM is a further property,
not known to follow from GRH **[conjectural/open]**. Heuristics: for large `n`, the `x > 1` part dominates, since
`|f|² x^{1−2α}` decays like `x^{1/2−2α+ε}` at `∞` versus `x^{3−2α}` at `0`. Hexley's check of the first
three signs at 12 points for χ₋₄ passes. Both are numerical evidence only.

**Correction 2: CM is not blind on one side.** Since `C(α) → +∞` as `α ↑ α*` (§6.3.2) while `C` is
finite on a left neighbourhood, `C` cannot be nonincreasing just left of `α*`. Even the **first-order**
sign condition `C' ≤ 0` fails there [proved]. The mechanism: on the left the representing density
`f_J ≈ R x^{−s_0}` puts mass near `x → 0` (`u → −∞`), which feeds the increasing part `C_−`. This explains
the ML review numerics: the `β_0 = 0.8` planted model fails CM at every sampled `α ≤ 0.885` and passes
above `α* = 0.9`, and `β_0 = 0.55` fails only at `α = 0.76 < α* = 0.775`. So CM detects from the
**left**, whereas Pick is blind on both sides.

**Consequence.** Let `Mon(χ)`: `C` is nonincreasing on its finiteness domain. Then `Mon ∧ Fin ⇒ GRH`
[proved, sketch]. Take `a < b < α*` both finite with `C(a) < C(b)`, which exists by blow-up and `Fin`.
But `GRH ⇒ Mon` is **not known**: it would need `∫₀^∞ log x |f(x)|² x^{1−2α} dx ≥ 0` for all
`α ∈ (3/4,1)`. So `Mon` and CM are hypotheses **at least as strong as GRH** (given `Fin`). They
are not known to be equivalences, and they carry the Conrey–Li risk (§4.2) of being simply false for some `χ`. They
must be tested on many true characters before being used. Under GRH, `C(α) → ∞` as `α ↓ 3/4`, which is
compatible with decrease.

### 6.6 Core table

| # | Criterion | Relation to `C(α)` / `counterterm_pick_psd_of_grh` | Status | Source |
|---|---|---|---|---|
| a | integrability of `|H|²` on every line ⇒ GRH | makes "Pick PSD + integrable at all nodes ⇒ GRH" vacuous; Lean junk `0` makes the real-valued version vacuous too | [proved]; the hypothesis is [equivalent to GRH] | §6.1; `GRHIff.lean`, `H_line_mem` |
| b | Pick PSD on node sets inside a zero-free open interval | `C = ` norm of `f_J` (residue-corrected `f`) there | [proved, sketch] | §6.2; Paley–Wiener 1934; ML review §5 |
| c | `C(α*) = ∞`, `C → ∞` at `α*`, rate `|Res|²/(2|α−α*|)` | the off-line signal; window width `~e^{−π|γ|/2}` | [proved] (rate: sketch) | §6.3; `s33_gram.py` |
| d1 | Hyp_PickE ∧ Fin ⇒ GRH | uses only midpoint-convexity of `{C<∞}` | [Lean, `Fin` as hypothesis] (`grh_of_finPropHypE_finAE`); with `Fin` discharged, `grh_iff_finPropHypE`; Hyp_PickE [equivalent to GRH] | §6.4 |
| d2 | Hyp_PickF ∧ Fin ⇒ GRH | uses the quantitative midpoint inequality plus blow-up; GRH ⇒ Hyp_PickF is `pickHypF_of_grh` | [Lean, `Fin` as hypothesis] (`grh_of_pickHypF_finAE`); with `Fin` discharged, `grh_iff_pickHypF`; Hyp_PickF [equivalent to GRH] | §6.4 |
| d3 | Fin (a.e. finiteness) | needed by d1/d2; implied by GRH | [proved] unconditionally, in Lean (`finAE_of_ne_one`, `FinAEUncond.lean`) | §6.4 |
| e1 | exponential convexity of `C` on `(3/4,1)` | = `counterterm_pick_psd_of_grh` | [conditional on GRH]; converse = d2 | `CountertermPick.lean`; Bernstein–Widder |
| e2 | CM / monotonicity of `C` | detects `α*` from the left; GRH ⇒ CM unknown | [conjectural/open]; Mon ∧ Fin ⇒ GRH [proved, sketch] | §6.5; ML review §5 |
| — | Weil positivity | same "quadratic form on a cone" shape; Bochner vs Bernstein | [equivalent to RH/GRH] | Weil 1952 |
| — | Li | linear sequence positivity; Toeplitz vs Hankel | [equivalent to GRH] | Li 1997, B–L 1999 |
| — | Lagarias `Re ξ'/ξ > 0` | true Nevanlinna–Pick-type criterion; not our matrix | [equivalent to RH] | Lagarias 1999 |
| — | de Branges positivity | the same strip `h = 2α − 3/2 ∈ (0,1/2)` | **false** (Conrey–Li) | Conrey–Li 2000 |

---

## 7. What would be genuinely new, and the no-go warnings

### 7.1 Restatements (already equivalent to GRH or already known)

- `grh_iff_finite_norm`, `grh_iff_counterterm`, `grh_iff_tower`: `L²` forms of Hardy–Littlewood–Riesz.
- `counterterm_pick_psd_of_grh`: Plancherel plus Paley–Wiener/Hardy–Ingham–Pólya on a zero-free strip. It contains
  no arithmetic beyond "`H` is analytic in `0 < Re s < 1/4`".
- Hyp_PickE, Hyp_PickF, `Sym`: reformulations equivalent to GRH (§6.4).
- The finite certificates `not_grh_of_counterterm_midpoint` and `not_grh_of_cutoff_excess`: correct and
  useful for testing, but by §6.3 they can only detect zeros at heights far below the verified range.

### 7.2 What would count as new

1. **A positive representation of `C` on the whole interval that does not presuppose zero-freeness.**
   Examples: a Hilbert space or operator whose Gram/trace gives `C((a+b)/2)`, or an arithmetic
   (prime-side) expression for `C` with a visible sign, in the way the explicit formula gives Weil's
   functional. This is the analogue of Connes' program and is at least as hard as GRH. The draft of
   Step 4 ("proving Pick PSD another way would give GRH") is right in logic. But by §3.3, remark 4,
   Pick PSD **is** analyticity of `H` in the strip, so "another way" must be a way of controlling zeros.
2. **Quantitative partial results**, for instance Pick or Mon on node sets of restricted geometry
   implying zero-free regions or zero-density bounds. Because of one-sided blindness (§6.2), such
   results must use nodes on both sides of every candidate `α*`. Because of §6.3, they degrade like
   `e^{−π|γ|/2}` with height.
3. **Characters where CM/Mon holds or fails.** If `Mon` failed for some true `χ` (with GRH verified
   numerically to the relevant height), that would show that the "second kernel" is a Conrey–Li-type
   dead end. If it held robustly, it would be a new conjecture **stronger** than GRH, not a proof.
4. **Formalisation**: Hyp_PickF ∧ Fin ⇒ GRH (primitive `χ ≠ 1`) is now in Lean with `lintegral` (`grh_of_pickHypF_finAE`, `CountertermPickF.lean`), and with `Fin` proved (`finAE_of_ne_one`) so is
   `grh_iff_pickHypF : GRH χ ↔ PickHypF χ`; `PickHypF` is open. We know of
   no earlier formalisation of this particular reduction; it is not new mathematics.
5. **GRH announced as proved (November 2026).** L. Alpöge, with Claude, announced a Lean proof of RH and of GRH for all Dirichlet
   L-functions on 20 November 2026 (https://alpo.ge/remark.pdf). The Lean FRO and the Mathlib Initiative certified the RH statement and
   proof; M. Rubinstein's machine check covers the GRH theorems too; a shorter version is github.com/lsernau/grh-lean and an
   exposition is arXiv 2612.09198. A human audit of the shorter version, targeting RH first, is under way (arXiv 2612.08225; 3 of 803
   units had met its two-approval threshold on 18 December 2026). OpenAI released a second Lean proof, by a different method, on
   12 December 2026 (github.com/openai/math). We have not checked these proofs and do not use them. If they
   stand, `GRH` and `PickHypF` hold for primitive `χ ≠ 1` (`FinAE` holds regardless, `finAE_of_ne_one`), and the reduction in item 4 has only expository value.

### 7.3 No-go warnings

- **Conrey–Li (2000).** A natural de Branges positivity condition that implies RH is false for ζ and for
  `L(s,χ₄)`. Positivity hypotheses stronger than GRH (CM, `Mon`) must be tested on true L-functions
  first.
- **Fixed-cutoff barrier [proved].** For every `χ` and every fixed `T`,
  `N_T(α) = ∫₀^T |f|² x^{1−2α} dx` is a Laplace transform of a positive density, so all its Pick
  matrices are PSD **unconditionally** (integrability: `truncF_integrable`; PSD by the §3.3 argument). Any positivity at a fixed cutoff can
  therefore never force GRH (`Counterterm.lean` docstring: "a finite `Δ_T ≤ 0` never proves GRH").
  The Weil-side analogue is that small-support positivity (Yoshida, Bombieri, Connes–Consani) is
  provable precisely because primes, and with them zeros, are invisible there.
- **Bombieri's remarks (2000, 2003).** Weil positivity for supports up to a given size is a
  finite-dimensional eigenvalue problem. The difficulty is uniformity as the support grows: the
  smallest eigenvalues get extremely small (see also the vault note `connes-2026-eigenvalues-weil-quadratic-form.md`,
  not independently checked). Our analogue is the window width `~e^{−π|γ|/2}` of §6.3.
- **"Barely true" (Rodgers–Tao 2020).** There is no slack. Criteria that would imply RH with a margin
  are false. For `C`: under GRH, `C(α) → ∞` as `α ↓ 3/4`, so nothing extends below `3/4`.
- **One-sided blindness (§6.2).** Pick and Gram tests on node sets inside a zero-free interval are PSD
  unconditionally and carry no information about zeros elsewhere.
- **Vacuity traps (§6.1, §6.4).** Integrability at every node, Lean's junk `0`, and Hyp_PickE all make
  the Pick hypothesis idle. Use `lintegral` and Hyp_PickF.

---

## 8. References

Bibliographic data I am unsure of is marked *(unverified detail)*. Vault notes are in
`grok2claude/docs/literature/notes/`.

- N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*, Oliver & Boyd,
  1965 (Russian original 1961).
- J. Agler, J. E. McCarthy, *Pick Interpolation and Hilbert Function Spaces*, Grad. Stud. Math. 44,
  AMS, 2002.
- J. Arias de Reyna, "Asymptotics of Keiper–Li coefficients", Funct. Approx. Comment. Math. 45 (2011)
  7–21.
- L. Báez-Duarte, "A strengthening of the Nyman–Beurling criterion for the Riemann hypothesis", Atti
  Accad. Naz. Lincei Rend. Lincei Mat. Appl. 14 (2003) 5–11; arXiv math/0202141.
- M. Balazard, E. Saias, M. Yor, "Notes sur la fonction ζ de Riemann, 2", Adv. Math. 143 (1999)
  284–287; doi 10.1006/aima.1998.1797.
- C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups*, GTM 100, Springer, 1984.
- S. Bernstein, "Sur les fonctions absolument monotones", Acta Math. 52 (1929) 1–66.
- A. Beurling, "A closure problem related to the Riemann zeta-function", Proc. Natl. Acad. Sci. USA 41
  (1955) 312–314.
- E. Bombieri, "Remarks on Weil's quadratic functional in the theory of prime numbers, I", Rend. Mat.
  Acc. Lincei (9) 11 (2000) 183–233.
- E. Bombieri, "Problems of the Millennium: the Riemann Hypothesis", Clay Mathematics Institute, 2000.
- E. Bombieri, "A variational approach to the explicit formula", Comm. Pure Appl. Math. 56 (2003)
  1151–1164.
- E. Bombieri, J. C. Lagarias, "Complements to Li's criterion for the Riemann hypothesis", J. Number
  Theory 77 (1999) 274–287; doi 10.1006/jnth.1999.2392.
- L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice-Hall, 1968.
- L. de Branges, "The Riemann hypothesis for Hilbert spaces of entire functions", Bull. AMS (N.S.) 15
  (1986) 1–17.
- L. de Branges, "The convergence of Euler products", J. Funct. Anal. 107 (1992) 122–210.
- N. G. de Bruijn, "The roots of trigonometric integrals", Duke Math. J. 17 (1950) 197–226.
- J.-F. Burnol, "Sur certains espaces de Hilbert de fonctions entières, liés à la transformation de
  Fourier et aux fonctions L de Dirichlet et de Riemann", C. R. Acad. Sci. Paris 333 (2001); arXiv
  math/0105120.
- J.-F. Burnol, "A lower bound in an approximation problem involving the zeros of the Riemann zeta
  function", Adv. Math. 170 (2002) 56–70.
- J.-F. Burnol, "Sur les 'espaces de Sonine' associés par de Branges à la transformation de Fourier",
  C. R. Acad. Sci. Paris 335 (2002) 689–692; arXiv math/0208121.
- M. W. Coffey, "Toward verification of the Riemann hypothesis: application of the Li criterion", Math.
  Phys. Anal. Geom. 8 (2005) 211–255.
- A. Connes, "Trace formula in noncommutative geometry and the zeros of the Riemann zeta function",
  Selecta Math. (N.S.) 5 (1999) 29–106; arXiv math/9811068.
- A. Connes, C. Consani, "Weil positivity and trace formula, the archimedean place", Selecta Math.
  (N.S.) 27 (2021) 77; arXiv 2006.13771.
- A. Connes, C. Consani, "Spectral triples and ζ-cycles", Enseign. Math. (2023); arXiv 2106.01715.
- A. Connes, C. Consani, H. Moscovici, "Zeta zeros and prolate wave operators", Ann. Funct. Anal. (2024);
  arXiv 2310.18423.
- Vault: `connes-2026-eigenvalues-weil-quadratic-form.md`, "On eigenvalues of the Weil quadratic form",
  by A. Connes and D. Kastoris, arXiv 2612.11934.
- J. B. Conrey, X.-J. Li, "A note on some positivity conditions related to zeta and L-functions", Int.
  Math. Res. Notices 2000, no. 18, 929–940; arXiv math/9812166.
- G. Csordas, T. S. Norfolk, R. S. Varga, "The Riemann hypothesis and the Turán inequalities", Trans.
  AMS 296 (1986) 521–541.
- H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000 (Ch. 16 for the local
  zero formula of `L'/L`).
- A. Dixit, A. Roy, A. Zaharescu, "Riesz-type criteria and theta transformation analogues", J. Number
  Theory 160 (2016) 385–408.
- G. Doetsch, "Über die obere Grenze des absoluten Betrages einer analytischen Funktion auf Geraden",
  Math. Z. 8 (1920) 237–240.
- G. H. Hardy, A. E. Ingham, G. Pólya, "Theorems concerning mean values of analytic functions", Proc. R. Soc. A 113
  (1927) 542–569.
- M. Garg, B. Maji, "Hardy–Littlewood–Riesz type equivalent criteria for the Generalized Riemann
  hypothesis", Monatsh. Math. (2023); arXiv 2208.07596.
- M. Griffin, K. Ono, L. Rolen, D. Zagier, "Jensen polynomials for the Riemann zeta function and other
  sequences", Proc. Natl. Acad. Sci. USA 116 (2019) 11103–11110.
- G. H. Hardy, J. E. Littlewood, "Contributions to the theory of the Riemann zeta-function and the
  theory of the distribution of primes", Acta Math. 41 (1916) 119–196.
- F. Hausdorff, "Summationsmethoden und Momentfolgen I, II", Math. Z. 9 (1921) 74–109, 280–299.
- G. Herglotz, "Über Potenzreihen mit positivem, reellem Teil im Einheitskreis", Ber. Verh. Sächs.
  Akad. Wiss. Leipzig 63 (1911) 501–511.
- F. Johansson, "Rigorous high-precision computation of the Hurwitz zeta function and its
  derivatives", Numer. Algorithms 69 (2015) 253–270.
- J. B. Keiper, "Power series expansions of Riemann's ξ function", Math. Comp. 58 (1992) 765–773.
- J. C. Lagarias, "On a positivity property of the Riemann ξ-function", Acta Arith. 89 (1999) 217–234.
- J. C. Lagarias, "Zero spacing distributions for differenced L-functions", Acta Arith. 120 (2005)
  159–184; arXiv math/0601653.
- J. C. Lagarias, "Hilbert spaces of entire functions and Dirichlet L-functions", in *Frontiers in
  Number Theory, Physics, and Geometry I*, Springer, 2006, 365–377.
- J. C. Lagarias, "Li coefficients for automorphic L-functions", Ann. Inst. Fourier 57 (2007)
  1689–1740; arXiv math/0404394.
- J. C. Lagarias, "The Schrödinger operator with Morse potential on the right half line", Commun.
  Number Theory Phys. 3 (2009) 323–361; arXiv 0712.3238.
- X.-J. Li, "The positivity of a sequence of numbers and the Riemann hypothesis", J. Number Theory 65
  (1997) 325–333; doi 10.1006/jnth.1997.2137.
- K. Maślanka, "Li's criterion for the Riemann hypothesis — numerical approach", Opuscula Math. 24
  (2004) 103–114.
- R. Nevanlinna, "Über beschränkte Funktionen, die in gegebenen Punkten vorgeschriebene Werte
  annehmen", Ann. Acad. Sci. Fenn. Ser. A 13 (1920).
- C. M. Newman, "Fourier transforms with only real zeros", Proc. AMS 61 (1976) 245–251.
- B. Nyman, *On some groups and semigroups of translations*, Thesis, Uppsala, 1950.
- R. E. A. C. Paley, N. Wiener, *Fourier Transforms in the Complex Domain*, AMS Colloq. Publ. 19, 1934.
- G. Pick, "Über die Beschränkungen analytischer Funktionen, welche durch vorgegebene Funktionswerte
  bewirkt werden", Math. Ann. 77 (1915) 7–23.
- D. Platt, "Numerical computations concerning the GRH", Math. Comp. 85 (2016) 3009–3027; arXiv
  1305.3087.
- D. Platt, T. Trudgian, "The Riemann hypothesis is true up to 3·10^12", Bull. LMS 53 (2021) 792–797;
  arXiv 2004.09765.
- G. Pólya, "Über die algebraisch-funktionentheoretischen Untersuchungen von J. L. W. V. Jensen", Kgl.
  Danske Vid. Selsk. Math.-Fys. Medd. 7 (1927) 3–33.
- D. H. J. Polymath, "Effective approximation of heat flow evolution of the Riemann ξ function, and a
  new upper bound for the de Bruijn–Newman constant", Res. Math. Sci. 6 (2019) 31; arXiv 1904.12438.
- L. D. Pustyl'nikov, "On a property of the classical zeta-function associated with the Riemann hypothesis",
  Russian Math. Surveys 54:1 (1999) 262–263 *(statement not verified; not relied on)*.
- M. Riesz, "Sur l'hypothèse de Riemann", Acta Math. 40 (1916) 185–190.
- B. Rodgers, T. Tao, "The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6;
  arXiv 1801.05914.
- R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions*, 2nd ed., de Gruyter, 2012.
- S. K. Sekatskii, S. Beltraminelli, D. Merlini, "On equalities involving integrals of the logarithm of
  the Riemann ζ-function and equivalent to the Riemann hypothesis", Ukrainian Math. J. 64 (2012) 247–261;
  preprints "A few equalities involving integrals …", arXiv 0806.1596 (I) and 0904.1277 (II).
- S. K. Sekatskii, "Generalized Bombieri–Lagarias' theorem and generalized Li's criterion with its
  arithmetic interpretation", arXiv 1304.7895 (Ukrainian Math. J. 66 (2014) 415–431).
- W. Sierpiński, "Sur les fonctions convexes mesurables", Fund. Math. 1 (1920) 125–128.
- J. Sondow, C. Dumitrescu, "A monotonicity property of Riemann's xi function and a reformulation of
  the Riemann hypothesis", Period. Math. Hungar. 60 (2010) 37–40.
- T. J. Stieltjes, "Recherches sur les fractions continues", Ann. Fac. Sci. Toulouse 8 (1894) J1–J122.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown), Oxford,
  1986 (§9.6 for the local zero formula).
- A. Voros, "Sharpenings of Li's criterion for the Riemann Hypothesis", Math. Phys. Anal. Geom. 9 (2006) 53–63, arXiv math/0506326.
- V. V. Volchkov, "On an equality equivalent to the Riemann hypothesis", Ukrainian Math. J. 47 (1995)
  491–493.
- A. Weil, "Sur les 'formules explicites' de la théorie des nombres premiers", Comm. Sém. Math. Univ.
  Lund, tome suppl. (1952) 252–265.
- D. V. Widder, "Necessary and sufficient conditions for the representation of a function by a doubly
  infinite Laplace integral", Bull. AMS 40 (1934) 321–326.
- D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Ch. II: abscissa of
  convergence and singularity; Ch. IV: completely monotone functions; Ch. VI: bilateral Laplace
  transform and exponentially convex functions. Chapter numbers from memory; check before citing in the
  paper).
- H. Yoshida, "On Hermitian forms attached to zeta functions", in *Zeta Functions in Geometry* (Tokyo,
  1990), Adv. Stud. Pure Math. 21 (1992) 281–325.

Repo and vault internal sources: `lean/RiemannLab/Counterterm.lean`, `CountertermPick.lean`,
`GRHIff.lean`, `GRHFromNorm.lean`; `riemann_lab/s33_gram.py`, `weil.py`, `li_rigorous.py`,
`nyman_beurling.py`, `riesz_redheffer.py`, `hlr.py`, `dbn.py`;
`grok2claude/docs/reviews/ml-norm-cutoff-review-2026-12-25.md` (§§1, 5);
`grok2claude/docs/plans/s33b/stream-a-norm-cutoff-synthesis.md`;
`grok2claude/docs/plans/step4-quantitative-equivalence-certified-zeros.md`.
