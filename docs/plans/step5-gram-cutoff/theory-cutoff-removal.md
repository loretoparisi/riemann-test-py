# Removing the Dirichlet cutoff with a Gram matrix: theory and verdict

Status: research note (Step 5, Track 3). No Lean, no commit. Sources read:
`lean/RiemannLab/Counterterm.lean` (`H`, `counterterm`, `grh_iff_counterterm`),
`lean/RiemannLab/CountertermPickF.lean` (`PickHypF`, `grh_iff_pickHypF_finAE`),
`GRHToNorm.lean` (`phi`, `H`, `fM`), `CombinedNorm.lean` (`Mt`, `coef = μχ(n)/n`, `b n = 1/n²`).

## 0. Notation

* `a_n = μ(n)χ(n)`, `C = 1/L(1,χ)`, `s = c + iy`, `c = 1 − α ∈ (0, 1/4)`, `w = 1 − 2s`,
  `σ = Re w = 2α − 1 ∈ (1/2, 1)`. **Identity: `σ + 2c = 1` for every α** (every node sits on the
  "borderline" diagonal; this is why the analysis below is always critical).
* `H(s) = Γ(s)(1/L(w) − C)`, `𝓒(α) = (1/2π)∫|H(c+iy)|² dy` (y-side, from `L` on `Re w = σ`).
* x-side: `f(x) = Σ_n (a_n/n) e^{−x/n²} − C e^{−x}` (this is `fM` after using `Σ a_n/n = C`),
  `𝓝(α) = ∫₀^∞ |f(x)|² x^{1−2α} dx ∈ [0, ∞]`. Repo: GRH ⇒ `𝓝 = 𝓒` on (3/4,1)
  (`normF_eq_counterterm`), and `𝓝 < ∞` on (3/4,1) ⇒ GRH (`grh_of_finiteNorms'`).

## 1. The truncated Gram matrix, explicitly

### 1.1 Kernel formula (verified)

For `c, c' > 0`, `x > 0`:

    (1/2π) ∫_ℝ Γ(c+iy) Γ(c'−iy) x^{−iy} dy = Γ(c+c') x^c / (1+x)^{c+c'}.

Proof: `Γ(c+iy)Γ(c'−iy) = Γ(c+c') B(c+iy, c'−iy) = Γ(c+c') ∫₀^∞ u^{c+iy−1}(1+u)^{−c−c'} du`;
the y-integral of `(u/x)^{iy}/2π` is `δ(log u − log x)`, i.e. evaluates at `u = x` with
`du = u d log u`. Checks: `x = 1, c = c' = 1/2` gives `1/2` (`∫ π sech(πy) dy / 2π`); mpmath at
`(c, c', x) = (0.2, 0.13, 2.7)`: both sides `2.14430976579576…`.

### 1.2 Bilinear form

Sharp cutoff: `H_N(s) = Γ(s)(Σ_{n≤N} a_n n^{−w} − C) = Γ(s) Σ_{n≤N} β_n n^{2s}` with
`β_1 = 1 − C`, `β_n = a_n/n` (2 ≤ n ≤ N) (`n^{−w} = n^{−1} n^{2s}`; the constant `C` merges into
`n = 1`). With `c_j = 1 − a_j` and `κ = c_j + c_k = 2 − a_j − a_k`, the term `(m/n)^{2iy}` is
`x^{−iy}` with `x = (n/m)²`, and 1.1 gives

    G_N(a_j, a_k) := (1/2π) ∫ H_N(c_j+iy) conj H_N(c_k+iy) dy
                   = Γ(κ) Σ_{m,n ≤ N} β_m conj(β_n) (m^{−2} + n^{−2})^{−κ}
                   = ∫₀^∞ f_N(x) conj f_N(x) x^{κ−1} dx,

with `f_N(x) = Σ_{n≤N} β_n e^{−x/n²} = Σ_{n≤N} (a_n/n) e^{−x/n²} − C e^{−x}`
(`Γ(κ)(λ_m+λ_n)^{−κ} = ∫₀^∞ t^{κ−1} e^{−λ_m t} e^{−λ_n t} dt`, `λ_n = n^{−2}`).
Numerical check (χ₋₄, N = 20, a = 0.82, b = 0.90): y-integral `0.0489491976304244…`, bilinear
sum `0.0489491976304245…`.

### 1.3 The Gram matrix *is* the Pick (midline) matrix

`G_N(a, b)` depends on `a + b` only: `G_N(a, b) = D_N((a+b)/2)`, where
`D_N(α) := G_N(α, α) = (1/2π)∫|H_N(1−α+iy)|² dy = ∫₀^∞ |f_N|² x^{1−2α} dx`.
(Numerically: the midpoint diagonal equals the off-diagonal entry to 17 digits.) So the
"P-entry analog" and the Gram entry coincide: `[G_N(a_j,a_k)] = [D_N((a_j+a_k)/2)]` is a Hankel
(Pick) matrix of the function `D_N`, and `D_N(α) = ∫ x^{1−2α} dν_N` with `dν_N = |f_N|² dx/x ≥ 0`.
PSD for every N, every node set, unconditionally. The 2×2 case is Cauchy–Schwarz:
`D_N((a+b)/2)² ≤ D_N(a) D_N(b)`.

Abel cutoff (b): replace `β_n` by `β_n e^{−nt}` (and keep `−C`); every formula above holds
verbatim with `β_n(t)`; `G^{(t)}` is PSD for every `t > 0`. Any smoothing `φ(n/N)` likewise.

## 2. Convergence as N → ∞

### 2.1 Absolute convergence fails for every α < 1

Diagonal: `Σ_n |β_n|² Γ(2c)(2n^{−2})^{−2c} ≍ Σ_n n^{4c−2} = Σ_n n^{−2σ}` — converges (σ > 1/2).
Full absolute sum: with `K_κ(m,n) = (mn)^{2κ−1}(m²+n²)^{−κ}` (the kernel after inserting
`|β_n| ≤ 1/n`), `K(m,n) ≈ m^{2κ−1}/n` for `m ≪ n`, so

    Σ_{m,n≤N} |β_m β_n| K_κ(m,n) ≍ N^{2κ} = N^{2−2σ} → ∞   (κ = 2c at the diagonal).

Borderline `σ = 1` (α = 1) is logarithmic. So `D_N(α)` converges (if at all) only through the
cancellation in `μχ`, i.e. through `M(u) = Σ_{n≤u} μ(n)χ(n)`.

### 2.2 What the Montgomery–Vaughan mean value gives

The y-weight `|Γ(c+iy)|² ≍ |y|^{2c−1} e^{−π|y|}` has effective length `T = O(1)`. MV:
`∫_0^T |Σ b_n n^{−it}|² dt = Σ |b_n|² (T + O(n))`. With `T = O(1)` the `O(n)` term dominates and
gives `Σ |a_n|² n^{1−2σ}`, divergent for σ < 1 — the same `N^{2−2σ}`. Carlson-type mean values
`∫|Σ_{n≤N} a_n n^{−w}|²` over long `t`-ranges are useless here: the weight lives at bounded
height. No mean-value theorem for Dirichlet polynomials alone controls `D_N` uniformly in `N`.

### 2.3 Pointwise and L² behaviour of the tail (x-side)

Tail `R_N = f − f_N = Σ_{n>N} (a_n/n) e^{−x/n²}`. Partial summation with the unconditional
`M(u) = O(u δ(u))`, `δ(u) = exp(−c₀√log u)` (PNT in APs; note `∫^∞ δ(u) du/u < ∞`):

    sup_{x>0} |R_N(x)| ≤ η_N → 0   (unconditional; f_N → f uniformly).

But the weight mass up to the transition `x ≈ N²` is `∫₀^{N²} x^{2c−1} dx ≍ N^{4c} = N^{2−2σ}`,
so the unconditional bound is `‖R_N‖² ≲ η_N² N^{2−2σ}` — divergent. With zero-free region up to
exactly `Re w ≤ σ'` one has `|R_N| ≲ N^{σ'−1+ε}` on `x ≤ N²`, so `‖R_N‖² ≲ N^{2σ'−2σ+ε}`:
convergence needs `σ' < σ` **strictly** (the `σ + 2c = 1` borderline: exponent exactly σ gives
`N^{ε}`, no decay). For `x ≥ N^{2+ε}`, `f_N` is exponentially small and `R_N ≈ f`, so
`∫_{x>N^{2+ε}} |R_N|² w ≈ ∫_{x>N^{2+ε}} |f|² w`, which → 0 iff `𝓝(α) < ∞`.

### 2.4 The limit

* **Unconditionally**: `liminf_N D_N(α) ≥ 𝓝(α)` (Fatou, from `f_N → f` pointwise, which needs
  only `Σ a_n/n = 1/L(1,χ)`). So if `𝓝(α) = ∞` then `D_N(α) → ∞`.
* **Limit = x-side norm, not y-side counterterm.** When it exists, `lim D_N(α) = 𝓝(α)`. Off
  GRH, with a zero `ρ = β+iγ`, `β > 1/2`, one has `𝓝(α) = ∞` for every `α < (1+β)/2` while
  `𝓒(α)` is finite for a.e. such α. So `lim D_N ≠ 𝓒` exactly on the region where PickHypF has
  content.
* **Under GRH**: `Σ_{n>N} a_n n^{−w} = O_ε(N^{1/2−σ+ε}(1+|t|)^ε)` on `Re w = σ > 1/2`, hence

      ‖H − H_N‖_{L²(line)} ≲ N^{1/2−σ+ε},   |𝓒(α) − D_N(α)| ≤ 2√𝓒 ‖H−H_N‖ + ‖H−H_N‖²,

  and for a node set `{a_j}` ⊂ (3/4,1), `‖P − G_N‖_{max} ≲ N^{3/2 − (a_j+a_k) + ε}`
  (σ at the midpoint is `a_j + a_k − 1`). The needed estimate is precisely the **weighted
  bounded-height mean value of the tail of `1/L`'s Dirichlet series on Re w = σ**, which is
  GRH-strength (it implies 1/L analytic on Re w > σ).
* **Abel/smooth cutoffs**: `Σ a_n n^{−w} φ(n/N) = (1/2πi)∫ φ̃(z) N^z / L(w+z) dz`; moving to
  `Re z < 0` crosses residues `φ̃(ρ−w) N^{ρ−w}/L'(ρ)` at zeros with `Re ρ > σ`, which blow up
  like `N^{β−σ}` (Abel: `t^{σ−β}`). Smoothing improves the `t`-dependence, never the
  zero obstruction. Same verdict.

### 2.5 Mollifiers (Levinson/Conrey/Selberg style)

Unconditionally, with `M_y(w) = Σ_{n≤y} a_n n^{−w}` and σ > 1/2,
`∫_T^{2T} |M_y L − 1|² dt ≪ T y^{1−2σ} + …` (the zero-density engine). Two obstructions:

1. It is a long-range (`T → ∞`) average; our weight is at bounded height, where the statement
   for a fixed χ is a finite computation (numerical GRH verification, e.g. Platt), not analysis.
2. To pass from `ML − 1` to `1/L − M` one divides by `L`: `1/L − M = (1 − ML)/L`, needing a
   lower bound for `|L|` on the line — pointwise zero-freeness, i.e. the statement itself.
   An L² smallness of `1 − ML` cannot exclude a single zero (it costs `O(1)` measure); and
   PickHypF is violated only in shrinking neighbourhoods of the pole α* (blow-up
   `𝓒ᴱ(α) ≥ c/|α−α*|` with `c ∝ e^{−π|γ|/2}` roughly), so it is a pointwise, not a mean, fact.

   One-sided content: mollified densities give zero-density bounds `N(σ,T) ≪ T^{A(1−σ)}log T`,
   i.e. `FinAE`-type (measure) information — consistent with the repo's view that `FinAE` is
   unconditional. They give nothing on the Pick side.

## 3. The "limit of PSD is PSD" lemma (Lean-provable, elementary)

    theorem pick_of_tendsto {D : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {a b : ℝ}
        (hpick : ∀ N, D N ((a+b)/2) ^ 2 ≤ D N a * D N b)
        (ha : Tendsto (fun N => D N a) atTop (𝓝 (P a)))
        (hb : Tendsto (fun N => D N b) atTop (𝓝 (P b)))
        (hm : Tendsto (fun N => D N ((a+b)/2)) atTop (𝓝 (P ((a+b)/2)))) :
        P ((a+b)/2) ^ 2 ≤ P a * P b
    -- le_of_tendsto_of_tendsto' (hm.pow 2) (ha.mul hb) hpick

General form: entrywise convergence `G_N → P` on a finite node set, each `G_N` PSD
(`Matrix.PosSemidef`), ⇒ `P` PSD (the PSD cone is closed). Together with §1.3
(`D_N` Pick by Cauchy–Schwarz, or as a Gram matrix of `x ↦ f_N(x) x^{(1−2a_j)/2}` in
`L²(dx)`), this yields: **(∀ α ∈ (3/4,1), D_N(α) → 𝓒(α)) ⇒ PickHypF χ**
(the guard `𝓒ᴱ < ⊤` is then automatic).

### Honest value of the hypothesis "G_N → 𝓒"

It is **exactly GRH-strength** (primitive nontrivial χ):

    GRH χ  ⇔  ∀ α ∈ (3/4,1), D_N(α) → 𝓒(α)  ⇔  ∀ α ∈ (3/4,1), sup_N D_N(α) < ∞.

* (⇒) §2.4 GRH rate.
* (middle ⇒ right) trivial. (right ⇒ GRH): Fatou gives `𝓝(α) ≤ liminf D_N(α) < ∞` on
  (3/4,1); then `grh_of_finiteNorms'`.
Classical background: `Σ a_n n^{−w}` converges on `Re w > 1/2` ⇔ `M(x) = O(x^{1/2+ε})` ⇔ GRH χ
(Littlewood's criterion for ζ; same proof for L(s,χ): convergence at real `σ₀` ⇒ `M(x) = o(x^{σ₀})`
⇒ the series continues 1/L analytically to `Re w > σ₀`; conversely GRH ⇒ `M(x) ≪ x^{1/2+ε}`
by Perron and `1/L(σ+it) ≪ |t|^ε` on GRH, Titchmarsh §14.2/14.25). Unconditionally only
`Re w ≥ 1` is known (PNT in APs gives `Σ a_n/n = 1/L(1,χ)`).

Note also: the limiting object of the Gram route is `𝓝` (x-side), and `𝓝` is log-convex in α
unconditionally (Hölder on the x-side, values in [0,∞]). The Gram route therefore proves a Pick
inequality that was never in doubt; PickHypF's content is the identification `𝓝 = 𝓒ᴱ`
(Plancherel through `1/L` on the line), which is the same gap as `normF_eq_counterterm`'s
hypothesis.

## 4. Verdict

**Circular.** The Gram/cutoff route converts PickHypF into "the truncated Gram matrices converge
to the counterterm", which is equivalent to GRH (and equivalent to bounded `D_N`). The PSD
property is free at every N and passes to limits, but the limit is the x-side norm `𝓝`, which
differs from `𝓒` exactly where an off-line zero lives. No cutoff shape (sharp, Abel, Riesz,
smooth, mollified) removes the residue `N^{ρ−w}` at a zero right of the line; no mean-value
theorem for Dirichlet polynomials is strong enough at bounded height (MV's `O(n)` term gives
`N^{2−2σ}`; the node set always sits on the critical diagonal `σ + 2c = 1`).

### Unconditional residual statements worth proving (cheap, honest)

1. `gram_entry_eq` : `G_N(a,b) = Γ(κ) Σ_{m,n≤N} β_m conj β_n (m^{−2}+n^{−2})^{−κ}
   = ∫₀^∞ f_N conj f_N x^{κ−1}`, and `G_N(a,b) = D_N((a+b)/2)`. Finite sums only, needs
   `∫₀^∞ x^{κ−1} e^{−λx} = Γ(κ)λ^{−κ}` (Mathlib `integral_rpow_mul_exp_neg_mul_Ioi`).
2. `pick_D_N` : `D_N((a+b)/2)² ≤ D_N(a) D_N(b)` for every N (Cauchy–Schwarz), no hypothesis.
3. `pick_of_tendsto` (§3), pure topology.
4. `grh_of_bounded_partial_gram` : `(∀ α ∈ (3/4,1), ∃ B, ∀ N, D_N(α) ≤ B) → GRH χ`, via Fatou +
   `grh_of_finiteNorms'`. Dependency: pointwise `f_N → fM`, i.e. `Σ μ(n)χ(n)/n = 1/L(1,χ)`
   (PNT in APs; check Mathlib — if absent, instead truncate with `C_N = Σ_{n≤N} a_n/n`,
   `f_N = Σ_{n≤N} (a_n/n)(e^{−x/n²} − e^{−x})`, which converges pointwise to `Mt − C_∞ g` only
   once `C_N → C` is known; so the PNT-AP input seems unavoidable for the sharp cutoff).
   Contrapositive is a *cutoff-side refutation criterion*: an off-line zero forces
   `D_N(α) → ∞` for `α < (1+β)/2` — the Gram analogue of `not_grh_of_cutoff_excess`.
5. (Optional) GRH ⇒ `D_N → 𝓒` with rate: needs GRH bound for `M(x)`; heavy, low value.

Items 1–4 are reformulations/refutation tools, not progress toward proving PickHypF.
