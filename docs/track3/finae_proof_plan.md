# `FinAE` holds unconditionally: proof and Lean plan

Status: written 2026-12-26 (Track 3, Step 4). **Formalised 2026-12-26**: `lean/RiemannLab/FinAEUncond.lean` (`finAE_of_ne_one`, `grh_iff_pickHypF`), 0 `sorry`. In Lean, Lemma A carries the extra hypothesis `M ≥ 1` (true for `L`, where `M = 5N(|t₀|+8)`).
**[proved]** below labels the paper argument that the Lean proof follows. It was checked line by line on 2026-12-26 (every step read twice, independently,
both times by Claude); the slips found are corrected below and none affects the theorem. It has not been refereed by a person. Nothing here touches GRH. It removes the
second hypothesis of the reduction `GRH ⇔ PickHypF ∧ FinAE` (`CountertermPickF.lean`,
`grh_iff_pickHypF_finAE`), which leaves `PickHypF` as the only gap.

**Verdict.** `FinAE` is provable unconditionally, with elementary inputs: polynomial growth of `L` on
`Re s > 0`, Jensen's inequality, Borel–Carathéodory, and Borel–Cantelli. It does **not** need the
Hadamard product, the completed L-function, the functional equation, primitivity, `N(T)` asymptotics, or
anything of GRH strength. Hexley's Borel–Cantelli sketch is correct. The one point that needs care,
clusters of zeros near the line, costs a factor `exp(O(log²T))`. The factor `e^{−π|y|}` from `|Γ|²`
absorbs it.

---

## 1. Theorem

Notation as in `CountertermConverse.lean`. `χ` is a Dirichlet character mod `N`, `χ ≠ 1`.
`L(w) = L(w, χ)`, which is entire for `χ ≠ 1`. For `s ≠ 0`,

  `H(s) = Γ(s+1)·dslope φ 0 s = Γ(s)·(1/L(1−2s) − 1/L(1))`, with `φ(s) = 1/L(1−2s)`,

and `𝓒ᴱ(α) = (1/2π) ∫⁻_ℝ |H(1−α+iy)|² dy ∈ [0, ∞]`. On the line `s = (1−α) + iy` we write
`w = 1 − 2s = σ + it`, with `σ = 2α − 1` and `t = −2y`.

> **Theorem (FinAE).** Let `χ ≠ 1` be any Dirichlet character, primitive or not. Then there is a set
> `E ⊂ ℝ` of Lebesgue measure zero such that `𝓒ᴱ(α) < ∞` for every `α ∈ (3/4, 1) \ E`. In particular
> `FinAE χ` holds.
>
> **Corollary.** For primitive `χ ≠ 1`: `GRH χ ⇔ PickHypF χ` (and likewise `GRH χ ⇔ FinPropHypE χ`).

`E` is explicit: `E = P ∪ limsup_n U_n`. Here `P` is the countable set of the points `α_ρ = (1+Re ρ)/2`
over the zeros `ρ` of `L` with `Re ρ > 0`, and `U_n` is a union of `O(log n)` intervals of length
`(|n|+2)^{−3}` around those `α_ρ` (§3, Step 4).

## 2. Inputs

| # | Input | Classical reference | Status in Lean |
|---|---|---|---|
| I1 | `|L(s,χ)| ≤ N|s|/Re s` for `Re s > 0`, `χ ≠ 1` (Abel summation, `|Σ_{k≤x} χ(k)| ≤ N`) | Davenport ch. 12 ("convexity", trivial bound); Montgomery–Vaughan §10.1 | **repo**: `LGrowth.lean`, `norm_LFunction_le` |
| I2 | `|L(4+it)| ≥ 1/ζ(4)` (Dirichlet series of `1/L`) | trivial | **repo**: `InvLBound.lean`, `one_le_norm_LFunction_mul_Z` (with `Z(3/2)`) |
| I3 | Jensen's inequality: number of zeros in `B̄(c,r)` ≤ `log(M/|f(c)|)/log(R/r)` | Titchmarsh, *Theory of Functions* §3.61; Titchmarsh, *Zeta* §9.2 | **Mathlib**: `AnalyticOnNhd.sum_divisor_le` (`Analysis/Complex/JensenFormula.lean`) |
| I4 | Borel–Carathéodory | Titchmarsh, *Theory of Functions* §5.5 | **Mathlib**: `Complex.borelCaratheodory` (`Analysis/Complex/BorelCaratheodory.lean`) |
| I5 | Extracting finitely many zeros: `f = ∏(z−ρ)^{ord}·g`, with `g` analytic and zero-free | — | **Mathlib**: `MeromorphicOn.extract_zeros_poles` (`Analysis/Meromorphic/FactorizedRational.lean`); finiteness on compacts from `divisor` API |
| I6 | Maximum modulus | — | **Mathlib**: `Complex.norm_le_of_forall_mem_frontier_norm_le` |
| I7 | Holomorphic logarithm on a disc | — | **repo**: `InvLBound.lean`, `exists_log_on_ball` |
| I8 | `|Γ(x+iy)| ≤ Γ(x)√2 e^{−π|y|/2}` for `0 < x ≤ 1/2`; `Γ(x) ≤ 1/x` on `(0,1]` | Euler product | **repo**: `GammaBounds.lean`, `norm_Gamma_le_exp`; `Γ(x) = Γ(x+1)/x` in Mathlib, with `Γ ≤ 1` on `[1,2]` by convexity and `Γ(1) = Γ(2) = 1` |
| I9 | Borel–Cantelli (first lemma) | — | **Mathlib**: `MeasureTheory.measure_limsup_cofinite_eq_zero` |
| I10 | `L(1,χ) ≠ 0` | Dirichlet | **Mathlib**: `DirichletCharacter.LFunction_apply_one_ne_zero` |

I3 + I4 + I5 together give the "local Hadamard" lemma (Lemma A below). This is the standard way to prove
the formula for `log|L|` or `L'/L` near zeros: Titchmarsh, *Zeta* §3.9 Lemma α and Thm 9.6(A) for `ζ`;
Montgomery–Vaughan Lemma 6.3 and §10.2; Davenport ch. 16, eqs. (1)–(4), where it comes from the Hadamard
product instead. The local zero count `N(T+1,χ) − N(T,χ) ≪ log(q(|T|+2))` (Davenport ch. 16 (1)) is
recovered from I1 + I2 + I3 alone. No global `N(T)` asymptotic is needed.

## 3. Proof [proved]

### Step 1 (Lemma A, local lower bound; pure complex analysis)

Fix radii `0 < r < r₁ < R₂` with `r₁ ≥ 1` and `R₂ − r₁ ≤ 1`. Let `f` be analytic on a neighbourhood of
`B̄(c, R₂)`, with `f(c) ≠ 0` and `|f| ≤ M` on `B̄(c,R₂)`, where `M ≥ 1`. Put `λ = log(M/|f(c)|)`, so
`λ ≥ 0` by the maximum principle. Let `D(ρ) = ord_ρ f` for `ρ ∈ B̄(c, r₁)` and `m = Σ_ρ D(ρ)`. Then:

(a) `m ≤ λ / log(R₂/r₁)`;

(b) for every `z ∈ B̄(c, r)` with `f(z) ≠ 0`,
  `log|f(z)| ≥ Σ_ρ D(ρ) log|z − ρ| − K(1 + λ + |log|f(c)||)`,
with `K` depending only on `r, r₁, R₂`.

*Proof.* (a) is I3 with radii `r₁ < R₂`.

(b) Apply I5 on `U = B̄(c, R₂)`; every order is finite, because `f(c) ≠ 0` and `U` is connected. This gives `f = ∏_{ρ∈U}(z−ρ)^{D₂(ρ)}·g₂` with `g₂` analytic and zero-free
on `U`. The equality holds off a discrete set, hence everywhere by continuity. Put
`Q(z) = ∏_{ρ∈U, |ρ−c|>r₁}(z−ρ)^{D₂(ρ)}`, a polynomial, and `g = g₂·Q`. Then
`f = P·g` with `P(z) = ∏_{|ρ−c|≤r₁}(z−ρ)^{D(ρ)}`, and `g` is analytic on `U` and zero-free on `B̄(c,r₁)`.

* Upper bound. On `|z−c| = R₂` we have `|z−ρ| ≥ R₂ − r₁` for every factor of `P`, so
  `|g| ≤ M (R₂−r₁)^{−m}`. By I6 the same bound holds on `B̄(c,R₂)`.
* By I7 there is a `G` holomorphic on `B(c, r₁)` with `e^G = g`. Then
  `Re G ≤ Λ := log M + m log(1/(R₂−r₁))`.
* Apply I4 to `F(z) = G(c+z) − G(c)` on `B(0, r₁)`. We have `F(0) = 0` and
  `Re F ≤ M' := max(1, Λ − log|g(c)|)`. For `|z−c| ≤ r` this gives `|G(z) − G(c)| ≤ 2M'r/(r₁−r)`.
  Hence `log|g(z)| ≥ log|g(c)| − 2M'r/(r₁−r)`.
* `log|g(c)| = log|f(c)| − Σ D(ρ) log|c−ρ| ≥ log|f(c)| − m log r₁`, and
  `M' ≤ 1 + λ + m log(r₁/(R₂−r₁))`.
* Then `log|f(z)| = Σ D(ρ) log|z−ρ| + log|g(z)|`. Inserting (a) to bound `m` by `λ` gives (b). ∎

Multiplicities and clusters cost nothing here: `P` contains every zero of the window, each repeated
according to its order.

### Step 2 (Lemma B, applied to `L`)

Take `c = 4 + it₀`, `R₂ = 19/5`, `r₁ = 37/10`, `r = 18/5`. Then:

* `B̄(c,R₂) ⊂ {Re ≥ 1/5}` and `|z| ≤ |t₀| + 8` there, so I1 gives `|L| ≤ M := 5N(|t₀|+8)`.
* I2 gives `|L(c)| ≥ 1/ζ(4)`. Hence `λ ≤ ℓ(t₀) := log(6N(|t₀|+8))`, and `1 ≤ ℓ(t₀)`. Also
  `−log ζ(4) ≤ log|L(c)| ≤ log M`, so `|log|L(c)|| ≤ ℓ(t₀)`. The error term of Lemma A(b) is thus at most `3Kℓ(t₀)`.
* The target set `{σ+it : 1/2 ≤ σ ≤ 1, |t−t₀| ≤ 1/4}` lies in `B̄(c, r)`, because
  `3.5² + 0.25² < 3.6²`.

Lemma A then gives, for every such `w = σ+it` with `L(w) ≠ 0`:

  `|1/L(w)| ≤ (6N(|t₀|+8))^{A} · ∏_{ρ ∈ Z(t₀)} |w−ρ|^{−D(ρ)}`,  with `m(t₀) ≤ B·ℓ(t₀)`.   (B)

Here `A ≥ 0` and `B` are absolute constants (`B = 1/log(38/37) < 38`). `Z(t₀)` is the set of zeros of `L` in
`B̄(c, 37/10)`. These zeros all have `Re ρ ∈ [3/10, 77/10]`; the trivial zeros are not in the disc.

### Step 3 (the `Γ` factor)

On the line, `x = 1−α ∈ (0, 1/4)`. By I8, `|Γ(x+iy)|² ≤ 2 Γ(x)² e^{−π|y|} ≤ 2(1−α)^{−2} e^{−π|y|}`.
Since `|a−b|² ≤ 2|a|²+2|b|²`,

  `|H(1−α+iy)|² ≤ 4(1−α)^{−2} e^{−π|y|} (|1/L(w)|² + |1/L(1)|²)`.   (C)

With Lean's convention `0⁻¹ = 0`, (C) also holds at zeros of `L`. We never use it there.

### Step 4 (covering and exceptional sets)

For `n ∈ ℤ` let `I_n = [n/4, (n+1)/4]`, `y_n = (2n+1)/8` and `t_n = −2y_n`. For `y ∈ I_n`:

* `|t − t_n| ≤ 1/4`, so (B) applies with `t₀ = t_n`, where `|t_n| + 8 ≤ |n| + 9`;
* `|y| ≥ (|n|−1)/4`.

Write `Z_n = Z(t_n)` and `m_n = m(t_n) ≤ B log(6N(|n|+9))`. Let `α_ρ = (1+Re ρ)/2`.

Put `δ_n = (|n|+2)^{−3}/2` and

  `U_n = ⋃_{ρ∈Z_n} (α_ρ − δ_n, α_ρ + δ_n)`,  so `vol(U_n) ≤ m_n (|n|+2)^{−3}`.

**Key observation.** `Re(w − ρ) = σ − Re ρ = 2(α − α_ρ)`. So if `α ∉ U_n`, then for every `ρ ∈ Z_n`
and every `y`, `|w − ρ| ≥ 2δ_n = (|n|+2)^{−3}`. In particular `L(w) ≠ 0` for `y ∈ I_n`. This is the only
place where the position of the zeros enters, and the bound is uniform in `y`.

So for `α ∈ (3/4,1) \ U_n`, (B) and (C) give

  `c_n(α) := ∫⁻_{I_n} |H(1−α+iy)|² dy ≤ (1−α)^{−2} b_n`,
  `b_n := e^{π/4} e^{−π|n|/4} [ (6N(|n|+9))^{2A} (|n|+2)^{6 m_n} + |L(1)|^{−2} ]`,

with `b_n < ∞` by I10.

### Step 5 (summability)

* `Σ_n vol(U_n) ≤ Σ_n B log(6N(|n|+9)) (|n|+2)^{−3} < ∞`.
* `log b_n ≤ −π|n|/4 + 2A log(6N(|n|+9)) + 6B log(6N(|n|+9)) log(|n|+2) + O(1)`, which equals
  `−π|n|/4 + O_N(log²(|n|+2))`. Hence `b_n ≤ C_N e^{−|n|/2}` for all `n`, and `Σ_n b_n < ∞`.

### Step 6 (Borel–Cantelli and conclusion)

Let `P = {α_ρ : ρ ∈ ⋃_n Z_n}`, a countable union of finite sets, hence null. By I9 (index set `ℤ`,
filter `cofinite`), `limsup U_n` is null. Set `E = P ∪ limsup U_n`.

Fix `α ∈ (3/4,1) \ E`. Then `α ∉ U_n` for all `|n| > n₀(α)`, so `c_n(α) ≤ (1−α)^{−2} b_n` for those `n`.

For the finitely many `|n| ≤ n₀`, put `δ = min_{ρ∈Z_n} |α − α_ρ|` (`δ = 1` if `Z_n` is empty). This is positive because `Z_n` is
finite and `α ∉ P`. The Step 4 argument with `δ` in place of `δ_n` gives
`c_n(α) ≤ (1−α)^{−2} e^{π/4}[(6N(|n|+9))^{2A} (min(1,2δ))^{−2m_n} + |L(1)|^{−2}] < ∞`.

The `I_n` cover `ℝ`, so `∫⁻_ℝ ≤ Σ_n ∫⁻_{I_n}`. Therefore
`𝓒ᴱ(α) ≤ (1/2π) [Σ_{|n|≤n₀} c_n(α) + (1−α)^{−2} Σ_n b_n] < ∞`. ∎

No measurability of `α ↦ 𝓒ᴱ(α)` is needed: `∀ᵐ` only asks that the bad set be contained in the null set
`E`.

## 4. Answers to the specific questions in the brief

1. **Multiplicities and clusters.** We never integrate across a pole. Every `α` that comes within `δ_n`
   of some `α_ρ` in the window is thrown out. This puts all `m_n` zeros of the window, with
   multiplicity, into the bound `(2δ_n)^{−2m_n} = (|n|+2)^{6m_n} = e^{O(log² n)}`. The bound is
   subexponential and is beaten by `e^{−π|n|/4}`. The route through `|α−α_k|^{1−2m}` in the brief also
   works: use `∏_{j≤m} a_j ≤ m^{−1} Σ a_j^m` (AM–GM) and `∫(d²+u²)^{−m} du ≤ π d^{1−2m}`. It is not
   needed, though, and it is worse for Lean.
2. **Which zero-counting input is needed.** The argument needs, for some radii `δ_n`:
   `Σ_n m_n δ_n < ∞` and `2E_n + 2m_n log(1/(2δ_n)) ≤ (π/4 − ε)|n|` for large `|n|`. Here `E_n` is the
   error term in the local lower bound `log|L(w)| ≥ Σ log|w−ρ| − E_n`. With polynomial `δ_n` this holds
   as soon as `m_n = o(|n|/log|n|)` and `E_n = o(|n|)`. The truth, `m_n, E_n = O(log|n|)`, is far
   stronger.
   A global bound `N(T) ≪ T log T`, used as a black box, does **not** suffice. It allows up to
   `≍ T log T` zeros in one unit window. But we never need it: the local count follows from Jensen and
   the trivial growth bound (Lemma A(a)). For the same reason `|L| ≤ e^{o(T/log T)}` on `Re ≥ 1/5` would
   already be enough.
3. **Is `𝓒ᴱ(α) < ∞` for every `α ∉ {α_k}`?** This is **not** settled by this method, and we do not
   expect it to be provable unconditionally. It is a Diophantine condition on how fast the real parts of
   off-line zeros could accumulate at `σ = 2α−1`. If there were zeros `ρ_j` with
   `|β_j − σ| ≤ exp(−|γ_j|²)`, the window of each `ρ_j` would contribute roughly
   `e^{−π|γ_j|/2}|L'(ρ_j)|^{−2}/|β_j − σ| → ∞`. Then `𝓒ᴱ(α) = ∞` with `α` not equal to any `α_k`
   [sketch; the lower bound needs `|L'(ρ_j)| ≤ poly(γ_j)` and an isolation argument]. Under GRH, `P ∩ (3/4,1)` is
   empty and the issue does not arise. Unconditionally the theorem shows that this bad set is null; with
   `δ_n = e^{−|n|/(Km_n)}` it even has Hausdorff dimension 0. A null set is all that `FinAE` requires.
4. **No GRH-strength tail bound is needed.** The tail problem the brief worried about (a large `1/L`
   near zeros close to the line) is exactly what the exceptional sets `U_n` remove. Their total measure
   is finite, so Borel–Cantelli applies.

## 5. Lean formalisation

Grep of `lean/.lake/packages/mathlib/Mathlib`, 2026-12-26:

* **Hadamard**: only the three-lines theorem (`Analysis/Complex/Hadamard.lean`) and Hadamard matrices.
  There is **no** Hadamard/Weierstrass factorisation of entire functions of finite order, and no
  completed `Λ(s,χ)` product. The proof avoids both.
* **Jensen**: `Analysis/Complex/JensenFormula.lean` has `MeromorphicOn.circleAverage_log_norm`
  (Jensen's formula) and `AnalyticOnNhd.sum_divisor_le` (the zero-count inequality, I3).
  `ValueDistribution/` has Nevanlinna counting functions.
* **Borel–Carathéodory**: `Analysis/Complex/BorelCaratheodory.lean` (2026), used by the repo in
  `InvLBound.lean`.
* **Zero extraction**: `MeromorphicOn.extract_zeros_poles` and `..._log`, plus
  `CanonicalDecomposition.lean` (Blaschke factors).
* **Zero counting for ζ/L**: only discreteness and finiteness on compacts (`LSeries/ZetaZeros.lean`).
  There is no `N(T)` and no Riemann–von Mangoldt. Not needed.
* **L-function growth bounds**: none in Mathlib (only kernel asymptotics in `HurwitzZeta*`). The repo
  has I1 (`LGrowth.lean`), I2, I8 and a Borel–Carathéodory template (`InvLBound.lean`).
* **Borel–Cantelli**: `measure_limsup_cofinite_eq_zero`, `measure_limsup_atTop_eq_zero`.

What was formalised (0 `sorry`, no new axioms; `#print axioms` in `lean/Audit.lean`). Each sub-lemma is
stated as a `Prop` in `FinAE/Interface.lean` and proved in its own file, all in `lean/RiemannLab/`:

| File | Content | Lines |
|---|---|---|
| `FinAE/Interface.lean` | the statements `J1`, `J2`, `J3`, `LocalInvBound` (Lemma A), `LBoundAt` (Lemma B), `HBound`, `SumLemma` | 96 |
| `FinAE/J1.lean` | `j1`: zero extraction on a closed disc, `f = ∏(z−ρ)^{D ρ}·g` with `g` entire and zero-free there (I5, proved directly rather than via `extract_zeros_poles`) | 146 |
| `FinAE/J2.lean` | `j2`: Jensen's inequality in product form, via Blaschke factors and maximum modulus (I3 + I6; gives the zero count `m`) | 77 |
| `FinAE/J3Alt.lean` | `j3'`: Borel–Carathéodory lower bound for a zero-free function (I4 + I7, `Complex.borelCaratheodory_zero`, `exists_log_on_ball`) | 113 |
| `FinAE/LocalInv.lean` | `localInvBound_of`: Lemma A (Step 1) from J1–J3, with the hypotheses `‖f c‖ ≥ 1/2` and `M ≥ 1` | 173 |
| `FinAE/LWindow.lean` | `lBoundAt_of`: Lemma B (Step 2) for `L(·,χ)`, `χ ≠ 1`, with `c = 4+it₀`, `M = 5N(|t₀|+8)` | 121 |
| `FinAE/HBound.lean` | `hBound`: the `Γ` factor (Step 3, I8) | 72 |
| `FinAE/SumLemma.lean` | `sumLemma`: the two summability facts (Step 5) | 105 |
| `FinAE/Assembly.lean` | `finAE_of`: windows, exceptional sets `|2α−1−Re ρ| < (|n|+2)^{−3}` (the `δ_n` of Step 4 in `w`-coordinates), Borel–Cantelli (`measure_limsup_cofinite_eq_zero`), countable abscissae, `lintegral_iUnion_le` (Steps 4–6) | 287 |
| `FinAEUncond.lean` | `finAE_of_ne_one : χ ≠ 1 → FinAE χ`; `grh_iff_pickHypF` and `grh_iff_finPropHypE` (primitive `χ ≠ 1`) from `grh_iff_pickHypF_finAE`, `grh_iff_finPropHypE_finAE` | 50 |

Total: about 1240 lines, within the 900–1400 estimated on 2026-12-26 (the plan then named three files,
`LocalJensen.lean`, `InvLLocal.lean`, `FinAE.lean`, and an edit of `CountertermPickF.lean`; the split above
replaced it, and `grh_iff_pickHypF` lives in `FinAEUncond.lean`). As planned, nothing deep (Hadamard,
functional equation, Gauss sums) was built, and the measure sum is a `p`-series. `PickHypF` itself is not
proved: `grh_iff_pickHypF` is a reformulation of GRH with one named hypothesis.

## 6. Numerics

Skipped (optional). The finiteness and smoothness of `𝓒` on grids of `α` for `χ₋₄` and the other 11
characters is already covered by campaign [R1] (`riemann_lab/s4_track3_pick.py`). Under GRH, which holds
numerically in the range probed, this is consistent with the theorem, but it does not test it: the
theorem is about a null set.
