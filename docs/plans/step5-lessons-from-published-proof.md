# Step 5 (`PickHypF`): lessons from the published Lean proof of RH/GRH

**Date:** 2026-12-29 (Europe/Rome). **Branch:** `box/step5-landau`.
**Source:** English condensation of the internal note
`/workspace/claude-loop/lessons/step5-lessons-from-published-proof.md` (Italian).

**Scope and rules.** This document records ideas and structure only. No code from the published
proof is copied or imported; everything in this branch is written from scratch and must build
with 0 `sorry`, no `admit`, no new `axiom`, no `native_decide`.

**Sources inspected:**
- Read-only local clone of the compact edition `grh-compact/src` (794 files, about 112.8k LOC:
  about 77.9k in `Lib/`, about 35.0k in `New/`, plus 2 root files).
- Our repository (`riemann-test-py`), the Step 5 plan
  (`grok2claude/docs/plans/step5-pickhypf-positivity.md`) and
  `docs/track3/transfer_assessment.md`.
- Public verification pages and announcements cited in the source note.

---

## 1. Dependency-chain map of the published proof (structure only)

The original announcement (20 Nov 2026, L. Alpöge with Claude) was a very large machine-generated
archive (about 175k files, about 17.4M lines). On 25 Nov 2026 L. Sernau published a structured
rewrite. Its compact edition `grh-compact` is about 113k LOC. The map below follows the compact
edition, top-down.

### 1.1 Façade theorems (`Main.lean`, `New/Main.lean`)
- The root file exposes Mathlib's `RiemannHypothesis` and GRH-type statements for Dirichlet
  `L`-functions, all derived from one core statement, `New.grh`: no zeros of the entire `L`-function
  in `Re s > 1/2`.
- "Zeros on the line" follows from "no zeros right of 1/2" via the functional equation.

### 1.2 One-sided Landau reduction (`New/Endgame/`: `OneSidedCriterion.lean`, `PrimeError.lean`; 4 files, about 480 LOC)
- `New.grh` passes to an auxiliary modulus and residue class. It then calls a one-sided criterion
  (`entireL_ne_zero_of_primeError_le`).
- **Key idea (Landau 1905).** Consider a weighted count of primes in a fixed residue class that
  do *not* split in an auxiliary imaginary quadratic field. Its coefficients (`lambdaClass`) are
  **nonnegative** (`lambdaClass_nonneg_and_abs_le`). Suppose its normalised error term satisfies
  an **upper bound only**, `primeError ≤ x^(β−1)` for large `x`. Then the `L`-function has no zero
  in `Re s > β`.
- Supporting inputs:
  - The error term has a "polar" structure (`isPolar_primeError`).
  - A quadratic twist exists with no real zeros in the relevant interval (this lives in `Lib/`).
  - A two-scale window argument (`IsPolar.exists_window_sub_mul_le`) picks a second scale that
    removes the extra term in the main inequality (⋆).

### 1.3 The inequality (⋆): bounding a covolume from both sides (`New/Main.lean`, `ShortAndEnough.lean`, `LongForms.lean`)
- Admissible data (`New/Data/`) fix a chain of `m ≈ √x` theta lifts between unitary groups
  `U(k) → … → U(r)`. The saving `x^(-1/2)` comes exactly from the factor `1/m`.
- For a quasi-generating family of cusp forms, the squared covolume of the lifts and the log of an
  index are bounded **above and below**. The main height term cancels between the two sides. What
  is left is `m · remainder ≤ (log factors) · budget`, and the remainder is expressed through
  `primeError`.

### 1.4 Upper side ("Theorems A and B")
- Analytic estimates at the real place: filling arguments, band limits, Bessel cut-offs, discrete
  series (`New/Filling/`, `New/RealPlace/`, `New/DiscreteSeries/`).
- Seesaw identities for the theta-lift chain (`New/Seesaw/`).
- `p`-adic divisibility and a Stepanov-type balancing: Hecke operators at inert primes, a root
  lemma under Frobenius twists, and Katz divisibility on CM formal groups (`New/Columns/`,
  `New/TwistedHecke/`, `New/Curve/`).

### 1.5 Lower side ("Theorem C")
- Heights and the **product formula** (`New/Heights/`). For a nonzero algebraic determinant, the
  archimedean log-modulus plus all `p`-adic log-norms is `≥ 0` (`HeightLe.nonneg`,
  `one_determinant`).
- Completion to a basis, row integrality, and lift volumes (`New/Exchange/`, `New/Rows/`).
- Control of Selmer groups through anticyclotomic twists and `p`-adic Hodge theory
  (`New/Selmer/`, `New/Lift/`), plus smaller support modules (trace, patching, Siegel–Weil, ...).

### 1.6 Where positivity actually enters
The proof does **not** use a global positivity criterion on the zeros or on `1/L`. It combines two
elementary, unconditional mechanisms:
1. **Arithmetic positivity (product formula).** `HeightLe.nonneg`, played against the theta-lift
   upper bound, gives an *upper* bound with saving `1/m ≈ x^(-1/2)` on a prime-sum remainder.
2. **Analytic positivity (one-sided Landau).** The prime-sum coefficients are nonnegative.
   Landau's theorem on Dirichlet series with nonnegative coefficients then turns an
   upper-only bound into the absence of zeros in `Re s > β`.

---

## 2. Honest assessment of our route (`PickHypF`)

### 2.1 What our Lean files state
- `CountertermPickF.lean` defines, for `χ ≠ 1`, the counterterm
  `𝓒ᴱ(α) = (1/2π) ∫⁻ |H(1−α+iy)|² dy ∈ [0,∞]`, where `H` is built from `Γ(s+1)` and `1/L(1−2s, χ)`.
  It also defines the two-node log-convexity hypothesis `PickHypF χ` on `(3/4, 1)` and proves
  `GRH χ ↔ PickHypF χ ∧ FinAE χ` for primitive `χ ≠ 1`.
- `FinAEUncond.lean` (PR #84) proves `FinAE χ` unconditionally for `χ ≠ 1`. This gives
  `GRH χ ↔ PickHypF χ`.
- `CountertermPickZeroFree.lean` proves `counterterm_pick_psd_of_zeroFree`: the Pick form is PSD
  to the right of a zero-free abscissa.
- `TailExponent.lean` and `TowerConverse.lean` (Track 1) prove the optimal tail exponent of the
  tower and `grh_of_tailRate`.

### 2.2 Diagnosis
1. **`PickHypF` is a genuine reformulation of GRH.** Proving it on all of `(3/4,1)` is logically
   equivalent to GRH and exactly as hard.
2. **Missing ingredient.** We work with `1/L` and the *signed* measure `μ(n)χ(n)`.
   Log-convexity of `𝓒ᴱ` is free (Parseval plus Cauchy–Schwarz) only where `1/L` is holomorphic.
   A zero `ρ` with `Re ρ > 1/2` creates residues `1/L'(ρ)` with no sign. We have **no external
   source of arithmetic positivity**. In our setting, `PickHypF` is a symptom of zero-freeness,
   not a lever that forces it.
3. **How the published proof avoids this.** It drops `1/L` and signed measures:
   - it moves to a **nonnegative** prime measure, where a one-sided Landau bound is enough;
   - it gets the `x^(-1/2)` saving from an outside arithmetic-geometric construction (theta lifts,
     the product formula, Selmer control).
4. **Transfer.** The published proof does not translate directly into `PickHypF`. It builds no
   positive kernel for `𝓒ᴱ`, and `PickHypF` follows only after GRH. The *strategic* lessons do
   transfer:
   - (a) formalise the bridge "one-sided Landau → `ZeroFreeRe` → local Pick positivity / tail
     rate";
   - (b) stop looking for a purely analytic proof of `PickHypF` through finite truncations of
     `μχ`. These hit the fixed-cut-off barrier recorded in `transfer_assessment.md`.

---

## 3. Target (2) as formalised in this branch

Status: formalised in `box/step5-landau`, 0 `sorry`, in the modules
`lean/RiemannLab/LandauNonneg.lean`, `lean/RiemannLab/LandauZeroFree.lean` and
`lean/RiemannLab/LandauTail.lean`. Full Lean names carry the `RiemannLab.` prefix
(e.g. `RiemannLab.LSeries.abscissaOfAbsConv_le_of_real_ray`). All code is our own; the published
proof's `Lib/` and `New/` are not used.

### 3.1 Landau's theorem for nonnegative Dirichlet series — `[Lean]` (classical, newly formalised)
Label: **[Lean] classical theorem (Landau 1905), newly formalised in this repository.**
Nothing here is new mathematics. What is new is the formal proof on top of Mathlib's `LSeries`.

- **Taylor step** (`LSeries.summable_of_taylor_nonneg`). Assume:
  - `a ≥ 0`;
  - `c` lies right of the abscissa of absolute convergence;
  - `F` is holomorphic on a ball `B(c, r)` and agrees with `LSeries a` near `c`.

  Then `LSeries a` is summable at every real `y` with `c − r < y < c`.
  Idea: expand `F` in its Taylor series at `c`. The `n`-th derivative is `(−1)^n Σ a_k (log k)^n k^{−c}`,
  so every Taylor term at `y < c` is nonnegative. Swap the nonnegative double sum (Tonelli) and use
  `Σ_n ((c−y) log k)^n / n! = k^{c−y}`.
- **Strong form** (`LSeries.abscissaOfAbsConv_le_of_real_ray`). Assume:
  - `a ≥ 0` and the abscissa is finite;
  - `f` is holomorphic on an open set `U` that contains the real ray `(σ, ∞)`;
  - `f = LSeries a` on `U` right of the abscissa.

  Then **abscissa of absolute convergence ≤ σ**. Only real points matter: an open neighbourhood of
  the real ray is enough, not a whole half-plane.
  Idea: argue by contradiction at `t = abscissa > σ`. Since `t ∈ U` and `U` is open, pick `ε > 0`
  with `B(t, ε) ⊆ U`. Glue `LSeries a` with `f` near `c = t + ε/3`, apply the Taylor step on the
  ball `B(c, 2ε/3)` at `y = t − ε/6`, and obtain summability left of `t`. This is a contradiction.
- **Half-plane corollary** (`LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane`). If `f`
  is holomorphic on `{Re s > σ}` and equals `LSeries a` far to the right, then the abscissa is `≤ σ`.
  It also gives `f = LSeries a` on all of `{Re s > σ}` (identity theorem on a convex half-plane).

### 3.2 L-function corollary — conditional criterion (not a proof of GRH)
The corollary lives in `LandauZeroFree.lean`, which imports `CountertermPickZeroFree.lean`.
- `LFunction_zero_imp_of_nonneg_LSeries`. Assume:
  - `χ ≠ 1`;
  - `a ≥ 0` has a finite abscissa `≤ x₀`;
  - `G` is holomorphic on `{Re s > β}`;
  - `L(s,χ) · LSeries a s = G s` for `Re s > x₀`;
  - `L(x,χ) ≠ 0` for real `x ∈ (β, 1)`.

  Then the abscissa of `a` is `≤ β`, and every zero `w` of `L(·,χ)` with `Re w > β` is a zero
  of `G`.
  Idea: apply the strong form with `U = {Re s > β} ∩ {L ≠ 0}` and `f = G/L`. The real ray lies in
  `U` by the hypothesis on `(β,1)` and by non-vanishing on `Re s ≥ 1`.
- `zeroFreeRe_of_nonneg_LSeries`: if, in addition, `G` has no zeros on `{Re s > β}`, then
  `ZeroFreeRe χ β`.
- `counterterm_pick_psd_of_nonneg_LSeries`: for `β ∈ [1/2, 1)`, the Pick form of `counterterm` is
  PSD on nodes in `((1+β)/2, 1) ∩ (3/4, 1)`. This uses `counterterm_pick_psd_of_zeroFree`.
- `LandauTail.lean`: `Theta_le_of_zeroFreeRe` (a zero-free half-plane `Re w > β ≥ 1/2` gives
  `Θ_χ ≤ β`), `Theta_le_of_nonneg_LSeries`, and `tailRate_of_nonneg_LSeries` (every
  `e ∈ [0, 2α − 1 − β)` is a tail rate of the tower at `α ∈ (3/4, 1]`).

**Honesty labels.**
- **[Lean] conditional criterion.** This criterion is **trivially equivalent to `ZeroFreeRe χ β`**.
  Conversely, if `ZeroFreeRe χ β` holds, take `a = δ_1` (so `LSeries a ≡ 1`) and `G = L(·,χ)`.
  It therefore **does not prove `PickHypF` or GRH**. It only re-routes the problem to producing the
  data `(a, G)`.
- **What is still missing: an arithmetic input.** We need a construction of nonnegative
  coefficients `a` for which `L · LSeries a` extends holomorphically and zero-free to
  `Re s > β`, or an equivalent one-sided bound on a nonnegative prime sum. In the published proof
  this input is the one-sided prime-sum bound `primeError ≤ x^(β−1)`. That bound comes from the
  product formula (`HeightLe.nonneg`) balanced against the theta-lift chain. No such input exists
  in this repository.
- **Value of the formalisation.** It is the analytic "entry door" that the published proof also
  uses, stated in our own framework and tied directly to `ZeroFreeRe` and the Pick/counterterm
  machinery (Track 3) and the tower tail rate (Track 1).

### 3.3 Target (2'): partial-sum and one-sided forms — `[Lean]` (classical, newly formalised)
File `lean/RiemannLab/LandauPartialSum.lean` (imports `LandauZeroFree.lean`). Write
`A(n) = Σ_{1 ≤ k ≤ n} ‖a_k‖`; for `a ≥ 0` this is the plain partial sum `Σ_{k ≤ n} a_k`.
- `LSeries.sum_norm_le_of_LSeriesSummable` (Rankin bound): absolute convergence at real `σ ≥ 0`
  gives `A(n) ≤ n^σ · Σ_k ‖a_k‖ k^{-σ}` for every `n`.
- `LSeries.abscissaOfAbsConv_le_iff_sum_norm`: for `r ≥ 0`, `σ_a ≤ r ⇔ ∀ ε > 0, A(n) = O(n^{r+ε})`.
  The direction `⇐` is Mathlib's Abel-summation lemma `LSeriesSummable_of_sum_norm_bigO`.
- `LSeries.sum_norm_isBigO_of_real_ray` (Landau, partial-sum form): `a ≥ 0`, `A(n)` polynomially
  bounded, holomorphic continuation to an open set containing the real ray `(σ, ∞)`, `σ ≥ 0`
  ⇒ `A(n) = O(n^{σ+ε})` for every `ε > 0`.
- `LSeries.abscissaOfAbsConv_le_of_le_of_real_ray` (one-sided Landau): `b ≤ h` coefficientwise,
  `σ_a(h) ≤ σ`, `σ_a(b) < ∞`, continuation of `LSeries b` to an open set containing `(σ, ∞)`
  ⇒ `σ_a(b) ≤ σ`. Landau's theorem is the case `h = 0`. Python
  (`tests/test_step5_partialsum.py`) shows the one-sided hypothesis cannot be dropped:
  `b_n = (−1)^{n+1}` has `η` entire but `σ_a = 1`.
- `partialSums_isBigO_of_nonneg_LSeries`, `zeroFreeRe_of_nonneg_partialSums`: the criterion of
  §3.2 with "abscissa of `c` ≤ `x₀`" replaced by "`Σ_{k ≤ n} c_k = O(n^{x₀})`", and the conclusion
  `Σ_{k ≤ n} c_k = O(n^{β+ε})`.

**Honesty label.** Classical analysis (Landau 1905; Montgomery–Vaughan I, §1.2, Theorem 1.7). The
`L`-function statements remain conditional criteria equivalent to `ZeroFreeRe χ β`; no proof of
`PickHypF` or GRH. What the partial-sum form buys: the arithmetic input still missing is now
exactly a **counting bound** `Σ_{n ≤ x} c_n ≤ C x^{x₀}` on nonnegative coefficients (any
polynomial rate suffices, Landau upgrades it to `x^{β+ε}`), together with a zero-free holomorphic
`G = L · LSeries c` on `Re s > β`. Constructing such `(c, G)` arithmetically is the open problem.

### 3.4 Unconditional real-axis input for `χ₋₄` — `[Lean]` (classical, newly formalised)

File `lean/RiemannLab/Chi4RealPos.lean`.
- `LFunction_chi4_real_pos`, `LFunction_chi4_eq_pos_real`, `LFunction_chi4_real_ne_zero`: for every
  real `σ > 0`, `L(σ, χ₋₄)` is a positive real number. Route: `L(s, χ₋₄) = 4^{-s} Σ_k ((k+1/4)^{-s} −
  (k+3/4)^{-s})` on `Re s > 0` (`Chi4RealPos.LFunction_chi4_eq_four_cpow_mul`, locally uniform
  convergence plus the identity theorem), and every term is positive for real `s`.
- `LFunction_chi4_zero_imp_of_nonneg_LSeries`, `zeroFreeRe_chi4_of_nonneg_LSeries`,
  `counterterm_pick_psd_chi4_of_nonneg_LSeries`: the Landau criterion of §3.2 for `χ₋₄` with the
  real-axis hypothesis `hreal` **removed** (discharged unconditionally for every `β ≥ 0`).
- Python: `tests/test_chi4_real_pos.py` (mpmath, 25 checks: positivity and `1/2 < L < 1` on
  `(0, 3]`, monotonicity, Hurwitz cross-check, `L(0) = 1/2`, `L(1) = π/4`, `L(2) = G`).

**Honesty label.** Classical (alternating series). The remaining hypothesis of the criterion,
an arithmetic `(c, G)` with `G` zero-free on `Re s > β`, is untouched; this is **not** GRH for
`χ₋₄` and **not** `PickHypF`. In the published proof the twist input is a zero-density statement,
not real-zero positivity; see `docs/plans/step5-arith-input-candidates.md` for the map of their
one-sided criterion and the candidate inequalities (all open for every `β < 1`).

---

## 4. Remaining targets (1), (3), (4), (5) as concrete lemma targets

All targets follow the rule that each PR is one new, valid mathematical result checked in Lean
(0 `sorry`, no `admit`, no new `axiom`, no `native_decide`), with numerical checks in Python where
relevant.

**(1) Two-node vs multi-node Pick positivity, plus regularity** (high feasibility).
- Lemma target: for `χ ≠ 1`, `PickHypF χ` holds if and only if, for every finite family of nodes
  `a_j ∈ (3/4,1)` with finite `𝓒ᴱ`, `Σ_{j,k} ξ_j ξ_k 𝓒ᴱ((a_j+a_k)/2) ≥ 0`.
- Lemma target: `PickHypF χ` implies that `𝓒ᴱ` is continuous and log-convex on `(3/4,1)`. The
  route is Sierpiński/Ostrowski: a measurable midpoint-convex function is convex.
- Inputs: `FinAEUncond.lean`, `PickMeasure.lean` (`exists_pick_violation`),
  `CountertermMeasurable.lean`.

**(3) Effective Pick positivity on height-certified windows** (medium-high feasibility).
- Lemma target: take a certified zero-free box `{1/2 < Re s < 1, |Im s| ≤ T}` (for example
  `Cert/M41` for `χ₋₄`, `T = 153`). Split `𝓒ᴱ(α) = 𝓒_low(α;T) + 𝓒_tail(α;T)`. Then the Pick matrix
  of `𝓒_low(·;T)` is PSD, or PSD up to an explicit margin `O(e^{−πT/2})` from the decay of `Γ`,
  wherever `𝓒ᴱ(α) < ∞`.
- Inputs: the vertical-decay lemmas in `CountertermPickZeroFree.lean` (`H_line_mem_of_zeroFree`)
  and the Track 2 certificates. This would be a new unconditional quantitative result linking
  Track 2 and Track 3.

**(4) `FinAE` and `PickHypF` for the Riemann zeta function, `χ = 1`** (medium feasibility).
- Lemma target: define a regularised counterterm `𝓒ᴱ_ζ(α)` that handles the pole of `ζ` at `s = 1`
  with a factor `(s − 1)`.
- Lemma target: prove `FinAE_zeta` unconditionally by adapting `RiemannLab/FinAE/`. That proof
  uses polynomial growth, local Jensen/Borel–Carathéodory, `Γ` decay and Borel–Cantelli.
- Lemma target: prove `RiemannHypothesis ↔ ZetaPickHypF`.

**(5) Classical zero-free region → unconditional Pick positivity near `α = 1`** (medium-low feasibility).
- Lemma target: formalise `3 + 4cos θ + cos 2θ ≥ 0`, which gives the de la Vallée Poussin region
  `Re w > 1 − c / log(N(|t|+2))`.
- Lemma target: derive explicit convergence and log-convexity estimates for `𝓒ᴱ(α)` as `α → 1⁻`,
  unconditionally, through `CountertermPickZeroFree.lean`.

---

## 5. Size comparison and status

| Project | Lean LOC (approx.) | Status w.r.t. GRH |
|---|---:|---|
| Original announced archive (Nov 2026) | 17.4M | Reported to prove `RiemannHypothesis` and GRH |
| `grh-compact` rewrite (Nov 2026) | 113k | Same statements, structured rewrite |
| `riemann-test-py` | about 140k (about 45.5k non-`Cert/`, about 94.2k `Cert/`) | Reformulation `GRH ↔ PickHypF`, tower tail exponent, finite certificates; **no proof of GRH** |

Public verification pages report that the published proof checks in several independent kernels
using only the standard axioms. Its acceptance by the mathematical community is still under
discussion, mainly on human readability and traditional review.

**Bottom line.** Our formulation (`GRH ↔ PickHypF`) is compact, but its mathematical core is open.
To make our route shorter than the published one, we would need a **new arithmetic or spectral
positivity principle**. It would have to imply `PickHypF`, or a one-sided Landau bound on a
nonnegative prime sum, without the theta-lift and Selmer machinery. Target (2) above formalises
the analytic half of that bridge. The arithmetic half is the open problem.
