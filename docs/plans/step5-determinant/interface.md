# Step 5 (det): the Lean interface for an arithmetic input, chi_-4

Date: 2027-01-01 (Europe/Rome). Read-only study of `/workspace/riemann-test-py-main/lean/RiemannLab`
(HEAD 45ec561) and of the published `grh-compact/src/New/Endgame/{OneSidedCriterion,PrimeError}.lean`.
Nothing was built. Nothing was copied.

Labels: **[LEAN]** = proved in our repo (0 sorry, per the file headers); **[NEW]** = a lemma we
still need, classical; **[OPEN]** = GRH strength.

Honesty up front: every statement below is a *conditional bridge*. For chi_-4 the input H(beta) below,
for all beta > 1/2, is **equivalent** to RH for zeta_{Q(i)} = zeta * L(., chi_-4), up to epsilon in the
exponent. It is open for every beta < 1. No known unconditional bound with beta < 1 exists.

Note: the 2026-12-31 candidate note lists gap G1 (no Mellin Landau lemma for summatory functions).
**That gap is now closed in the repo**: the discrete Abel-summation Landau files below exist.

## 1. Inventory: one-sided Landau statements we already prove [LEAN]

Notation: `S a n = sum_{k in Icc 1 n} a k`. Every bound below is assumed **for all n >= 1**, with a
free constant `C >= 0`, and with `0 < beta < 1`.

| Theorem (file) | Hypotheses | Conclusion |
|---|---|---|
| `ne_zero_of_partialSum_le` (`LandauMellin.lean`) | `a >= 0`; `S(n) <= n + C n^beta`; `E` holomorphic on Re > beta; `E x != 0` for real x > beta; `E * LSeries a = E/(s-1) - E'` on Re > 1 | `E s != 0` on Re s > beta |
| `ne_zero_of_partialSum_ge` (`LandauMellinLower.lean`) | the same, but with `S(n) >= n - C n^beta` and `S(n) <= K n` | the same |
| `analyticOrderAt_eq_of_partialSum_le` (`LandauMellinPoles.lean`) | `S(n) <= n + C n^beta`; `LSeries a = 1/(s-1) - E1'/E1 + E2'/E2`; `E1` has no real zero > beta; `E2 2 != 0` | `ord_s E1 = ord_s E2` on Re > beta (and so `E2` has no real zero > beta) |
| `inv_norm_le_of_partialSum_defect` (`LandauMellinLimit.lean`) | either sign, plus a constant `K`; `E` entire, no real zero in [beta, inf) | a zero on Re = beta forces `1/abs(rho) <= C` |
| `zeroFreeRe_of_nonneg_LSeries`, `LFunction_zero_imp_of_nonneg_LSeries` (`LandauZeroFree.lean`) | `L * LSeries c = G` with `c >= 0`; `L(x) != 0` on (beta, 1) | zeros of L are zeros of G; `ZeroFreeRe` if G is zero-free. Trivially equivalent to ZeroFreeRe |
| `riemannZeta_ne_zero_of_psi_le` / `_ge` (`LandauMellinPrimes`, `OmegaPsiLower`) | `psi(n) <= n + C n^beta` (or `>=`) | zeta != 0 on Re > beta |
| `zeroFree_of_psi_twist_le` (`LandauMellinPrimes`) | real `chi != 1` (`0 <= 1 + chi n`); `L(x, chi) != 0` on (beta, 1); `sum Lambda(k)(1 + chi k) <= n + C n^beta` | `ZeroFreeRe chi beta` and zeta != 0 on Re > beta |
| **`zeroFree_chi4_of_psi_le`** (candidate A) | only `sum_{k<=n} Lambda(k)(1 + chi4 k) <= n + C n^beta` for all n >= 1 | `ZeroFreeRe chi4 beta` and zeta != 0 on Re > beta. Real-zero hypotheses are discharged by `LFunction_chi4_real_ne_zero` and `riemannZeta_real_ne_zero` |
| `counterterm_pick_psd_chi4_of_psi_le` | the same, with beta in [1/2, 1) | Pick form PSD on nodes in ((1+beta)/2, 1) intersected with (3/4, 1) |
| `analyticOrderAt_zeta_eq_LFunction_of_psi_nonsplit_le`, `riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le`, `LFunction_real_ne_zero_of_psi_nonsplit_le` (candidate B, `LandauMellinNonsplit`) | `sum Lambda(k)(1 - chi k) <= n + C n^beta` (upper bound on non-split primes) | `ord((s-1)zeta) = ord L(chi)` on Re > beta; no Siegel zero. **Not** zero-freeness |
| `frequently_psi_lt` (`OmegaPsiLower`), `OmegaPsiHalf` | unconditional | Schmidt-type Omega results |

Downstream consumers:
- `counterterm_pick_psd_of_zeroFree` (`CountertermPickZeroFree.lean`) needs beta in [1/2, 1) and
  `ZeroFreeRe chi beta`.
- `zeroFreeRe_half_iff` (`ConverseTheta.lean`): for primitive chi != 1, `ZeroFreeRe chi (1/2) <-> GRH chi`.
- `grh_iff_pickHypF` (`FinAEUncond.lean`): `GRH chi <-> PickHypF chi`.
- `chi4_isPrimitive` and `chi4_ne_one` are in `EM/Chi4.lean`.

**Weakest H(beta) for chi_-4 that current Lean turns into `ZeroFreeRe chi4 beta`:**

    exists C >= 0, forall n >= 1,  psi_{Q(i)}(n) := sum_{k<=n} Lambda(k)(1 + chi_-4(k)) <= n + C n^beta

- This is a one-sided (upper) Chebyshev bound for Gaussian prime ideals. `Lambda(1 + chi_-4)` is
  exactly the von Mangoldt function of Q(i) pushed to norms.
- Nothing else is assumed. The bound then gives Pick positivity on ((1+beta)/2, 1) ∩ (3/4, 1).
- To reach PickHypF / GRH you need the bound **for every beta > 1/2**. The bound at beta = 1/2 itself
  is expected to be false, by Littlewood-type Omega_+ results.
- Numerics (Python, n <= 10^7): max (psi_K(n) - n)/n^beta is 1.73 at beta = 0.5 (reached at
  n = 617537), 0.91 at beta = 0.55 and 0.67 at beta = 0.6. So the input is numerically plausible,
  but this is evidence, not proof.

## 2. Comparison with the published criterion (`entireL_ne_zero_of_primeError_le`)

| Feature | Theirs | Ours | Gap |
|---|---|---|---|
| Weight | `1_{nu≡1 (M)} Lambda(nu)(1 - (nu/d))`: non-split primes of Q(sqrt(-d)), in the class 1 mod M | split (A) or non-split (B), M = 1, a single fixed chi | the family / modulus-M version is not instantiated |
| Normalisation | R(x) = -∫_x^∞ (S(t) - t/phi(M)) t^-2 dt, a smoothed **tail**, with the exact constant 1 and `x^{beta-1}` | pointwise partial sums S(n) with a free constant C | a pointwise lower bound `S >= n - Cn^beta` implies their bound (with constant C/(1-beta), absorbed by beta' > beta). The converse needs Tauberian input: an upper bound on R alone does not give a pointwise bound. **Theirs is weaker, so ours needs a stronger input** |
| Quantifier | `∀ᶠ x in atTop` | for all n >= 1 | trivial to bridge by enlarging C [NEW, about 30 lines] |
| Sign | an upper bound on R, i.e. a **lower** bound on the smoothed non-split count | B uses an **upper** bound on non-split primes | we lack the lower-bound *pole* variant (mirror of `LandauMellinPoles` with `LandauMellinLower`'s defect) [NEW, about 300 lines]. With their sign the twist's real zeros must be assumed; for chi_-4 that is `L(sigma, chi_-4) > 0`, which we have [LEAN] |
| Breaking cancellation | for each rho they pick d ≡ a with all twists zero-free on the box Re >= beta, abs(Im) <= abs(Im rho) (Jutila zero density); the hypothesis is for **all** d ≡ a | none: B only gives `ord zeta = ord L` | this is the essential extra. 2000+ lines (Jutila, Pólya–Vinogradov, Jacobi sums). It targets all chi mod M at once, with chi_-4 induced into M; it cannot isolate chi_-4 |
| Analytic engine | Laplace `IsPolar.landau` on E(v) = R(e^v), meromorphic with residues `sum_xi (ord L(xi) - ord L(xi chi_d))/(phi(M) s(1-s))` | discrete Abel summation on `sum T(n) n^{-1-s}` | needed only if the input arrives in the smoothed form: `IsPolar.landau` is 300–500 lines and polarity of R is 400–700 lines [NEW] |
| Window lemma (`exists_window_sub_mul_le`) | turns a **two-scale** remainder `R(x) - R(x1) + c R_1(x1)` into single-scale control | none | needed only if the arithmetic argument bounds a difference at two scales (as their (⋆) does). 250–400 lines [NEW] |

Bottom line.
- For chi_-4 on its own, candidate A is the only route that current Lean turns into zero-freeness.
  It handles zeta * L(chi_-4) and needs no twist and no Jutila.
- The published route needs the whole family mod M and a non-split bound for infinitely many d.
- Any B-type (non-split) input for a *single* chi gives only coincidence of zeros. It is never
  enough for ZeroFreeRe without an independent input about zeta, or without a zero-free twist at rho.

## 3. Interface hypothesis and missing lemmas

```lean
open ArithmeticFunction RiemannLab.EM in
/-- Split-prime (candidate A) arithmetic input for chi_-4 at exponent beta: for every beta' > beta,
an eventual one-sided Chebyshev bound for Q(i). Either sign is allowed (`up`). -/
def ArithInput (β : ℝ) (up : Bool := true) : Prop :=
  ∀ β' : ℝ, β < β' → ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    let ψK := (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re
    if up then ψK ≤ n + C * (n : ℝ) ^ β' else (n : ℝ) - C * (n : ℝ) ^ β' ≤ ψK

theorem zeroFreeRe_chi4_of_arithInput {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {up : Bool}
    (h : ArithInput β up) : ZeroFreeRe chi4 β ∧ ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0
theorem grh_chi4_of_arithInput (h : ArithInput (1/2) true) : GRH chi4 ∧ PickHypF chi4
  -- via zeroFreeRe_half_iff chi4 chi4_isPrimitive chi4_ne_one, then grh_iff_pickHypF
theorem counterterm_pick_psd_chi4_of_arithInput -- via counterterm_pick_psd_of_zeroFree
```

Notes on the interface.
- The `∀ β' > β` with eventual and any-C form is the loosest shape that still feeds our bridges.
  It absorbs log losses (`n^β log^k n ≤ C_ε n^{β+ε}`) and finitely many exceptions.
- With β = 1/2 it is exactly what an "x^{1/2+ε}" arithmetic argument would deliver.

Missing lemmas (all [NEW], classical, 0-sorry feasible):

| # | Lemma | Size |
|---|---|---|
| L1 | `zeroFreeRe_of_forall_gt : (∀ β' > β, ZeroFreeRe χ β') → ZeroFreeRe χ β` | about 10 lines |
| L2 | eventual to for all n ≥ 1: enlarge C by `max_{n<N0} S(n)`, using n^β ≥ 1 | 30–40 lines |
| L3 | lower-sign chi_-4 instance via `ne_zero_of_partialSum_ge`, with K = 2(log 4 + 4) from Chebyshev | about 50 lines |
| L4 | assembly of `zeroFreeRe_chi4_of_arithInput`, GRH/PickHypF and Pick corollaries (L1–L3, `zeroFree_chi4_of_psi_le`, `zeroFreeRe_half_iff`, `grh_iff_pickHypF`) | 40–60 lines |
| L5 (optional) | real-x form (`Nat.floor`) | about 20 lines |

Total for the chi_-4 interface: **about 150–200 lines, one file**, importing `LandauMellinPrimes`,
`LandauMellinLower`, `ConverseTheta`, `FinAEUncond`.

Only if the arithmetic input arrives in the published shape:
- lower-bound pole Landau: about 300 lines;
- modulus-M family: orthogonality and a product of L over xi mod M, about 300 lines;
- smoothed/Laplace `IsPolar` engine and polarity of R: 700–1200 lines;
- window lemma: 250–400 lines;
- Jutila twist selection: 2000+ lines.

The chi_-4 candidate-A interface avoids all of these.
