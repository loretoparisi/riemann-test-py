# Round 2: can one Z[i] congruence construction replace the level prime and the Selmer control? (2027-01-01)

**Honesty label.** This is read-only research evidence with a NEGATIVE verdict. It is not a proof and it is not progress on `ZeroFreeRe`/GRH.
- Source (ideas only, nothing copied): `grh-compact/src/New`.
- Script: `round2/scripts/hurwitz_valuations.py`. It is exact rational arithmetic and runs in a few seconds.

## 1. What each ingredient contributes, with its m- and x-dependence

Notation as in `balance.md`:
- `budget = f a log³b`, `L = log b·budget`, `a ≈ x b`;
- `B₀ = budget/(m k)`, `k ≈ r ≈ x⁵`, `k ≥ 100 m`.

### 1a. Level prime N: an (UP)/E₁ term only

- **Role.** `heightPerRow` (Columns/SizeEstimates.lean:20) subtracts `#tops·a·log N`.
  - This is an archimedean gain. `restrictToY` multiplies by `∏_τ Φ_τ(π̄)^{−branchExp τ}` (ColumnDefs.lean:93, LiftCharacters.lean:42), where `N = π π̄` is split.
  - So the gain comes from dividing by one prime above a split N. The forms are π̄-divisible but do not need to be π-divisible.
  - It cancels the per-top Stirling excess `m·#tops·(jetSize a − mainAsk) ≤ m·#tops·(a(w̄+G) + O(log a))` (`heightPerRow_le`, ShortAndEnough.lean:48-70).
  - Here `G = log(g·rd_E/2π)`, so the level target is `log N ≈ λ = m(w̄+G) − G − 7.5 log b`. It grows linearly in m.
- **Costs inside E₁:**
  - (i) **Window residual** `#tops·(m(1 + ½log a) + a(G + 7.5 log b + √log b))`. This is `≤ f a log b` and fits in the budget.
  - (ii) **N-adic loss** `allowedLoss(N) = 4 m f b`, from the Fourier power `F^{ϱ+1}` (ϱ+1 = m/2) with entries `≤ N^{2fb}` per step (TwistedHeckeType.lean:32, 113; `exists_indexDvd_fourierOp_pow`). Weighted by `log N ≤ 30 m log b`, it costs `≈ 120 m² f b log b`.
- **Resulting bound.** Requiring the loss to fit the budget gives `120 m² f b log b ≤ f x b log³b`, that is `m ≲ √x·log b`. The b cancels, so this is structural: (#Fourier steps ∝ m) × (log N ∝ m).
- **Lower side.** N also appears on the lower side, but only as bookkeeping: the filling index `(N^k−1)^f` and the `logLevelTarget` comparisons `≤ f k log b/4` (FillingAdmissible.lean:17-63). N must sit in a window from both sides, so "overshooting N" is not free.
- **Deep inputs.** None. The existence of N is data (`exists_prime_window`, AdmissibleData.lean:44): a prime `≡ 1 mod Mω²` with `log p ∈ [U, U+√log b]`. That is Dirichlet/PNT-in-AP input in the Siegel–Walfisz range (`log Mω² ≍ log x ≪ log N`). It is not GRH-strength.
- **Verdict on the level prime.** It only caps θ at 1/2 (β ≥ 1/2). It is **irrelevant for "some fixed β < 1"**: any θ > 6ε works with room to spare.

### 1b. Selmer control: a (LOW)/E₂ term only

- **The condition.** `IsFitFamily.denominator_le` (Selmer/FitTwists.lean:256): for each lift j ≤ m and **every** ℓ (every ι : ℂ ≅ ℂ_ℓ), the ℓ-adic denominators of the lift image `𝒵_j` and of the rank-one L-lines satisfy `∑_ℓ γ_ℓ ≤ B₀`.
- **How it is consumed.**
  - `heightLe_inv_ratio` (Rows/HeckeValueHeight.lean:154): `ht(1/ρ) ≤ 6B₀ − 𝖴`. In local terms, `v_ℓ(ρ)·log ℓ ≤ forcedPart_ℓ·log ℓ + γ_ℓ`.
  - So an L-value ratio may be ℓ-divisible only by the forced inert part plus a tiny `γ`.
  - `heightLe_liftVolume_ratio` (Rows/LiftVolumeHeight.lean:103) gives each lift `D·k·(B₀ log b − 𝖴)`.
  - Summed over m lifts this is `D·m·k·B₀·log b = D·L`.
- **m-dependence.** E₂ ⊇ L is **m-independent in total**. The allowance per lift is `∝ 1/m`, and relative to the per-lift signal `k𝖴` it is `B₀/𝖴 ≈ x^{−4}/m·log³b`.
  - At m = 1 the requirement is still "ℓ-adic valuation of L-values = forced part + O(x^{−4}) of the jet size, for all ℓ".
  - Bloch–Kato/`SelmerLengthLe` (AptTupleDefs.lean:34) plus the anticyclotomic twist supply exactly this. It is an **upper** bound on the ℓ-divisibility of L-value numerators, i.e. on Selmer lengths / congruence modules.

## 2. Candidate simplifications

| # | candidate | what it would replace | cost in the balance | verdict |
|---|---|---|---|---|
| A | fixed level 4: divide by `(1+i)^e` | N | `(1+i)` is ramified and self-conjugate: `(1+i)^{2e} = unit·2^e` is rational up to a unit, so the π/π̄ asymmetry is lost; the 2-adic gain beyond Legendre's `v₂(a!)` is already the `ν = 2^e` term of `primeSum` | **O2**: dividing by a global scalar is a product-formula identity |
| B | fixed split prime power `N = 5^e`, e ∝ m | prime window | (a) 5 cannot split completely in E (f ~ m²² → ∞), but `IsSplitLevel` needs that; (b) even ignoring (a), the loss per Fourier step scales with the depth e, so the cost is `m f b·e log 5 = m f b log N`, the same m² | **O1** (the losses add) + incompatible with the tower |
| C | Chebotarev-free N: squarefree `N = ∏ p_i` or `p₀^e` with `p_i ≡ 1 mod Mω²` | PNT-in-window | loss `4 m f b ∑ log p_i`, unchanged; hitting the window needs a prime `≡ 1 mod q` with `log p ≤ √log b`; the elementary Φ_q(n) argument gives only `log p ≲ φ(q)·log 2 ≍ x^{C} ≫ √log b`, so Linnik/Siegel–Walfisz is needed anyway | feasible with Linnik, but it removes **no deep input** and saves nothing |
| D | von Staudt–Hurwitz / Kummer congruences for Hurwitz numbers (Z[i] Bernoulli analogue) | Selmer control | controls **denominators** elementarily (§3: exact up to log 2); but the balance needs an **upper** bound on numerator ℓ-valuations beyond the forced inert part, and Kummer congruences propagate divisibility (ℓ ∣ H_n ⇒ ℓ ∣ H_{n'} for n' ≡ n mod ℓ−1) | **new obstruction O3** (direction mismatch) |
| E | Eisenstein ↔ theta congruences over Z[i] (Ribet style) | congruence module of `𝒵_j` | a congruence between a theta series and an Eisenstein series *creates* a denominator of the projector (that is what `RibetElement.lean` exploits to build Selmer classes); it gives lower bounds on Selmer, never upper bounds | **O3** |
| F | Hasse invariant / Katz supersingular divisibility at inert p | forced part of (LOW) | already the mechanism for `forcedPart` (Curve/KatzDivisibility); §3 confirms the inert primes carry most of the numerator; it gives ≥, not ≤, so it cannot bound the free part | the match already exists, and it does not replace Selmer |

**O3 (new, direction mismatch).** Elementary congruences (Kummer, von Staudt, Eisenstein/theta, Hasse) give **lower** bounds on ℓ-adic valuations and Selmer lengths, and **upper** bounds on denominators. (LOW) needs an **upper** bound on numerator valuations for every ℓ (Bloch–Kato finiteness/shortness). No congruence construction can supply it, because the free numerator primes are "irregular-type" primes that are not predicted by any congruence (§3).

**Conclusion of §2.**
- The level prime can be re-engineered (candidate C), but it is neither a deep input nor the bottleneck for a fixed β < 1.
- The Selmer control cannot be replaced by congruences. A single p-adic/congruence construction over Z[i] therefore fails on the Selmer half, whatever is done with N.

## 3. Numerics: Hurwitz numbers H_{4k}, k = m = 1..16 (the analogue of one CM L-value per lift)

Setup:
- Normalisation: `℘'' = 6℘² − 2` (g₂ = 4). Sanity check: H₄ = 1/10, H₈ = 3/10, H₁₂ = 567/130.
- Definitions:
  - `DEN = log den`;
  - `vS = ∑_{p≡1(4), (p−1)|n} log p`;
  - `INERT = ∑_{p≡3(4)} v_p(num)·log p`;
  - `Leg3` = inert part of `log n!`;
  - `FREE = log num − INERT − (2, 5-parts)`.

```
  k   n   SIZE   DEN  vS-pred  INERT   Leg3    FREE  FREE/SIZE  largest p|free
  1   4  -2.30  2.30   1.61    0.00    1.10    0.00   0.000          1
  4  16   5.55  5.14   4.44   10.68   12.88    0.00   0.000          1
  7  28  22.88  5.67   4.98   28.55   32.94    0.00   0.000          1
  8  32  29.92  5.14   4.44   29.65   37.47    5.41   0.181        223
 10  40  45.42  6.02   5.32   43.66   49.16    7.78   0.171       2.38e3
 12  48  62.52  7.70   7.01   56.25   68.64   13.97   0.223       1.16e6
 15  60  90.59  8.98   8.29   77.88   90.49   21.69   0.239       2.63e9
 16  64 100.50  5.14   4.44   87.33   98.07   18.30   0.182       8.15e5
fit FREE(n) ≈ 0.059·n log n (n = 20..64);  max |DEN − vS| = log 2 exactly
```

Findings:
1. **Denominators** (the elementary side, candidate D) cost exactly `vS + log 2 ≤ 9` per value for n ≤ 64. That is `O(τ(n) log n)` per lift, negligible. This part of the claimed per-lift cost holds.
2. **Inert divisibility** (Katz/Hasse) explains the numerator completely for n ≤ 28. It reaches `INERT/Leg3 ≈ 0.86–0.93`, the analogue of `forcedPart`, consistent with (LOW)'s forced term.
3. **The free numerator part** is exactly what the Selmer control must bound by `B₀ ≈ x^{−4}·𝖴/m`.
   - It switches on at n = 32 and grows like `≈ 0.06 n log n`, about 18–24% of `log|H_n|`.
   - Its prime factors are large and unpredictable (up to 2.6·10⁹ at n = 60).
   - So the per-lift cost of "congruences instead of Selmer" is `≍ n log n`, a constant fraction of the jet size, not `O(B₀)`.
   - The published proof avoids this only by choosing an anticyclotomic twist that makes these ℓ disappear (Selmer/TwistTheorem), which is the deep input.

## 4. Verdict

- **Level prime.**
  - Its exact role is an archimedean normalisation by a split prime, `#tops·a·log N ≈ m·#tops·a(w̄+G)`, in (UP).
  - Its cost is `4mfb·log N ≈ 120 m² f b log b` in E₁, which gives only the ceiling m ≲ √x.
  - Fixed level 4 fails (O2). A fixed split prime power fails (O1, and 5 cannot split completely in E). A Chebotarev-free squarefree level is feasible with Linnik but buys nothing.
  - The level prime is not an obstacle to a fixed β < 1.
- **Selmer control.**
  - It enters (LOW)/E₂ as ℓ-adic upper bounds on L-value numerators, `∑_ℓ γ_ℓ ≤ B₀` per lift (m-independent in total), and it is needed at m = 1.
  - Congruence constructions over Z[i] control only denominators and lower bounds (new obstruction O3).
  - Numerically, the uncontrolled numerator part of H_{4k} is ≈ 20% of the value's size for k ≥ 8, against a required share of ≈ x^{−4}.
- **Overall.** The candidate fails. No change to README's conclusion: hold under rule 5.
