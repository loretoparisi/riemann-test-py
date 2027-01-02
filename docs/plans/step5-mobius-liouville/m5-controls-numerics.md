# Strand M5: control numerics for Möbius / Liouville summatory functions

Script: `m5_controls.py` (run `python m5_controls.py 1e7 1e6`, 36–128 s wall, peak RSS 726 MB).
Log: `/workspace/claude-loop/logs/mobliou-m5-run.log`. Tests: `tests/test_step5_mobius_liouville.py`
(16 passed in 1.41 s, log `/workspace/claude-loop/logs/mobliou-m5-pytest.log`).
All numbers are **uncertified floats** (numpy int64/float64 and flint midpoints); none is Arb-certified.

## 1. True object, X = 10^7

| quantity | value |
| --- | --- |
| M(X, χ₋₄) | 349; max\|M\| = 1326; max_{[10³,X]} \|M\|/√x = 0.6556; log–log slope of running max (10³..X) = 0.504 |
| L(X, χ₋₄) | 2694; max\|L\|/√x = 1.490; slope 0.508; **L(x, χ₋₄) > 0 for every 1 ≤ x ≤ 10⁷** |

The positivity of L(x, χ₋₄) is a √x-bias, not cancellation content: Σ λχ(n) n^{-s} = ζ(2s)(1−2^{-2s})/L(s,χ₋₄), whose pole at s = 1/2 gives the main term x^{1/2}/(2 L(1/2, χ₋₄)) = 0.749 √x [PROVED-here as a residue computation, with L(1/2, χ₋₄) = 0.66769 from flint]. Observed L(10⁷)/√10⁷ = 0.852. This is the closed one-sided Pólya/Landau family (type A/B/E); cite only.

## 2. O-FE control: G(s) = L(s, χ₋₄)(1 + 5^{0.8−s})(1 + 5^{0.2−s})

- 1/G = Σ μ_G(n) n^{-s}, μ_G = μχ₋₄ * h, h(5^k) = (−1)^k (A^{k+1} − B^{k+1})/(A − B), A = 5^{0.8}, B = 5^{0.2}.
  |h(5^k)|/5^{0.8k} → A/(A−B) = 1.6148 (k = 11): **coefficients of 1/G are unbounded**, ~ n^{0.8} on powers of 5. μ_G is multiplicative (tested), and Σ μ_G(n) n^{-3} = 1/G(3) to 10⁻⁶ (tested).
- M_G(x) = Σ_k h(5^k) M(x/5^k, χ₋₄) [PROVED-here, Dirichlet convolution]; checked equal to the cumulative sum of the directly convolved coefficients.
- Growth: slope of log max\|M_G\| vs log x over [10³, 10⁷] = **0.8154** (expected β₀ = 0.8); max\|M_G\|/x^{0.8} stays in [0.84, 1.78] for x ∈ {10⁴, 10⁵, 10⁶, 10⁷}; max\|M_G\|/√x = 223 at X (vs 0.66 for M).
- Vertical line of zeros at Re s = 0.8 with spacing 2π/log 5: median of M_G(5x)/M_G(x) over x ∈ [10⁴, X/5] = **−3.6237** vs −5^{0.8} = −3.6239.
- Classical bounds still hold for the control: max_{[X/10, X]} \|M_G\|/x = 0.0996, and [PROVED-here] from the convolution identity, any bound M(y, χ₋₄) = O(y exp(−c√log y)) gives M_G(x) = O(x exp(−c′√log x)) (split k ≤ log x/(2 log 5), where the exp factor is ≤ exp(−c√(log x/2)), and larger k, where the terms are ≤ x^{(1+β₀)/2+o(1)}). More generally M = O(x^θ) ⇒ M_G = O(x^{max(θ, β₀)+ε}).

## 3. Bounded local factor: G_a(s) = L(s, χ₋₄)(1 − a 5^{-s}), |a| ≤ 1

h(5^k) = a^k (bounded); the extra zeros sit on 5^s = a, i.e. Re s = log|a|/log 5 ≤ 0.

| a | Re(extra zeros) | max_{[10³,X]} \|M_a\|/√x | slope |
| --- | --- | --- | --- |
| 1 | 0 | 0.702 | 0.450 |
| −1 | 0 | 1.007 | 0.520 |
| 0.9 | −0.065 | 0.668 | 0.459 |
| i | 0 | 0.640 | 0.495 |
| 0.6 − 0.8i | 0 | 0.571 | 0.495 |
| 0.5 | −0.431 | 0.589 | 0.488 |

[PROVED-here] \|M_a(x)\| ≤ Σ_k \|M(x/5^k)\|, so every bound O(x^θ), θ > 0, transfers with the same θ. Conversely, a finite Euler-factor polynomial P(p^{-s}) with a zero on Re s = β₀ has a root u₀ with \|u₀\| = p^{-β₀}, so the coefficients of 1/P grow like p^{kβ₀}: **planting an off-line zero with finitely many local factors forces unbounded 1/L coefficients**, i.e. a violation of an (S5)-type local axiom, not of any global cancellation statement.

## 4. Davenport–Heilbronn f(s) = ½(1 − iκ)L(s, χ₅) + ½(1 + iκ)L(s, χ̄₅), χ₅(2) = i

- Convention checked against flint `dirichlet_char(5, 2)` (same as `step5-value-distribution/v6_check.py`): a(n) = 1, κ, −κ, −1, 0 for n ≡ 1, 2, 3, 4, 0 mod 5, κ = 0.284079.
- 1/f = Σ b(n) n^{-s} by Dirichlet inversion up to N = 10⁶ (0.7 s): a*b = δ to 8e−15 (n ≤ 2·10⁴); Σ b(n) n^{-2} = 0.9999316668 = 1/f(2).
- **Non-multiplicative**: b(6) = −1.1614 vs b(2)b(3) = −0.0807; 426 coprime defects among m, n < 60.
- **Unbounded**: max\|b(n)\| = 1421 (n = 825552); running-max slope of \|b\| ≈ 0.70 on [10³, 10⁶].
- B(x) = Σ_{n≤x} b(n): running-max slopes 0.612 (10²–10⁴), 0.689 (10³–10⁵), 0.776 (10⁴–10⁶), drifting up towards β₀ = 0.808517; env\|B\|/x^{β₀} = 0.0445, 0.0532, 0.0416 at 10⁴, 10⁵, 10⁶ (bounded).
- Explicit-formula projection: least-squares fit of B(x) x^{-β₀} ≈ 2 Re(c x^{iγ₀}) gives c_fit = 0.00186 − 0.00923i on [10⁵, 10⁶] (0.00192 − 0.00903i on [10⁴, 10⁵]) vs predicted c = 1/(ρ₀ f′(ρ₀)) = 0.00187 − 0.00910i (relative residual 0.67: other zeros, including the critical-line ones). **The off-line zero ρ₀ = 0.808517 + 85.699348i (|f(ρ₀)| = 6.5e−7) is detected only as the x^{ρ₀} term of B(x)**, i.e. through the explicit formula = a reformulation of zero location.
- Caveat (from memory): DH-type combinations have infinitely many zeros in Re s > 1 (Davenport–Heilbronn 1936; Saias–Weingartner 2009 for periodic Dirichlet series without Euler product), so asymptotically B(x) grows faster than x (fails o(x)). Not visible here: min \|f(σ + it)\| over t ∈ [0, 400] is 0.209, 0.245, 0.300 at σ = 1.02, 1.05, 1.10. The failure of o(x) for DH is then again a zero location (zeros with σ > 1).

## 5. Conclusion tested

Confirmed on all computed controls: the unconditional bounds M(x, χ) = o(x) and M(x, χ) = O(x exp(−c√log x)) **hold for O-FE** (proved transfer plus numerics: M_G ≍ x^{0.8}, which is o(x)), hold for all bounded-factor variants, and can fail for DH only through zeros with Re s ≥ 1. What separates O-FE from χ₋₄ is (i) the unbounded coefficients of 1/G, a local (S5)-type axiom, or (ii) the growth exponent of M_G, which is the zero location itself. Halász / Matomäki–Radziwiłł / Tao-type theorems assume |f| ≤ 1 and do not apply to μ_G; they apply to the bounded variants, which have no new zeros in Re s > 0; their conclusions (o(x), o(h) in short intervals) are at most (b)-strength and are satisfied by O-FE anyway.

## Verdict table

| candidate | class | controls that satisfy it | reason |
| --- | --- | --- | --- |
| M(x, χ) = o(x) | N, (b) | O-FE (proved transfer; numerically max\|M_G\|/x = 0.10 on [10⁶, 10⁷]), bounded variants, Beurling DMV (cited in brief); DH fails only via σ > 1 zeros (from memory) | PNT-strength, near Re s = 1 only |
| M(x, χ) = O(x exp(−c√log x)) | N, (a) | O-FE (proved transfer), bounded variants | classical region |
| M(x, χ) = O(x^θ), θ < 1 | REFORMULATION (zero-free Re s > θ); θ = 1/2+ε ≡ GRH | O-FE iff θ ≥ 0.8 (slope 0.8154) | Landau / Mellin–Perron |
| growth exponent / x^{ρ} term of Σ b(n) for 1/DH | REFORMULATION (explicit formula) | — | c_fit matches 1/(ρ₀ f′(ρ₀)) to ~1.5% |
| boundedness \|coeff of 1/L\| ≤ 1 (multiplicative, finitely many local factors) | N w.r.t. zeros in (1/2, 1); local (S5)-type axiom | bounded variants (\|M_a\|/√x ≤ 1.01); O-FE fails (\|h(5^k)\| ~ 1.61·5^{0.8k}) | planting via a local factor forces p^{kβ₀} growth |
| Halász / MR / Tao cancellation for bounded multiplicative f | N, (b) or weaker | bounded variants; not applicable to O-FE (unbounded), whose M_G is o(x) anyway | uses only multiplicativity + bounded values |
| L(x, χ₋₄) > 0 (observed for all x ≤ 10⁷) | N, closed Pólya/Landau family | — | √x main term x^{1/2}/(2L(1/2, χ₋₄)) = 0.749√x from the pole of ζ(2s) |
