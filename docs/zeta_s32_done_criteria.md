# Step 3 S3.2: numerics for the ζ parity results (done criteria)

## The question

Step 2 and Step 3 S3.1 proved for every χ ≠ 1 the α = 1 endpoint, Parseval in Majorana's tower, the classical
zero-free region and the exp(−c′√log x) decay. S3.2 proves the same statements for ζ, with

    M_ζ(x) = Σ_n μ(n)/n · (e^{−x/n²} − 1) = Σ_n μ(n)/n · e^{−x/n²}        (Lean `Mzeta`; Σ μ(n)/n = 0),
    H_ζ(s) = Γ(s)/ζ(1 − 2s) = −2Γ(s + 1)/Z₁(1 − 2s),    Z₁(w) = (w − 1)ζ(w)  (Mathlib's `riemannZeta₁`).

For ζ there is no e^{−x} counterterm: f_ζ = M_ζ. H_ζ is analytic at s = 0 with H_ζ(0) = −2. The Lean results are:

1. **Endpoint (unconditional).** |1/Z₁(w)| ≤ C(|Im w| + 2)^K on 1 ≤ Re w ≤ 3 (`invZeta₁LineBound`); H_ζ is holomorphic and
   O((1 + Im²s)⁻¹) on −1/2 ≤ Re s ≤ 0 (`differentiableOn_Hzeta_endpoint`, `norm_Hzeta_le_endpoint`); M_ζ is the inverse
   Mellin transform of H_ζ on Re s = 0 (`Mzeta_eq_mellinInv_zero`); and
   ∫₀^∞ |M_ζ|² x⁻¹ dx = 𝓒_ζ(1) = (1/2π)∫|H_ζ(iy)|² dy (`integrableOn_Mzeta_endpoint`, `normMzeta_eq_countertermZeta_one`).
2. **Tower.** With c_m^ζ(α) the coefficients of M_ζ in Majorana's level basis of D⁺_α: for 0 < α < 1 the partial
   sums Σ_{m<n}|c_m^ζ(α)|² are bounded iff ∫₀^∞|M_ζ|²x^{1−2α} < ∞, and tend to ∞ otherwise
   (`towerZeta_bounded_iff_normFiniteZeta`, `towerZeta_tendsto_atTop_of_not_normFiniteZeta`); RH ⇔ bounded for every
   α ∈ (3/4, 1) (`riemannHypothesis_iff_towerZeta_bounded`); Parseval at α = 1: Σ_m|c_m^ζ(1)|² = 𝓒_ζ(1)
   (`towerZeta_hasSum_countertermZeta_one`), unconditionally.
3. **Zero-free region.** Zeros with |Im ρ| ≥ 1/2 satisfy Re ρ ≤ 1 − c/log(|Im ρ| + 3) for some 0 < c ≤ 1/8
   (`exists_zeroFree_riemannZeta`); ζ(w) ≠ 0 and |1/ζ(w)| ≤ C log(|Im w| + 3) on |Im w| ≥ 1,
   1 − c/log(|Im w| + 3) ≤ Re w ≤ 3 (`zeroFreeRegion_zeta`).
4. **Decay.** |H_ζ(s)| ≤ K e^{−|Im s|} on the thin region 0 ≤ Re s ≤ min(σ₀, c₁/log(|Im s| + 3)) (`exists_Hzeta_bound_zfr`);
   |M_ζ(x)| ≤ C exp(−c′√log x) for x ≥ 2 (`norm_Mzeta_le_zfr`); for α < 1,
   ∫₀^X|M_ζ|²x^{1−2α} ≤ C(1 + X^{2−2α}exp(−c′√log X)) (`truncNormSqZeta_le_zfr`). The constants in items 3 and 4 are existential;
   items 5 and 6 give explicit ones for the region, H_ζ and the pointwise decay.
5. **Effective region.** With explicit inputs Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + 1 on (1, 3] (`vonMangoldt_sum_le_explicit`),
   |ζ(s)| ≤ 11(|Im s| + 3) on 1/4 ≤ Re s ≤ 4, |Im s| ≥ 1/4 (`norm_riemannZeta_strip_le_explicit`), Landau's lemma with
   constant 48 (`landau_logDeriv_48`) and ζ₁(w) ≠ 0 on Re w ≥ 9/10, |Im w| ≤ 1/2 (`riemannZeta₁_ne_zero_low`): zeros with
   |Im ρ| ≥ 1/2 satisfy Re ρ ≤ 1 − c/log(|Im ρ| + 3) with c = `cZetaZFR` = 5·10⁻⁵ (`riemannZeta_zeroFree_explicit`);
   ζ(w) ≠ 0 and |1/ζ(w)| ≤ C log(|Im w| + 3) with C = `CZetaInv` = exp(1700/c) = exp(3.4·10⁷) on |Im w| ≥ 1,
   1 − (c/4)/log(|Im w| + 3) ≤ Re w ≤ 3 (`norm_inv_riemannZeta_le_explicit`); ζ(w) ≠ 0 on Re w ≥ 9/10, |Im w| ≤ 1/2,
   w ≠ 1 (`riemannZeta_ne_zero_low_explicit`).
6. **Effective decay.** With explicit inputs |Γ(z)| ≤ 100(1 + |Im z|)²e^{−π|Im z|/2} on −1/4 ≤ Re z ≤ 7/4, |z| ≥ 1/4
   (`norm_Gamma_upper_strip_explicit`), |ζ₁(w)| ≥ 1/10 on 9/10 ≤ Re w ≤ 3, |Im w| ≤ 1 (`norm_riemannZeta₁_ge_box`)
   and the bound on 1/ζ of item 5: H_ζ is holomorphic with |H_ζ(s)| ≤ K_H e^{−|Im s|} on
   0 ≤ Re s ≤ (c/16)/log(|Im s| + 3), K_H = `KHzeta` = exp(2000/c) ≈ 10^(1.7·10⁷) (`Hzeta_bound_explicit`), and |M_ζ(x)| ≤ C_M exp(−c_M√log x)
   for x ≥ 2, C_M = `CMzeta` = 100·K_H, c_M = `cMzeta` = c/100 = 5·10⁻⁷ (`norm_Mzeta_le_explicit`).
   Also proved, not used here: Re ζ₁′/ζ₁(σ) ≥ −2/3 on [1, 3] (`logDeriv_riemannZeta₁_ge_explicit`) and ζ(w) ≠ 0 on
   |Im w| ≤ 1, Re w ≥ 1 − c/2, w ≠ 1 (`riemannZeta_ne_zero_strip_explicit`).

The numerics test these statements. They are numerical evidence, not proof. Items that use the zero expansion use the
zeros of ζ below height 80, which are on the line by computation, so they test the identities, not RH.

## Predictions

1. **A1, 1/Z₁ on the strip.** Z₁(1) = 1 and Z₁(w) ≈ (w − 1)ζ(w) grows like |t| away from w = 1, so |1/Z₁| should be
   largest at w = 1 and decay like log|t|/|t| on Re w = 1 (classical 1/ζ(1 + it) = O(log t)). The Lean polynomial
   bound then holds with C = 1, K = 0 on the scanned range. A vectorised Z₁ (Euler–Maclaurin for ζ, the Stieltjes
   series Z₁(w) = 1 + Σ(−1)^kγ_k(w − 1)^{k+1}/k! for |w − 1| < 1/4) must match mpmath.
2. **A2, endpoint.** 𝓒_ζ(1) is a smooth absolutely convergent integral: |H_ζ(iy)|² is regular at 0 (value 4) and decays
   like e^{−π|y|}. Gauss–Legendre with the vectorised H and tanh-sinh with mp.zeta must agree. The inverse Mellin
   integral on Re s = 0 must reproduce M_ζ(x), and so must the Lean form Σμ(n)/n(e^{−x/n²} − 1). The x side
   ∫₀^∞|M_ζ|²dx/x, computed (A) from the power series plus the closed zero tail and (B) from the Möbius sum plus the
   tail, must equal 𝓒_ζ(1). M_ζ(x) = −x/ζ(3) + O(x²) at 0.
3. **A3, tower.** S_n(1) = Σ_{m<n}|c_m^ζ(1)|² is nondecreasing, stays below 𝓒_ζ(1) and converges to it. The gap is the
   x-side tail beyond 2n (as for χ in `endpoint`). For ζ the trivial x^{−3/2} term dominates: |M|²x⁻¹ ~ x⁻⁴, so the gap
   falls like n⁻³; the zero part 4B(2n)^{−1/2} with B = 2.14·10⁻¹⁰ stays below 10⁻¹⁰. For α ∈ {0.8, 0.9, 0.95} the
   tower sums are bounded by the (finite, on-line zeros) norm N(α) and converge to it, with the gap equal to the
   x-side tail beyond 2n.
4. **A4, region.** With c = 0.05 on 1 ≤ |t| ≤ 100: |ζ| bounded below on the curves Re w = 1 − θc/log(|t| + 3)
   (θ = 1, 0.5, 0), on Re w = 1.5, 2, 3 and on a 2-D grid of the region; |1/ζ|/log(|t| + 3) bounded with no growth
   between the windows [1, 10] and [10, 100]; the 29 zeros below 100 lie left of the boundary.
5. **A5, decay.** The rectangle contour from Re s = 0 to Re s = σ = c₁/log(T + 3), T = √log x, reproduces M_ζ(x) (no
   zero of ζ(1 − 2s) is crossed). Its absolute value B(x) bounds |M_ζ(x)| and is itself below the Lean majorant
   K x^{−σ} + 5K e^{−T/2}, K = max|H_ζ|e^{|Im s|} on the thin region. The decade maxima of |M_ζ|exp(c′√log x) are
   bounded for c′ ≤ 2. N_α(X) = ∫₀^X|M_ζ|²x^{1−2α} is nondecreasing and N_α(X)/(1 + X^{2−2α}e^{−c′√log X}) is bounded.
6. **A6, effective constants.** −ζ′/ζ(σ) − 1/(σ − 1) = Σ Λ(n)n^{−σ} − 1/(σ − 1) → −γ as σ → 1+ and stays negative on
   (1, 3], so the Lean bound +1 is loose. |ζ(s)|/(|t| + 3) is largest next to the pole (about 1/(|s − 1|·3.25) ≈ 1.2 at
   s = 1 + i/4), far below 11. ζ₁ is close to 1 + γ(w − 1) on the low strip, so min|ζ₁| ≈ 0.94 at w = 0.9. The zeros
   below 1000 lie on Re = 1/2, trivially inside the explicit region. The proved region constant is about 3.6·10³ times
   smaller than the best published c = 1/R (R = 5.69693, Kadiri 2005; 5.573412, Mossinghoff–Trudgian 2015; 5.558691,
   Mossinghoff–Trudgian–Yang 2022; context only, not used), and `CZetaInv` is far above the observed
   max |1/ζ|/log(|t| + 3) ≈ 1.1.
7. **A7, explicit H_ζ and M_ζ decay.** |Γ(z)|/((1 + |y|)²e^{−π|y|/2}) is largest at the left edge next to the pole,
   |Γ(−1/4)| ≈ 4.90, far below 100. Z₁′/Z₁(σ) = 1/(σ − 1) + ζ′/ζ(σ) = −(Σ Λ(n)n^{−σ} − 1/(σ − 1)) lies in
   [0.335, γ] on [1, 3], positive, far above −2/3. On the box 9/10 ≤ Re w ≤ 3, |Im w| ≤ 1, |Z₁| ≥ ~0.94 > 1/10, and ζ
   has no zero in the strip |Im w| ≤ 1, Re w ≥ 1 − c/2 (trivial, as 1 − c/2 > 9/10). On the thin region, which for
   c = 5·10⁻⁵ is essentially the line Re s = 0, |H_ζ(s)|e^{|Im s|} is of order 2 (|H_ζ(0)| = 2) and decays like
   e^{(1 − π/2)|t|}, so it is astronomically below `KHzeta`. |M_ζ| ≤ ~0.6 on [2, 10¹¹], so the explicit decay bound
   holds with a margin of the order of `CMzeta` itself.

## Numerics

ζ zeros below height 80 from `zeros.first_zeros`; M_ζ on [0, 100] from `hlr.Series`, at large x from `hlr.MobiusSum`
(N = 10⁷; 10⁶ in `--quick`) and `hlr.ZeroExpansion`. The vectorised ζ and Z₁ are in `zeta_s32`; the x side reuses
`endpoint.x_side_series` / `x_side_mobius` with χ = None, the tower `majorana_counterterm.tower_coeffs_f` with χ = None,
the norms `combined.line_norm_x` and `zeta_u4.partial_integrals`, the contour helpers `zfr`.

A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| 1 | `inv-zeta1` | vectorised Z₁ vs mpmath at six points of the strip ≤ 1e-12; Stieltjes branch vs `zeta_u4.Z1_stieltjes` ≤ 1e-12; both branches agree on \|w − 1\| = 0.24 to 1e-12; on Re w ∈ {1, 1.05, 1.5, 2, 3}, \|t\| ≤ 1000 (200 in `--quick`), step 0.02: max \|1/Z₁\| ≤ 1, last window max < first, dyadic growth exponent ≤ 0, (\|t\| + 1)\|1/Z₁\|/log(\|t\| + 3) ≤ 2 |
| 2 | `endpoint` | 𝓒_ζ(1): Gauss–Legendre vs tanh-sinh ≤ 1e-12, panel width/cut variation ≤ 1e-12, cut ≤ 1e-30 relative; H_ζ(0) = −2 exactly (Stieltjes form) and to 1e-14 (vectorised); \|H(iy)\| = \|H(−iy)\| to 1e-12; Mellin inversion on Re s = 0 vs series at x ∈ {0.5, 2, 10, 50} ≤ 1e-13; Lean M_ζ form vs series ≤ 1e-10; x side A, B vs 𝓒_ζ(1), A vs B, h = 0.1 vs 0.2: all ≤ 1e-12 relative; \|M(1e-6)/1e-6 + 1/ζ(3)\| ≤ 1e-5 relative |
| 3 | `tower` | α = 1: FFT size and Holo N variation ≤ 1e-12; S_n nondecreasing, 𝓒_ζ(1) − S_n > 0 for all n ≤ nmax; gap decreasing over n = 50, 200, 800, 2000; gap/tail(2n) within 1e-2 of 1 for n ∈ [200, 2000]; log-log slope on [200, 2000] within 0.05 of the tail law and ≤ −2.5. α ∈ {0.8, 0.9, 0.95}: FFT variation ≤ 1e-12; S_n nondecreasing and < N(α); gap/tail(2n) within 0.05 of 1 for n ∈ [200, 2000]; gap(2000) ≤ gap(50)/1000 |
| 4 | `region` | vectorised ζ vs mp.zeta on the boundary curve ≤ 1e-12; on each curve and line min \|ζ\| ≥ 0.2 and max \|1/ζ\|/log(\|t\| + 3) ≤ 1.5; 2-D grid min \|ζ\| ≥ 0.2; 29 zeros below 100, all with positive margin to the boundary |
| 5 | `decay` | c₁ ∈ {0.025, 0.05}, x ∈ {2, 10, 10², 10³, 10⁵, 10⁷, 10⁹, 10¹¹}: shifted contour vs M_ζ(x) ≤ 1e-13 absolute; \|M\| ≤ B(x) ≤ K x^{−σ} + 5K e^{−T/2}; the needed region constant ≤ 0.15; Möbius sum vs zero expansion ≤ 1e-12 absolute at 8 points of [10², 10¹¹] (10⁹ in `--quick`); for c′ ∈ {0.5, 1, 2} the decade maxima of \|M\|exp(c′√log x) are ≤ 10 and the last is below the largest; α ∈ {0.6, 0.8, 0.95}: N_α(X) nondecreasing on X = 10^{1.5} … 10¹¹ and N_α(X)/(1 + X^{2−2α}e^{−c′√log X}) ≤ 2 |
| 6 | `effective` | `cZetaZFR`, `CZetaInv` parsed from the Lean files, 0 < `cZetaZFR` ≤ 1/8; (a) on σ ∈ 1 + [10⁻⁶, 2] (80 points, 25 in `--quick`): max of −ζ′/ζ(σ) − 1/(σ − 1) ≤ 1, increasing, within 10⁻⁵ of −γ at σ = 1 + 10⁻⁶, sieve sum Σ_{n≤N}Λ(n)n^{−σ} + tail vs mpmath ≤ 10⁻⁵ relative at σ = 2, 3; (b) max \|ζ(s)\|/(\|Im s\| + 3) ≤ 11 over 31 lines (16 in `--quick`) of 1/4 ≤ Re s ≤ 4, 1/4 ≤ Im s ≤ 1000 (300 in `--quick`), step 0.02 (0.05), and vectorised ζ vs mp.zeta at the maximiser ≤ 1e-12; (c) min \|ζ₁\| > 0.5 on a 421 × 201 grid (106 × 51) of 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1/2, checked against the Stieltjes series to 1e-12; (d) sign changes of Z on (10, 1000] = N(1000) − N(10) = 649 and all zeros inside the explicit region; (e) max \|1/ζ\|/log(\|t\| + 3) on Re w = 1 − (`cZetaZFR`/4)/log(\|t\| + 3), 1 ≤ \|t\| ≤ 1000 (200) is ≤ `CZetaInv`; prints the ratios to the literature constants |
| 7 | `effective2` | `KHzeta`, `CMzeta`, `cMzeta` parsed from the Lean files, all > 0; (a) max \|Γ(z)\|/((1 + \|y\|)²e^{−π\|y\|/2}) ≤ 100 on a 161-line grid (41 in `--quick`) of −1/4 ≤ Re z ≤ 7/4, 0 ≤ Im z ≤ 100 (40), step 0.005 (0.02), \|z\| ≥ 1/4, plus 2001 points of the arc \|z\| = 1/4, checked against mp.gamma at the maximiser to 1e-10; (b) Z₁′/Z₁(σ) ≥ −2/3 at σ = 1 and 80 points (25) of 1 + [10⁻⁶, 2], decreasing, and vs mp.diff at σ = 3 ≤ 1e-12; (c) min \|ζ₁\| ≥ 1/10 on a 421 × 401 grid (106 × 101) of 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1, checked against the Stieltjes series to 1e-12; (d) min \|ζ\| > 0.5 on a 401 × 401 grid (101 × 101) of 1 − `cZetaZFR`/2 ≤ Re w ≤ 3, \|Im w\| ≤ 1, \|w − 1\| ≥ 0.05; (e) max \|H_ζ(s)\|e^{\|Im s\|} ≤ `KHzeta` on the lines Re s = θ(`cZetaZFR`/16)/log(\|Im s\| + 3), θ ∈ {0, 1/2, 1}, 0 ≤ Im s ≤ 1000 (200), step 0.005 (0.01), and vs `H_mp` at the maximiser ≤ 1e-10; (f) max of \|M_ζ(x)\|exp(`cMzeta`√log x) ≤ `CMzeta` (compared in log10) on x ∈ [2, 10¹¹] (zero expansion, step 0.002 in log x), zero expansion vs power series at x = 2, 5, 20, 90 ≤ 1e-10 |
| 8 | `verdict` | prints the statement → check table |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 8/8 in one pass.

## Results

`python -m riemann_lab zeta-s32`: 8/8 consistent in 89 s (`--quick`: 8/8 in 28 s); full output in
`results/zeta_s32_report.txt`. Convergence log: the first `--quick` run was 6/6, but its branch check of Z₁
compared two neighbouring points across |w − 1| = 1/4, which measures the slope of Z₁, not the branch error. The check
now evaluates both branches at the same 16 points of |w − 1| = 0.24 (agreement 1.2·10⁻¹⁵); the full run then passed
6/6 in one pass. For `effective2`, the first run failed only its own cross-check of (b): the mp.diff reference
at σ = 3 divided ζ₁′(3) by ζ(2) instead of ζ₁(3) = 2ζ(3); with that fixed the check passed, and the full run gave 8/8 in
one pass.

| Check | Prediction | Result |
| --- | --- | --- |
| 1/Z₁ on 1 ≤ Re w ≤ 3, \|t\| ≤ 1000 | max at w = 1, decay ~ log t/t | max \|1/Z₁\| = 1 at w = 1; window maxima 1.000, 0.217, 0.023 on Re w = 1; growth exponent −1.00 … −0.97; (\|t\| + 1)\|1/Z₁\|/log(\|t\| + 3) ≤ 1.37 |
| 𝓒_ζ(1) | two quadratures agree | 0.7878817920220 (Gauss–Legendre vs tanh-sinh 1.7·10⁻¹⁵) |
| Mellin inversion on Re s = 0 | = M_ζ(x) | 3.3·10⁻¹⁶ at x = 0.5, 2, 10, 50; Lean form 7.5·10⁻¹⁴ |
| x side ∫\|M_ζ\|²dx/x | = 𝓒_ζ(1) | series 5.6·10⁻¹⁶, Möbius 4.4·10⁻¹⁶ relative |
| tower at α = 1 | S_n ↑ 𝓒_ζ(1), gap = tail(2n) ~ n⁻³ | gap 6.3·10⁻⁵, 1.1·10⁻⁶, 1.7·10⁻⁸, 1.2·10⁻⁹, 1.5·10⁻¹⁰ at n = 50 … 4000; gap/tail(2n) 0.971 … 0.9998; slope −2.978 (law −2.980) |
| tower at α = 0.8, 0.9, 0.95 | bounded by N(α), → N(α) | N(α) = 1.1205315, 0.9229653, 0.8488880; S_n < N(α), gap/tail(2n) 0.97–1.05 |
| region c = 0.05, \|t\| ≤ 100 | ζ ≠ 0, \|1/ζ\| ≪ log t | min \|ζ\| = 0.317 (on the boundary at t = −14.12); \|1/ζ\|/log(\|t\| + 3) ≤ 1.11; on the boundary curve it rises from 0.92 on [1, 10] to 1.11 on [10, 100], so the predicted "no growth" fails between these windows (the pass condition is only the bound 1.5) |
| decay | \|M\| ≤ B ≤ majorant | contour reproduces M_ζ to 1.2·10⁻¹⁶; \|M\|/B, B/majorant ≤ 0.98; B/\|M\| up to 2·10⁷ (far from sharp) |
| truncated norm | bounded ratio | max N_α(X)/shape ≤ 1.30 for α = 0.6, 0.8, 0.95, c′ ≤ 2 |
| (a) Σ Λ(n)n^{−σ} − 1/(σ − 1) on (1, 3] | ≤ 1, → −γ | range [−0.577215, −0.335177], increasing; sieve vs mpmath 6.9·10⁻¹⁰ |
| (b) \|ζ(s)\|/(\|t\| + 3) on the strip, \|t\| ≤ 1000 | ≤ 11 | max 1.2380 at s = 1 + 0.25i (8.9× below 11) |
| (c) min\|ζ₁\| on 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1/2 | > 0 | 0.943011 at w = 0.9 |
| (d) zeros below 1000 vs the explicit region | inside | 649 zeros (= N(1000)), all on Re = 1/2, margin ≈ 0.5 |
| (e) \|1/ζ\|/log(\|t\| + 3) on the `CZetaInv` boundary, \|t\| ≤ 1000 | ≤ `CZetaInv` = exp(1700/c) = exp(3.4·10⁷) | max 1.0799 (min\|ζ\| 0.312) |
| (e) `cZetaZFR` = 5·10⁻⁵ vs the literature | far below | 1/R ≈ 0.1755, 0.1794, 0.1799 for R = 5.69693, 5.573412, 5.558691 |
| A7 (a) \|Γ(z)\|/((1 + \|y\|)²e^{−π\|y\|/2}) on the strip | ≤ 100 | max 4.901667 = \|Γ(−1/4)\| at z = −1/4 (20.4× below 100) |
| A7 (b) Z₁′/Z₁(σ) on [1, 3] | ≥ −2/3 | range [0.335177, 0.577216], decreasing (γ₀ at σ = 1) |
| A7 (c) min\|ζ₁\| on 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1 | ≥ 1/10 | 0.943011 at w = 0.9 |
| A7 (d) min\|ζ\| on the strip \|Im w\| ≤ 1, Re w ≥ 1 − c/2, \|w − 1\| ≥ 0.05 | > 0 | 1.094497 at w = 0.999975 ± i |
| A7 (e) \|H_ζ(s)\|e^{\|Im s\|} on the thin region, \|Im s\| ≤ 1000 | ≤ `KHzeta` = exp(2000/c) ≈ 10^(1.7·10⁷) | max 2.491762 at Im s = 0.465 |
| A7 (f) \|M_ζ(x)\| vs `CMzeta` exp(−`cMzeta`√log x), x ∈ [2, 10¹¹] | holds | max \|M_ζ\| = 0.592741 at x = 2.248; max \|M_ζ\|exp(`cMzeta`√log x) = 10^{−0.227} vs `CMzeta` = 100·K_H |
