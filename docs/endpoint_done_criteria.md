# Step 2: numerics for the α = 1 endpoint (done criteria written before building the checks)

## The question

For a nontrivial character χ let f_χ(x) = M_χ(x) − e^{−x}/L(1, χ), where
M_χ(x) = Σ μ(n)χ(n)/n · e^{−x/n²}. The Mellin transform of f_χ on −1 < Re s < 0 is

    H(s) = Γ(s) (1/L(1 − 2s, χ) − 1/L(1, χ)).

H is analytic at s = 0, with H(0) = 2L′(1, χ)/L(1, χ)². On Re s = 0 it only sees L on Re w = 1, where L has no
zeros. The new Lean results are:

1. **Endpoint Plancherel (unconditional, no GRH).** ∫₀^∞ |f_χ(x)|² x^{−1} dx = C(1) := (1/2π) ∫_ℝ |H(it)|² dt.
2. **Parseval in Majorana's tower at α = 1.** Σ_m |c_m(1)|² = C(1). Here c_m(1) = ∫₀^∞ ψ_m f_χ x^{−1} dx and
   ψ_m(x) = N_m x e^{−x} L_m^{(1)}(2x) is orthonormal in L²(x^{−1} dx).
3. **The input on the line.** |1/L(1 + it, χ)| ≤ C (|t| + 2)⁴, proved by 3-4-1. Classically the bound is O(log |t|).

The numerics test these three statements. Item 1 is the α = 1 member of the counterterm family C(α) of `majorana-ct`.
At α = 1 the line Re w = 2α − 1 = 1 has no zeros of L, so C(1) is finite whatever the zeros do, and the identity
does not involve GRH.

## Predictions

1. **Mellin side.** C(1) is a smooth, absolutely convergent integral. |H(it)|² = (π/(t sinh πt)) |1/L(1 − 2it) −
   1/L(1)|² is regular at t = 0, with the value |H(0)|², and decays like e^{−π|t|}/|t|. So the cut at |t| = 30
   costs about e^{−94}. Two independent quadratures must agree:
   - Gauss–Legendre panels with a vectorised L. This uses Hurwitz ζ and Euler–Maclaurin, with exact roots of unity
     for χ.
   - mpmath tanh-sinh with `mp.dirichlet`.

   The closed form H(0) = 2L′(1)/L(1)² must equal the numerical limit of H(it) as t → 0, taken by Richardson
   extrapolation on the even part.
2. **x side.** ∫₀^∞ |f|² x^{−1} dx is computed two ways:
   - (A) The power series (`hlr.Series`) on [1e-8, 50], plus |f′(0)|² x₀²/2 below 1e-8, plus the zero expansion in
     closed form beyond 50.
   - (B) The Möbius sum with tails (`majorana_counterterm.FSide`, N = 1e5) on [1e-6, 1e4], plus the closed-form
     tail beyond 1e4.

   Both must equal C(1). f(0+) = 0 because M(0+) = 1/L(1), and f(x) = f′(0)x + O(x²) with f′(0) = 1/L(1) − 1/L(3).
   At ∞, |f|² ~ 2B x^{−1/2} (plus trivial terms), so the integrand is integrable at both ends.
3. **Tower.** S_n = Σ_{m<n} |c_m(1)|², with c_m(1) from `majorana_counterterm.tower_coeffs_f` at α = 1. S_n is
   nondecreasing, S_n ≤ C(1), and C(1) − S_n → 0. ψ_m lives on x ≲ 2m, so
   C(1) − S_n ≈ tail(2n) = ∫_{2n}^∞ |f|² x^{−1} dx, taken from the zero expansion with its trivial terms. With only
   the zeros this is (B/h)(2n)^{−2h} at h = 1/4, that is, rate n^{−1/2} (`majorana-cl`). For even χ (chi5_2) the
   trivial term x^{−1/2} has |coefficient|² ≫ B, so its gap decays like n^{−1} in the reachable range.
4. **1/L(1 + it).** Let R(t) = |1/L(1 + it)|/log(|t| + 3). R stays bounded on |t| ≤ 1000. The window maxima over
   |t| ≤ 10, 10 ≤ |t| ≤ 100 and 100 ≤ |t| ≤ 1000 do not grow, and |1/L| is far below (|t| + 2)⁴.

## Numerics

The characters are χ₋₄ (`chi4`, real, odd) and the primitive characters mod 5: `chi5_1` (complex, odd, exact
roots of unity via `hlr.exact_values`) and `chi5_2` (real, even). `chi5_3` = conj(`chi5_1`) adds nothing, because
f_{χ̄} = conj(f_χ). The zeros come from `hlr_checks.zero_table` (ordinates below 80, or 40 in `--quick`). They enter
only the closed-form x-side tails and the predicted gap law; the Mellin side C(1) uses no zeros.

Numerical evidence, not proof. A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| E1 | `mellin` | for chi4, chi5_1, chi5_2: C(1) by Gauss–Legendre (panel width 1, \|t\| ≤ 30) vs tanh-sinh/mp.dirichlet (dps 20, \|t\| ≤ 30) agree to 1e-11 relative; Gauss–Legendre width 1/\|t\| ≤ 30 vs width 0.5/\|t\| ≤ 40 agree to 1e-12 relative; cut bound 2\|H(30i)\|²/π² ≤ 1e-30 relative to C(1); H(0) closed form 2L′(1)/L(1)² vs Richardson limit of the even part of H(it) (t = 2e-3, 1e-3) agree to 1e-8 relative; for real χ, \|H(it)\| = \|H(−it)\| at t ∈ {0.5, 3, 10} to 1e-12 relative |
| E2 | `x-side` | same characters: method A and method B each equal C(1) (tanh-sinh value) to 1e-11 relative, and A vs B to 1e-11; A with h = 0.1 vs h = 0.2 in u = log x to 1e-12; f = O(x) at 0: \|f(x)/x − f′(0)\|/\|f′(0)\| ≤ 1e-5 at x = 1e-6 and f′(0) = 1/L(1) − 1/L(3) |
| E3 | `tower` | same characters, nmax = 4096 (2048 in `--quick`): S_n at FFT sizes 2^16 vs 2^17 (2^15 vs 2^16 in `--quick`) and Holo N = 3000 vs 10000 (6000 in `--quick`) agree to 1e-12 absolute for all n; S_n nondecreasing; C(1) − S_n > 1e-10 (≫ the numerical error) for every n ≤ nmax, i.e. S_n ≤ C(1); gap C(1) − S_n reported at n = 50, 200, 800, 2000 (and 4000), strictly decreasing, with gap(2000) ≤ gap(50)/5; gap(n)/tail(2n) ∈ [0.99, 1.01] at n = 200, 800, 2000 and within 1e-3 of 1 at n = 2000; fitted log-log slope of the gap over 11 log-spaced n ∈ [200, 2000] within 0.02 of the slope of tail(2n), and ≤ −0.4 (the gap decays at least at the zero-driven rate n^{−1/2} up to fit error) |
| E4 | `inv-L-bound` | same characters, t ∈ [−1000, 1000] step 0.02 (`--quick`: [−200, 200]): vectorised L vs mp.dirichlet at t ∈ {0.5, ±7, ±63, ±300, ±999} (\|t\| ≤ T) to 1e-12 relative; the 5 largest local maxima of R refined on a 401-point grid of ±0.05 change by ≤ 1e-3 relative; window maxima of R over \|t\| ≤ 10, 10 ≤ \|t\| ≤ 100, 100 ≤ \|t\| ≤ T: all ≤ 3 and the last ≤ the first (no growth); max_{\|t\| ≤ T} \|1/L(1 + it)\|/(\|t\| + 2)⁴ ≤ 0.2 and ≤ 1e-6 on \|t\| ≥ 100 |
| E5 | `verdict` | prints the statement → check table |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 5/5 in one pass.

The thresholds come from a short scouting run of the numerics (not of the checks), recorded below.

## Results and convergence log

Scouting (numerics only, before the checks were written):

- C(1), Gauss–Legendre + vectorised L vs tanh-sinh + mp.dirichlet: chi4 0.0747785278072 (1.4e-13),
  chi5_1 0.0334429621673 (6.6e-14), chi5_2 2.08967131961 (3.8e-14). Width 1 vs 0.5: ≤ 3.5e-13. Cut bound at
  |t| = 30: ~1e-42.
- H(0): `hlr.Ld_of` at w = 1 agrees with the Stieltjes-constant formula
  L′(1) = q^{−1}(−log q Σχ(r)γ₀(r/q) − Σχ(r)γ₁(r/q)) to 30 digits. `mp.diff` of the digamma-formula L is off by
  4.5e-11, so it is not used.
- x side, method A (h = 0.2) and method B (h = 0.25) vs C(1): ≤ 1.4e-13 relative for all three characters, about
  2 s each.
- Tower, nmax = 4096: FFT 2^16 vs 2^17 ≤ 1.5e-14, Holo N = 3000 vs 10000 ≤ 9e-16. gap/tail(2n) = 0.9997–0.9998 at
  n = 2000, and 0.997–0.998 at n = 200. Log-log slopes of the gap (fit on n = 200, 800, 2000): chi4 −0.734 (law −0.735),
  chi5_1 −0.515 (−0.516), chi5_2 −1.000 (−1.001, trivial x^{−1/2} term).
- 1/L(1 + it), |t| ≤ 1000: the window maxima of R are 1.16/0.66/0.44 (chi4), 1.22/0.80/0.55 (chi5_1) and
  2.11/0.74/0.49 (chi5_2). max |1/L| = 2.38, 3.04 and 3.05. Step 0.02 vs 0.05 changes max R by ≤ 3e-5.
- H(0) by Richardson on the even part of `H_vec`: step h = 1e-2 left 4e-8 (the O(h⁴) term), and h = 1e-3 left up to
  4.5e-10 (cancellation in 1/L(1 − 2it) − 1/L(1)). The check uses h = 2e-3 (≤ 9e-11). The criterion (1e-8) is
  unchanged.

Full pass 1: 5/5 in 229 s (`--quick`: 5/5 in 200 s; the tanh-sinh C(1) for the complex chi5_1 takes about 55 s of
`mellin` and dominates both). Nothing was amended. Full output is in `results/endpoint_report.txt`.

| Quantity | Predicted | Measured |
|---|---|---|
| C(1) = (1/2π)∫\|H(it)\|² dt | finite, no zeros used | chi4 0.0747785278072, chi5_1 0.0334429621673, chi5_2 2.0896713196112 |
| Gauss–Legendre + vectorised L vs tanh-sinh + mp.dirichlet | ≤ 1e-11 | 1.4e-13, 6.6e-14, 3.8e-14 |
| width 1/\|t\| ≤ 30 vs 0.5/\|t\| ≤ 40; cut at \|t\| = 30 | ≤ 1e-12; ≤ 1e-30 | ≤ 3.5e-13; ≤ 7.3e-42 |
| H(0) = 2L′(1)/L(1)² vs the limit of H(it) | ≤ 1e-8 | 6.8e-12, 5.6e-11, 8.5e-11 (H(0) = 0.625439671809, 0.300133982837 − 0.275143170607i, 3.846014327034) |
| x side A (series + zero tail) vs C(1) | ≤ 1e-11 | 2.2e-16, 6.7e-16, 0 |
| x side B (Möbius N = 1e5 + zero tail) vs C(1) | ≤ 1e-11 | 1.7e-15, 0, 8.9e-16 |
| f(x)/x → f′(0) = 1/L(1) − 1/L(3) at x = 1e-6 | ≤ 1e-5 | 5.6e-7, 6.5e-7, 5.6e-7 |
| tower: FFT 2^16 vs 2^17; Holo N 3000 vs 10000 | ≤ 1e-12 | ≤ 1.5e-14; ≤ 8.9e-16 |
| min over n ≤ 4096 of C(1) − S_n | > 0 | 1.84e-6, 3.06e-5, 4.22e-4 (S_n ≤ C(1) throughout) |
| gap C(1) − S_n at n = 50 / 200 / 800 / 2000 / 4000 (chi4) | → 0 | 3.49e-5, 1.48e-5, 4.03e-6, 2.84e-6, 1.84e-6 |
| same, chi5_1 | → 0 | 2.68e-4, 1.44e-4, 6.59e-5, 4.43e-5, 3.08e-5 |
| same, chi5_2 | → 0 | 3.34e-2, 8.40e-3, 2.14e-3, 8.37e-4, 4.32e-4 |
| gap/tail(2n) at n = 2000 | ≈ 1 | 0.99972, 0.99983, 0.99976 |
| log-log slope of the gap on [200, 2000] (tail(2n)) | = slope of tail(2n) | −0.609 (−0.611), −0.493 (−0.494), −1.001 (−1.002) |
| window max of R = \|1/L(1+it)\|/log(\|t\|+3) over \|t\| ≤ 10 / [10, 100] / [100, 1000] | bounded, no growth | 1.159/0.657/0.438, 1.220/0.796/0.547, 2.115/0.744/0.494 |
| max \|1/L(1 + it)\| on \|t\| ≤ 1000 | O(log\|t\|) | 2.38 (t = 400.7), 3.04 (t = −255.9), 3.05 (t = −90.6) |
| max \|1/L\|/(\|t\| + 2)⁴ (on \|t\| ≥ 100) | ≪ 1 | 0.080, 0.070, 0.145 (all at t = 0); ≤ 1.9e-8 |

Nothing is left unconverged. The gap decay rate is not one exponent. It is the rate of the x-side tail beyond 2n,
which the zero expansion (with its trivial terms) gives to within 3e-4 at n = 2000:
- n^{−1/2} for chi5_1, where the zeros dominate;
- n^{−1} for chi5_2, where the trivial x^{−1/2} term has coefficient ≈ 2 against B ≈ 1e-5;
- for chi4 also n^{−1/2} asymptotically; the fitted −0.61 on [200, 2000] comes mainly from the trivial x^{−1} term and
  its cross terms with the zeros, which are still visible there (the zeros alone give −0.51 on the same 11 points).

The tower and x-side tails use zeros below height 80 that are on the line by computation. So they test the zero
expansion, not GRH. The endpoint identity itself (E1 against E2) uses no zeros on the Mellin side.
