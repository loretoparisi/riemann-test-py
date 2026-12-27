# Step 2, PR U1: numerics for the unconditional statements (done criteria written before building the checks)

## The question

PR U1 proves three unconditional facts about M_χ(x) = Σ μ(n)χ(n)/n · e^{−x/n²} = Σ_k (−x)^k/(k! L(2k+1, χ)):

1. `tendsto_M_atTop`: M_χ(x) → 0 as x → ∞. The input is Landau's A(t) = Σ_{n≤t} μχ(n) = o(t), followed by partial
   summation. No zero of L is used, and no rate is claimed.
2. The tail ∫_1^∞ |M_χ|² x^{1−2α} dx is finite for every α > 1, because M is bounded (in fact → 0). The tail is
   o(X^{2−2α}) beyond X.
3. The full norm is still infinite for α ≥ 1 and χ ≠ 1, because M_χ(0+) = 1/L(1, χ) ≠ 0. The ε-cut integral
   ∫_ε^1 |M|² x^{1−2α} dx grows like |1/L(1)|² ε^{2−2α}/(2α − 2) for α > 1, and like |1/L(1)|² log(1/ε) at α = 1.

Lean checks the limit, the finiteness of the tail and the divergence for α ≥ 1. The o(X^{2−2α}) rate and the ε-cut
asymptotics are elementary consequences that are not stated in Lean.

The numerics below test these statements. They also show which parts of the picture depend on where the zeros are.
The fact that M → 0 holds unconditionally. The rate x^{−1/4} is the GRH signature (Hardy–Littlewood, Garg–Maji), and
a planted off-line zero changes the rate but not the limit.

## Predictions

Notation as in `hlr`: the residue (zero) expansion is M_χ(x) = Σ_ρ c_ρ x^{−(1−ρ)/2} + (trivial terms), with
c_ρ = Γ((1−ρ)/2)/(2L′(ρ)), A = Σ|c_ρ| and B = Σ|c_ρ|². The trivial terms are x^{−1/2}, x^{−3/2}, … for even χ,
x^{−1}, x^{−2}, … for odd χ and x^{−3/2}, x^{−5/2}, … for ζ.

1. **Decay.** The Möbius sum and the power series agree with the Γ-weighted zero expansion up to x = 1e11. The decade
   envelope E_k = max_{x∈[10^k, 10^{k+1})} |M(x)| is strictly decreasing, so M → 0. Under GRH (the zeros used are on the
   line), x^{1/4}|M − trivial| ≤ A everywhere, its mean square over a decade is ≈ B (the Besicovitch mean of an almost
   periodic sum with distinct frequencies), and the envelope of |M − trivial| has log-log slope −1/4. Landau's input:
   max_{t∈[T/10, T]} |A(t)|/t → 0. As a sanity check only, a least-squares fit log E_k ≈ a − b √(log x_k) must give
   b > 0. It must not contradict decay. The fit is not a rate claim, since the true decay under GRH is x^{−1/4}.
2. **Tail for α > 1.** I(X) = ∫_1^X |M|² x^{1−2α} dx. Beyond X₀ the zero expansion gives the tail in closed form,
   Σ_{j,k} c_j c̄_k X^{2−2α−s_j−s̄_k}/(s_j + s̄_k + 2α − 2), and the power series covers [1, X₀]. So I(∞) must not
   depend on X₀, I(X) + tail(X) = I(∞) for each X, and tail(X)/X^{2−2α} → 0. That is the unconditional o(X^{2−2α}).
   Under GRH, tail(X) ≈ B X^{3/2−2α}/(2α − 3/2) once the x^{−1/4} terms dominate the trivial ones.
3. **The divergence at 0 for α ≥ 1.** With M = Σ a_k x^k on [0, 1], where a_0 = 1/L(1) and a_1 = −1/L(3), the
   ε-cut integral I_ε = ∫_ε^1 |M|² x^{1−2α} dx is Σ_n b_n ∫_ε^1 x^{n+1−2α} dx, with b_n = Σ_{j+k=n} a_j ā_k. So:
   - α > 1: I_ε · (2α − 2) ε^{2α−2}/|a_0|² → 1;
   - α = 1: I_ε − |a_0|² log(1/ε) converges, with increments O(ε);
   - α = 1.1: R(ε) = I_ε − |a_0|²(ε^{−0.2} − 1)/0.2 converges, with increments O(ε^{0.8});
   - α = 1.5: the n = 1 term is logarithmic, so R(ε) − b_1 log(1/ε) converges, with b_1 = 2 Re(a_0 ā_1);
   - ζ, where a_0 = 1/ζ(1) = 0: I_ε converges for α < 2. This is the reference case without the obstruction.
4. **Planted zero.** D(w) = L(w, χ₋₄)(1 − 2^{β₀}2^{−w}) with β₀ = 0.8, from `converse`. Its coefficient sums
   A_D(t) = Σ_k 2^{kβ₀} A_χ(t/2^k) are still o(t), so M_D → 0 by the same partial summation. The rate, however, is
   x^{−(1−β₀)/2} = x^{−0.1}: M_D x^{0.1} → c = 9.22872 and log|M_D| has slope −0.1. For χ₋₄ itself the slope is −1/4.
   x^{1/4}|M_D| grows like x^{0.15}, so it breaks the GRH signature. Θ sets the rate, not the limit.

## Numerics

The zeros come from `hlr_checks.zero_table`: ordinates below 80 (40 in `--quick`) for ζ, χ₋₄ (`chi4`), and the
primitive characters mod 5, `chi5_1` (odd, complex) and `chi5_2` (even, real). `chi5_3` = conj(`chi5_1`) gives
M_{χ̄} = conj(M_χ), so it adds nothing. M at large x comes from `hlr.MobiusSum` (N = 1e7, J = 3; N = 1e6 in `--quick`)
and from `hlr.ZeroExpansion`. M on [0, X₀] comes from `hlr.Series`. The planted M_D comes from `converse.MD`, and is
cross-checked by a direct Dirichlet sum with N = 1e7 and the tail constants at 70 digits. Quadratures are
Gauss–Legendre panels in u = log x.

Numerical evidence, not proof. A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| 1 | `decay` | for ζ, chi4, chi5_1, chi5_2: series vs zero expansion at x ∈ {1, 10, 50, 100}: x^{1/4}\|diff\| ≤ 1e-10; Möbius sum vs zero expansion at 10 log-spaced x ∈ [1e2, 1e11] (1e9 in `--quick`): x^{1/4}(\|diff\| + budget) ≤ 1e-8; decade envelopes E_2 > E_3 > … > E_10 and E_10 ≤ E_2/10; sup x^{1/4}\|M − trivial\| ≤ A(1 + 1e-6) on the grid (du = 0.002) and at the Möbius points; decade RMS of x^{1/4}(M − trivial) in [0.8, 1.25]·√B; log-log slope of the decade envelope of \|M − trivial\| within 0.02 of −1/4; √log fit coefficient b > 0; max_{[T/10,T]} \|A(t)\|/t decreasing over T = 1e5, 1e6, 1e7 (1e6 in `--quick`) and ≤ 1e-2 at the largest T |
| 2 | `tail` | α ∈ {1.1, 1.5}, same four functions: I(∞) for X₀ ∈ {20, 30, 50} agree to 1e-10 relative; quadrature I(X) + closed-form tail(X) equals I(∞) to 1e-10 relative at X = 1e3, 1e5, …, 1e11; I(X) increasing (amended, see log: every segment ∫_{X_i}^{X_{i+1}} > 0 and equal to tail(X_i) − tail(X_{i+1}) to 1e-8 relative); tail(X) X^{2α−2} strictly decreasing over X = 1e3 … 1e11 and ≤ 1e-3 × its value at X = 1e3 at X = 1e11; GRH rate: tail(1e11) X^{2α−3/2}(2α − 3/2)/B ∈ [0.5, 2] |
| 3 | `zero-end` | chi4, chi5_1, chi5_2 at α ∈ {1, 1.1, 1.5}, ε = 1e-2, 1e-4, …, 1e-12: quadrature vs closed form ≤ 1e-10 relative; α > 1: \|I_ε (2α−2) ε^{2α−2}/\|a_0\|² − 1\| decreasing as ε ↓ and ≤ 1e-2 at ε = 1e-12; α = 1: \|I_ε/(\|a_0\|² log(1/ε)) − 1\| decreasing and successive increments of I_ε − \|a_0\|² log(1/ε) ≤ 1e-9 at the last step; α = 1.1: increments of R(ε) shrink by ≥ 10× per step after ε = 1e-4 (predicted 100^{0.8} = 40×); α = 1.5: increments of R(ε) − b_1 log(1/ε) ≤ 1e-9 at the last step; ζ at α ∈ {1.1, 1.5}: increments of I_ε decreasing and ≤ 1e-9 at the last step (converges; at α = 1.5 the predicted last increment is \|a_1\|² · 1e-10 ≈ 7e-11) |
| 4 | `planted` | composition M_D vs direct Dirichlet sum (N = 1e7; 1e6 and x ≤ 1e9 in `--quick`) at x ∈ {1e3, 1e6, 1e9, 1e11}: \|diff\| ≤ 1e-9; slope of log\|M_D\| on [1e6, 1e11] within 1e-3 of −0.1; \|x^{0.1} M_D(1e11)/c − 1\| ≤ 1e-3; decade envelopes of \|M_D\| strictly decreasing (M_D → 0); χ₋₄ envelope slope on [1e6, 1e11] within 0.03 of −1/4; x^{1/4}\|M_D\| at 1e11 over at 1e6 ≥ 4 (predicted 10^{0.75} = 5.6) and above A(χ₋₄); max_{[T/10,T]} \|A_D(t)\|/t decreasing over T = 1e5, 1e6, 1e7 and its log-slope in T within 0.1 of β₀ − 1 = −0.2 |
| 5 | `verdict` | prints the prediction → check table |

In `--quick` (zeros below 40, N = 1e6, x ≤ 1e9, T ≤ 1e6) the two `tail` items stated at X = 1e11 are skipped.

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 5/5 in one pass.

The thresholds come from a short scouting run of the numerics (not of the checks), recorded below.

## Results and convergence log

Scouting (numerics only, before the checks were written):

- Möbius sum (N = 1e6) vs zero expansion at x = 1e2 … 1e9: x^{1/4}|diff| ≤ 2e-15 for all four functions.
- Decade RMS of x^{1/4}(M − trivial) over √B: 0.95–1.04 (chi4), 0.99–1.01 (chi5_1), 0.91–1.09 (chi5_2), 0.98–1.01 (ζ).
  Decade envelope over A: 0.93–1.00.
- Log-log slope of the decade envelope of the full |M| on [1e2, 1e11]: −0.27 (chi4), −0.25 (chi5_1), −0.48 (chi5_2),
  −0.59 (ζ). The last two are dominated by the trivial terms x^{−1/2} (coefficient ≈ 2 for chi5_2) and x^{−3/2}
  (ζ, whose on-line amplitude is only A = 2.9e-5) until x ≈ 1e10 for chi5_2 and x ≈ 4e4 for ζ (whose early
  decades still steepen the fitted slope). This is why the slope criterion uses M − trivial.
  The √log fit coefficients are 1.8–4.5, all positive.
- tail(X) X^{2α−3/2}(2α − 3/2)/B at X = 1e11: 0.88/0.76 (chi4, α = 1.1/1.5), 1.02/1.05 (chi5_1), 1.10/0.93 (chi5_2),
  1.03/1.07 (ζ). It oscillates by ±25% because of the cross terms between zeros. For chi5_2 it reaches O(1) only near
  1e11, where the x^{−1/2} trivial term stops dominating.
- M_D slope on [1e6, 1e11]: −0.1000015; x^{0.1}M_D(1e11) = 9.22968 vs c = 9.22872. `converse.DirichletSum` at N = 1e7
  differed from the composition by 4e-7 at x = 1e11. Its tail constants T_j are formed at 40 digits, and x³T_3 needs
  about 50. The check therefore uses a 70-digit variant (`uncond.PlantedSum`).

Full pass 1: 3/5. `decay` and `planted` were CONSISTENT and `tail` and `zero-end` were not.

- `tail`: every item held except "I(X) increasing". For ζ at α = 1.5, I(1e9) and I(1e11) differ by about 1e-24, while
  I ≈ 0.26, so the two doubles are equal and the strict inequality fails. This is a float-resolution artefact of the
  criterion, not of the numerics. **Amendment 1:** the monotonicity is tested on the segments. Each
  ∫_{X_i}^{X_{i+1}} |M|² x^{1−2α} dx is computed by its own quadrature, must be > 0, and must equal
  tail(X_i) − tail(X_{i+1}) from the closed form to 1e-8 relative. This is stronger than the original item. Measured:
  ≤ 3.1e-15.
- `zero-end`: at α = 1.5 the increments of R(ε) − b_1 log(1/ε) grew at the last two steps (2.5e-6, then 2.1e-4,
  against a predicted 2e-10). Cause: the subtraction I_ε − |a_0|² ε^{−1} (I_ε ≈ 1e12) ran in mpmath's default
  15-digit context with a float |a_0|². This was a numerics bug, and the criterion is unchanged. The check now runs at
  40 digits with |a_0|² in mpmath, and the increments fall as 2.3e-2, 2.3e-4, …, 2.3e-10 (factor 100 per step,
  as predicted).

Full pass 2: 5/5 in 74 s (`--quick`: 5/5 in 48 s). Full output in `results/uncond_report.txt`.

| Quantity | Predicted | Measured |
|---|---|---|
| Möbius sum (N = 1e7) vs zero expansion, x ∈ [1e2, 1e11], units x^{−1/4}, incl. error budget | ≤ 1e-8 | ≤ 2.5e-10 (all four) |
| series vs zero expansion, x ≤ 100 | ≤ 1e-10 | ≤ 2.8e-13 |
| decade max \|M\|, 1e2 → 1e10 decade (chi4) | decreasing → 0 | 9.83e-3 → 3.98e-5 (chi5_1 1.13e-2 → 1.34e-4, chi5_2 1.82e-1 → 2.60e-5, ζ 1.37e-2 → 8.95e-8) |
| sup x^{1/4}\|M − trivial\| / A | ≤ 1 | 0.9998 (chi4), 0.9983 (chi5_1), 0.9938 (chi5_2), 1.0000 to 4 digits (ζ) |
| decade RMS of x^{1/4}(M − trivial) / √B | ≈ 1 | 0.949–1.046, 0.989–1.009, 0.911–1.086, 0.984–1.014 |
| envelope slope of \|M − trivial\| | −1/4 | −0.2467, −0.2512, −0.2510, −0.2494 |
| full \|M\| slope; √log fit b | sanity only; b > 0 | −0.272, −0.246, −0.480, −0.587; b = 2.03, 1.81, 3.54, 4.50 |
| Landau max \|A(t)\|/t, T = 1e5, 1e6, 1e7 (chi4) | → 0 | 3.69e-3, 1.79e-3, 4.42e-4 (all four decreasing, ≤ 5.4e-3 → ≤ 5e-4) |
| I(∞) = ∫_1^∞ \|M\|² x^{1−2α}, α = 1.1 / 1.5 | finite, cut-independent | chi4 0.20724732088 / 0.14599642370; chi5_1 0.11728662555 / 0.08590414801; chi5_2 2.3145265810 / 1.3277859028; ζ 0.50310789178 / 0.25850149551; X₀ spread ≤ 2.2e-16 |
| tail(X) X^{2α−2}, X = 1e3 → 1e11 | → 0 (o(X^{2−2α})) | falls by 1e-4 (chi4, chi5_1) to 3e-8 (ζ) |
| tail(1e11) X^{2α−3/2}(2α−3/2)/B, α = 1.1 / 1.5 | ≈ 1 (GRH rate) | 0.877 / 0.756 (chi4), 1.018 / 1.051 (chi5_1), 1.104 / 0.930 (chi5_2), 1.031 / 1.071 (ζ) |
| I_ε (2α−2) ε^{2α−2}/\|1/L(1)\|² − 1 at ε = 1e-12, α = 1.1 / 1.5 | → 0 | 5.1e-3 / 4.5e-11 (chi4); 5.2e-3 / 4.9e-11 (chi5_1); 4.8e-3 / 2.8e-11 (chi5_2) |
| α = 1: I_ε/(\|1/L(1)\|² log(1/ε)) − 1 at ε = 1e-12 | → 0 like 1/log | 4.0e-2, 4.3e-2, 2.7e-2; I_ε − \|a_0\|² log(1/ε) → −1.8106364525, −1.5166687450, −4.0479416407 (last increment 2.6e-10, 2.2e-10, 5.4e-10) |
| α = 1.1: R(ε) increments per step | ×100^{−0.8} = 1/40 | 8.0e-2, 2.0e-3, 5.1e-5, 1.3e-6, 3.2e-8 (chi4) |
| α = 1.5: R(ε) − b_1 log(1/ε), b_1 = 2Re(a_0ā_1) | converges | b_1 = −2.628091, −2.245684, −5.435902; limits 1.7929401, 1.6048471, 3.0016093 |
| ζ, α = 1.1 / 1.5: I_ε | converges (1/ζ(1) = 0) | 0.19501623250 / 0.41592853418; last increments 3.8e-19 / 6.9e-11 |
| M_D composition vs direct Dirichlet sum, x ≤ 1e11 | 0 | 5.3e-12 |
| slope of log\|M_D\| on [1e6, 1e11] | −0.1 | −0.100002 |
| x^{0.1} M_D(1e11)/c | → 1 | 1.000105 |
| decade max \|M_D\|, 1e2 → 1e10 decade | decreasing → 0 | 5.820 → 0.923 |
| χ₋₄ decade-envelope slope on [1e6, 1e11] | −1/4 | −0.2293 |
| x^{1/4}\|M_D\| growth 1e6 → 1e11 | 10^{0.75} = 5.62 | 5.62 (reaches 412 vs A(χ₋₄) = 0.0132) |
| max \|A_D(t)\|/t, T = 1e5, 1e6, 1e7; log-slope | → 0, β₀ − 1 = −0.2 | 0.440, 0.291, 0.192; −0.180 |

Nothing is left unconverged. The χ₋₄ envelope slope (−0.229 against −0.25, tolerance 0.03) is the closest margin: the
decade maxima of an almost periodic sum with 74 frequencies (37 conjugate pairs of zeros) fluctuate by a few percent. The envelope of M − trivial
over the longer range [1e2, 1e11] gives −0.2467. All GRH-rate items use zeros that are on the line by computation,
below height 80, so they test the zero expansion, not GRH.
