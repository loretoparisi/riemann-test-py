# S5 numerics: shifted correlations twisted by chi_{-4} (uncertified floats)

Evidence, not proof. Every number below is an uncertified IEEE double unless it is marked as an exact integer.
Script: `shifted_corr_numerics.py` (32 s, peak RSS 1.44 GB, x <= 1e7, lags h <= 3162). Data: `shifted_corr_results.json`.
Tests: `tests/test_step5_shifted_corr.py` (8 tests here plus 4 for the S3 checks below, 0.13 s in total; they recompute the x = 1e4 values independently).

Notation: a(n) = Lambda(n) chi(n), C(h;x) = sum_{n<=x} a(n) a(n+h), and eps(h) = 0 (h odd), +1 (h = 0 mod 4), -1 (h = 2 mod 4).

## 1. chi's own correlations are exact (integers, all x <= 1e7, h = 1..20)

S(h;x) = sum_{n<=x} chi(n)chi(n+h) = eps(h) * floor((x+1)/2). This holds for every x <= 1e7 and h <= 20 (exact integer check).
The reason: chi(n)chi(n+h) depends only on n mod 4, so the sum is periodic, carries no arithmetic, and contains no zero information.

## 2. Twisted twin correlations against the Hardy-Littlewood prediction

**Exact identity.** For odd n, chi(n)chi(n+h) = eps(h). Hence C(h;x) = eps(h) * sum_{n<=x, n odd} Lambda(n)Lambda(n+h).
- Checked for h <= 20 on the whole x-grid; the deviation is 0.0.
- For odd h, C(h;x) = 0 exactly.

So for chi_{-4}, the twist only multiplies the untwisted (odd-n) twin correlation by a sign. The twisted singular series is eps(h) S_HL(h), where S_HL(h) = 2 C2 prod_{p|h, p>2} (p-1)/(p-2) and C2 = 0.6601618.
A binary correlation of Lambda chi_{-4} therefore has *the same* content as the classical twin/h-tuple problem. No unconditional asymptotic for it is known, let alone one with a power saving.

Relative error |C - eps S_HL x| / (S_HL x) (uncertified floats):

| h | S_HL | x=1e4 | 1e5 | 1e6 | 1e7 | fitted saving 1-theta |
|---|---|---|---|---|---|---|
| 2 | 1.3203 | 7.5e-3 | 3.9e-3 | 5.7e-3 | 5.2e-3 | 0.18 |
| 4 | 1.3203 | 8.9e-3 | 1.4e-2 | 9.4e-3 | 1.3e-3 | 0.35 |
| 6 | 2.6406 | 9.2e-3 | 1.1e-2 | 3.6e-3 | 1.7e-3 | 0.25 |
| 12 | 2.6406 | 1.4e-3 | 1.6e-2 | 2.5e-3 | 1.2e-3 | 0.25 |
| 30 | 3.5209 | 9.4e-3 | 1.5e-2 | 2.6e-3 | 4.2e-4 | 0.39 |
| 210 | 4.2250 | 1.3e-2 | 7.9e-4 | 4.1e-3 | 4.1e-4 | 0.30 |

How the saving was fitted: theta is the least-squares slope of log(running max |E|) against log x on 31 log-spaced x in [1e4, 1e7].
- Over the 100 even h <= 200, the saving has median 0.33 and range 0.12 to 0.58.
- **There is no clean power law.** The saving swings a lot from one h to the next, and log factors are mixed into it.
- This is consistent with E(h;x) = x^{1/2+o(1)}, i.e. heuristic saving 1/2 minus logs, but it does not determine it.

## 3. Averaged squared error W(x,H) = sum_{h<=H} |C(h;x) - pred(h) x|^2

(Renamed from V after review: this W is not the Fejér variance V of S1 3.1/S3 §4.)

| H | W at x=1e4 | 1e5 | 1e6 | 1e7 | exp W | exp rms E | exp W/(H x log^2 x) |
|---|---|---|---|---|---|---|---|
| x^{1/3} | 1.87e6 | 1.22e8 | 3.85e9 | 1.28e11 | 1.60 | 0.63 | 0.11 |
| x^{1/2} | 8.91e6 | 6.66e8 | 3.72e10 | 1.82e12 | 1.79 | 0.64 | 0.13 |

- The rms of E over even h <= x^{1/2} is 422, 2.05e3, 8.63e3 and 3.39e4 at x = 1e4 to 1e7.
- W grows like H * x^{1+o(1)}, i.e. rms E is about x^{1/2} * log^{~2} x per lag. This is square-root cancellation at best, with no extra saving from averaging over h.
- Signed average A(x,H) = sum_{h<=H} E(h;x) at x = 1e7 (exact rewriting: A = sum_{n<=x} a(n)(psi(n+H,chi) - psi(n,chi)) - main term):
  - -2.62e5 for H = 215;
  - -6.41e5 for H = 3162.

## 4. Moebius and Liouville twisted by chi_{-4}

- **h odd (including h = 1): exactly 0 for all x <= 1e7** (exact integers). One of n, n+h is even, so chi kills the term.
- **h even:** the sum equals eps(h) * sum_{n odd} mu(n)mu(n+h). So the twisted Chowla problem for h = 1 is vacuous, and for even h it is the untwisted odd-n Chowla problem.

| h | mu-sum at 1e4 | 1e5 | 1e6 | 1e7 | exp of runmax \|S\|/x | lambda-sum at 1e7 | exp lambda |
|---|---|---|---|---|---|---|---|
| 2 | 17 | -95 | 383 | -109 | -0.40 | -1608 | -0.47 |
| 4 | 22 | -67 | -290 | 146 | -0.49 | 246 | -0.44 |
| 6 | 37 | 151 | -36 | 840 | -0.44 | 1118 | -0.48 |
| 8 | 64 | 149 | 306 | 1848 | -0.55 | 28 | -0.61 |
| 10 | 71 | 335 | 731 | 5118 | -0.45 | 6224 | -0.52 |

The fitted exponents of |S|/x lie around -0.4 to -0.6, i.e. |S| is roughly x^{1/2}, the random-model scale. These are single realisations, and the fits are noisy.

## 5. Planted zero: how much a fixed-beta zero moves the correlations (x = 1e7)

**Model.** f~(n) = a(n) + m(n), with m(n) = -2 cos(g log n)(n^{b-1} + n^{-b}) for n >= 2. This is the explicit-formula density of the zero quadruple b +- ig, 1-b +- ig.
- The shift Delta_h = C~(h;x) - C(h;x) is computed for all h <= 3162 by FFT correlation. The maximum error against the direct sums is 1.1e-6.
- The m*m part of the shift matches 2 x^{2b-1}/(2b-1) to within 15%.
- Observed fluctuation: rms E over even h, 3.46e4 for H = x^{1/3} and 3.39e4 for H = x^{1/2}.

| b, g | Delta_2 | rms Delta / rms E (H=x^{1/3}) | (H=x^{1/2}) | W~/W (x^{1/2}) | \|A shift\|/sqrt(W) (x^{1/2}) |
|---|---|---|---|---|---|
| 0.6, 6.02 | 450 | 0.011 | 0.0093 | 1.000 | 0.73 |
| 0.6, 10 | 192 | 0.0044 | 0.0039 | 1.000 | 0.30 |
| 0.75, 6.02 | 1.32e4 | 0.38 | 0.37 | 1.27 | 29.5 |
| 0.75, 10 | 1.24e4 | 0.35 | 0.35 | 1.24 | 27.8 |
| 0.9, 6.02 | 9.62e5 | 27.8 | 28.2 | 1.59e3 | 2.2e3 |
| 0.9, 10 | 1.03e6 | 29.7 | 30.1 | 1.81e3 | 2.4e3 |

Reading (all numbers uncertified floats; the model is heuristic):

1. **Per-lag threshold.** A fixed-beta zero shifts each C(h;x) by about x^{2b-1}/(2b-1), while the natural per-lag error is about x^{1/2+o(1)}. The ratio x^{2b-3/2} decides visibility:
   - b = 0.6: invisible (0.004 to 0.011 at 1e7, and shrinking);
   - b = 0.75: borderline (about 0.36, log factors);
   - b = 0.9: visible (about 29).
2. **Power saving versus zero exclusion.** Relative to the main term x, the shift is x^{2b-2}. So an estimate E(h;x) << x^{1-delta} only excludes zeros with b > 1 - delta/2. Even the optimal delta = 1/2, which is far beyond anything unconditional, reaches only b > 3/4. A power saving in a binary correlation *for individual h* cannot reach 1/2 < b <= 3/4; the Fejér average over h does reach every b > 1/2 (S3 §4).
3. **Averaging over h (A).** The h-sum adds the planted shift coherently, so it is more sensitive: it sees b = 0.75 at about 28 sqrt(W). But A is exactly sum_n a(n)(psi(n+H,chi) - psi(n,chi)), a short-interval chi-twisted PNT quantity. A power-saving bound on A *would be* a short-interval zero-free or zero-density statement about L(s,chi) itself, i.e. a reformulation of type (e) that no unconditional method gives.
4. **The twist brings nothing new.** By the identity in section 2, any unconditional power-saving estimate for the chi_{-4}-twisted binary correlation is the same as one for the untwisted odd twin correlation. That is the open Hardy-Littlewood problem, and it makes no reference to L(s,chi).

## S3 prediction checks

Script `s3_predictions_check.py` (33 s, peak RSS 0.71 GB), data `s3_predictions_results.json`; tests 9-12 in `tests/test_step5_shifted_corr.py`. Uncertified floats.
Definitions: f = Lambda chi, f~ = f + Lambda 1_odd b, b(n) = -2 n^{b0-1} cos(6.0209 log n); F = cumsum; A(y) = F(y+H) - F(y);
**V(x,H) = sum_{y=1}^{x} A(y)^2** (unnormalised mean square); Delta V = V~ - V; Z1 = closed form of s3 section 3 (incl. oscillating part); x = 1e7.

**P1: PARTIAL.** Delta V / (H^2 Z1), and the cross part 2 sum A A_b relative to the b-b part:

| H | 1 | 12 | 91 | 247 | 1835 | 13613 | 61192 | 166666 (x/60) | cross/bb | H* found | H* predicted |
|---|---|---|---|---|---|---|---|---|---|---|---|
| b0 = 0.9 | 14.9 | 1.92 | 1.10 | 1.04 | 1.006 | 0.994 | 0.967 | 0.923 | +0.006 | 100 | 1e2 |
| b0 = 0.75 | 14.9 | 1.95 | 1.14 | 1.08 | 1.040 | 0.990 | 0.912 | 0.826 | +0.06 | 5.2e3 | 5e3 |
| b0 = 0.6 | 17.7 | 2.29 | 1.41 | 1.33 | 1.21 | 1.01 | 0.81 | 0.67 | +0.50 | none <= x/60 (V~/V = 1.96 at x/60) | 1.5e5 |

- Holds within 10% for 150 <= H <= x/60 (b0 = 0.9) and 247 <= H <= 6.1e4 (b0 = 0.75); V/(H x log(x/H)) lies in [0.77, 0.91] for 1e2 <= H <= 1e5 (band 1.18 < 2).
- Three wrong pieces in s3, none tuned away: (i) **small H**: s3 omits the h = 0 diagonal H sum Lambda^2 1_odd b^2 ~ (log x - 1) H Z1, so the ratio is ~ 1 + 14.8/H; adding it gives 0.86-1.0 at all H for b0 = 0.9.
  (ii) **large H**: s3's own condition H|rho0| <= y/10 needs y >= 60H, i.e. at H = x/60 it holds only at y ~ x; the b-b part drops to 0.92 / 0.79 / 0.47.
  (iii) **the cross term is not <= 10% at b0 = 0.6**: the planted ordinate 6.0209 *is* the first true zero 1/2 + 6.0209i of L(s,chi_{-4}), so the true data carry a coherent -2y^{-1/2}cos(gamma log y) term; cross/bb ~ 4 x^{1/2-b0} = 0.80 / 0.071 / 0.0063 (observed 0.50 / 0.06 / 0.006).

**P2: CONFIRMED** (b0 = 0.9, x = 1e7). Delta C(h) = 0 exactly for odd h (one of n, n+h is even); positive for all even h <= 12.

| h | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|
| Delta C(h) | 1.268e6 | 1.268e6 | 2.521e6 | 1.312e6 | 1.681e6 | 2.573e6 |
| Delta C / (S(h) Z1) | 1.004 | 1.004 | 0.998 | 1.038 | 0.998 | 1.018 |
| linear cross part | -21 | 1.0e4 | -62 | 5.0e4 | -79 | 4.8e4 |

- Ratios Delta C(2):(4):(6) = 1 : 1.000 : 1.988; true C(2)/C(4) = -1.0065. Z1 = 9.57e5.
- Caveat: the linear cross term is ~ 1e4-5e4 for h = 0 mod 4, not <= 1e3 as s3 says. For 4 | h it is 2 sum_{n odd} Lambda(n)Lambda(n+h)chi(n)b(n), whose random-model size is ~ 2 log x sqrt(S Z1) ~ 3.6e4 (s3 dropped the log x); for h = 2 mod 4 it telescopes to b(n+h) - b(n) and is ~ 1e2. At b0 = 0.6 this cross term swamps the b-b part (ratios 1 : 1.49 : 1.96), so the pattern is a b0-dependent visibility statement.

**P3: CONFIRMED for true data and b0 in {0.75, 0.9}; PARTIAL at b0 = 0.6.** R(x) = x^{-2} sum_{y=x}^{2x-1} (F(floor(1.1y)) - F(y))^2, 16 log-spaced x in [1e5, 4.55e6].

| data | true | b0 = 0.6 | 0.75 | 0.9 |
|---|---|---|---|---|
| log-log slope of R (planted) | -0.030 | 0.068 | 0.460 | 0.782 |
| slope of b-part alone | - | 0.189 | 0.488 | 0.787 |
| predicted 2 b0 - 1 | 0 (\|s\| < 0.1) | 0.2 | 0.5 | 0.8 |

- R_true fluctuates in [0.15, 0.63] with no trend. At b0 = 0.6 the planted slope 0.068 is below the 0.1 threshold: this range is too short to separate 0 from 0.2 (the b-part alone has slope 0.19; top-half fit 0.24).

## O8 control checks

Script `o8_controls_check.py` (18 s, peak RSS 0.98 GB), data `o8_controls_results.json`; tests 13-17 in `tests/test_step5_shifted_corr.py`. Uncertified floats (mpmath 30 digits for L-values/roots). chi = chi_{-4}, x <= 1e7, h in {2,4,6}, b0 in {0.6, 0.75, 0.9}.
Computed: O8' f = chi * (mu_K n^{b0-1}) with mu_K := Dirichlet inverse of 1*chi (coefficients of 1/zeta_K, K = Q(i)); f, mu_F by multiplicative sieve from the s4 local tables, equal to the literal convolution / Dirichlet inverse to 6e-16 for n <= 2000 (and independently in the tests to n <= 1e4). O8: greedy S as in s4 §3(a).

**O8' (1) bounds: CONFIRMED.** max|f| = 1, max|mu_F| = 1 on n <= 1e6 (equality at f(1), mu_F(p) = 1 for p = 3 mod 4; min mu_F = -0.992 / -0.937 / -0.498); |Lambda_F| <= Lambda to 1e7.
**psi: CONFIRMED.** (psi_F - psi_chi)/x^{b0} at 1e7 = -1.6664 / -1.3332 / -1.1110 vs -1/b0 = -1.6667 / -1.3333 / -1.1111.
**(C_F - C_chi)/x^{b0} stable: PARTIAL.** s4's b0 = 0.75 numbers reproduced (h=2: 3.50 -> 3.54; h=4: -3.28 -> -3.41; h=6: 7.01 -> 7.03, x = 1e6 -> 1e7). h = 2, 6 move < 1% from 1e6 to 1e7 at every b0; **h = 4 drifts** monotonically from 1e5 to 1e7: -4.13 -> -4.35 (0.6), -3.11 -> -3.41 (0.75), -1.82 -> -2.27 (0.9, +10% per decade from 1e6). Order x^{b0} confirmed; a constant limit for h = 4 is not established at this range.
**Transfer bound: CONFIRMED** with slack: |C_F - C_chi| / (8 log^2(x+h) x^{b0}/b0) <= 0.005 at all x, h, b0 (0.0010-0.0025 at 1e7).
**Real-axis zero: CONFIRMED (genuine check; exact F known).** Smoothed sums S_N(sigma) = sum f(n) n^{-sigma} e^{-n/N}, N = 1e6, match L(sigma)/zeta_K(sigma+1-b0) to <= 3e-6 on sigma in [b0-0.08, b0+0.2]; sign change at b0 (S_N(b0) = 1.3e-6 / 1.6e-6 / 1.8e-6, shrinking ~ 1/N).

**O8 (2) greedy S: CONFIRMED.** max|#S - T1| = 1.0 (< 1); |S(1e7)| = 930 / 8094 / 74292; #S / (x^{b0}/(2 b0 log x)) = 1.13 / 1.10 / 1.08 at 1e7, decreasing slowly (1/log x correction). |Lambda_F| = |Lambda chi| exactly.
**psi: CONFIRMED.** -1.6679 / -1.3324 / -1.1102 at 1e7 (s4 numbers reproduced). **Transfer: CONFIRMED** (ratio <= 0.0055). **dC stable: CONFIRMED** to ~3% from 1e6 to 1e7 (h=2 at 1e7: 4.41 / 3.64 / 2.95 as in s4; h=6 at b0 = 0.6 moves 9.76 -> 8.36 from 1e5 to 1e6).
**D(f,chi)^2: PARTIAL.** s4's 0.62 / 0.85 / 1.39 are the **partial sums at x = 1e7** (0.6202 / 0.8455 / 1.3905; at 1e5: 0.619 / 0.834 / 1.304). Tail estimate E1((1-b0) log x) gives limits ~0.620 / 0.849 / **1.475**: for b0 = 0.9 the quoted 1.39 is not D(f,chi;inf)^2.
**Real-axis zero (heuristic): sign change VISIBLE.** For sigma > b0 the Euler product L(sigma) prod_{p in S} (1-p^{-sigma})/(1+p^{-sigma}) with the E1(a log x) tail matches S_N to < 0.7% (sigma >= b0+0.05; at b0+0.02 within 0.1-2.2%, S_N still converging). S_N(sigma) < 0 for sigma = b0 - 0.02..0.08 and S_N(b0) = 2e-5 / 6.6e-4 / 1.2e-3 (N = 1e6, shrinking with N): linear crossing at b0 - 0.0006 (0.9), within 4e-4 of b0 (0.75). Below b0 S_N is not N-converged for b0 >= 0.75 (e.g. -0.180, -0.184, -0.186 at sigma = 0.82, N = 1e5, 3e5, 1e6), consistent with the uncontrolled e^G.

**O8'' (3): CONFIRMED.** Real roots beta0(d) = 0.69424 (= log2 phi to 1e-16), 0.87915, 0.94678, 0.97523, 0.99713 (d = 2,3,4,5,8). |F_d(beta0 + 2 pi i k/log 2)| <= 2e-30 for k = 0,1,2 with |L| in [0.43, 1.60] there (the zero is from P_d). Other roots of P_d have |X| >= 1.056, so their zeros have Re s <= -0.078. f_d = chi * c_d (literal convolution, n <= 2e4): periodic mod 2^{d+2}, not mod 2^{d+1}, period sum 0, max|f_d| = 1.
