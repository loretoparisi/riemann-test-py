# P4 numerics: pretentious distance for chi_{-4}(n) n^{-it} (uncertified floats)

Evidence, not proof. The prime sums are IEEE doubles and the L-values come from mpmath at dps=20.
Script: `pretentious_numerics.py` (about 52 s, under 1 GB). Data: `pretentious_results.json`.
Tests: `tests/test_step5_pretentious.py` (9 tests, under 1 s).

Definitions:

- D^2(x,t) = sum_{p<=x} (1 - chi(p) cos(t log p))/p, with f(n) = chi_{-4}(n) n^{-it}.
- The term at p = 2 contributes 1/2.
- t-grid: 2116 points on [0,60]. The step is 0.05 in general and 0.01 within +-0.3 of each of the first 15 zero ordinates.

## Zero ordinates of L(s, chi_{-4})

Found as sign changes of Z(t) = e^{i theta} L(1/2+it), with theta = (t/2) log(4/pi) + Im log Gamma(3/4+it/2).
The first 15 ordinates are:

6.020949, 10.243770, 12.988098, 16.342607, 18.291993, 21.450611, 23.278377,
25.728756, 28.359634, 29.656384, 32.592187, 34.199958, 36.142880, 38.511923, 40.322674.

These match PARI `lfunzeros` (6.0209489...).

## 1–2. D^2 and the Halasz-type relation

diff(t) = D^2(x,t) - (log log x - log|L(1 + 1/log x + it)|)

| x | loglog x | sum 1/p - loglog x | D^2(x,0) | D^2(x,gamma_1) | mean diff | max\|diff-mean\| | std diff |
|---|---|---|---|---|---|---|---|
| 1e4 | 2.2203 | 0.2627 | 2.8167 | 3.270 | 0.2909 | 0.1646 | 0.0675 |
| 1e5 | 2.4435 | 0.2618 | 3.0399 | 3.494 | 0.2843 | 0.1432 | 0.0604 |
| 1e6 | 2.6258 | 0.2615 | 3.2223 | 3.676 | 0.2801 | 0.1286 | 0.0559 |
| 1e7 | 2.7799 | 0.2615 | 3.3764 | 3.830 | 0.2771 | 0.1232 | 0.0530 |

- **The O(1) term is confirmed.** The mean of diff is close to the Mertens constant M = 0.2615, plus the prime-power and 1/log x corrections.
- The spread max|diff - mean| over t in [0,60] is at most 0.165 and decreases with x.
- What is left is Re sum_{k>=2} chi(p)^k p^{-k(1+it)}/k, which depends on t.
- At each zero ordinate, D^2(x,gamma) - log log x is the same at every x to within 0.001:
  - 1.050 at gamma_1;
  - it ranges from 0.36 to 1.05 across the 15 ordinates.
- At the ordinates, D^2 is *above* the typical value, because |L(1+i gamma)| tends to be small there. This is a fixed constant, not a signal that grows with x.

## 3. Planted off-line zero (analytic model term)

- Planted shift: s_beta(x) = x^{beta-1}/((1-beta) log x).
- Natural fluctuation: the std of D^2(x,.) on [gamma_1 - 1, gamma_1 + 1] is 0.231 at every x. This is deterministic t-structure coming from -log|L(1+it)|.
- The Halasz residual spread (0.12–0.16) is a second yardstick.
- For comparison, the critical-zero scale x^{-1/2} goes from 1e-2 (x = 1e4) to 3.2e-4 (x = 1e7).

| x | beta=0.6 shift (ratio to std) | 0.75 | 0.9 | 0.99 |
|---|---|---|---|---|
| 1e4 | 6.8e-3 (0.030) | 4.3e-2 (0.19) | 0.43 (1.87) | 9.90 (42.8) |
| 1e5 | 2.2e-3 (0.009) | 1.9e-2 (0.085) | 0.27 (1.19) | 7.74 (33.5) |
| 1e6 | 7.2e-4 (0.003) | 9.2e-3 (0.040) | 0.18 (0.79) | 6.30 (27.2) |
| 1e7 | 2.5e-4 (0.001) | 4.4e-3 (0.019) | 0.12 (0.54) | 5.28 (22.8) |

Asymptotic values of s_beta (analytic):

| beta | x=1e10 | 1e20 | 1e50 | 1e100 | 1e1000 |
|---|---|---|---|---|---|
| 0.6 | 1.1e-5 | 5.4e-10 | 2e-22 | 1e-42 | 0 |
| 0.75 | 5.5e-4 | 8.7e-7 | 1e-14 | 2e-27 | 2e-253 |
| 0.9 | 4.3e-2 | 2.2e-3 | 8.7e-7 | 4.3e-12 | 4e-103 |
| 0.99 | 3.45 | 1.37 | 0.27 | 4.3e-2 | 4.3e-12 |

Reading:

1. Zeros with beta <= 0.75 are invisible at every x that can be computed. The shift is at most 0.19 of the natural fluctuation, and at most 0.02 at x = 1e7.
2. Zeros with beta near 1 give a large shift at small x. That is only because x^{beta-1} is still close to 1. For every fixed beta < 1, s_beta(x) -> 0 as x -> infinity.
3. So D(x) -> infinity, and lim inf / lim sup statements about D^2 - log log x, cannot see a zero with beta < 1. The limit D^2 - log log x -> M - log|L(1+it)| + (prime powers) is finite whatever zeros L has off the 1-line.
4. A true zero at beta + i gamma would not show up as an anomaly against the Halasz relation either. It would already be contained in log|L(1+1/log x+it)|, which stays bounded away from -infinity when beta < 1.
5. Pretentious distance only feels zeros whose distance to the 1-line shrinks with x, at a rate of about 1/log x. That is zero-free-region or Siegel-type information, not beta < 1 versus beta = 1/2.

## 4. Growth like log log x; classical n^{it} bound

For f = chi_{-4}(n) n^{-it}:

| x | min_{t in [1,60]} D^2 (argmin t) | / loglog x | D^2 min - loglog x | max_{t>=1} D^2 |
|---|---|---|---|---|
| 1e4 | 1.8838 (43.35) | 0.848 | -0.337 | 3.272 |
| 1e5 | 2.1054 (43.35) | 0.862 | -0.338 | 3.495 |
| 1e6 | 2.2873 (43.35) | 0.871 | -0.339 | 3.677 |
| 1e7 | 2.4415 (43.35) | 0.878 | -0.338 | 3.832 |

- The minimum of D^2 over t equals log log x - 0.338 at every x: an additive O(1) gap that does not depend on x.
- This is consistent with D^2 ~ log log x uniformly for t in [1,60]. The ratio min D^2 / log log x tends to 1 slowly.

For f = n^{it}, compared with log(1+|t| log x):

- The gap stays in [-0.46, 0.49] for t in [0.05, 1], at every x. So the bound "D^2 >= log(1+|t| log x) - C" holds there with C of about 0.5.
- The gap is not uniform up to t = 60: its minimum is -4.34, about -log t. For large t the correct form is D^2 = log log x - log|zeta(1+it)| + O(1).
- The Halasz spread for zeta is at most 0.44.

## Bottom line

For fixed t, D^2(x,t) = log log x + c(t) + o(1), where c(t) = M - log|L(1+it)| + (bounded prime-power terms). This was checked to about 1e-3 on the recorded range.

Zeros with beta < 1 enter D^2 only through c(t), which is finite. The model shift is x^{beta-1}/((1-beta) log x) -> 0. So the pretentious distance is blind to zeros with beta < 1 that stay away from Re s = 1.
