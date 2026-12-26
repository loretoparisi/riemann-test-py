# Track 3 cross-check: independent mpmath counterterm vs t3_pick (numerical evidence only)

mpmath dps 22, tanh-sinh on [-20, 20] split at our own zero ordinates (Hardy-Z sign changes) with graded breakpoints; 1/L(1) by digamma; L values cross-checked with Arb.

| label | #alphas | max rel diff vs t3_pick.counterterm | max quad err (rel) | max tail |y|>Y (rel) |
|---|---|---|---|---|
| chi4 | 27 | 2.49e-13 | 6.1e-23 | 9.8e-28 |
| zeta | 6 | 2.67e-15 | 3.4e-24 | 3.4e-29 |
| chi3_1 | 6 | 1.97e-14 | 1.8e-23 | 4.6e-28 |

Per-value rows (C_mp, rel diff):

- chi4 alpha=0.751000: C = 0.1645981999150989528, rel diff 2.5e-13, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- chi4 alpha=0.755000: C = 0.13031680255549751355, rel diff 6.4e-15
- chi4 alpha=0.757900: C = 0.12641336978666950758, rel diff 7.7e-15
- chi4 alpha=0.760000: C = 0.12469105232427926065, rel diff 1.2e-15
- chi4 alpha=0.760799: C = 0.12414940998925698971, rel diff 9.7e-15
- chi4 alpha=0.764162: C = 0.12225659479489735392, rel diff 1.4e-14
- chi4 alpha=0.767062: C = 0.12092285306127283941, rel diff 2.4e-14
- chi4 alpha=0.773324: C = 0.11849588054417927004, rel diff 1.5e-14
- chi4 alpha=0.777688: C = 0.11700468191733476557, rel diff 1.6e-14
- chi4 alpha=0.780588: C = 0.11606952905680252498, rel diff 9.9e-15
- chi4 alpha=0.786850: C = 0.11415667923297084389, rel diff 1.1e-14
- chi4 alpha=0.800000: C = 0.11046061127304629621, rel diff 1.1e-14
- chi4 alpha=0.800377: C = 0.11035960938874448841, rel diff 1.0e-14
- chi4 alpha=0.806902: C = 0.10864448854760149786, rel diff 1.5e-14
- chi4 alpha=0.809802: C = 0.10790226435408904255, rel diff 2.9e-14
- chi4 alpha=0.816065: C = 0.10633693394843383336, rel diff 1.3e-15
- chi4 alpha=0.829591: C = 0.10311410327641897408, rel diff 7.8e-15
- chi4 alpha=0.850000: C = 0.098606058859187740123, rel diff 8.3e-15
- chi4 alpha=0.858805: C = 0.096778607425862095887, rel diff 2.9e-16
- chi4 alpha=0.870000: C = 0.094548701409471986744, rel diff 2.2e-15
- chi4 alpha=0.872900: C = 0.093987521078678523518, rel diff 5.9e-16
- chi4 alpha=0.879162: C = 0.092797643352601376671, rel diff 1.6e-15
- chi4 alpha=0.892688: C = 0.090327371418598699842, rel diff 7.1e-15
- chi4 alpha=0.900000: C = 0.089046392708292560583, rel diff 4.2e-15, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- chi4 alpha=0.921902: C = 0.085423468378347836293, rel diff 5.4e-15
- chi4 alpha=0.985000: C = 0.076575615262681619504, rel diff 7.4e-15
- chi4 alpha=0.990000: C = 0.075964539689005078564, rel diff 2.0e-14
- zeta alpha=0.751000: C = 1.2481135693927450908, rel diff 2.7e-15, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- zeta alpha=0.760000: C = 1.2228697798268379302, rel diff 2.5e-15
- zeta alpha=0.800000: C = 1.1205315482032676552, rel diff 9.9e-16
- zeta alpha=0.850000: C = 1.0124962837578113346, rel diff 6.6e-16
- zeta alpha=0.900000: C = 0.92296533485182438189, rel diff 2.4e-16, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- zeta alpha=0.990000: C = 0.79913290658240554113, rel diff 5.6e-16
- chi3_1 alpha=0.751000: C = 0.43940150382262138632, rel diff 2.9e-15, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- chi3_1 alpha=0.760000: C = 0.42903021179823883412, rel diff 2.0e-14
- chi3_1 alpha=0.800000: C = 0.39391268672760760378, rel diff 2.0e-14
- chi3_1 alpha=0.850000: C = 0.35728709594614517657, rel diff 3.0e-15
- chi3_1 alpha=0.900000: C = 0.3271871108858678236, rel diff 1.2e-14, |C(Y=16)-C(Y=20)|/C < 1e-16 (double resolution)
- chi3_1 alpha=0.990000: C = 0.28598745489712650216, rel diff 4.7e-15

## chi4 6-node Pick matrix (u-nodes on [0.755, 0.985], all 21 node/midpoint values recomputed)

- scaled lambda_min, mpmath values, dps 25: 1.38133339877265e-5
- scaled lambda_min, double eigvalsh of t3_pick double values: 1.381333e-05
- scaled lambda_min, double eigvalsh of mpmath values: 1.381333e-05
- t3_pick.lambda_min: 1.381333e-05; relative difference double vs dps 25: 5.0e-10

## L values: mpmath vs Arb (python-flint); PARI/GP not installed on this box

- chi4 w = 0.7-3i: rel diff 0.0e+00
- chi3_1 w = 0.55+14.5i: rel diff 0.0e+00
- zeta w = 0.6+20i: rel diff 0.0e+00
- chi4 w = 0.502-30i: rel diff 0.0e+00
- L(1) digamma vs closed form: chi4 0.0, chi3_1 0.0

Nothing here proves GRH.
