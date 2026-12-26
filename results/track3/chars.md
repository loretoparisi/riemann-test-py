# Track 3 chars: Pick / CM / log-convexity of C(alpha), true characters (numerical evidence, not proof)

Driver `riemann_lab/t3_chars.py` (batches A + B). Node sets: u = -log(alpha - 3/4) grids on [lo, 0.99], lo in {0.751, 0.76, 0.78, 0.82}, n in {4, 6, 8} plus n = 10 for lo in {0.78, 0.82}; Y = 15, n_gl = 24 (check n_gl = 32, Y = 55), dyadic nodes (exact midpoints). Error model (module docstring): per-value R = |C32 - C24|/C + eps_Y + 5e-15 + K eps (1/(alpha-3/4) + [chi]/(1-alpha)), K >= 4 calibrated on mpmath at alpha = 0.751, 0.78, 0.9, 0.99 (the double integrand is ill-conditioned near 3/4: chi5_1 is off by 1.4e-12 at 0.751); Pick err = n max|dS| (Weyl) + 2 n eps lambda_max. No node set is negative beyond error; inconclusive = |lambda_min| below its error bar (only sets with cond >= 2e12).

| label | node sets | min scaled lambda_min (err; n, lo) | verdict counts | CM k=1..4 all >= 0? | min pair defect | max rel C error: vs mpmath (error model) |
|---|---|---|---|---|---|---|
| zeta | 14 | -5.80e-16 (err 4.1e-13; n=10, lo=0.82) | PSD within error: 8, inconclusive: 6 | yes (k=1..4) | 2.80e-05 | 2.7e-15 (model 9.0e-13) |
| chi4 | 14 | -8.90e-15 (err 2.5e-12; n=10, lo=0.82) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 3.05e-05 | 2.5e-13 (model 9.2e-13) |
| chi3_1 | 14 | -1.20e-14 (err 3.6e-12; n=10, lo=0.82) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 2.96e-05 | 1.2e-14 (model 1.4e-12) |
| chi5_2 | 14 | 3.20e-15 (err 2.1e-12; n=10, lo=0.78) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 6.78e-05 | 1.3e-14 (model 9.1e-13) |
| chi5_1 | 14 | 5.65e-15 (err 6.0e-12; n=10, lo=0.82) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 8.37e-05 | 1.4e-12 (model 2.9e-12) |
| chi7_2 | 14 | -6.94e-15 (err 2.8e-12; n=10, lo=0.82) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 6.83e-05 | 1.4e-13 (model 1.2e-12) |
| chi7_3 | 14 | 5.19e-15 (err 2.1e-12; n=10, lo=0.82) | PSD within error: 13, inconclusive: 1 | yes (k=1..4) | 1.78e-04 | 3.3e-13 (model 9.1e-13) |
| chi8a | 14 | -5.53e-15 (err 2.4e-12; n=10, lo=0.82) | PSD within error: 11, inconclusive: 3 | yes (k=1..4) | 6.70e-05 | 3.8e-14 (model 9.1e-13) |

## zeta: the earlier "negative beyond error" was a midpoint-rounding artefact

| span, n | rounded midpoints | exact midpoints (err) | all-mpmath (dps 25) | max rel C dev double vs mp |
|---|---|---|---|---|
| [0.78, 0.99], 10 | -1.878e-13 | -3.71e-16 (2.8e-13) | 1.209e-18 | 2.8e-15 |
| [0.82, 0.99], 8 | -1.349e-13 | 2.01e-16 (2.1e-13) | 2.512e-18 | 2.4e-15 |
| [0.82, 0.99], 10 | -1.095e-13 | -2.24e-15 (2.6e-13) | 3.301e-22 | 2.2e-15 |

Batch C (chi8b, chi11_5, chi13_1, chi13_6) is reported separately by `t3_chars_c.py` (chars_C.md).
