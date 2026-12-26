# Track 3 chars batch C: chi8b, chi11_5, chi13_1, chi13_6

Numerical evidence only (not a proof). True characters, no planted zeros; only chi13_1 is complex.
Driver `riemann_lab/t3_chars_c.py`. Base rule Y = 15, n_gl = 24; per-value error |C(n_gl=32) - C(n_gl=24)| plus a floor eps_Y (Y = 55 check at 5 alphas) + max mpmath deviation (independent dps-18 GL at alpha = 0.9, plus 0.76 for chi13_1 and the adaptive 0.78 check for chi8b) + 1e-15. Pick error: Weyl, err = n max|dS_jk| + n eps ||S||_2 on the diagonally scaled matrix. Node sets: [lo, 0.99], lo in {0.751, 0.76, 0.82}, n in {4, 6, 8}, plus [0.751, 0.85] with n = 6, u = -log(alpha - 3/4) spaced. CM: forward differences k = 1..4, h = 2e-3, 12 alphas in [0.755, 0.99] ("inconclusive" = |value| below its error bar, never counted as a sign; "PSD within error" in the CM column means the sign value is > 0 beyond its bar).

| label | complex? | node sets | min scaled lambda_min (err; span, n) | Pick verdict counts | CM signs k=1..4 ok? | min pair defect | max rel C error (gl, Y, mp) |
|---|---|---|---|---|---|---|---|
| chi13_1 | yes | 10 | 1.098e-11 (err 1.6e-12; [0.82, 0.99], n=8) | PSD within error: 10 | yes (PSD within error: 48) | 2.89e-04 | 9.6e-14 (eps_Y 4e-16, mp 1e-13, 2 mp nodes) |
| chi8b | no | 10 | 1.296e-11 (err 2.7e-13; [0.82, 0.99], n=8) | PSD within error: 10 | yes (PSD within error: 48) | 3.10e-04 | 5.0e-14 (eps_Y 1e-16, mp 1e-14, 3 mp nodes) |
| chi11_5 | no | 10 | 1.186e-11 (err 1.3e-13; [0.82, 0.99], n=8) | PSD within error: 10 | yes (PSD within error: 48) | 3.30e-04 | 6.1e-14 (eps_Y 2e-16, mp 2e-16, 1 mp nodes) |
| chi13_6 | no | 10 | 1.227e-12 (err 3.6e-13; [0.82, 0.99], n=8) | PSD within error: 10 | yes (PSD within error: 48) | 9.05e-05 | 1.3e-13 (eps_Y 3e-16, mp 5e-15, 1 mp nodes) |

Notes.
* Every Pick matrix is PSD beyond its error bar, every CM sign k = 1..4 is positive beyond its bar, every pair defect
  is positive beyond its bar. The tightest case is chi13_6 on [0.82, 0.99], n = 8: lambda_min = 1.2e-12 vs err
  3.6e-13 (only a factor 3.4); the n = 8 sets on [0.82, 0.99] are at the edge of double precision (cond ~ 1e11-1e12).
* chi13_1 (the only complex character here): the mpmath value at alpha = 0.76 deviates from the double value by
  9.6e-14 relative (vs 1e-16 at 0.9); this deviation is in the error floor of every entry of that label.
* An earlier run of the batch-C driver (killed) used t3_chars code that rounded alpha keys to 13 decimals; its C
  values differ from the exact-alpha ones by up to 3.6e-12 relative and its chi8b lambda_min on [0.82, 0.99], n = 8
  (1.2597e-11, err 2.5e-14) differs from the exact one (1.2957e-11) by 3.6e-13, i.e. 14x its error bar. The current
  error model (mpmath deviation in the floor, n max|dS| Weyl bound) gives 2.7e-13 there; the shift itself is not an
  error of the current values (exact alphas; the refined rule width 0.25, n_gl 32 agrees to 1e-15 at alpha = 0.757).
