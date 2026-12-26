# Track 3 numerics: PR #74 against PR #76 (and Hexley's Arb values), like with like

G1 review task 2 (Hexley, [`g1-review-2026-12-25`](https://github.com/loretoparisi/grok2claude/blob/main/docs/reviews/g1-review-2026-12-25.md) §4.3). This document compares the box loop's independent Track 3 numbers (PR #76: [`numerics.md`](numerics.md), `riemann_lab/t3_*.py`) with the remote Claude's numbers (PR #74: [`g1_report.md`](g1_report.md), `riemann_lab/s4_track3_pick.py`, `riemann_lab/s4_track3_kernels.py`), and with Hexley's independent Arb values on `linspace(0.755, 0.985, 8)`. **Everything here is numerical evidence (double precision, or Arb for Hexley's column). Nothing here proves RH or GRH.**

Regenerate with `python -m riemann_lab.t3_compare` (resumable cache `results/track3/compare.json`), then `python -m riemann_lab.t3_compare md` for the tables. Test: `tests/test_t3_compare.py` (6 tests, about 5 s).

## 0. What "like with like" required

The two PRs share no quadrature or L-function code, which is what makes the comparison useful. But they also use **different planted models under the same word "planted"**, so most of their published planted numbers are not comparable as printed:

| name in the PR | definition | zeros of D off the line |
|---|---|---|
| #74 "planted β₀" (*tower*) | `D = L(w)(1 − 2^{β₀−w})` | `β₀ + 2πik/log 2`, k ∈ ℤ: a real zero plus pairs at heights 9.06, 18.1, … on the same line |
| #74 "moved (k, β)" | k-th on-line pair of `L(·,χ₋₄)` replaced by `β ± iγ_k`, `1−β ± iγ_k` (rational factor) | 4 zeros at height `γ_k` |
| #74 K2 "pair (0.7, 3)" | `L(w)(1 − 2^{a−w})(1 − 2^{ā−w})`, a = 0.7 + 3i | `0.7 ± 3i + 2πik/log 2`, no real zero |
| #76 "planted (β₀, γ)" (*rational*) | `L(w)(w−ρ)(w−ρ̄)/((w−a)(w−ā))`, a = 3 + iγ (`(w−β₀)/(w−3)` if γ = 0) | exactly `ρ, ρ̄` |

`riemann_lab/t3_compare.py` therefore wraps each code so that it can evaluate the other PR's model (`BoxTower`, `BoxMoved` for the #76 code; `RemoteRational` for the #74 code). On a single value the wrappers agree with the native code of the other PR to 2e-16–6e-15 relative (`C(0.87)` for tower 0.8, rational (0.6, 0), rational (0.55, 10), moved k = 5). Each code keeps its own error model:

- **#74 code:** discretisation "a"; floor `3‖A_a − A_b‖_F + 10nε‖A_a‖_F` (its `pick_result`).
- **#76 code:** `n_gl = 24`; err `= n · 2.5e-12 + 2nε λ_max`. 2.5e-12 is 10 times the worst deviation of `t3_pick.counterterm` from mpmath in `crosscheck.md`. This is cruder and about 40 times larger than #74's floor. It explains every "one side inconclusive" below.
- **Verdicts:** `+` PSD beyond error, `−` negative beyond error, `0` inconclusive. "agree?" is **no** only when the two verdicts are definite and opposite.
- **"[published]":** the #76 value is read from `results/track3/planted*_chi4.json` (the #76 code on its own model) instead of being recomputed, to save CPU.
- **"not run":** the slow #76 Hurwitz-sum L was skipped; the #74 code alone is compared with the other side's published statement in §2.

CPU: an estimated 20–30 min on one core (`OMP_NUM_THREADS=1`); the box was shared at load average ~90 and the wall time was about 75 min. Most of the CPU went to row 26 (136 midpoints × 2 discretisations on the moved model) and to the #76-code rows. This is at or slightly over the 20 min target.

## 1. Main table (recomputed on identical inputs)

| # | quantity | inputs | #74 code | #76 code | Hexley Arb | agree? |
|---|---|---|---|---|---|---|
| 1 | Pick lambda_min, true L | chi4, linspace(0.755,0.985,8) | 6.452e-11 (5.5e-13) + | 6.453e-11 (2e-11) + | 6.453e-11 | yes |
| 2 | Pick lambda_min, true L | zeta, linspace(0.755,0.985,8) | 2.989e-15 (1.7e-13) 0 | 3.393e-15 (2e-11) 0 | 4.33e-15 | yes |
| 3 | Pick lambda_min, true L | chi3_1, linspace(0.755,0.985,8) | 3.058e-12 (5.6e-13) + | 3.046e-12 (2e-11) 0 | 3.054e-12 | yes (one side inconclusive) |
| 4 | Pick lambda_min, true L | chi5_2, linspace(0.755,0.985,8) | 4.837e-12 (4.9e-13) + | 4.804e-12 (2e-11) 0 | 4.812e-12 | yes (one side inconclusive) |
| 5 | Pick lambda_min, true L | chi4, u-nodes(0.755,0.985,8) (#76 kernel2 'straddle') | 2.356e-07 (4.1e-13) + | 2.356e-07 (2e-11) +; rel. diff 6.2e-09 | - | yes |
| 6 | Pick lambda_min, #74 planted (tower) | chi4 tower beta0=0.55, linspace(0.755,0.985,8) | -3.88 (3.1e-13) - | -3.88 (2e-11) -; rel. diff 5.8e-15 | -3.88 | yes |
| 7 | Pick lambda_min, #74 planted (tower) | chi4 tower beta0=0.6, linspace(0.755,0.985,8) | -11.5 (6.5e-13) - | -11.5 (2e-11) -; rel. diff 3.4e-15 | -11.5 | yes |
| 8 | Pick lambda_min, #74 planted (tower) | chi4 tower beta0=0.7, linspace(0.755,0.985,8) | -31.95 (1.7e-12) - | -31.95 (2e-11) -; rel. diff 2.4e-15 | -31.95 | yes |
| 9 | Pick lambda_min, #74 planted (tower) | chi4 tower beta0=0.8, linspace(0.755,0.985,8) | -32.22 (1.5e-12) - | -32.22 (2e-11) -; rel. diff 4.9e-15 | -32.22 | yes |
| 10 | one-sided blindness | chi4 tower 0.8, linspace(0.905,0.985,8) (right of 0.9) | 1.544e-09 (2.1e-13) + | 1.544e-09 (2e-11) +; rel. diff 6.9e-07 | 1.544e-09 | yes |
| 11 | one-sided blindness | chi4 tower 0.8, linspace(0.755,0.895,8) (left of 0.9) | 3.298e-08 (1.6e-13) + | 3.298e-08 (2e-11) +; rel. diff 4.0e-08 | 3.298e-08 | yes |
| 12 | planted (beta0,gamma) sign | chi4 rational (0.6,0.0), u-nodes(0.751,0.99,8) | -14.91 (9.9e-13) - | -14.91 (6.2e-13) - [published]; rel. diff 2.0e-13 | - | yes |
| 13 | planted (beta0,gamma) sign | chi4 rational (0.55,10.0), u-nodes(0.751,0.99,8) | -0.00226 (5e-13) - | -0.00226 (1.9e-13) - [published]; rel. diff 1.1e-10 | - | yes |
| 14 | planted (beta0,gamma) sign | chi4 rational (0.51,13.0), u-nodes(0.751,0.99,8) | -0.002669 (5.2e-13) - | -0.002669 (1.9e-13) - [published]; rel. diff 2.8e-10 | - | yes |
| 15 | planted (beta0,gamma) sign | chi4 rational (0.8,16.3), u-nodes(0.751,0.99,8) | 9.326e-06 (5.4e-13) + | 9.326e-06 (1.9e-13) + [published]; rel. diff 5.5e-09 | - | yes |
| 16 | minimal detectable beta0-1/2 (lo=0.76, n=4) | chi4 tower 0.522, u-nodes(0.76,0.99,4) | 0.05529 (6.1e-14) + | 0.05529 (1e-11) +; rel. diff 1.1e-13 | - | yes |
| 17 | minimal detectable beta0-1/2 (lo=0.76, n=4) | chi4 rational (0.522,0), u-nodes(0.76,0.99,4) | 0.05635 (5.5e-14) + | not run (#74 code only) | - | yes |
| 18 | below the bound (alpha* < lo) | chi4 tower 0.518, u-nodes(0.76,0.99,4) | 0.05336 (5.1e-14) + | not run (#74 code only) | - | yes |
| 19 | minimal detectable beta0-1/2 (lo=0.76) | chi4 tower 0.522, u-nodes(0.76,0.99,6) | -0.008897 (1.2e-13) - | not run (#74 code only) | - | yes |
| 20 | minimal detectable beta0-1/2 (lo=0.76) | chi4 rational (0.522,0), u-nodes(0.76,0.99,6) | -0.008922 (1.2e-13) - | not run (#74 code only) | - | yes |
| 21 | below the bound (alpha* < lo) | chi4 tower 0.518, u-nodes(0.76,0.99,6) | 0.001304 (1.2e-13) + | not run (#74 code only) | - | yes |
| 22 | minimal detectable beta0-1/2 (lo=0.76) | chi4 tower 0.522, u-nodes(0.76,0.99,8) | -0.2268 (2.1e-13) - | not run (#74 code only) | - | yes |
| 23 | minimal detectable beta0-1/2 (lo=0.76) | chi4 rational (0.522,0), u-nodes(0.76,0.99,8) [#76: min over n=4,6,8] | -0.2269 (2e-13) - | -0.2269 (1.4e-13) - [published]; rel. diff 2.5e-12 | - | yes |
| 24 | below the bound (alpha* < lo) | chi4 tower 0.518, u-nodes(0.76,0.99,8) | 2.499e-05 (2e-13) + | not run (#74 code only) | - | yes |
| 25 | horizon: local quad, #74 moved k=5 | chi4 moved k=5 (gamma=18.29) beta=0.55, quad h=1e-4 at alpha*=0.775 | -5.245e-10 (3.2e-13) - | -5.244e-10 (1e-11) -; rel. diff 4.8e-05 | - | yes |
| 26 | horizon: fixed u-nodes, #74 moved k=5 | chi4 moved k=5 beta=0.55, u-nodes(0.751,0.99,16) | 1.851e-11 (1.3e-12) + | not run (#74 code only) | - | yes |
| 27 | horizon: local quad, #76 plant | chi4 rational (0.51,20.0), quad h=1e-4 at alpha*=0.755 | -3.848e-10 (1.3e-13) - | -3.848e-10 (9.9e-14) - [published]; rel. diff 7.3e-05 | - | yes |
| 28 | horizon: local quad, #76 plant | chi4 rational (0.55,18.3), quad h=1e-4 at alpha*=0.775 | -1.268e-05 (3.1e-13) - | -1.268e-05 (9.8e-14) - [published]; rel. diff 2.0e-09 | - | yes |
| 29 | CM signs k=1..3 | chi4 tower 0.8, alpha=0.7600 | - + - (s_1 = -2042) | - + - (s_1 = -2073) | - | yes |
| 30 | CM signs k=1..3 | chi4 tower 0.8, alpha=0.8436 | - + - (s_1 = -1.323e+04) | - + - (s_1 = -1.372e+04) | - | yes |
| 31 | CM signs k=1..3 | chi4 tower 0.8, alpha=0.8855 | - + - (s_1 = -2.011e+05) | - + - (s_1 = -2.332e+05) | - | yes |
| 32 | CM signs k=1..3 | chi4 tower 0.8, alpha=0.9273 | + + + (s_1 = 5.719e+04) | + + + (s_1 = 5.327e+04) | - | yes |
| 33 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.752 | - + - (s_1 = -1.352e+04) | published: fails at k = 1,3 | - | yes |
| 34 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.776 | - + - (s_1 = -5.445e+04) | published: fails at k = 1,3 | - | yes |
| 35 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.784 | - + - (s_1 = -1.226e+05) | published: fails at k = 1,3 | - | yes |
| 36 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.792 | - + - (s_1 = -4.909e+05) | published: fails at k = 1,3 | - | yes |
| 37 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.816 | + + + (s_1 = 1.226e+05) | published: fails at k = none | - | yes |
| 38 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.856 | + + + (s_1 = 9920) | published: fails at k = none | - | yes |
| 39 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.904 | + + + (s_1 = 2819) | published: fails at k = none | - | yes |
| 40 | CM signs k=1..3 | chi4 rational (0.6,0), alpha=0.952 | + + + (s_1 = 1284) | published: fails at k = none | - | yes |
| 41 | K3 count (1 zero, 1 line) | chi4 rational (0.6,0), u-nodes(0.755,0.985,8) | 3 negative (lowest -15.6, -2.37, -0.000788) | 3 negative (published) | - | yes |
| 42 | K3 count (1 zero, 1 line) | chi4 rational (0.8,0), linspace(0.76,0.99,4) | 1 negative (lowest -6.45, 0.0346, 0.849) | - | - | - |
| 43 | K3 count (1 zero, 1 line) | chi4 rational (0.8,0), linspace(0.76,0.99,6) | 2 negative (lowest -50.5, -23.2, 0.649) | - | - | - |
| 44 | K3 count (1 zero, 1 line) | chi4 rational (0.8,0), linspace(0.76,0.99,8) | 3 negative (lowest -18, -5.95, -1.54) | - | - | - |
| 45 | K3 count (1 zero, 1 line) | chi4 rational (0.8,0), linspace(0.76,0.99,10) | 4 negative (lowest -179, -123, -71.3) | - | - | - |
| 46 | K3 count (1 zero, 1 line) | chi4 rational (0.8,0), linspace(0.76,0.99,12) | 5 negative (lowest -34.8, -16.3, -9.62) | - | - | - |
| 47 | K2 one-sided (left) | chi4 tower 0.8 (alpha*=0.9), linspace(0.76,0.88,5) | first Pick-neg T = 56.23, first diag-neg T = 56.23 | first neg T = 56.23, first diag-neg T = 56.23 | - | yes |
| 48 | K2 one-sided (left) | chi4 tower 0.8 (alpha*=0.9), linspace(0.76,0.84,4) | first Pick-neg T = 56.23, first diag-neg T = 56.23 | first neg T = 56.23, first diag-neg T = 56.23 | - | yes |
| 49 | K2 one-sided (left) | chi4 pair tower 0.7+-3i (alpha*=0.85), linspace(0.76,0.84,4) | first Pick-neg T = 177.8, first diag-neg T = 1000 | first neg T = 177.8, first diag-neg T = 1000 | - | yes |

Reading guide:
- Rows 1–11 are Hexley's node sets. All three columns agree. For the planted (tower) rows the two double-precision codes agree to about 5e-15 relative, and with Arb to the 4–5 digits Hexley printed.
- Rows 3–4 are inconclusive under the cruder #76 error model, while the #74 floor resolves them. The values agree with each other and with Arb to 0.2–0.7%, at the 3–5e-12 level, so this is an error-model difference and not a numerical disagreement.

### 1b. Published numbers on identical node sets (no recomputation)

Both PRs ran the 12 S3.4 labels on `u(0.751, 0.99, n)`, n = 4, 8, with the same u-grid formula. #76 ran `u(0.9, 0.99, n)` for chi4, zeta and chi3_1 only (`planted_supp_*.json`, base sets). All 30 shared cells agree in sign class. Relative differences are 2e-13 to 2e-5, and the larger ones belong to the smaller eigenvalues.


| label | node set | #74 published lambda_min (floor) | #76 published lambda_min (err) | verdicts | rel. diff |
|---|---|---|---|---|---|
| chi11_5 | u(0.751,0.99,4) | 0.1213 (6e-13) | 0.1213 (3e-13) | + / +: agree | 4.7e-13 |
| chi11_5 | u(0.751,0.99,8) | 0.000413 (1e-12) | 0.000413 (6e-13) | + / +: agree | 2.7e-11 |
| chi13_1 | u(0.751,0.99,4) | 0.1169 (7e-13) | 0.1169 (9e-13) | + / +: agree | 8.2e-13 |
| chi13_1 | u(0.751,0.99,8) | 0.0003972 (2e-12) | 0.0003972 (3e-12) | + / +: agree | 4.4e-11 |
| chi13_6 | u(0.751,0.99,4) | 0.0352 (2e-13) | 0.0352 (1e-12) | + / +: agree | 4.8e-13 |
| chi13_6 | u(0.751,0.99,8) | 8.497e-05 (6e-13) | 8.497e-05 (2e-12) | + / +: agree | 1.7e-11 |
| chi3_1 | u(0.751,0.99,4) | 0.000122 (3e-13) | 0.000122 (1e-11) | + / +: agree | 1.5e-10 |
| chi3_1 | u(0.751,0.99,8) | 2.222e-07 (6e-13) | 2.222e-07 (2e-11) | + / +: agree | 6.4e-09 |
| chi3_1 | u(0.9,0.99,4) | 7.448e-10 (2e-13) | 7.448e-10 (1e-13) | + / +: agree | 2.5e-05 |
| chi3_1 | u(0.9,0.99,8) | -1.676e-14 (6e-13) | 1.019e-15 (2e-13) | 0 / 0: agree | - |
| chi4 | u(0.751,0.99,4) | 0.006333 (3e-13) | 0.006333 (7e-12) | + / +: agree | 6.8e-11 |
| chi4 | u(0.751,0.99,8) | 9.745e-06 (6e-13) | 9.745e-06 (1e-11) | + / +: agree | 7.8e-11 |
| chi4 | u(0.9,0.99,4) | 9.863e-09 (2e-13) | 9.863e-09 (9e-14) | + / +: agree | 8.4e-07 |
| chi4 | u(0.9,0.99,8) | -3.559e-15 (6e-13) | 2.209e-15 (2e-13) | 0 / 0: agree | - |
| chi5_1 | u(0.751,0.99,4) | 0.05292 (4e-13) | 0.05292 (2e-11) | + / +: agree | 4.5e-11 |
| chi5_1 | u(0.751,0.99,8) | 0.0001916 (1e-12) | 0.0001916 (5e-11) | + / +: agree | 2.1e-10 |
| chi5_2 | u(0.751,0.99,4) | 0.0001743 (2e-13) | 0.0001743 (7e-12) | + / +: agree | 2.5e-10 |
| chi5_2 | u(0.751,0.99,8) | 1.625e-07 (4e-13) | 1.625e-07 (1e-11) | + / +: agree | 9.5e-08 |
| chi7_2 | u(0.751,0.99,4) | 0.002669 (2e-13) | 0.002669 (1e-11) | + / +: agree | 8.6e-11 |
| chi7_2 | u(0.751,0.99,8) | 4.864e-06 (4e-13) | 4.864e-06 (2e-11) | + / +: agree | 6.4e-10 |
| chi7_3 | u(0.751,0.99,4) | 0.09497 (1e-13) | 0.09497 (7e-12) | + / +: agree | 6.9e-11 |
| chi7_3 | u(0.751,0.99,8) | 0.0003394 (7e-13) | 0.0003394 (1e-11) | + / +: agree | 2.0e-10 |
| chi8a | u(0.751,0.99,4) | 0.002673 (2e-13) | 0.002673 (7e-12) | + / +: agree | 8.5e-11 |
| chi8a | u(0.751,0.99,8) | 4.875e-06 (4e-13) | 4.875e-06 (1e-11) | + / +: agree | 3.7e-10 |
| chi8b | u(0.751,0.99,4) | 0.1183 (2e-13) | 0.1183 (2e-13) | + / +: agree | 2.4e-13 |
| chi8b | u(0.751,0.99,8) | 0.0004114 (4e-13) | 0.0004114 (5e-13) | + / +: agree | 5.2e-11 |
| zeta | u(0.751,0.99,4) | 3.998e-08 (5e-14) | 3.998e-08 (7e-12) | + / +: agree | 1.9e-08 |
| zeta | u(0.751,0.99,8) | 2.308e-11 (2e-13) | 2.308e-11 (1e-11) | + / +: agree | 1.6e-05 |
| zeta | u(0.9,0.99,4) | 3.311e-10 (5e-14) | 3.311e-10 (9e-14) | + / +: agree | 5.0e-06 |
| zeta | u(0.9,0.99,8) | -9.713e-16 (2e-13) | -2.003e-15 (2e-13) | 0 / 0: agree | - |

## 2. Quantities compared through published statements only

| quantity | inputs | #74 | #76 | Hexley | agree? |
|---|---|---|---|---|---|
| Pick on true L, all sets | 12 labels | 77 matrices: 49 `+`, 28 `~0`, 0 `−` (floor ~1e-12) | 164 sets: 0 negative beyond error; inconclusive only when cond ≥ 2e12 | reproduces χ₋₄, ζ, χ3_1, χ5_2 | yes |
| one-sided sets, planted | 6 #74 models / 3 labels × 49 #76 models | 56 sets, 0 negative | 196 per label plus 320 (main chi4), 0 negative | tower 0.8 left/right: `+` | yes (rows 10–11 recomputed) |
| minimal detectable β₀ − 1/2 vs lo | χ₋₄ | reaches `2(lo − 3/4)` at n = 16, on the grid 0.002…0.45 | `2(lo − 3/4) + 0.002`, fine scan, best of n = 4, 6, 8 | – | yes: the threshold is the straddling bound in both. The #74 entries above the bound (for example 0.03 at lo = 0.76) are grid resolution: rows 19–24 show that 0.022 is detected by the #74 code on both models for n = 6, 8, and that 0.018 (α* < lo) is not |
| detection horizon, fixed nodes | χ₋₄, `u(0.751, 0.99, 16)` (#74), u-node sets n ≤ 8 (#76) | moved k = 4 (γ = 16.34) `−3.5e-10`; k ≥ 5 (γ ≥ 18.3) `+1.9e-11…+3.3e-11` | fixed u-nodes lose β₀ − 1/2 ≤ 0.05 from γ ≈ 13–20 | "horizon γ ≈ 16–18" | yes on fixed nodes (row 26 reproduces #74's k = 5 value) |
| detection horizon, local nodes | quad `α* + h(−3, −1, 2, 4)`, h = 1e-4 | not tested; G1 §5.6 says "no detection beyond γ ≈ 16–18 in double precision" | detected up to γ = 20 for every β₀ and all three labels, λ between −2e-10 and −2e-9 with err ≈ 1e-13 | – | **no** on the statement; resolved by rows 25, 27, 28 (see D5) |
| e^{−πγ/2} decay | fixed nodes | factors at least as fast as `e^{−πΔγ/2}` (no fit) | fitted slope/π −0.51 to −0.66 | – | yes |
| CM on true L | 12 labels | CM3, CM4 at 144 points (Cauchy circles, `linspace(0.76, 0.99, 12)`) | k = 1..4 at every tested point; 0/90 chi4 forward differences | – | yes |
| CM on plants | χ₋₄ | fails only left of α* | fails only left of, or straddling, α* | – | yes (rows 29–40 recomputed) |
| K1 (one-sided bound) | real-zero plant | blind (`m > 0`) for tower β₀ = 0.7 | "sign-dependent": flags the rational real plant, blind for the ζ plant | – | yes once the sign is accounted for (see D2) |
| K2 on true χ₋₄ | T up to 1e16 (#74) / 1e12 (#76) | "no failure" on 5 node sets | PSD to T = 1e9, inconclusive at 1e12; ζ inconclusive at every T | – | yes; #74 does not separate PSD from inconclusive (see D3) |
| K2 one-sided on #76 pair (0.55, 10) | left u-nodes in [0.7568, 0.7713] | not tested | PSD up to T = 1e12 (Δ/C 0.018 → 0.009) | – | not comparable: different plants (see D3) |
| K3 false | planted | equals #crossed lines in 13 of 50; grows with n (1…5 for n = 4…12) | (0.6, 0): 3 negatives on 8 nodes | confirmed false | yes (rows 41–46 recomputed in scope) |

## 3. Disagreements and their explanations

On identical inputs there is **no sign or verdict disagreement** in any of the 49 recomputed rows or the 30 shared published cells. Each apparent disagreement between the two reports traces to one of the following.

**D1. Planted-model naming clash.** "Planted β₀" in #74 is the tower `1 − 2^{β₀−w}`: a real zero plus infinitely many pairs on the same line. "Planted (β₀, 0)" in #76 is a single real zero. The printed magnitudes therefore differ. For example, #74's tower 0.8 on Hexley's nodes gives −32.2, and #76's rational (0.8, 0) on its 8-node u-set gives −16.5. These are different functions, not a conflict. Evaluated on the same model, the two codes agree to about 5e-15 (rows 6–11, 12–15, 23). The factors also differ in sign at w = 1: the tower keeps `D(1)` positive, while `(w − β₀)/(w − 3)` makes it negative. This matters for K1 (D2).

**D2. K-label clash.** The labels refer to different objects in different documents:

| object | vault note "Weil/Li/Bombieri" | vault note "Pick/Nevanlinna" | PR #74 (R2) | PR #76 (`kernel2.md`) |
|---|---|---|---|---|
| Gram/Pick identity `P = G` | K1 | – | §3.6 (A3), not a K | – |
| one-sided bound `Re f ≥ −K x^{−1/4}` | – | K1 | **K1** | **K1 remote** |
| Pick form of K1 | – | K1′ | **K1′** | not implemented |
| Pick of the cutoff `N_T` (unconditional) | K4 (Yoshida analogue, "P^T") | – | the `P^T` inside K2 | **K1 local** |
| `C − N_T` PSD for all T ("Loewner domination") | K2 | – | **K2** | **K2** |
| Hermite–Biehler / de Branges transfer | – | K2 | – | – |
| eigenvalue count vs crossed lines | K3 | – | **K3** | **K3 remote** |
| cluster Hankel / two-variable Gram | – | – | – | **K3a / K3b** |
| `Re ξ′/ξ > 0` (Lagarias) | – | K3 | – | **K5a** (as a Loewner matrix) |
| residue-subtracted `E` | – | – | – | **K4** |
| Euler-product (Bochner) kernel | – | – | – | **K5b** |
| Li/Sekatskii coefficients | K5 | – | – | – |

Hexley's review (§1) uses the #74 labels. "Loewner" also means two things. In #74 K2 it is the Loewner *order* (`P ⪰ P^T`); in #76 K5a it is a Loewner *matrix* `(F(x_j) + F(x_k))/(x_j + x_k)`.

On K1 with real zeros, both PRs find the bound blind to a physical real zero. The #76 chi4 rational plant has the unphysical sign `D(1) < 0`, so `f → −∞` and K1 fires. The #74 tower keeps the physical sign and K1 is silent. This is the same conclusion as "K1 needs a separate real-zero check".

**D3. K2 with one-sided nodes.** The disagreement recorded in `numerics.md` §4 is with the remote's vault note ("kills both plants even with one-sided nodes"). It is a difference of plants, not of numbers:
- On #74's own plants and left-only node sets, the #76 code reproduces #74 exactly on the same T grid (rows 47–49):
  - real tower 0.8: first failure at T = 56;
  - pair tower (0.7 ± 3i): Pick failure at T = 178, diagonal at T = 1e3.
- #76's (0.55, 10) rational pair was never tested by #74. Its left-only sets stay PSD to T = 1e12. #76's own `T_crit` (the first x with `|g| < |f|`) is 3e-3 for this plant, so `Δ_T` is in theory not exponentially convex on the left for T > 3e-3. The 6-node sets simply do not resolve it. The residue is small (`|Γ(s_ρ)|² ∝ e^{−5π}` at height 10), and the left sets sit next to 3/4, where the on-line tail dominates `Δ_T`.
- **Status:** the claim "K2 kills every plant with one-sided nodes" is false as a general statement (counterexample (0.55, 10) on #76's sets). #74's narrower claim, "first failure at T = 56–178 on every straddling or left-only set" for its two plants, is reproduced. A residual point is that the #74 K2 tolerance `1e3 · cdev · n` is scaled to C, not to `Δ_T`. Its "no failure up to T = 1e16" on true χ₋₄ is therefore "not negative beyond a C-relative tolerance", which #76 would call inconclusive once `Δ_T/C < 1e-7` (true ζ at every T).

**D4. K3 tested out of scope.** The vault statement of K3 assumes **finitely many** off-line zeros and node sets "dense enough across each crossing" (Pitfall 5 in the Weil note). #74's K3 test bed is the tower, which has infinitely many zeros on one line. There a negative count that grows with n could simply mean that more tower zeros are being resolved, so the #74 refutation is out of the statement's scope. The in-scope check does not change the verdict:
- the #74 code on a single rational real zero (0.8, 0), on #74's own node family `linspace(0.76, 0.99, n)`, gives 1, 2, 3, 4, 5 negatives for n = 4…12 (rows 42–46), the same growth #74 reported for the tower;
- on #76's (0.6, 0) both codes give 3 negatives (−15.6, −2.37, −7.9e-4; row 41).

K3 is false as stated, in scope. Separately, #76's K3a/K3b are new unconditional kernels outside the G1 candidate list. They are blind by construction, so they need no comparison.

**D5. Detection horizon.** #74 (G1 §3.4, §5.6) says that detection dies at γ ≈ 16–18 in double precision. #76 says the cutoff "is not intrinsic". Both are right about what they measured:
- On fixed u-node sets the horizon is reproduced (row 26: moved k = 5, γ = 18.29, `+1.85e-11`, PSD).
- With the #74 code, on #74's own moved model, a local quad with h = 1e-4 at α* detects the same zero at `−5.245e-10` with floor 3.2e-13. The #76 code gives `−5.244e-10` (row 25).
- The #76 plants at γ = 18.3 and 20 are detected the same way by the #74 code (rows 27–28, matching #76's published values to 7e-5 and 2e-9 relative).

The horizon is a property of the node spacing. #76's detection distance `d_max` shrinks like `e^{−cπγ}`, with fitted c between 0.10 and 0.13. A local set needs α* known in advance, so #74's practical conclusion still holds: finite certificates on true L-functions cannot be expected to find zeros. The sentence "no detection beyond γ ≈ 16–18" should be read as "with node spacing ≳ 1e-2".

**D6. FinAE vs LineDense (Lean route, not numerics).** There is no conflict:
- #74 B2 (`GRH ⇔ FinAE ∧ GuardedPick`) is the preferred route and B3 (`QuasiGRH ∧ LineDense ∧ GuardedPick`) the fallback. #74 notes that `FinAE ⇒ LineDense` and that B3 carries the open `QuasiGRH`.
- The #76 audit (`lean_converse_audit.md` §3) says the same thing and recommends the same route.
- Both define `FinAE` identically (`∀ᵐ α ∂(volume.restrict (Ioo (3/4) 1)), countertermE χ α < ∞`), call it unconditional only as a sketch (Borel–Cantelli; #74 uses `e^{−√γ}`, #76 `|γ|^{−2}` neighbourhoods), and keep it explicit.
- The only difference is the size of the Pick hypothesis. #74's `GuardedPickE` is n-node with every midpoint guarded. #76's `PickHypF` is two-node with `a`, `b` and the midpoint guarded. #74 itself notes that n = 2 suffices, and Hexley adopted `PickHypF`.
- The idle variant is the box branch's endpoint-guarded `PickHypE`, which #74 (Hyp_PickE), #76 and Hexley all reject as the named gap.

## 4. Minor findings (no verdict affected)

- **`t3_planted` still keys C values by `round(α, 13)`**, the rounding that `numerics.md` reports as fixed in `t3_pick.pick`. Its error model (24/32-point difference + 1e-14·C) also omits the mpmath-calibrated floor that `t3_chars` adds.
  - Effect: on the shared base sets the scaled λ_min moves by at most 7e-13 (chi4 `u(0.751, 0.99, 4)`), against a stated err of 1.1e-13 there.
  - No planted verdict depends on it: planted negatives are ≥ 1e-10 beyond err, or are the local sets (rows 27–28 recomputed at exact midpoints by the #74 code).
  - The base-set errors in `planted.md` §1 near α = 3/4 are about 6 times too small.
- **The two error models differ by about 40 times** for the same matrices. The #74 floor of 1.7e-13 to 1.7e-12 is a two-discretisation difference. The #76 bound of about 1e-11 for true labels in `chars.md` is a Weyl bound with an mpmath floor. That is why χ3_1 and χ5_2 on Hexley's nodes come out `+` under #74 and inconclusive under #76.
- **Hexley's "+2.4e-7 for true χ₋₄"** in the #76 brief is the u-node set `u(0.755, 0.985, 8)`. Row 5 confirms it with both codes: 2.356e-7 (relative difference 6e-9). On the linspace set the value is 6.45e-11 (row 1). Different node sets, as Hexley noted.
