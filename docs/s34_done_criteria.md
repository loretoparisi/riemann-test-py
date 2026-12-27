# S3.4 tower decay campaign: done criteria and outcome

Numerical evidence, not proof. Asymptotic tail statements cannot be proved by finite computation. Report:
[`results/s34_tower_decay_report.txt`](../results/s34_tower_decay_report.txt); every number in it is read from
`results/s34/<wave>/*.json`. Plan: 7 waves (harness, 60-cell grid, cross-validation, falsification, edges, constants,
synthesis).

Notation: c_m(α) = `towerCoeff χ α m`, T_n = Σ_{m≥n} |c_m|², predicted rate T_n ≍ n^{−(2α−3/2)}
(Lean proves the upper-bound form: for primitive χ ≠ 1, GRH ⇔ T_n ≤ C n^{−(2α−2α′)} for every α′ ∈ (3/4, α), `TowerTailRate`,
`grh_iff_tower_tail`), A₀ = 2^{3/2−2α} Σ_ρ |d_ρ|²/(2α−3/2).

| Criterion (written before the runs) | Result |
| --- | --- |
| All 60 grid cells (12 primitive characters, real and complex, conductors 1 to 13, × α ∈ {0.80, …, 1.00}) have JSON results | 60/60 in `results/s34/wave1` |
| 12 cross-checks, 10 controls, 5 edge runs have JSON results | 12 (+8 sensitivity) in `wave2`, 10 in `wave3`, 7 in `wave4` |
| Harness reproduces `results/s33_tower_report.txt` to 1e-9 | tower 6e-13; tails 2e-8 (the zero list now has both signs and a finer search) |
| Cross-validation: exact `towerCoeff_eq_alt` (60 digits) vs FFT ≤ 1e-8 on sampled m | met against the local scale of c_m in 12/12 jobs; pointwise 10/12 (chi4 α = 1: 2.3e-8 at m = 32768; chi3_1 α = 0.8: 1.9e-8 at a near-zero of c_m) |
| γ_fit vs 2α − 3/2 and Θ̂ vs 1/2 for every cell | tower fit γ_fit within 2e-3 in 47/60 cells (exceptions chi7_3, all 5 cells, up to 0.036; chi7_2, 4 cells, up to 0.0058; chi13_1, 4 cells, up to 0.0061); expansion fit within 2e-3 of the prediction in 50/60 cells; the exceptions are chi7_3 (4 cells, up to 0.011, ripple not resolved on [2^10, 2^19]), chi7_2 (4 cells, up to 0.0053) and chi13_1 (2 cells, up to 0.0034); Θ̂ in 0.45–0.57 |
| Detection-power table for planted zeros | `wave3`: β₀ ∈ {0.51, …, 0.8}, converse model and k-th zero moved (k = 1, 2, 5, 10, 20) |
| Empirical constants table C_emp(α, α′) | `wave5/constants_<label>.json` |
| Lean target list mapped to the Python results | `results/s34/wave5/lean_targets.md` |

## Fixes found on the way

1. `combined.Holo` stores its tail sums at 40 digits. They enter multiplied by |w|^{−j}, and on FFT circles with
   K ≥ 2^19 the j = 8 term loses all accuracy near r = −1 (ζ at K = 2^21: tower wrong from m = 64 on).
   `s34_decay.holo` recomputes them at 140 digits; the S3.3 settings (K ≤ 2^18, criterion at n ≤ nmax/32) are below
   the affected range.
2. For complex characters the ripple frequencies |γ − γ′|/2 include values that are slow or nearly equal on the fit
   range, which made the least-squares fit meaningless. `ripple_freqs` keeps only frequencies at least one period
   apart on [2^10, 2^17].

## What the numbers say

* The GRH rate holds on all 12 characters, real and complex, with amplitude A₀ (geometric mean of T_n n^{2α−3/2}/A₀
  within 1 ± 0.03), and near α = 3/4 (α = 0.76: fitted 0.019999 against 0.02).
* The ripple is R = r_χ (2α − 3/2) relative to the diagonal, with r_χ = 0.07 (ζ) to 0.41 (chi11_5).
* At α = 1, Parseval Σ|c_m(1)|² = C(1) holds to 9e-11 (chi4, nmax 2^20) and 2e-15 (ζ).
* Off-line zeros at low height are detected from n ≈ 10² to 10³ for β₀ ≥ 0.55. β₀ ≤ 0.52 needs slope or growth
  statistics. Zeros at height γ contribute ~e^{−πγ/4}, so the 10th and 20th zeros are invisible at any reachable n.
* The counterterm certificate of `not_grh_of_counterterm_midpoint` has no violation on true chi4 data (400 pairs,
  min margin 1.4e-4) and separates every off-line model through pairs straddling α* = (1 + β)/2.
* The raw empirical constant sup_n T_n n^{2α−2α′} sits at n = 1 in most cells (279 of 335), where it is T₁ = C(α) − |c₀|², of the order of C(α).
  The proof constant of `tower_tail_grh` is 10^{5.7}–10^{7.9} times larger.
