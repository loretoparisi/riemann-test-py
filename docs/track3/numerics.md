# Track 3 numerics: Pick/Gram matrices, complete-monotonicity signs and planted off-line zeros for the counterterm C(α)

Box-loop deliverable for Step 4 Track 3, sub-problems 2–3 (due 26 Dec 2026). **This is numerical evidence only. Nothing here proves RH or GRH.**

Setup: `C(α) = (1/2π) ∫ |H(1−α+iy)|² dy` with `H(s) = Γ(s)(1/D(1−2s) − 1/D(1))`, for α ∈ (3/4, 1), where D is one of the 12 S3.4 L-functions, optionally with planted off-line zeros.
- Under GRH, C is a Laplace transform of a positive density, so every Pick matrix `P_jk = C((a_j+a_k)/2)` is PSD. In Lean this is `counterterm_pick_psd_of_grh` (Dirichlet `χ ≠ 1`; ζ is not covered).
- Unconditionally, C is still such a transform on any α-interval whose lines avoid zeros. A zero β₀ + iγ creates a `1/|α − α*|` singularity at `α* = (1+β₀)/2`. So only node sets that straddle α* can detect it.

Node sets use the grid `u = −log(α − 3/4)`, spanning [lo, 0.99] with lo down to 0.751.

Detailed tables are in [`results/track3/`](../../results/track3/):
- `chars.md`, `chars_c.md`: true data
- `planted.md`: planted zeros
- `kernel2.md`: the second-kernel search
- `crosscheck.md`: an independent mpmath computation

The numbers come from the drivers in `riemann_lab/t3_*.py`. `tests/test_t3_*.py` recompute a sample and check the main verdicts
in the stored results, not every number.

## Error model

Every verdict is one of three: "PSD within error", "negative beyond error" or "inconclusive".

**The eigenvalue bound is a Weyl bound:** `|δλ| ≤ n·max|δP_jk| + 2n·ε·λ_max`, computed on the diagonally scaled matrix. For the true data (§1), the per-entry error δP_jk is the sum of the terms below. The planted and kernel2 runs use the simpler models stated in `planted.md` and `kernel2.md`.
- the change from 24 to 32 Gauss–Legendre points;
- the change in the y-cutoff Y;
- a floor calibrated against mpmath at α = 0.751, 0.78, 0.9 and 0.99.

The floor is needed because double precision loses about 1e-13–1e-12 relative accuracy near α = 3/4 and α = 1, and the first two checks cannot see this.

**Independent cross-check (`t3_crosscheck.py`):** this shares no code with `t3_pick`. It uses `mp.zeta`/`mp.dirichlet`, tanh-sinh quadrature and its own zero search, and its L values were checked against Arb.
- Over 39 values (zeta, χ₋₄, χ₃) it agrees with `t3_pick.counterterm` to **2.5e-13 relative at worst** (χ₋₄ at α = 0.751), and about 1e-14 elsewhere.
- Sanity value: χ₋₄ C(0.9) = 0.089046392708292560583 (α = the double nearest 0.9).
- On 6 straddling nodes for χ₋₄, the scaled λ_min is 1.38133339877e-5 in mpmath (dps 25) and in double precision, a relative difference of 5e-10.

**Bug found and fixed:** `t3_pick.pick` used to look up midpoints by `round(m, 13)`. The resulting shift in α of up to 5e-14 is a systematic error of about 1e-12 per entry. It produced false "negative" eigenvalues for zeta, for example −1.878e-13 at n = 10 on [0.78, 0.99]. With exact midpoints in double that eigenvalue becomes −3.7e-16, and in mpmath it is +1.2e-18. Exact midpoints are now used everywhere, and the nodes are dyadic, so `(a+b)/2` is exact in double. A regression test reproduces the artefact.

## 1. True data, all 12 S3.4 labels

| label | node sets | min scaled λ_min (err) | PSD / inconclusive / negative | CM k=1..4 all ≥ 0 |
|---|---|---|---|---|
| zeta | 14 | −5.8e-16 (4.1e-13) | 8 / 6 / 0 | yes |
| chi4 | 14 | −8.9e-15 (2.5e-12) | 11 / 3 / 0 | yes |
| chi3_1 | 14 | −1.2e-14 (3.6e-12) | 11 / 3 / 0 | yes |
| chi5_2 | 14 | 3.2e-15 (2.1e-12) | 11 / 3 / 0 | yes |
| chi5_1 | 14 | 5.6e-15 (6.0e-12) | 11 / 3 / 0 | yes |
| chi7_2 | 14 | −6.9e-15 (2.8e-12) | 11 / 3 / 0 | yes |
| chi7_3 | 14 | 5.2e-15 (2.1e-12) | 13 / 1 / 0 | yes |
| chi8a | 14 | −5.5e-15 (2.4e-12) | 11 / 3 / 0 | yes |
| chi8b | 10 | 1.30e-11 (2.7e-13) | 10 / 0 / 0 | yes |
| chi11_5 | 10 | 1.19e-11 (1.3e-13) | 10 / 0 / 0 | yes |
| chi13_1 | 10 | 1.10e-11 (1.6e-12) | 10 / 0 / 0 | yes |
| chi13_6 | 10 | 1.23e-12 (3.6e-13) | 10 / 0 / 0 | yes |

- **No Pick matrix is negative beyond error** (152 node sets in total).
- **Inconclusive sets are ill-conditioned:** every inconclusive set has condition number ≥ 2e12. These are n = 6–10 sets, where the true λ_min is far below the double-precision floor. For zeta, mpmath gives +3.3e-22 to +2.5e-18 on such sets.
- **CM signs** for k = 1..4 hold at every tested point, and every two-node pair defect is positive (min 2.8e-5).

The chi8b–chi13_6 batch used lo ∈ {0.751, 0.76, 0.82} and n ≤ 8. Its error floor also includes the mpmath deviation.

## 2. Planted off-line zeros

Plants were made for chi4, zeta and chi3_1, with β₀ ∈ {0.51, 0.52, 0.55, 0.6, 0.7, 0.8, 0.9} and γ ∈ {0, 5, 10, 13, 16.3, 18.3, 20}.

- **Positivity margin:** every plant with β₀ − 1/2 ≥ 0.01 and γ ≤ 20 is **negative beyond error** on some straddling node set, for all three labels. At γ = 0, λ_min ranges from about −5.5 (β₀ = 0.52) to −200 (β₀ = 0.9), with error at most 8e-12.
- **One-sided node sets are blind,** as the theory predicts. There are 0 negative results among 196 one-sided sets per label, and 0 among the 320 checks of the main chi4 grid.
- **Minimal detectable β₀ − 1/2** depends on the node span (chi4 fine scan, γ ≤ 10). It is set by the straddling condition α* > lo, that is β₀ − 1/2 > 2(lo − 3/4):

| lo | 0.751 | 0.76 | 0.8 | 0.9 |
|---|---|---|---|---|
| bound 2(lo − 3/4) | 0.002 | 0.02 | 0.1 | 0.3 |
| detected | 0.003 | 0.022 | 0.102–0.104 | 0.302 |

  With n = 8, zeta and chi3_1 give the same results on the coarse grid. With n = 4, detection is lost from γ ≈ 10–16.
- **Height dependence:** on fixed node sets, the negative λ_min decays like `e^{−πγ/2}` (fitted slope/π between −0.51 and −0.66). The γ ≈ 18 cutoff on fixed nodes is **not intrinsic**: node sets placed within 4e-4 of α* still detect β₀ − 1/2 = 0.01 at γ = 20, with λ between −2e-10 and −2e-9 against an error of about 1e-13.
- **CM sign failures** occur only for planted models, and only on windows left of or straddling α*. For example, β₀ = 0.9 at γ = 0 fails 48 of 87 tests. With h = 0.002, the failures disappear for γ ≥ 13–16.3.
- **Precision:** mpmath and double agree to 2e-16–4e-15 relative, and changing Y from 45 to 55 moves C by 4e-16.

## 3. Search for a second positive kernel

No candidate is both unconditional and able to detect the plants (details in `results/track3/kernel2.md`).
- **Unconditional candidates are blind or not specific:** K1-local (the Pick matrix of the cutoff N_T) and K3a/K3b (cluster Hankel and Gram matrices) miss the plants. K5b (the Euler-product kernel) fails on the plants, but its on-line control also fails, so it really detects "not an Euler product".
- **Candidates that do detect are implied by GRH, except K1-remote, which needs extra assumptions:**
  - **K2** (the Pick matrix of C − N_T, for all T) is equivalent to GRH; its 1×1 case is `grh_iff_counterterm`. On true chi4 it is PSD (+1.4e-5) up to T = 1e9. It catches the real-zero plants on one-sided nodes from T = 10–1e3, but misses the χ₋₄ (0.55, 10) pair up to T = 1e12.
  - **K5a** (the Lagarias–Loewner kernel) is also equivalent to GRH, and also catches the planted real zeros. Of the pairs it catches only χ₋₄ (0.7, 6), and only at the 1e-12 level (λ_min −6.7e-13 on 8 nodes in 40-digit mpmath); the (0.55, 10) pair is PSD on 8 nodes (+1.2e-19).
  - **K1-remote** (`Re f ≥ −K x^{−1/4}`) would follow from GRH together with simple zeros and `Σ_ρ |Γ((1−ρ)/2)/L′(ρ)| < ∞` (open; `g1_report.md` B5). It is not known to follow from GRH alone. It catches pairs, but a real zero with the physical sign makes `f → +∞`, so it is blind to physical real-zero plants.
- **K3-remote is refuted:** "number of negative eigenvalues = number of crossed lines" fails.

## 4. Comparison with the remote Claude's independent run (vault note, 25 Dec 22:46)

- **Minimal detectable β₀ − 1/2:** we agree. Our values sit at the low end of the remote ranges: 0.005–0.002, 0.03–0.02, 0.15–0.1 and 0.45–0.3.
- **Height limit on fixed nodes:** we agree (γ ≈ 13 full, 16–18 partial). Local node sets go further, as described in section 2.
- **K2:**
  - We agree on the 1×1 equivalence and on catching the real-zero plants.
  - We **disagree** on the claim that it "kills both plants even with one-sided nodes": the chi4 (0.55, 10) pair stays PSD up to T = 1e12.
  - Zeta is inconclusive at every T in double precision.
- **K1 and K3:** we agree, with the sign caveat for K1.
- **CM:** neither run finds a CM sign failure on true data. GRH gives exponential convexity; it is not known to imply complete monotonicity.

## 5. Lean converse audit (input to the 28–29 Dec Lean reduction)

See [`lean_converse_audit.md`](lean_converse_audit.md).
- **`FinPropHypE` is idle** (called `PickHypE` on the audited branch): in `grh_of_finPropHypE_finAE` (`grh_of_pickHypE_finAE` there), the proof uses only finiteness propagation, never the Pick inequality.
- **Recommended replacement:** the named hypothesis `PickHypF`, the two-node Pick inequality restricted to triples whose values are all finite, together with an explicit `FinAE`. Its proof must use the inequality (the blow-up `𝓒ᴱ ≥ c/|α − α*|` plus measurability).
- **Outcome:** the replacement is in Lean as `grh_iff_pickHypF_finAE`. Since `FinAE` is now proved in Lean (`finAE_of_ne_one`, PR #84), this becomes `grh_iff_pickHypF : GRH χ ↔ PickHypF χ` for primitive `χ ≠ 1`; `PickHypF` is open.
