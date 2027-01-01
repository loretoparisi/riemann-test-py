# Review of the Step 5 counterterm positivity candidates A1–A5

Honesty label: **numerical evidence only**. This is not progress on `PickHypF` or GRH. Nothing here is proved
in Lean. The Lean side proves `PickHypF` ⇔ GRH (`lean/RiemannLab/CountertermPickF.lean`,
`lean/RiemannLab/CountertermConverse.lean`). This review asks only whether any of the five scripted
representations could plausibly be a "structural positivity" route to `PickHypF`.

Setting: χ = χ₋₄, H(s) = Γ(s)(1/L(1−2s, χ) − 1/L(1, χ)), C(α) = (1/2π)∫|H(1−α+iy)|² dy, α ∈ (3/4, 1).
Planted models keep everything except one zero pair. They move ρ₁ = 1/2 + iγ₁ (γ₁ = 6.0209…) to ρ₀ = β₀ + iγ₁ with a
rational factor (A5 uses an FE-symmetric quadruple). This creates a pole line at α* = (1+β₀)/2. The residue is
r = −Γ(s₀)/(2L̃′(ρ₀)), with s₀ = (1−ρ₀)/2.

## Verdict table

| Cand. | Claim | Survives planted zero? | Verdict | Key numbers | Corrections |
|---|---|---|---|---|---|
| **A1** residue-corrected Plancherel | C = Q + E + X. Q = energy of H − P (P = principal part) is log-convex. E = \|r\|²/δ + 2Re(r²/(2δ + i sgn(α*−α)γ₁)) in closed form. X is a cross term with no fixed sign | Q: yes. C, and also C − E: no | **Zero-blind (Q); circular (building Q needs the zero locations, and C is log-convex ⇔ E = X = 0 ⇔ no pole)** | Q fails on 0/812 pairs in all 6 planted models. C fails on 16–299 pairs, all of them straddling α*. C − E still fails (4–549 pairs; for fe(0.6), 529 of the failing pairs are non-straddling). δ·C/\|r\|² → 1.02 at δ = 1e-5. The E closed form matches quadrature to 1e-12 | None. I checked the E formula analytically: each pole gives \|r\|²/(2δ), and the cross term is ∫dy/(A²+y²) = π/(sgn·A) with A = e + iγ₁/2 |
| **A2** Hardy / outer / Lᵖ | Renormalise \|H\|² so that it is log-convex | G = HD, outer and Lq(−0.25): yes. orig, Lq(−1.5), Lq(−1), Lp(0.5, 1, 1.5, 3), ratio, logmean: no. Lq(−0.5): marginal failure | **Passing ones are zero-blind. Failing ones are zero-sensitive. The Jensen/Blaschke defect J = 0 is a restatement of GRH** | From `logs/ct-a2.log` (g = generic grid triples, s = straddling triples; each cell gives the count of violating triples and the max defect; positive = violation). Genuine L: g0 for every candidate. Planted β₀ = 0.6/0.7/0.8: orig g11/35/31, s12 (max +0.27…+0.82). Lp(3) s10–11 (up to +3.4). logmean g36–58. G and outer g0 s0 (max defect −2.6e-4 to −6.6e-5). Lq(−0.25) g0 s0. Lq(−0.5) g0 s2, max defect +5.4e-5 to +5.9e-5 (error ~4e-13). Jensen J matches the Blaschke sum to ≤ 6e-5 | The outer part has the same modulus as D on Re w = 1/2 (checked). It therefore equals the "GRH version" of D, so outer energy = C ⇔ no zeros in Re w > 1/2 |
| **A3** smoothed Dirichlet energies | C_X (from D_X = Σ μχ(n) n^{−w} e^{−n/X}, which is entire) is log-convex for every X, and C_X → C | Log-convexity of C_X: yes, for every X. Convergence C_X → C: no, left of α* | **Zero-blind for fixed X. The limit X → ∞ is GRH-equivalent (Littlewood-type convergence criterion for Σ μχ(n) n^{−w})** | From `a3_results.json`, nodes α* − 0.02 and α* + 0.03, β₀ = 0.6 / 0.7 / 0.8. Pick ratio of C: 1.122 / 1.145 / 1.170 (FAIL). Pick ratio of C_X for X = 30, 300, 3000: 0.9958–0.9977 (pass, all three β₀). At α = 0.76, C_X − C for X = 300, 3000, 30000 is: β₀ = 0.8: 0.0034, 0.027, 0.102 (diverges); β₀ = 0.7: −0.0012, 0.0065, 0.0176. The growth energy follows X^{2(β₀−σ)} (β₀ = 0.7: measured ratio 2.29 per decade, predicted 10^{0.36} = 2.29). Genuine L: C_X → C (0.1099 at X = 3000 vs 0.1105) | The Montgomery–Vaughan ratio C/S has a spike at α* (0.29 at 0.8499 vs 0.05–0.07 elsewhere). It is zero-sensitive, with no sign structure. (iii) sign of f(x): 12 sign changes on [10, 1e8] (15.4 predicted from γ₁), and the zero expansion misses f by 48% for x > 1e3. The large-x f numerics are not reliable (truncation of the conditionally convergent tail), so no conclusion should be drawn from them. f oscillates: there is no positivity there |
| **A4** α-moment / Laplace view | On a pole-free interval, C = ∫e^{−2αt}dμ with μ ≥ 0. Across α*: C_L = C_R^cont + 4Re[r H(2−2α−s₀)] (signed). Locally C = \|r\|²/\|α−α*\| ± 2Re(r̄h₀) + smooth | One-sided: yes. Straddling and distributional: no | **Zero-blind on each side. GRH-equivalent globally: μ_L − μ_R = (2Re(f_R R̄z) + \|Rz\|²)e^{2t}dt is signed** | From `a4_results.json` (β₀ = 0.6 / 0.7 / 0.8): f_L − f_R − Rz = 2.7e-7 / 1.2e-12 / 1.1e-12. r from circle mean = formula to 1e-14. Measured jump of the regular part vs 2J: 4.90e-4 vs 4.88e-4, 4.73e-4 vs 4.71e-4, 4.55e-4 vs 4.54e-4. Continuation residual ≤ 1.6e-7 against a background of about 0.08–0.11. Pick fails for midpoints within d_max ≈ 0.62h of α*; the pure 1/δ cone gives 1/√2 ≈ 0.71. One-sided Pick λ_min > 0. Weak log-convexity W(ε) < 0 for every ε ∈ [0.002, 0.045] | I checked the signed relation by a contour pinch: H(s)H(2c−s) has poles s₀ and 2c−s₀ that swap sides. It holds for real χ only (it uses conj H(s) = H(s̄)). I also cross-checked the local form on the A5 FE model: jump 2.68878e-5 vs 4Re(r̄h₀) = 2.68874e-5 |
| **A5** functional-equation reflection | A planting that keeps the FE (Λ_D(w) = Λ_D(1−w) to 1e-16). Reflected energies C(α) + C(3/2−α) and C(α)·C(3/2−α). Γ and Hadamard pair factors | No. Straddling triples fail for C and for both symmetrised energies; one-sided triples pass | **Zero-sensitive, fails. The FE gives no extra positivity. Pointwise (Artin-type) log-convexity fails already for the genuine L** | sym2(0.7): midpoint r = +0.47, +3.31, +0.034 (FAIL) on straddling pairs. Symmetrised sum +0.33, product +0.84 (FAIL). Fraction of y where log\|H\|² is pointwise log-concave: 0.59 at α = 0.9 (genuine L). The spike amplitude A = \|r\|² (1.0759e-5) matches the two-distance estimate to 4e-4. Regular part B₀ ≈ 0.098 | **Two test claims were wrong and are now fixed.** (i) 2Re ψ′(0.1 + 0.5i) = −5.08 < 0. The Γ factor is pointwise log-convex only for \|y\| < ~σ. (ii) d·C(α*+d) at d = 1e-3 is 1.09e-4, about 10A, because the regular part dominates. The test now extracts A from two distances and also checks the jump 4Re(r̄h₀). The claim in the code (A = lim δC = \|r\|²) was right |

## Numerical checks of the docstring mathematics done in this review

- **A1 E-formula.** The closed form agrees with adaptive quadrature (rel 1e-9) and with an independent trapezoid on
  [−3000, 3000] plus the 1/y² tail (rel 1e-5), at α* ± 0.01, α* − 0.03 and α* + 0.05 (`tests/test_step5_ct_a1.py`). The
  split C = Q + X + E is exact to 1e-12. On a straddling triple, C fails by more than 20% while Q passes.
- **A4 signed relation.** Verified by the existing `test_signed_continuation_relation` (passes), and by the JSON
  continuation residual of about 1e-7 against a background of about 0.1.
- **A4 local form on the A5 model.** lim δC = \|r\|² to 1e-9 relative. The regular-part jump B₀(−) − B₀(+) matches
  4Re(r̄h₀) to 1.4e-5 relative.

## Meta-observation (agreed, with one refinement)

Every representation that stays log-convex under the planted rational-factor zeros is blind to those zeros:

- G = HD is entire.
- The outer part reflects the zero out of Re w > 1/2.
- C_X is the energy of an entire function.
- Q subtracts the principal part.
- One-sided Laplace measures never see the pole.

None of these controls C. Every representation that sees the zero fails midpoint log-convexity across α*:

- C itself, C − E, Lᵖ, ratio, logmean and Lq for q ≤ −1/2.
- The FE-symmetrised energies.
- Weak (distributional) log-convexity.

Refinement: Lq(−0.25) = ∫|G|²|D|^{−1/4} has an integrable singularity at the planted zero. It passes on these grids
and fails first at q = −1/2 (defect about 5e-5). It is not log-convex by any structural reason, since |D|^q with q < 0
is not log-subharmonic, and convexity of Lq says nothing about C = Lq(−2). It is a weak-sensitivity case below the
detection threshold, not a counterexample to the dichotomy.

All planted models share the same local structure: a rational factor with the right degree and, in A5, the right
functional equation. This holds whichever renormalisation one picks. A valid argument for `PickHypF` must therefore use
information the planted models lack, that is, **arithmetic (Euler-product) information**. Local analytic, Hardy-space,
Laplace and functional-equation structure is the same for the genuine L and for the planted counterexamples, and the
planted counterexamples violate the inequality.

## Tests

- `tests/test_step5_ct_a1.py` (new, 7 tests): residue, E closed form (two independent quadratures), C-fails/Q-passes
  on a live triple, JSON grid summary.
- `tests/test_step5_ct_a2.py` (new, 4 tests): outer part (same modulus on the line, no off-line zero), live straddling
  triple (orig, Lp(1) and ratio fail; G and outer pass), JSON table outcome, Jensen/Blaschke defect.
- `tests/test_step5_ct_a5.py` (2 tests fixed): `test_gamma_not_pointwise_logconvex` had a wrong sign expectation. It
  now checks the thin positive band at y = 0.05 and negativity at y = 0.5 and y = 10, plus a partial-fraction series
  cross-check. `test_spike_amplitude_positive_and_matches` now uses two-distance elimination of the regular part, and
  also checks the regular-part jump against the A4 local form.
- Run: `pytest tests/test_step5_ct_a4.py tests/test_step5_ct_a5.py` gives 14 passed (log in `logs/ct-pytest-review.log`).
  `pytest tests/test_step5_ct_a1.py tests/test_step5_ct_a2.py` gives 11 passed in about 3 s.
