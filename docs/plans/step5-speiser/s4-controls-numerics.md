# Step 5 Speiser scout, strand S4: Speiser-type and argument-type criteria on planted controls

Script: `docs/plans/step5-speiser/s4_check.py` (deterministic; about 153 s CPU on 1 thread, well under 1 GB).
Log: `/workspace/claude-loop/logs/speiser-s4-1.log`. Fast tests: `tests/test_step5_speiser.py`, 9 tests passing in 0.84 s
(`/workspace/claude-loop/logs/speiser-pytest-1.log`).
All numbers are **uncertified floats**. The bulk runs use python-flint `acb` midpoints (balls are not propagated), and the FE checks use mpmath at 40 digits.
S1 covers L'(s, χ₋₄) and Davenport–Heilbronn directly. This strand only covers the planted controls, with χ₋₄ as the baseline.

## Functions (all with an exact FE, verified numerically)

- **chi4**: Λ(s) = (4/π)^{s/2} Γ((s+1)/2) L(s, χ₋₄), Λ(s) = Λ(1−s). The first zeros are at γ = 6.0209489, 10.2437703, 12.9880980, 16.3426071, 18.2919932, 21.4506113, …, and there are 17 zeros in (0, 45).
- **O8c**: L_P = L·P and Λ_P = Λ·P, with
  P(s) = Q(s; ρ₀) / [(s−ρ_a)(s−ρ̄_a)(s−ρ_b)(s−ρ̄_b)], Q = (s−ρ₀)(s−(1−ρ₀))(s−ρ̄₀)(s−(1−ρ̄₀)),
  where ρ₀ = β₀ + iγ_a, and ρ_a = 1/2 + iγ_a, ρ_b = 1/2 + iγ_b are two **consecutive** actual zeros.
  Main case: (γ_a, γ_b) = (6.0209, 10.2438). Second case: γ_a = 21.4506.
  **Correction to the task recipe [PROVED-here, elementary].** For an on-line zero, 1−ρ̄₁ = ρ₁. So a denominator (s−ρ₁)(s−(1−ρ₁))(s−ρ̄₁)(s−(1−ρ̄₁)) has double poles. Removing only ρ₁ and ρ̄₁ would change N(T) by +1.
  Removing two consecutive zeros keeps deg P = 0, P(1−s) = P(s), P → 1 at infinity, and N(T) unchanged for T > γ_b.
- **O-FE**: G = L·F with F = (1+p^{β−s})(1+p^{1−β−s}), p = 5, β = 0.7, and Λ_G = Λ·p^{s−1/2}·F.
  Since F(1−s) = p^{2s−1} F(s), we get Λ_G(1−s) = Λ_G(s) [PROVED-here].
  The zeros of F are at σ ∈ {0.3, 0.7} with t = π(2k+1)/log 5 = 1.952, 5.856, …; there are 10 per line in 0 < t < 40.

Relative FE residual |Λ(s)−Λ(1−s)|/|Λ(s)| at dps 40, maximum over 3 test points:

| function | residual |
|---|---|
| χ₋₄ | 9.2e-41 |
| O8c, β₀ = 0.75 | 8.3e-41 |
| O8c, β₀ = 0.9 | 9.0e-41 |
| O-FE | 8.1e-41 |

The pytest version runs at dps 30 and checks < 1e-20.

## 1. Speiser-type criterion: zeros of f' (uncompleted f) in 0 < σ < 1/2

Method: winding number of f' on boxes [0.02, s₁] × [T, T+1], for T = 0.25, …, 39.25. The phase is unwrapped adaptively, with no step above 0.3 rad. Every winding number is within 1e-14 of an integer. Zeros are located by bisecting winding numbers and then a secant polish.
The box [0.02, 0.4999] × [0, 0.25] gives winding 0, and f' has no sign change on the real segment.

Counts for t ∈ (0.25, 40.25):

| function | zeros of f' with σ ≤ 0.49 | zeros of f' with σ ≤ 0.4999 | zeros of f with σ ≤ 0.4999 |
|---|---|---|---|
| χ₋₄ | 0 | 0 | 0 |
| O8c, β₀ = 0.55 | **0** | 1, at 0.499161 + 6.020477i | 1 |
| O8c, β₀ = 0.6 | **0** | 1, at 0.496643 + 6.019065i | 1 |
| O8c, β₀ = 0.75 | 1 | 1, at 0.478990 + 6.009285i | 1 |
| O8c, β₀ = 0.9 | 1 | 1, at 0.446098 + 5.991611i | 1 |
| O8c, β₀ = 0.75, γ_a = 21.45 | 1 | 1, at 0.459677 + 21.442361i | 1 |
| O-FE, p = 5, β = 0.7 | 10 | 10 | 10 |

For O-FE, the zeros of f' sit at σ ≈ 0.37–0.47, next to each F zero at σ = 0.3.
For χ₋₄ and for O8c with every tested β₀, f' has no zero in [0.5001, 0.99] × [4.52, 7.52] either.

**Finding: the f' zero is not near the reflected planted zero.** The zero of L_P' does *not* sit near 1−β₀ + iγ_a (which is 0.45, 0.40, 0.25, 0.10). It sits just left of the critical line at the planted height. Writing ε = β₀ − 1/2:

| ε | 1/2 − σ' | (1/2 − σ')/ε² |
|---|---|---|
| 0.02 | 1.34e-4 | 0.3356 |
| 0.05 | 8.39e-4 | 0.3356 |
| 0.1 | 3.36e-3 | 0.3357 |
| 0.25 | 0.0210 | 0.3362 |
| 0.4 | 0.0539 | 0.3369 |

This fits a local analysis [PROVED-here, heuristic first-order expansion; not a theorem].
Near c = 1/2 + iγ_a, write f = ((s−c)² − ε²)·h. Then f' = 0 at s − c ≈ (ε²/2)·h'/h(c).
On the line, Re Λ'/Λ = 0, so Re h'/h ≈ −(1/2)[log(4/π) + Re ψ(3/4 + iγ_a/2)]. This gives 1/2 − σ' ≈ (ε²/4)·log(qγ/(2π)) ≈ 0.3356·ε². The measured constant is 0.3356–0.3369.
The first-order formula is valid only for small ε (relative to the spacing and to 1/log(qγ)): at γ = 30, ε = 0.25 (the S1 O8c control) it predicts σ' ≈ 0.454, while the actual F' zero is at σ' ≈ 0.393 (S1 §4).
For ε = 0.01, the predicted 1/2 − σ' = 3.4e-5 is inside the gap (0.4999, 0.5), so the 0.4999-box misses it, as predicted.

**Classification.**
- The Speiser count detects O8c and O-FE. It also counts exactly the off-line zeros of f: #f' = #f in every case above.
- This matches the Levinson–Montgomery-type equivalence [CITED: Speiser 1934; Levinson–Montgomery 1974, (from memory): for ζ, the numbers of zeros of ζ and ζ' in 0 < σ < 1/2, 0 < t < T agree up to a small error; RH ⇔ ζ' ≠ 0 in 0 < σ < 1/2]. The analogue for Dirichlet L [CITED: Yıldırım 1996, (from memory), exact form not checked] needs only the FE and Stirling. So it applies to O8c, O-FE and DH, which have no Euler product.
- The detected f' zero is an explicit function of the planted zero: σ' ≈ 1/2 − (ε²/4)·log(qγ/(2π)).
- Verdict: **[REFORMULATION ≡ GRH]**. The criterion is not blind, but it detects nothing that is independent of the off-line zero.
- Finite boxes are blind to small ε: a box ending at 1/2 − δ misses any ε ≲ 2√(δ / log(qγ/2π)), so it gives no quantitative information near the line.
- It gives no unconditional constraint, because no unconditional theorem puts the zeros of L' in 0 < σ < 1/2 anywhere other than near the critical line at the heights of the off-line zeros of L.

## 2. Argument and monotonicity: Re Λ'/Λ and ∂σ log|Λ| for σ ∈ (1/2, 1)

- Criterion 2a: Re Λ'/Λ(σ+it) > 0 for σ > 1/2 [CITED: Lagarias 1999, (from memory), for ξ; the χ version is the same Hadamard argument].
- Criterion 2b: |Λ| strictly increasing in σ for σ > 1/2 [CITED: Sondow–Dumitrescu 2010, (from memory), for ξ].
- Since ∂σ log|Λ| = Re Λ'/Λ, criterion 2b is criterion 2a integrated. The numbers confirm this: the two minima agree in sign and argmin in every row.

Global grid: σ = 0.505, 0.515, …, 0.995 and t = 0.05, 0.15, …, 39.95. The t grid is not aligned with γ_a.

| function | min Re Λ'/Λ | at (σ, t) | min ∂σ log\|Λ\| (finite difference) |
|---|---|---|---|
| χ₋₄ | **+7.8e-4** | (0.505, 0.05) | +1.6e-3 |
| O8c, β₀ = 0.55 | −5.42 | (0.525, 6.05) | −4.93 |
| O8c, β₀ = 0.6 | −11.4 | (0.575, 6.05) | −11.4 |
| O8c, β₀ = 0.75 | −14.9 | (0.725, 6.05) | −15.0 |
| O8c, β₀ = 0.9 | −15.7 | (0.875, 6.05) | −15.8 |
| O8c, β₀ = 0.75, γ_a = 21.45 | −195 | (0.745, 21.45) | −107 |
| O-FE | −170 | (0.695, 1.95) | −101 |

For χ₋₄ the minimum is positive but small, because Re Λ'/Λ → 0 as σ → 1/2⁺ (it vanishes on the line).

**Minimal detected ε = β₀ − 1/2 at height γ_a = 6.0209**, tested for ε ∈ {0.001, 0.002, 0.004, 0.006, 0.008, 0.01, 0.02, 0.05}:

| grid | min detected ε |
|---|---|
| fine t grid through γ_a (step 0.002), σ step 0.01 (offset 0.005) | **0.006** (ε ≤ 0.004 gives min ≈ +3.9) |
| fine t grid, σ step 0.001 (offset 0.0005) | **0.001** (all ε detected) |
| global coarse grid (t step 0.1, misses γ_a by 0.029) | **0.05** (ε = 0.02 not detected) |

Explanation [PROVED-here]. The symmetric planted pair contributes Re[1/(s−ρ₀) + 1/(s−(1−ρ̄₀))] = (2σ−1)/((σ−β₀)(σ−1+β₀)) at t = γ_a. This is < 0 on (1/2, β₀) and tends to −∞ as σ → β₀⁻.
So on a continuous grid, every β₀ > 1/2 is detected. On a discrete grid, detection is limited only by the grid resolution (in σ and in t) relative to ε.

**Classification.** The criterion detects every planted control, including O-FE, which has no Euler-product defect visible to it. It also detects DH-type functions through the same Hadamard formula. But Re Λ'/Λ = Σ_ρ Re 1/(s−ρ) can be negative only near zeros with β > 1/2. Detection is the off-line zero itself: **[REFORMULATION ≡ GRH]**. The monotonicity criterion 2b is the same statement.

## 3. S(T) and N(T): blindness of S(T) bounds

N(T) = θ(T)/π + S(T), where θ(T) = (T/2)·log(4/π) + Im logΓ(3/4 + iT/2), plus T·log 5 for O-FE. S is the continuous argument of f along 3 → 3+iT → 1/2+iT, computed for T = 1.0, 1.5, …, 40.0.

| function | max\|S\| | max\|S\|/log T (T > 3) | max\|N − round N\| | notes |
|---|---|---|---|---|
| χ₋₄ | 0.624 | 0.252 | 3.6e-15 | N agrees with the direct zero count at every T |
| O8c, β₀ = 0.75 | 1.439 | 0.769 | 3.6e-15 | S_P = S_χ₋₄ for T > 11; N_P(40) = N(40) |
| O8c, β₀ = 0.9 | 1.439 | 0.769 | 3.6e-15 | identical to β₀ = 0.75 for T > 11 |
| O-FE | 1.329 | 0.684 | 7.1e-15 | max\|S_G − S\| = 0.99 for T > 11; N_G(40) − N(40) = 20 |

For O-FE, the 20 extra zeros match the expected 2·10 zeros of F, and the extra main term T·log 5/π is absorbed in θ (conductor 4·25).

**Exact blindness of O8c [PROVED-here].** P is FE-symmetric and real on ℝ, so P(1/2+iT) is real. For T > γ_b, each numerator pair contributes argument π and each denominator factor contributes π/2, so arg P(1/2+iT) = 0. Hence S_P(T) = S(T) *identically* for T > γ_b. The test checks this to < 1e-10 at T = 12 and T = 20.
Inside the window [γ_a, γ_b], S_P − S is a bounded O(1) bump (max|S| 1.44 vs 0.62).
For O-FE, S_G − S = (1/π)·arg F is O(1) uniformly.
So any bound of the form S(T) = O(log T), or S(T) ≤ c·log T, is **blind**: it holds for every planted control with the same constant up to O(1). [CITED: von Mangoldt/Backlund-type S(T) = O(log qT) bounds (from memory) use only the FE, the Hadamard product and growth, so they hold for O8c, O-FE and DH.]
Outcome class: structural (blind), as in S2. It gives no zero constraint.

## Summary table

| criterion | detects O8c? | detects O-FE? | nature of the detection | class |
|---|---|---|---|---|
| Speiser f' zeros in 0 < σ < 1/2 | yes, if the box reaches within ~0.34ε² of 1/2 (constant (1/4)log(qγ/2π) at γ ≈ 6.02; it grows with γ) | yes, 10/10 | #f' zeros = #f zeros; location σ' = 1/2 − (ε²/4)·log(qγ/2π) | REFORMULATION ≡ GRH |
| Re Λ'/Λ > 0 (Lagarias) | yes; grid-limited, min ε = 0.006 / 0.001 / 0.05 on the three grids | yes | sign change only next to ρ₀ | REFORMULATION ≡ GRH |
| \|Λ\| increasing in σ (Sondow–Dumitrescu) | same as above | yes | same quantity, integrated | REFORMULATION ≡ GRH |
| S(T) = O(log T) | no: S_P ≡ S for T > γ_b | no: difference O(1) | blind | structural (blind), rejected |

**Conclusion for S4 [numerical, uncertified].** On the planted controls, no Speiser-type or argument-type criterion separates "detects off-line zeros" from "is the off-line zero". The sensitive criteria are exact reformulations, and the unconditional ones (S(T) bounds) are blind. None gives an unconditional input stronger than zero density. This is consistent with the FE-only nature of all these arguments, which also covers DH (S1).
