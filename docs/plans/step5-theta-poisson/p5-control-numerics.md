# P5: theta kernels of χ₋₄ and of the controls O-FE, DH and O8c (numerics)

Strand P5 of the Step 5 theta/Poisson scout ([BRIEF](BRIEF.md)). Script: `p5_check.py` (the `test_*` functions run under pytest: 5 tests in about 12 s; `python p5_check.py` prints the full report in about 2 min).
Logs: `/workspace/claude-loop/logs/theta-p5-report.log`, `theta-p5-pytest.log`, `theta-p5-o8c-beta.log`.
**Every number below is an uncertified mpmath float (dps 30, with dps 20 for the Laguerre windows).** Nothing is Arb-certified.

## 0. Normalisations (checked numerically)

- θ(t) = Σ_{n≥1} n χ₋₄(n) e^{−πn²t/4}. Λ(s) = (4/π)^w Γ(w) L(s,χ₋₄) = ∫_0^∞ θ(t) t^w dt/t, with w = (s+1)/2.
  **Correction to the brief:** there is no factor 1/2 here, because the sum runs over n ≥ 1. The factor 1/2 belongs to the sum over n ∈ ℤ. [PROVED-here, termwise Mellin]
- θ(1/t) = t^{3/2} θ(t). Checked to < 10⁻¹² relative at t = 0.3, 0.55, 0.9 from direct sums on both sides.
- θ(t) = η(it)³ = e^{−πt/4} ∏(1 − e^{−2πnt})³, checked to < 10⁻²⁰. So θ > 0 on (0,∞) [PROVED-here from the Jacobi identity, CITED Jacobi (from memory)].
- Pólya kernel: Φ(u) = 2e^{3u/2} K(e^{2u}) and Ξ(z) = Λ(1/2+iz) = ∫_ℝ Φ(u) e^{izu} du. The law K(1/t) = t^{3/2}K(t) is equivalent to Φ being even. The moments are b_m = ∫_0^∞ u^{2m}Φ(u) du, so Ξ(z) = 2Σ(−1)^m b_m z^{2m}/(2m)!.
- Numerical method: every kernel is evaluated on the grid x = log t ∈ [−9, 9] with step 0.04. For t < 1 the script uses the transformation law, D^jθ(t) = t^{−3/2}[(−3/2 − D)^j θ](1/t) with D = t d/dt, which avoids cancellation. Mellin integrals and moments use the trapezoid rule in x, which is spectrally accurate here. Derivatives in t come from t^k d^k/dt^k = Σ_j s(k,j) D^j (signed Stirling numbers of the first kind).

## 1. The kernels

**O-FE** (p = 5, β₀ = 0.8). G = L(1 + p^{β₀−s})(1 + p^{1−β₀−s}). Its FE-symmetric completion is Λ_G = p^{s−1/2}(1 + p^{β₀−s})(1 + p^{1−β₀−s}) Λ. Using p^{−s}Λ(s) = p ∫θ(p²t) t^w dt/t:

K_G(t) = p^{−3/2} θ(t/p²) + C θ(t) + p^{3/2} θ(p²t), with C = p^{β₀−1/2} + p^{1/2−β₀} = 2cosh((β₀−½)log p).

Equivalently, Φ_G(u) = Φ(u − log p) + C Φ(u) + Φ(u + log p), so Ξ_G(z) = Ξ(z)(2cos(z log p) + C). [PROVED-here]
The uncompleted series Σ n a_G(n) e^{−πn²t/4} = θ(t) + Cp^{3/2}θ(p²t) + p³θ(p⁴t) is p^{3/2}K_G(p²t).

- The transformation law K_G(1/t) = t^{3/2}K_G(t) holds exactly, and was checked to 10⁻¹².
- The Mellin transform matches Λ_G at s = 2 and s = 0.3 + 1.7i to about 10⁻³⁰.
- **K_G > 0 on all of (0,∞)**, because it is a combination of positive dilates of θ with positive coefficients. [PROVED-here]

**DH.** f = ((1−iκ)/2)L(s,χ₅) + ((1+iκ)/2)L(s,χ̄₅), with χ₅(2) = i (an odd character), κ = (√(10−2√5) − 2)/(√5 − 1) = 0.284079…
- The real coefficients a(n) are 1, κ, −κ, −1, 0 for n ≡ 1, 2, 3, 4, 0 (mod 5).
- θ_DH(t) = Σ n a(n) e^{−πn²t/5} and Λ_DH = (5/π)^wΓ(w) f(s).
- The law θ_DH(1/t) = t^{3/2}θ_DH(t) was checked to < 10⁻¹² at 3 values of t, and the Mellin transform matches to about 10⁻³¹.
- θ_DH > 0 on the grid, and it is positive on all of (0,∞) because it is positive on [1,∞) and satisfies the transformation law. Positivity on [1,∞) is immediate from the dominant first term: at t = 1 the first term is 0.53 and the others total less than 0.05 in absolute value. [PROVED-here, elementary, as in P2 §DH: the first-term dominance on [1,∞) follows from an elementary tail bound; the grid check is numerical]

**O8c** (β₀ = 0.75, γ_a = 6.0209489047, γ_b = 10.2437703042, which are the first two zeros of L(s,χ₋₄)). Λ_P = ΛP, where P = ∏_{ρ∈{ρ₀, 1−ρ₀, ρ̄₀, 1−ρ̄₀}}(s − ρ) / [(s−ρ_a)(s−ρ̄_a)(s−ρ_b)(s−ρ̄_b)].
- P = 1 + Σ_j A_j/(s − ρ_j). The function Λ/(s − ρ) has kernel g_ρ/2, with g_ρ(t) = t^{−a}∫_t^∞ θ(u)u^{a−1} du and a = (ρ+1)/2.
- g_ρ decays at t → 0 because Λ(ρ) = 0. So **K_P = θ + Re(A_a g_a) + Re(A_b g_b)**, which is smooth, real, and decays at both ends. [PROVED-here]
- **K_P is not a theta series.** LP is not a Dirichlet series, so K_P is not of the form Σ c_n e^{−λ_n t}. It is only the inverse Mellin kernel of Λ_P.
- The Mellin transform matches at 2 values of s to about 10⁻³⁰. The transformation law follows from P(1−s) = P(s).

## 2. Property table (numerical on the grid t ∈ [e⁻⁹, e⁹]; Laguerre on finite z-windows)

| property | χ₋₄ | O-FE | DH | O8c |
|---|---|---|---|---|
| K(1/t) = t^{3/2}K(t) | yes | yes (exact) | yes | yes |
| K > 0 on (0,∞) | yes (η³) | yes (proved) | yes | yes |
| completely monotone | no (K → 0 at 0) | no | no | no |
| number of sign changes of (−d/dt)^k K, k = 1..6 | **1,2,3,4,5,6** | 5,6,7,8,9,12 | **1,2,3,4,5,6** | 3,4,5,8,9,10 |
| log-concave in log t (max D² log K) | yes (−0.974) | **no** (+6.39, for t ∈ [0.115, 8.67]) | yes (−0.638) | **no** (+0.191, for t ∈ [0.43, 2.32]) |
| Turán b_m² > (2m−1)/(2m+1) b_{m−1}b_{m+1}, m = 1..11 | yes (T_m/b_m² from 0.153 down to 0.039) | yes (0.23 down to 0.060) | yes (0.18 down to 0.041) | yes (0.17 down to 0.042) |
| first Laguerre inequality Ξ′² − ΞΞ″ ≥ 0 on the real z-window | holds on [0, 30] (min 0.156) | fails on [1.7, 5.75] | fails on [85.5, 85.9], next to the known off-line zero 0.8085 + 85.699i (from memory) | fails on [5.8, 6.2], next to the planted zero |

Notes.
- For O8c, the failure of log-concavity and the extra derivative sign changes do **not** come from the off-line zero. At β₀ = 0.55 and β₀ = 0.9 the values are essentially the same: max D² log K = 0.188 and 0.195, and the sign-change counts are (1,4,5,8,9,10) and (3,4,5,8,9,10). They come from the rational factor P, which removes the two on-line zeros ρ_a and ρ_b.
- For O-FE, the failure comes from the three dilates θ(p^{±2}t), which are spread apart by the factor p². It is present for every β₀ tested: max D² log K = 6.30, 6.32 and 6.39 at β₀ = 0.5, 0.6 and 0.8. At β₀ = 1/2, every zero of G is on the critical line, because the extra factor is (1 + p^{1/2−s})², whose zeros lie on Re s = 1/2. So the failure measures "a large extra local factor", not off-line zeros.
- The Turán inequalities at m ≤ 11 hold for all four kernels with comparable margins. Low-order Turán inequalities see only the gross shape of Φ, which is positive, even and fast-decaying. This is consistent with the Griffin–Ono–Rolen–Zagier-type asymptotics [CITED: GORZ 2019, (from memory): Jensen polynomials of fixed degree are eventually hyperbolic, from the asymptotics of the Taylor coefficients alone]. Those asymptotics also apply to these controls, because the Taylor-coefficient asymptotics are governed by the tail of Φ, and the tail has the same shape for every control.

## 3. Candidates: properties that hold for χ₋₄ but fail for both O-FE and DH

- **Shape properties of the kernel** (positivity, sign pattern of the derivatives, log-concavity in log t, low-order Turán): **none**. DH matches χ₋₄ exactly in every shape property tested, even though DH has infinitely many off-line zeros. Positivity and Turán also hold for O-FE and O8c. Log-concavity and the minimal sign pattern fail for O-FE and O8c, but the cause is not the off-line zeros (see the notes above), and DH satisfies both. So these properties carry no zero content: (N).
- **The only property that separates is the Laguerre inequality on the real axis.** It holds on the χ₋₄ window and fails for O-FE, DH and O8c near their off-line zeros. But it is a local detector of non-real zeros:
  - For every real z it is a consequence of GRH [COND GRH; CITED: Csordas–Varga 1990, (from memory): for ξ, RH ⇔ all the generalized Laguerre inequalities hold].
  - Verified on windows, it is class (d).
  - On all of ℝ, it is [REFORMULATION ≡ GRH]-strength: no unconditional proof is known, and the full family is equivalent to GRH.
- **Answer: no candidate found.**

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| θ > 0 (η³ product), Φ > 0 | N | O-FE (proved), DH, O8c | positivity survives off-line zeros (O-FE is a positive combination of dilates) |
| transformation law K(1/t) = t^{3/2}K(t) | N | all (it is equivalent to the FE) | the FE alone does not separate O-FE |
| minimal derivative sign pattern (k sign changes of K^{(k)}) | N | DH | DH has it, with infinitely many off-line zeros; the O-FE and O8c failures do not depend on β₀ |
| log-concavity of K in log t (equivalently of Φ in u, PF₂) | N | DH | same as the row above; PF₂ has no zero consequence |
| Turán inequalities for b_m, m ≤ 11 | N | O-FE, DH, O8c | low-order Turán and GORZ-type asymptotics hold for every control |
| first Laguerre inequality on real z | (d) on windows; REFORMULATION (≡ GRH-strength) on ℝ | none (it fails near every off-line zero) | a local detector of off-line zeros, with no unconditional proof |
