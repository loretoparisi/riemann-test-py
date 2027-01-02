# V6: value-distribution statistics on χ₋₄ and on controls (numerics)

Strand V6 of the Step 5 value-distribution scout ([BRIEF](BRIEF.md)). **All numbers are uncertified floats** (flint midpoints, mpmath), and are not Arb-certified.
- Script: `v6_check.py` (deterministic; seeds 11/12/13/21).
- Log: `/workspace/claude-loop/logs/valdist-v6-main.log`, plus `valdist-v6-run1-partial-tau500.log` (same parts 1–2, part 3 with τ ≤ 500, stopped early).
- Tests: `tests/test_step5_value_distribution.py` (15 passed, 2.2 s).
- Resources: 376 MB RSS, 440 s CPU.

## Setup

- **χ₋₄:** L = L(s, χ₋₄), evaluated with flint `dirichlet_char(4,3)`.
- **O-FE:** G = L·(1+5^{0.7−s})(1+5^{0.3−s}). The zeros of the extra factor are at 0.7 + iπ(2k+1)/log 5 and 0.3 + iπ(2k+1)/log 5.
- **O8c:** L·P, where the planted pair is 0.75 + iγa, 0.25 + iγa (and conjugates), with γa = 251.086563 and γb = 251.636916 (the two removed consecutive zeros).
- **DH:** f = ½(1−iκ)L(s,χ) + ½(1+iκ)L(s,χ̄), with χ mod 5, χ(2) = i and κ = 0.284079043840. The refined zero is 0.808517182 + 85.699348485i, with |f| = 8e−15.

FE residuals |Λ(s) − Λ(1−s)|/|Λ(s)| are below 1e−29 for χ₋₄, O-FE and DH (mpmath, 30 digits).

**Grid.** t ∈ [100, 400] with step 0.05 (N = 6001), at σ = 0.6 and σ = 0.75. Baseline window [400, 700].

**Random (Bohr–Jessen, BJ) models.** p^{−it} → X_p, i.i.d. uniform phases for p ≤ 10⁵, plus a Gaussian proxy for the tail, with E|Z|² = E₁((2σ−1) log 10⁵). Each model has 20 000 samples.
- BJ χ₋₄: the Euler product over odd p.
- BJ G: the same, times (1+5^{b−σ}X₅)(1+5^{1−b−σ}X₅), using the **same** X₅.
- BJ DH: the same combination of the two random Euler products (mod 5), using the same X_p. The two tails are taken as independent, which is an approximation.

**Noise floor.** The samples along t are correlated, so the KS noise is estimated empirically:
- χ₋₄ half vs half: 0.020 / 0.030 (σ = 0.6 / 0.75);
- χ₋₄ [100,400] vs [400,700]: 0.016 / 0.020;
- 400-point windows: 0.08.

## Table 1: distribution statistics

"f(<ε)" is the fraction of grid points with |F| < ε. "R" is the mean resultant length of arg F. "drift" is the slope of the unwrapped arg F along the vertical line, in rad per unit t.

| σ | function | mean log\|F\| | var | q05 / q50 / q95 | R | f(<.05) | f(<.1) | min\|F\| | drift |
|---|---|---|---|---|---|---|---|---|---|
| 0.6 | χ₋₄ | +0.002 | 0.529 | −1.21/+0.02/+1.16 | 0.763 | 0 | 0 | 0.107 | −0.0002 |
| 0.6 | χ₋₄ [400,700] | −0.002 | 0.543 | −1.18/+0.02/+1.18 | 0.760 | 0 | 0.0015 | 0.060 | – |
| 0.6 | BJ χ₋₄ | −0.005 | 0.560 | −1.22/−0.02/+1.25 | 0.755 | 0 | 0.0003 | 0.071 | – |
| 0.6 | G (O-FE) | +0.166 | 2.347 | −2.70/+0.41/+2.30 | 0.053 | 0.0345 | 0.081 | 0.008 | **−1.607** |
| 0.6 | BJ G | +0.160 | 2.379 | −2.73/+0.42/+2.31 | 0.051 | 0.0344 | 0.084 | 0.007 | – |
| 0.6 | O8c | +0.004 | 0.527 | −1.20/+0.03/+1.16 | 0.759 | 0 | 0 | 0.106 | **−0.0211** |
| 0.6 | DH | +0.018 | 0.490 | −1.13/+0.09/+1.10 | 0.759 | 0.0008 | 0.0020 | 0.024 | **−0.126** |
| 0.6 | BJ DH | +0.034 | 0.498 | −1.13/+0.05/+1.15 | 0.729 | 0.0011 | 0.0052 | 0.007 | – |
| 0.75 | χ₋₄ | +0.001 | 0.253 | −0.77/−0.04/+0.88 | 0.880 | 0 | 0 | 0.230 | −0.0014 |
| 0.75 | BJ χ₋₄ | −0.003 | 0.257 | −0.81/−0.02/+0.85 | 0.880 | 0 | 0 | 0.217 | – |
| 0.75 | G (O-FE) | +0.005 | 1.875 | −2.70/+0.33/+1.82 | 0.279 | 0.0343 | 0.078 | 0.009 | −0.011 |
| 0.75 | BJ G | +0.001 | 1.874 | −2.72/+0.31/+1.77 | 0.281 | 0.0352 | 0.077 | 0.009 | – |
| 0.75 | O8c | +0.000 | 0.259 | −0.77/−0.04/+0.88 | 0.877 | 0.0003 | 0.0005 | **0.018** | −0.0014 |
| 0.75 | DH | +0.004 | 0.239 | −0.82/+0.00/+0.81 | 0.881 | 0.0003 | 0.0012 | **0.026** | **−0.062** |
| 0.75 | BJ DH | −0.003 | 0.254 | −0.85/+0.02/+0.75 | 0.875 | 0.0007 | 0.0022 | 0.010 | – |

BJ χ₋₄ variance check: ½ Σ Li₂(p^{−2σ}) + tail = 0.558 / 0.255, against sample values 0.560 / 0.257.

## Table 2: two-sample KS distances (log|F| / arg F)

| pair | σ = 0.6 | σ = 0.75 | verdict |
|---|---|---|---|
| noise: χ₋₄ [100,400] vs [400,700] | 0.016 / 0.010 | 0.020 / 0.012 | floor |
| χ₋₄ vs BJ χ₋₄ | 0.029 / 0.012 | 0.019 / 0.014 | ≈ floor (slow convergence at σ = 0.6) |
| O8c vs χ₋₄, full window | 0.005 / 0.003 | 0.006 / 0.006 | **blind** |
| O8c vs χ₋₄ in W_in = [γa±10] (n = 400) | 0.045 / 0.050 | 0.073 / 0.080 | **blind** (the 400-point floor is 0.08) |
| O8c vs χ₋₄ in W_out = [γa+40, γa+60] | 0.020 / 0.003 | 0.023 / 0.005 | blind |
| G vs χ₋₄ (same t) | 0.256 / 0.285 | 0.269 / 0.302 | separates |
| G vs BJ G | 0.020 / 0.007 | 0.012 / 0.014 | G matches **its own** Euler model |
| DH vs χ₋₄ | 0.038 / 0.015 | 0.066 / 0.042 | weak separation (different conductor) |
| DH vs BJ DH | 0.055 / 0.020 | 0.025 / 0.015 | ≈ own model (the σ = 0.6 gap may come from the tail approximation) |

## Table 3: self-approximation (part 3)

- D is the disk of radius 0.05 around s0, and d(τ) = max over ∂D (16 points) of |F(z+iτ) − F(z)|, for τ ∈ (0, 300] with step 0.05.
- m = min over ∂D of |F|.
- When d(τ) < m, Rouché says that F(·+iτ) has the same number of zeros in D as F.

| F @ s0 | \|F(s0)\| | m | min d | d<0.05 | d<0.1 | d<0.25 | d<0.5 | d<m |
|---|---|---|---|---|---|---|---|---|
| χ₋₄ @ 0.75+100i | 0.807 | 0.724 | 0.031 | 0.0005 | 0.0047 | 0.083 | 0.408 | 0.607 (no zero) |
| χ₋₄ @ 0.7+99.551i | 1.338 | 1.269 | 0.031 | 0.0003 | 0.0020 | 0.022 | 0.103 | 0.756 (no zero) |
| G @ zero 0.7+99.551i | 6e−15 | 0.050 | 0.021 | 0.0165 | 0.063 | 0.159 | 0.255 | **0.0167 (one zero in the shifted disk)** |
| DH @ zero 0.8085+85.699i | 8e−15 | 0.062 | 0.062 | 0 | 0.0008 | 0.0065 | 0.045 | **0.00017 (one zero)** |
| DH @ 0.75+100i | 0.713 | 0.682 | 0.030 | 0.0010 | 0.0093 | 0.139 | 0.405 | 0.569 (no zero) |

For G, the recurrent shifts lock to the period 2π/log 5: the median distance of τ/period to an integer is 0.064, against 0.25 for uniform τ.

## Findings

1. **Blind statistics (F1).** Mean, variance and quantiles of log|F|, the distribution of arg F, and the KS distance to the BJ model are all blind to planted zeros. For O8c, which is χ₋₄ with one planted FE-pair, the full-window KS distance (≤ 0.006) is below the noise floor. Even in the 20-unit window containing the planted zero, the KS distance (0.045 to 0.080) is at the 400-point floor. The pair changes only O(1/H) of the mass, so any statistic that is continuous in the empirical measure cannot see a finite (or o(T)) set of off-line zeros. [numerical illustration, uncertified; the mechanism is PROVED-here, elementary: the empirical measures differ by at most O(#zeros · width / H).]

2. **O-FE separates, but not because of its zeros (F2).** G is far from χ₋₄ (KS about 0.26 to 0.30, variance 2.35 against 0.53), yet it matches its own random Euler model BJ G (KS 0.012 to 0.020). Two observations show the separation comes from the altered local factor at p = 5:
   - The separation has the same size at σ = 0.6, where no zero of G lies on the line.
   - A local modification with no zero in the strip should separate just as well. [CONJ; this control was not run here.]

   This is the per-prime (S5) information, a closed family. The random model "knows" about the zeros of G only because 1 + 5^{b−σ}X₅ can vanish on the circle when σ = b (test `test_bj_ofe_model_small_values_at_b`).

3. **DH (F3).** DH matches its own combination-of-Euler-products random model (KS 0.025 at σ = 0.75), and it is only weakly distinguished from χ₋₄ (0.04 to 0.07). That gap is expected for a different function, so it is not a zero signal.

   The only DH-specific signal is at small values: at σ = 0.75, min|f| = 0.026 and f(<0.1) = 0.0012, against min|L| = 0.23 and f(<0.1) = 0. The BJ DH model shows the same pattern: P(|f_X| < 0.05) ≈ 7e−4, against 0 of 20 000 samples for BJ χ₋₄. In a window of length H, however, these are 2 to 7 grid points sitting next to individual DH zeros with Re ρ close to 0.75. The "small-value frequency" at a fixed ε > 0 is therefore a count of near-zeros, i.e. zero location.

   Background from memory, (N) side: the lower tail of log|L| for an Euler-product model is double-exponentially thin (Lamzouri, from memory), but a discrepancy bound for a fixed ε gives no zero information. Turning it into a zero statement needs ε → 0 at a rate tied to T, i.e. Jensen or Littlewood counting. That is the zero-density/argument route, (c).

4. **The unwrapped-arg drift separates, because it is the argument principle (F4).**
   - G at σ = 0.6: −1.607 rad per unit t, against −log 5 = −1.609, i.e. one zero per period to the right.
   - O8c at σ = 0.6: −0.0211 × 300 = −6.33 ≈ −2π, the one planted zero.
   - DH: −0.126 at σ = 0.6 and −0.062 at σ = 0.75, i.e. about 6 and 3 zeros to the right in [100, 400].
   - χ₋₄: ≈ 0.

   This is Littlewood's lemma / Speiser-type counting, already closed (step5-speiser).

5. **Recurrence (F5).** Near a zero, Bagchi-type self-approximation separates only through Rouché, i.e. by locating a zero in the shifted disk.
   - The raw recurrence fractions for χ₋₄ and DH at generic points are comparable (d < 0.1: 0.0047 and 0.0093). G recurs *more* often at its zero (d < 0.1: 0.063), because of the periodic factor.
   - At a zero, d(τ) < m forces an off-line zero in the shifted disk. This happens at a positive fraction for G (0.0167, consistent with G's zero density ≍ T on Re s = 0.7) and essentially never for DH (0.00017, i.e. one shift). For χ₋₄ there is no zero to start from.
   - So strong recurrence, the property [CITED: Bagchi 1981 thesis / 1987 (from memory): ζ is strongly recurrent in 1/2 < σ < 1 ⟺ RH; the same for Dirichlet L], is not refuted by G at its planted zeros: they recur with positive frequency (the period 2π/log 5), although G has off-line zeros of positive density. Full strong recurrence of G is ⟺ GRH(χ₋₄) (V1 §2), and DH is strongly recurrent because it is strongly universal (V1 T3); the rare DH hits above (d < m) only mean that its recurrence density at ε = m is small, not zero.
   - Bagchi's implication "recurrence ⇒ no off-line zero" uses zero density: a positive-density set of shifts at a zero gives ≫ T zeros, which contradicts N(σ,T) = o(T). It applies only to functions that satisfy a density theorem. This is [REFORMULATION ≡ GRH] on the (Z) side, driven by (c).

## Verdict

- **Blind:** the moments and quantiles of log|F|, the arg distribution, and the KS distance to the Bohr–Jessen model, for the planted controls O8c (and, relative to each function's own random model, for G and DH).
- **Separating:**
  - the KS distance / variance for O-FE. The cause is the local factor, i.e. (S5), closed; it is not the zeros.
  - the small-value frequency and min|F|;
  - the arg drift;
  - recurrence with a Rouché margin.

  The last three separate only by locating individual zeros, i.e. counting. All are (N), or (Z) via counting, no stronger than zero density. The recurrence route is ≡ GRH (Bagchi).
- No statistic tested here gives a zero constraint on χ₋₄ beyond the classical one.
