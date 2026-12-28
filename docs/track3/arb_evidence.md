# Track 3: Arb certificates for truncated Pick matrices of the counterterm (finite evidence only)

Task 3 of Hexley's G1 review. **This is finite evidence. It certifies nothing about GRH or RH.** The certified objects are
finitely many *truncated* integrals on finitely many nodes. The tail of each integral is not bounded unconditionally.
The test is also blind beyond a height: by [`g1_report.md`](g1_report.md) §3.4, Pick tests on fixed node sets lose
off-line zeros above `γ ≈ 16–18`, because their signal decays like `e^{−πγ/2}`.

Code: [`riemann_lab/t3_arb.py`](../../riemann_lab/t3_arb.py). Tests: [`tests/test_t3_arb.py`](../../tests/test_t3_arb.py).
Data: [`results/track3/arb_evidence.json`](../../results/track3/arb_evidence.json) (it includes the exact enclosures)
and `arb_evidence.md`. Reproduce with `OMP_NUM_THREADS=1 python -m riemann_lab.t3_arb`.

## 1. What is certified

Notation and normalisation follow `t3_pick`:

- `H_χ(s) = Γ(s)(1/L(1−2s, χ) − 1/L(1, χ))`. For ζ the term `1/ζ(1)` is 0, so `H(s) = Γ(s)/ζ(1−2s)`.
- `C_Y(α) = (1/2π) ∫_{−Y}^{Y} |H_χ(1−α+iy)|² dy`.

**Statement (for each row of the table).** Let `a_1 < … < a_n` be the listed nodes. They are exact dyadic rationals
(multiples of `2⁻²⁰`), so every midpoint `(a_j+a_k)/2` is exact. Let `P_Y = [C_Y((a_j+a_k)/2)]_{j,k}` and
`A_Y = D^{−1/2} P_Y D^{−1/2}` with `D = diag P_Y`. Then:

1. `P_Y` is positive definite, and
2. `λ_min(A_Y) ≥ σ`, where `σ` is the certified value in the table.

Both hold for the stated `Y`, the true character χ, and the integral over `[−Y, Y]` only.

Every node set spans `[0.755, 0.985]`. So it straddles every hypothetical pole line `α* = (1+β₀)/2` with
`β₀ ∈ (0.51, 0.97)`, which is the configuration in which Pick tests are not blind (`numerics.md` §2).

## 2. Method

1. **Analytic integrand.** For real `y`, with `c = 1 − α`,
   `|H_χ(c+iy)|² = G(y) := H_χ(c+iy) · H_χ̄(c−iy)`.
   This uses `conj Γ(s) = Γ(conj s)`, `conj L(w,χ) = L(conj w, χ̄)` and `conj(1/L(1,χ)) = 1/L(1,χ̄)`. `G` is meromorphic
   in `y`. It is evaluated on complex balls with `acb.gamma`, `acb.dirichlet_l(·, dirichlet_char(q, l))` and
   `acb.zeta`.
   - The Conrey indices `l` for χ and χ̄ are found by matching the label's values in `s34_decay` (checked in the tests).
   - Poles give non-finite balls, so the `analytic` flag can be ignored, as the python-flint documentation states
     for meromorphic integrands.
2. **Rigorous quadrature.** `acb.integral` (Arb's `acb_calc_integrate`) is applied on `[−Y, Y]`.
   - The interval is split at `0` and at the near-pole ordinates `−γ/2`, where the γ come from `t3_pick.true_zeros`.
     The split points only save time: any partition is rigorous.
   - The relative tolerance is `2^{−(prec−16)}`.
   - The output is a ball. Its imaginary part is checked to contain 0, and its real part is taken as the enclosure of
     `C_Y(α)`.
3. **Certificates.** The Pick matrix is assembled from the balls.
   - `LDLᵀ` without pivoting is run in ball arithmetic at `2·prec` bits. If every pivot is a ball contained in
     `(0, ∞)`, then every symmetric matrix inside the ball matrix, the true `P_Y` among them, is positive definite
     (Sylvester).
   - For the λ_min bound, the same `LDLᵀ` is run on `A_Y − σI`. The shift `σ` is the first of
     `0.9, 0.5, 0.1, 0.01` times the double-precision `λ_min` (rounded to 3 significant digits) that passes.
4. **Multiprocessing.** All midpoints of all node sets go through one process pool (8 workers, `OMP_NUM_THREADS=1`).
   Each set is certified as soon as all of its entries are available. The CPU column is the summed worker
   `process_time`. Wall time on this shared box is unreliable, because the box was oversubscribed (load 25–60 on 8
   cores) and its clock jumped during the runs.

## 3. The tail is not bounded, and why

`C(α) − C_Y(α) = (1/2π) ∫_{|y|>Y} |H|² dy` is **not** bounded here.

- An unconditional bound needs an upper bound for `|1/L(w, χ)|` on the line `Re w = 2α − 1 ∈ (1/2, 1)` for large
  `|Im w|`.
- Such a bound is a zero-free statement on that line, which is not proved here.

**Non-rigorous tail estimate.** We report `T(m) = (1/2π) ∫_{Y<|y|<50} |H|² dy`, computed with the double-precision
`t3_pick.Model.H` and graded Gauss–Legendre. Beyond `|y| = 50` the `|Γ|²` factor is below `e^{−157}`. From it we form
the Weyl margin `σ − n·max_{jk} T_jk/√(P_jj P_kk)`. If the estimate is right, the full matrix `[C(m_jk)]` is positive
definite whenever this margin is `> 0`.

With `Y = 16`, the estimated tail is at most `9.9e−21` of `C` over all labels and nodes. The largest value is on the
u-grid that reaches 0.752, and every other row is at most `4.3e−21` (rounded up). The Weyl tail term `n·max T′` is at least 5 orders
of magnitude below the certified `σ` in every row. The tightest row is ζ with n = 8: `σ = 2.22e−15` against `9.0e−21`.

## 4. Results (`Y = 16`)

Every row below is certified. "min pivot" is the lower endpoint of the smallest `LDLᵀ` pivot of the unscaled `P_Y`.

| label | n | nodes | prec (bits) | min pivot of P_Y (lower) | certified σ ≤ λ_min(A_Y) | double λ_min(A_Y) | max entry rel. radius | max tail/C (double) | n·max T′ (double) | CPU s |
|---|---|---|---|---|---|---|---|---|---|---|
| zeta | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 1.5054e-06 | 8.27e-08 | 9.1938e-08 | 4.0e-15 | 1.2e-21 | 4.5e-21 | 11 |
| chi4 | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 2.1282e-05 | 4.22e-05 | 4.6939e-05 | 2.9e-15 | 4.3e-21 | 1.7e-20 | 41 |
| chi4 | 6 | equispaced 0.7550001 … 0.9849977 | 64 | 1.0886e-07 | 5.96e-08 | 6.6238e-08 | 3.3e-15 | 4.3e-21 | 2.6e-20 | 62 |
| chi3_1 | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 2.3128e-05 | 9.52e-06 | 1.0580e-05 | 3.5e-15 | 3.1e-22 | 1.3e-21 | 53 |
| chi5_1 | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 8.8474e-05 | 0.000578 | 6.4271e-04 | 1.2e-14 | 2.7e-21 | 1.1e-20 | 149 |
| chi8b | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 7.8111e-05 | 0.00227 | 2.5239e-03 | 6.1e-15 | 1.3e-21 | 5.1e-21 | 104 |
| zeta | 6 | equispaced 0.7550001 … 0.9849977 | 128 | 1.0427e-09 | 1.36e-11 | 1.5119e-11 | 2.4e-34 | 1.2e-21 | 6.7e-21 | 118 |
| chi4 | 8 | equispaced 0.7550001 … 0.9849987 | 128 | 4.2091e-10 | 5.81e-11 | 6.4536e-11 | 9.2e-35 | 4.3e-21 | 3.4e-20 | 529 |
| chi7_2 | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 4.9717e-04 | 8.12e-05 | 9.0276e-05 | 3.9e-15 | 1.1e-22 | 4.4e-22 | 342 |
| chi4 | 5 | u-grid: 0.7519999, 0.7565851, 0.7716799, 0.8213768, 0.9849997 | 64 | 4.6448e-04 | 0.00041 | 4.5541e-04 | 4.1e-15 | 9.9e-21 | 5.0e-20 | 118 |
| zeta | 8 | equispaced 0.7550001 … 0.9849987 | 192 | 9.3736e-13 | 2.22e-15 | 2.4721e-15 | 8.4e-54 | 1.2e-21 | 9.0e-21 | 466 |
| chi13_6 | 4 | equispaced 0.7550001 … 0.9850006 | 64 | 5.1120e-04 | 0.000332 | 3.6878e-04 | 4.6e-15 | 1.7e-22 | 6.8e-22 | 789 |

Columns:
- **nodes:** the exact values are in the JSON. "equispaced" means `a_j = a_1 + jh`, with `a_1` and `h` multiples of
  `2⁻²⁰`, the dyadic version of `linspace(0.755, 0.985, n)`. The u-grid is `t3_pick.u_nodes(0.752, 0.985, 5)` rounded
  to `2⁻²⁰`.
- **n·max T′:** the Weyl term of the double tail estimate on the scaled matrix.
- In every row, `σ − n·max T′ > 0`.

**Not certified at 64 bits.** For ζ with n = 6, the 64-bit run fails: the last pivot is a ball containing 0, because
the entry radii (`4e−15` relative) are too large for a matrix with `λ_min ≈ 1.5e−11`. This is a failure of precision,
not a negative eigenvalue. At 128 bits the same matrix is certified, with `σ = 1.36e−11`. The 64-bit row is kept in
the JSON for transparency.

Cross-checks:
- The Arb midpoints agree with the double-precision `t3_pick.counterterm(·, Y=16)` to a relative difference of at most
  `2e−13`, which is the documented double floor.
- For χ₋₄ at α = 0.9 (the double nearest 0.9), a 128-bit Arb run with `Y = 20` gave `[0.089046392708292560582982775739627 ± 5.7e−34]`.
  This matches the independent mpmath sanity value `0.089046392708292560583` (`t3_crosscheck`) to all 21 digits.
  The test suite repeats a cheaper version (53 bits, `Y = 8`).
- For χ₋₄ with 8 nodes (dyadic, close to Hexley's `linspace(0.755, 0.985, 8)`), the double/mpmath `λ_min` is
  `6.4536e−11` (`g1_report.md` §3.1: `6.45266841929e−11` on the undyadic nodes). The certified bound is `σ = 5.81e−11`.

## 5. Honest limits

1. **It is not about GRH.** Pick PSD on any finite node set is implied by GRH, and in zero-free bands it holds
   unconditionally. A finite certificate cannot imply GRH.
2. **The truncation is real.** The certificate concerns `C_Y`, not `C`. Bounding the tail unconditionally is
   equivalent in difficulty to a zero-free region on the lines `Re w = 2α − 1`, which is what we lack. The tail figure
   is a double-precision estimate.
3. **The detection horizon remains.** Even for the full `C`, a hypothetical zero `β₀ + iγ` with `γ ≳ 16–18` gives a
   negative contribution of order `e^{−πγ/2}·|L′(ρ)|^{−2}` on these node sets. That is below most of the certified
   margins here (not those of ζ with n = 6 and 8, or χ₋₄ with n = 8), so a positive certificate does not in general exclude such zeros. This follows `g1_report.md` §3.4: moved pair `k = 4`
   (`γ = 16.34`) gives `λ_min ≈ −3.5e−10` on 16 nodes, and `k ≥ 5` is not detected.
4. **The node sets are finite.** They are 4–8 dyadic nodes on `[0.755, 0.985]` plus one u-grid down to `0.752`.
   - Zeros with `β₀ − 1/2 < 2(a_1 − 3/4)` put every node on the same side of `α*`, so they are invisible by
     construction. The bound is `≈ 0.01` for the equispaced sets and `0.004` for the u-grid.
   - Zeros with `β₀ > 0.97` are also invisible by construction.
   - Only 7 of the 12 labels were run: ζ, χ₋₄, χ3_1, χ5_1, χ7_2, χ8b and χ13_6. Labels not run: χ5_2, χ7_3, χ8a,
     χ11_5 and χ13_1.
5. **The trust base** is python-flint 0.9.0 (FLINT/Arb): the ball arithmetic and `acb_calc_integrate`. Nothing is
   formalised in Lean, and this is not a Lean certificate.
