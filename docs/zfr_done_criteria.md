# Step 2 U3: numerics for the zero-free-region decay (done criteria written before building the checks)

## The question

Step 2 U3 added a classical named hypothesis to the Lean development:

    ZeroFreeRegion χ c A:  for |Im w| ≥ 1 and 1 − c/log(|Im w| + 3) ≤ Re w ≤ 3,
                           L(w, χ) ≠ 0 and |1/L(w, χ)| ≤ C log(|Im w| + 3)^A

(de la Vallée Poussin / Landau). Step 3 S3.1 proves it in Lean with A = 1 for every χ ≠ 1, primitive or not
(`zeroFreeRegion_holds`; see [Z6](#z6-the-steps-of-the-lean-proof)). Under it, Lean shifts the Mellin inversion of f_χ = M_χ − e^{−x}/L(1, χ) from
Re s = 0 to Re s = σ ≍ 1/log T on the rectangle |Im s| ≤ T, with T = √log x, and proves

1. |M_χ(x)| ≤ C exp(−c′√log x) for x ≥ 2;
2. N_α(X) = ∫₀^X |M_χ|² x^{1−2α} dx ≤ C(1 + X^{2−2α} exp(−c′√log X)) for α < 1.

Here M_χ(x) = Σ μ(n)χ(n)/n · e^{−x/n²} and H(s) = Γ(s)(1/L(1 − 2s, χ) − 1/L(1, χ)) is the Mellin transform of f_χ.
Under GRH the true decay is x^{−1/4}, so the bound is weak, but it is unconditional: with the region proved,
`norm_M_le_uncond` and `truncNormSq_le_uncond` carry no hypothesis beyond χ ≠ 1.

The numerics test (Z1) the hypothesis itself on the characters used, (Z2) the contour inequality that Lean proves,
pointwise in x, (Z3) the shape of the decay, and (Z4) the shape of the N_α bound. Z3 and Z4 are sanity checks: on
any finite range of x the data cannot tell exp(−c′√log x) from x^{−1/4}, and the report says so.

## Predictions

Notation. w = 1 − 2s maps the s-plane to the L-plane: Re s = σ is Re w = 1 − 2σ, and |Im w| = 2|Im s|. The region
for c is R(c) = {|Im w| ≥ 1, 1 − c/log(|Im w| + 3) ≤ Re w ≤ 3}.

1. **Z1, the hypothesis.** For χ₋₄ and the characters mod 5, all known zeros lie on Re w = 1/2, at distance
   ≥ 1/2 − c/log 4 ≥ 0.42 from R(c) for c ≤ 0.1. Inside R(c), L is a small perturbation of its behaviour on
   Re w = 1 (endpoint E4: |1/L(1 + it)| ≤ 3.1 for |t| ≤ 1000). So on the boundary curve
   Re w = 1 − c/log(|t| + 3) we expect min |L| ≳ 0.3, R(t) = |1/L(w)|/log(|t| + 3) ≲ 1.5, with window maxima that
   do not grow (A = 1 suffices on this range; classically A = 1 is what de la Vallée Poussin gives). The same holds
   at interior levels Re w = 1 − θc/log(|t| + 3), θ ∈ [0, 1], and on Re w ∈ {1.5, 2, 3}, where the Euler product
   gives |1/L| ≤ ζ(Re w)/ζ(2 Re w) ≤ 1.6. The small box |Im w| ≤ 1, 1 − c/log 3 ≤ Re w ≤ 1 (not covered by the
   hypothesis, but crossed by the contour) has L ≈ L(1) ≠ 0.
2. **Z2, the contour bound.** For x ≥ 2, T = √log x and σ = c₁/log(T + 3), Cauchy on the rectangle gives the
   signed identity

       f(x) = (1/2π)∫_{−T}^{T} H(σ+iy) x^{−σ−iy} dy + (horizontals at y = ±T, 0 ≤ Re s ≤ σ)
              + (1/2π)∫_{|y|>T} H(iy) x^{−iy} dy,

   with no residues (H is analytic there iff L has no zeros on the corresponding w-segment). Its triangle
   inequality is the bound Lean proves:

       |f(x)| ≤ B(x) := (1/2π)[x^{−σ}∫_{−T}^{T}|H(σ+iy)| dy + ∫_0^σ x^{−u}(|H(u+iT)| + |H(u−iT)|) du
                               + ∫_{|y|>T}|H(iy)| dy].

   The right-edge points w = 1 − 2σ − 2iy lie in R(c) as soon as c ≥ 2c₁ log(2T + 3)/log(T + 3). Since (T + 3)² ≥ 2T + 3, c ≥ 4c₁
   always suffices: c₁ = 0.025 sits inside R(0.1) and c₁ = 0.05 inside R(0.2), both scanned in Z1. Sizes: on the right edge |H| is
   O(1) near y = 0 (H(σ) ≈ H(0) = 2L′(1)/L(1)² ∈ [0.3, 3.9]), so the right edge is ~ x^{−σ}, with x^{−σ} ≈ 0.7 at
   x = 1e11. The tails are ~ e^{−πT/2}. So B(x) is O(0.1–1) on the whole range while |f(x)| ≲ 1e-2 at large x: the
   ratio B/|f| should be ≫ 1 (we expect 1e2–1e6), which is the point: the bound is far from sharp. Lean's own
   majorant (`norm_fM_le_rect`): with K ≥ sup |H(s)| e^{|Im s|} over the thin region and the line Re s = 0,
   |f(x)| ≤ K x^{−σ} + 5K e^{−T/2}; it is weaker still.
3. **Z3, decay shape.** The decade maxima E_k of |M| decrease. A least-squares fit log E_k ≈ a − c′√log x gives
   c′ > 0; with x^{−1/4} decay over u = √log x ∈ [1.9, 5.0] the fitted c′ is about 2. The products
   D_k = max_{decade k} |M| e^{c′√log x} and P_k = max_{decade k} x^{1/4}|M| both stay bounded on the range. The
   fit log E_k ≈ a + p log x is equally good. **The data cannot distinguish the rates**; the check only confirms
   that the proved inequality is consistent with what M does.
4. **Z4, N_α.** For α ∈ {0.8, 0.9, 0.95}, ∫₀¹ is finite (M(0+) = 1/L(1), integrand ~ |1/L(1)|² x^{1−2α}, with
   1 − 2α > −1), and under GRH (zeros up to height 80 are on the line) N_α converges for α > 3/4 with tail
   ~ X^{3/2−2α} (or X^{1−2α} from the trivial x^{−1/2} term of the even character). So N_α(X) increases to a finite
   N_α(∞) and the ratio Q(X) = N_α(X)/(1 + X^{2−2α}e^{−c′√log X}) stays bounded by N_α(∞) for every c′ > 0: the
   unconditional shape is consistent with, and much weaker than, the GRH behaviour.

## Numerics

Characters: χ₋₄ (`chi4`, real, odd), `chi5_1` (complex, odd, exact roots of unity) and `chi5_2` (real, even), as in
`endpoint`. `chi5_3` = conj(`chi5_1`) adds nothing. L off the line comes from `endpoint.L_vec` (Hurwitz +
Euler–Maclaurin), cross-checked with `mp.dirichlet`. f and M come from `hlr.Series` (x ≤ 50), `hlr.ZeroExpansion`
(zeros below height 80, 40 in `--quick`) and `hlr.MobiusSum`. Contour integrals use 20-point Gauss–Legendre
panels. N_α uses the closed power-series form on [0, 1], `uncond.HeadIntegral` on [1, 30] and the zero expansion
(quadrature and closed form) beyond 30.

Numerical evidence, not proof. A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| Z1 | `region` | chi4, chi5_1, chi5_2; t ∈ ±[1, 1000], step 0.02 (`--quick`: ±[1, 200]): (a) `L_vec` vs mp.dirichlet at w = 1 − 0.1/log(\|t\|+3) + it, t ∈ {±1, ±7, ±63, ±300, ±999} (\|t\| ≤ T) to 1e-12 relative; (b) on each boundary curve c ∈ {0.05, 0.1, 0.2}: min \|L\| ≥ 0.2, window maxima of R(t) = \|1/L\|/log(\|t\|+3) over 1 ≤ \|t\| ≤ 10, 10–100, 100–T all ≤ 3 and the last ≤ the first (no growth); the 5 largest local maxima of R and the 5 smallest local minima of \|L\| on the c = 0.1 curve refined on a 401-point grid of ±0.05 change by ≤ 1e-3 relative; (c) interior: min \|L\| over the levels θ ∈ {0.75, 0.5, 0.25, 0} of c = 0.1 and Re w ∈ {1.5, 2, 3} (step 0.05) ≥ 0.2 and max R there ≤ 3; (d) box \|Im w\| ≤ 1, 1 − 0.2/log 3 ≤ Re w ≤ 1 (grid 0.01 × 0.01): min \|L\| ≥ 0.2; (e) distance from the known zeros (Re = 1/2, height ≤ 80) to the c = 0.1 curve ≥ 0.4 |
| Z2 | `contour` | same characters; x ∈ {2} ∪ {10^{k/3}: k = 1 … 33} (`--quick`: k ≤ 27); c₁ ∈ {0.025, 0.05}: (a) reference f: series vs zero expansion at x ∈ {10, 30, 50} to 1e-12 absolute, Möbius sum (N = 1e6) vs zero expansion at x ∈ {1e3, 1e6, 1e9} to 1e-10 absolute incl. budget; (b) Mellin inversion on Re s = 0, (1/2π)∫ H(iy) x^{−iy} dy = f(x), to 1e-12 absolute for every x; (c) the signed contour sum (right edge + horizontals + tails) = f(x) to 1e-12 absolute for every x and both c₁ (no residue: no zero crossed); (d) quadrature: panel width 0.05 vs 0.025 changes every abs piece by ≤ 1e-10 relative, tail cut \|y\| = 40 vs 60 by ≤ 1e-14 absolute; (e) \|f(x)\| ≤ B(x) at every x and both c₁, with min ratio B/\|f\| reported; (f) the right edge lies in R(c) for c = 0.1 (c₁ = 0.025) and c = 0.2 (c₁ = 0.05), i.e. 2c₁ log(2T+3)/log(T+3) ≤ c at every x; (g) Lean's majorant: K = max \|H(s)\|e^{\|Im s\|} over the thin region 0 ≤ Re s ≤ c₁/log(\|Im s\|+3), \|Im s\| ≤ 40 (grid), and \|f\| ≤ K x^{−σ} + 5K e^{−T/2} ≥ B(x) at every x |
| Z3 | `shape` | same characters; decades k = 1 … 10 of x (`--quick`: k ≤ 8), grid du = 0.002 from the zero expansion: decade maxima E_k strictly decreasing; √log fit c′ > 0; D_k = max \|M\|e^{c′√log x} satisfies max_k D_k ≤ 3 D_1 and D_last ≤ 1.5 D_1 (bounded, no net growth over the range); P_k = max x^{1/4}\|M\|: max of the last 3 ≤ max of the first 3 (no growth); the residual RMS of both fits reported, no criterion on which is better |
| Z4 | `n-alpha` | same characters, α ∈ {0.8, 0.9, 0.95}, X = 10^k, k = 0 … 11 (`--quick`: k ≤ 8): (a) ∫₀¹ closed series vs quadrature (series on [1e-12, 1] + \|1/L(1)\|²ε^{2−2α}/(2−2α) below) to 1e-9 relative; (b) N(X) + closed tail(X) = N(∞) to 1e-10 relative at every X ≥ 1e2 (below X₀ = 30 the closed tail would need the expansion where it is truncated); N(X) nondecreasing; (c) Q(X) = N(X)/(1 + X^{2−2α}e^{−c′√log X}) for c′ ∈ {0.5, 1, 2}: max_k Q ≤ N(∞)(1 + 1e-12) (bounded; C = N(∞) works); (N(X_last) − N(X_last/1e3))/N(∞) ≤ 1e-2 (N no longer grows; amended, see log) |
| Z6 | `proof` | see [Z6](#z6-the-steps-of-the-lean-proof) below (added with Step 3 S3.1) |
| Z5 | `verdict` | prints the statement → check table |


### Z6: the steps of the Lean proof

Added with Step 3 S3.1, where Lean proves `ZeroFreeRegion χ c 1` for every χ ≠ 1 (`zeroFreeRegion_holds`). The proof:
Landau's lemma bounds f′/f minus the zeros of a disc by K(M + 1)/R (`landau_logDeriv`); for Re s > 1,
\|L′/L(s, ψ)\| ≤ Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + C (`norm_logDeriv_LFunction_le`, `exists_vonMangoldt_sum_le`), the 3-4-1
inequality for −L′/L (`logDeriv_341`), \|1/L(s, ψ)\| ≤ 1 + 1/(σ − 1) (`norm_inv_LFunction_le_of_one_lt`) and
\|L(s, ψ)\| ≤ C(\|t\| + 3) on 1/4 ≤ σ ≤ 4, \|t\| ≥ 1/4 (`exists_norm_LFunction_strip_le`) give de la Vallée Poussin's
region for zeros with \|Im ρ\| ≥ 1/2 (`exists_zeroFree_LFunction`). Landau's lemma at s₁ = 1 + η/log(\|t\| + 3) + it,
η = 1/16, then gives \|L′/L(w)\| ≤ K log(\|t\| + 3) in a smaller region (`exists_norm_logDeriv_LFunction_le_log`), and
Gronwall along [Re w, Re s₁] turns \|1/L(s₁)\| ≤ 1 + log/η into \|1/L(w)\| ≪ log(\|t\| + 3). The check tests each
intermediate statement on sample points. Characters: χ₋₃ (`chi3_1`), χ₋₄, `chi5_1` (complex, χ² = `chi5_2`),
`chi5_2` (real, χ² = χ₀) and χ₋₄ induced mod 12 (`chi4@12`, imprimitive, χ ≠ 1); for each, also χ₀ (the trivial
character mod q, the Lean `1`) and χ². L′ comes from Cauchy's formula (trapezoid rule, 48 nodes, radius
min(0.05, (σ − 1)/2) near the pole of χ₀). T = 100, region grid step 0.02 (`--quick`: T = 50, step 0.05).

| # | Item | Done when |
|---|------|-----------|
| Z6a | reference | L′/L vs mp.dirichlet (derivative 1) at s ∈ {1.001, 1.01 + 3i, 0.98 + 7.3i, 2 + 40i}, for χ, χ₀, χ²: ≤ 1e-9 relative |
| Z6b | `logDeriv_341` | Re(3(−L′/L)(σ, χ₀) + 4(−L′/L)(σ + it, χ) + (−L′/L)(σ + 2it, χ²)) > 0 for σ ∈ {1.001, 1.01, 1.05, 1.1, 1.3, 1.6, 2, 3}, \|t\| ≤ T (step 0.1; `--quick` 0.25); at σ = 2, 3 and t ∈ {0, 1, 7.3, −20, T} it equals the Dirichlet-series form Σ Λ(n)n^{−σ}(3χ₀(n) + 4 Re χ(n)n^{−it} + Re χ(n)²n^{−2it}) (N = 2·10⁵) within 8× the tail bound |
| Z6c | `exists_vonMangoldt_sum_le` | g(σ) = −ζ′/ζ(σ) − 1/(σ − 1) at σ − 1 ∈ {1e-6, 1e-4, 1e-3, 1e-2, 0.1, 0.5, 1, 1.5, 2}: sup g ≤ 0 (so C = 0 works), inf g ≥ −1, g(1 + 1e-6) = −γ to 1e-5; the direct sum Σ_{n≤2·10⁵} Λ(n)n^{−σ} = −ζ′/ζ(σ) at σ = 2, 3 within the tail bound |
| Z6d | `norm_logDeriv_LFunction_le`, `norm_inv_LFunction_le_of_one_lt` | for ψ ∈ {χ, χ₀, χ²}, the σ of Z6b, \|t\| ≤ T (step 0.25): \|L′/L(s, ψ)\| ≤ Σ Λ(n)n^{−σ} and \|1/L(s, ψ)\| ≤ 1 + 1/(σ − 1) (max ratios ≤ 1), L ≠ 0 |
| Z6e | `exists_norm_LFunction_strip_le` | for ψ ∈ {χ, χ₀, χ²}, Re s ∈ {1/4, 1/2, 1, 2, 4}, 1/4 ≤ \|t\| ≤ T (step 0.05): max \|L\|/(\|t\| + 3) ≤ 5 over 1/4 ≤ \|t\| ≤ 10, and the max over 10 ≤ \|t\| ≤ T is ≤ the first (no growth) |
| Z6f | region, `zeroFreeRegion_holds`, `exists_norm_logDeriv_LFunction_le_log` | c = 0.05, 1 ≤ \|t\| ≤ T, on Re w = 1 − θc/log(\|t\| + 3), θ ∈ {1, 1/2, 0}, on Re w = 1 + η/log(\|t\| + 3) and on Re w ∈ {1.5, 2, 3}: min \|L\| ≥ 0.2; window maxima of R = \|1/L\|/log(\|t\| + 3) and D = \|L′/L\|/log(\|t\| + 3) over 1–10 and 10–T both ≤ 3, the second ≤ the first |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until every check passes in one pass (5/5, 6/6 with Z6). A tolerance
is only loosened with a line in the log below.

## Results and convergence log

Scouting (numerics only, before the checks were written):

- `L_vec` off the line: one boundary curve (2 × 50 000 points, |t| ≤ 1000) takes 3–5 s per character. min |L| on the
  c = 0.1 curve: 0.41 (chi4), 0.32 (chi5_1), 0.31 (chi5_2); window maxima of R: 1.02/0.69/0.46, 1.32/0.83/0.56,
  1.17/0.77/0.51. These fixed nothing in the criteria (≥ 0.2 and ≤ 3 were written from endpoint E4).
- Contour, chi4/chi5_1/chi5_2, x from 2 to 1e11, c₁ ∈ {0.025, 0.05}: signed contour vs f ≤ 5e-15, Mellin line vs f
  ≤ 9e-14, B/|f| from 1.03 (x ≈ 2) to 6.5e5. **Panel width 0.1 vs 0.05 changed the absolute tails by up to 8.3e-10
  relative for chi4 and chi5_1** (over the 1e-10 criterion; 0.05 vs 0.025: 6.7e-13). The tails ∫_{|y|>T}|H(iy)| are
  ~1e-5 at large x, so this is a 1e-14 absolute effect where |H| has a kink (|H| is the modulus of an oscillating
  complex function). The numerics were changed, not the tolerance: Z2 now uses widths 0.05 vs 0.025 (criterion
  text updated before the first run of the checks).
- Lean's K = max |H(s)|e^{|Im s|} on the thin region: 0.77 (chi4), 0.92 (chi5_1), 4.34 (chi5_2) at c₁ = 0.025.

Pass 1 (`--quick`): 3/5. Two failures, both in the checks, not the numerics:

1. `region`: the refinement of the c = 0.1 extrema changed by 2e-2 (chi4) and 4e-2 (chi5_2), over 1e-3. Cause:
   `t_grid` concatenates −[1, T] and [1, T], so t = −1 and t = +1 are neighbours in the array. The seam was read as a
   local maximum of R, and the ±0.05 refinement window crossed into |t| < 1, outside R(c), where R is larger.
   Fix: `refine_extrema` skips candidates whose neighbours have opposite signs and clips the window to |t| ≥ 1. After
   the fix: ≤ 2e-4. The tolerance is unchanged.
2. `n-alpha`: the item "Q(10^k) ≤ 1.01 Q(10^{k−3}) (no growth)" failed for most (χ, α, c′), at k = 3–9. Cause: the
   shape S(X) = 1 + X^{2−2α}e^{−c′√log X} equals 2 at X = 1 for every c′ and then *decreases* towards 1 over the
   whole range when c′√log X outgrows (2 − 2α) log X (for α = 0.95, c′ = 1 it decreases until log X = 25 and is back at 2 only at log X = 100). So
   Q = N/S rises even though N has converged: (N(1e11) − N(1e8))/N(∞) ≤ 4.6e-4 in every case. The item tested the
   shape, not N. **Amended** (criterion changed, logged here): it is replaced by "(N(X_last) − N(X_last/1e3))/N(∞) ≤
   1e-2", which tests what was meant: N no longer grows. The boundedness item max Q ≤ N(∞) is unchanged. It holds
   trivially, since S ≥ 1. That triviality is the honest content of Z4: the proved shape is weaker than the GRH
   behaviour.

Pass 2 (`--quick`): 5/5 in 45 s. Full pass 1: 5/5 in 96 s. Full pass 2, after wording-only edits to the summary
lines: 5/5 in 95 s, identical numbers. Full output is in `results/zfr_report.txt`.

| Quantity | Predicted | Measured (chi4, chi5_1, chi5_2) |
|---|---|---|
| `L_vec` vs mp.dirichlet on the c = 0.1 curve | ≤ 1e-12 | 1.2e-14, 7.8e-14, 8.4e-14 |
| min \|L\| on the boundary c = 0.05 / 0.1 / 0.2, \|t\| ≤ 1000 | ≳ 0.3 | 0.413/0.406/0.393, 0.324/0.319/0.308, 0.321/0.314/0.300 |
| window max of R on c = 0.1 over 1–10 / 10–100 / 100–1000 | bounded, no growth | 1.021/0.690/0.456, 1.320/0.833/0.565, 1.168/0.775/0.507 |
| same on c = 0.2 | bounded, no growth | 1.104/0.730/0.475, 1.447/0.877/0.585, 1.192/0.810/0.520 |
| interior: min \|L\| over θ ∈ {0.75, 0.5, 0.25, 0} and Re w ∈ {1.5, 2, 3}; max R | ≥ 0.2; ≤ 3 | ≥ 0.409, ≥ 0.321, ≥ 0.317; ≤ 1.30 |
| box \|Im w\| ≤ 1 near w = 1: min \|L\| | ≈ \|L(1)\| | 0.748, 0.847, 0.363 |
| known zeros (Re = 1/2, \|γ\| ≤ 80) to the c = 0.1 curve | ≥ 0.4 | ≥ 0.455, 0.449, 0.456 |
| Mellin inversion on Re s = 0 vs f(x), 34 x in [2, 1e11] | ≤ 1e-12 | 1.6e-13, 1.3e-13, 3.1e-13 |
| shifted contour (signed) vs f(x), c₁ = 0.025 / 0.05 | ≤ 1e-12, no residue | ≤ 6.4e-16, ≤ 4.8e-16, ≤ 3.5e-15 |
| right edge inside R(c): needed c, c₁ = 0.025 / 0.05 | ≤ 0.1 / ≤ 0.2 | 0.0617 / 0.1233 |
| \|f(x)\| ≤ B(x) at all 34 x, both c₁ | yes | yes, yes, yes |
| B/\|f\| (c₁ = 0.025): min (x) / max | ≫ 1 at large x | 1.04 (2.15) / 1.5e5; 1.15 (2) / 1.3e3; 1.03 (2.15) / 6.5e5 |
| B(x) at x = 2 / 1e5 / 1e11 (c₁ = 0.025) | O(0.1–1), slow decay | 0.189/0.162/0.139, 0.133/0.115/0.099, 0.901/0.771/0.664 |
| \|f(1e11)\| | ~ x^{−1/4} scale | 1.6e-5, 7.5e-5, 3.6e-6 |
| K (Lean's constant), c₁ = 0.025; \|f\| ≤ B ≤ Kx^{−σ} + 5Ke^{−T/2} | holds | 0.774, 0.924, 4.345; yes at every x |
| decade max \|M\|, x in [1e1, 1e11] | decreasing | 8.8e-2 → 4.0e-5, 6.3e-2 → 1.3e-4, 5.7e-1 → 2.6e-5 |
| fitted c′ (√log fit), residual RMS; power fit p, RMS | c′ > 0 | 2.20, 0.27; −0.33, 0.56 / 1.84, 0.12; −0.28, 0.23 / 3.08, 0.41; −0.48, 0.09 |
| D_k = max \|M\|e^{c′√log x}: max/D_1, D_last/D_1 | ≤ 3, ≤ 1.5 | 1.00, 0.61 / 1.21, 0.86 / 1.63, 0.71 |
| P_k = max x^{1/4}\|M\| over the last decades | no growth | 1.3e-2 (flat), 4.3e-2 (flat), 1.0e-2 (decreasing: trivial x^{−1/2}) |
| ∫₀¹ \|M\|²x^{1−2α}, closed vs quadrature | ≤ 1e-9 | ≤ 1.2e-14 |
| N_α(X) + tail(X) = N_α(∞), X ≥ 1e2 | ≤ 1e-10 | ≤ 2.2e-16 |
| N_α(∞) for α = 0.8 / 0.9 / 0.95 | finite (GRH) | 3.1426/6.9116/14.8415, 2.3291/5.2617/11.4506, 15.6825/27.3158/53.5243 |
| (N(1e11) − N(1e8))/N(∞), worst α | ≤ 1e-2 | 2.2e-5, 4.6e-4, 7.3e-6 (all at α = 0.8) |
| max_X Q = N/(1 + X^{2−2α}e^{−c′√log X}), c′ ∈ {0.5, 1, 2} | ≤ N(∞) | yes in all 27 cases |

What the numbers say, and what they do not:

- **Z1** is a finite scan: |t| ≤ 1000, three characters. On it, ZeroFreeRegion χ c 1 holds with C = 1.5 for
  c ≤ 0.2. R decreases window by window, so nothing suggests the log power A = 1 is tight. It does not prove the
  region for all t; that is the classical theorem, now proved in Lean (`zeroFreeRegion_holds`).
- **Z2** checks the actual inequality, pointwise. The signed contour sum reproduces f(x) to rounding, so no zero of
  L was crossed between Re s = 0 and Re s = σ. B(x) is dominated by the right edge, which decays only like
  x^{−σ} = exp(−c₁ log x/log(√log x + 3)): x^{−σ} = 0.74 at x = 1e11. The bound is far from sharp, by factors up
  to 6.5e5. It is nearly sharp only at x ≈ 2, before f starts to oscillate.
- **Z3** cannot distinguish rates. On chi4 and chi5_1 the √log fit has the smaller residual, because of the fast
  transient below x ≈ 1e3. On chi5_2 the power fit is better (p = −0.48, close to the trivial x^{−1/2} term).
  x^{1/4}|M| is flat at the GRH amplitude for chi4 and chi5_1. Neither fit is a rate claim.
- **Z4**: N_α has converged to N_α(∞) to ≤ 5e-4 by 1e11 (the GRH behaviour, with zeros below height 80 on the
  line), so any shape ≥ 1 bounds it. The proved C(1 + X^{2−2α}e^{−c′√log X}) is consistent with this, and weaker.

Nothing is left unconverged. All of this is numerical evidence on three characters and a finite range, not proof.

### Z6 results (Step 3 S3.1)

Criteria above written before the check; scouting (one run of the helpers) found the Cauchy derivative at 32 nodes
off by 2e-10 at σ = 1.001 (geometric error (1/2)^32 from the pole of χ₀), so the check uses 48 nodes; no tolerance was
changed. First run of `proof`: CONSISTENT, `--quick` in 11 s, full in 45 s (4 workers). Whole suite: `--quick` 6/6 in 57 s, full
6/6 in 141 s (output in `results/zfr_report.txt`); checks Z1–Z4 reproduce the numbers above.

| Quantity | Predicted | Measured (chi3_1, chi4, chi5_1, chi5_2, chi4@12; full run) |
|---|---|---|
| L′/L (Cauchy) vs mp.dirichlet | ≤ 1e-9 | 2.0e-11, 1.8e-10, 3.1e-10, 1.5e-11, 2.2e-10 |
| min of the 3-4-1 combination at σ = 1.001 / 2 / 3 | > 0 | ≈ 2990 / 0.13–0.44 / 0.0043–0.061 (smallest for chi4@12) |
| 3-4-1 vs its Dirichlet series at σ = 3 | ≤ tail bound 1.3e-9 | ≤ 5.0e-11 |
| g(σ) = Σ Λ n^{−σ} − 1/(σ − 1) on (1, 3] | bounded | from −0.5772 (σ → 1, = −γ) up to −0.3352 (σ = 3): C = 0 works |
| max \|L′/L\| / Σ Λ n^{−σ}; max \|1/L\| / (1 + 1/(σ − 1)) | ≤ 1 | 0.9988–0.9996 (attained by χ₀ at t = 0); 0.67–0.78 |
| max \|L\|/(\|t\| + 3) on the strip, \|t\| ≤ 10 / 10–100 | bounded, no growth | ≤ 1.015 (χ₀ mod 5) / ≤ 0.354 |
| region c = 0.05, \|t\| ≤ 100: min \|L\| | ≥ 0.2 | 0.414, 0.462, 0.353, 0.321, 0.546 |
| max \|1/L\|/log(\|t\| + 3), max \|L′/L\|/log(\|t\| + 3) | ≤ 3, no growth | ≤ 1.27, ≤ 0.82; both decrease from the 1–10 to the 10–100 window |

The intermediate inequalities hold with room except \|L′/L(s, χ₀)\| ≤ Σ Λ(n)n^{−σ} near s = 1, which is nearly an
equality there (χ₀ differs from 1 only at the primes dividing q), as expected. A finite scan on five characters; the
proof is the Lean one.
