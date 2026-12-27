# Step 1 converse on a planted off-line zero: done criteria (written before building the checks)

## The question

The Step 1 endpoint theorem says that the weighted norm N(α) = ∫_0^∞ |M|² x^{1−2α} dx is finite for every
α ∈ (3/4, 1) under GRH, and that an off-line zero at β > 1/2 makes it infinite. The converse direction is quantitative:
a zero at β should make N(α) diverge exactly for α ≤ α* = (1 + β)/2, logarithmically at α* itself. A real L-function
has no known off-line zero, so the test plants one.

## The planted series

χ = χ₋₄ (`chi4`), β₀ = 0.8, α* = 0.9. D(w) = L(w, χ)(1 − 2^{β₀} 2^{−w}) has the zeros of L(w, χ) and the zeros
w_k = β₀ + 2πik/log 2 of the factor, all on Re w = β₀, including the real zero w₀ = β₀. 1/D(w) = Σ a_m m^{−w} with
a_m = 2^{kβ₀} μ(n)χ(n) at m = 2^k n, n odd (χ(2) = 0, so the factor does not interfere). So a_m/m = r^k μχ(n)/n with
r = 2^{β₀−1}, and e^{−x/m²} = e^{−(x/4^k)/n²}:

    M_D(x) = Σ_m a_m/m e^{−x/m²} = Σ_{k≥0} r^k M_χ(x/4^k),        M_D(0+) = 1/D(1) = 1/(L(1, χ)(1 − r)).

## Predictions

Mellin: ∫_0^∞ x^{s−1}(M_D − 1/D(1)) dx = Γ(s)/D(1 − 2s) on −1 < Re s < 0, as for M_χ. Moving the line to the right
picks up −(residue)·x^{−s} at each pole. At p_k = (1 − β₀)/2 + iπk/log 2, D(1 − 2s) = L(1 − 2s)(1 − 2^{β₀−1+2s}),
and the factor has derivative −2 log 2 there. So

    M_D(x) = Σ_k c_k x^{−p_k} + O(x^{−1/4}),     c_k = Γ(p_k)/(2 log 2 · L(β₀ − 2πik/log 2, χ)),

with c = c_0 = Γ(0.1)/(2 log 2 · L(0.8, χ)) > 0. The k ≠ 0 terms form a ripple with period log 4 in log x. Their size
is |c_1|/c ≈ 6e-5. The O(x^{−1/4}) part is the sum over the zeros of L on the line, with coefficients
c_ρ/(1 − 2^{β₀−ρ}).

1. Leading term: M_D(x) ≈ c x^{−(1−β₀)/2}, c ≈ 9.22872.
2. log(dN/dlog X) has slope 1 + β₀ − 2α in log X.
3. At α* = 0.9: dN/dlog X → c² (logarithmic divergence, the strict endpoint).
4. At α = 0.95: N(X) + c² X^{−0.1}/0.1 is constant in X (convergence, with the predicted tail).
5. Tower: S_n(α) = Σ_{m<n}|c_m(α)|², with c_m the coefficients of f = M_D − C e^{−x}, C = 1/D(1), in Majorana's basis
   ψ_m(t) = N_m t^{2α−1} e^{−t} L_m^{(2α−1)}(2t) (Laguerre parameter 2α − 1, as in `majorana_counterterm`). S_n tracks
   the x-side norm cut at the turning point t = 2n. Its dyadic increment ratio is 2^{1+β₀−2α}, and at α* its
   increments are c² log 2.
6. (Optional) Davenport–Heilbronn on the Mellin side: (c − σ)·∫_{|t−Im p|<0.3}|Γ(s)/f(1−2s)|² dt → π|R|², with
   R = −Γ(p)/(2f′(ρ)) and p = (1 − ρ)/2, at the off-line zero ρ = 0.808517… + 85.699348…i. The DH function has no
   Euler product, so no M is built from it.

## Numerics

M_D comes from the composition Σ_k r^k M_χ(x/4^k). Above Y₀ = 30, M_χ comes from its zero expansion
(`hlr.ZeroExpansion`, zeros with |γ| < 40). Below Y₀, M_D comes from its own power series
Σ_j (−y)^j/(j! L(2j+1)(1 − r 4^{−j})), through a Chebyshev fit. Two independent routes check it. The first is a
direct truncated Dirichlet sum with the `MobiusSum` tail device, which uses no zeros. The second is the full residue
expansion of Γ(s)/D(1−2s). The tower coefficients come from the generating function of the Laplace transform of f.
That transform uses the planted a_m directly (a `combined.Holo` with planted weights), not the composition.

Numerical evidence, not proof. A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| 1 | `identity` | composition vs direct Dirichlet sum (N = 1e5 and 2e5) at x ∈ {0.5, 5, 29.9, 30.1, 50, 500, 5000}: \|diff\| ≤ 1e-11; composition vs full residue expansion on [30, 1e8]: relative diff ≤ 1e-11; M_D(0+) = 1/D(1) to 1e-10 |
| 2 | `leading-coeff` | c > 0; closed form vs −(s−p)Γ(s)/D(1−2s) at s = p + 1e-12 agree to 1e-9 relative; \|c − 9.22872\| ≤ 5e-5; \|M_D(1e7)/(c·1e7^{−0.1}) − 1\| ≤ 1e-3; x^{1/4}\|M_D − Σ_k c_k x^{−p_k}\| on [1e3, 1e8] at most 1.01 × the on-line amplitude Σ\|c_ρ/(1 − 2^{β₀−ρ})\| (the remainder is the on-line x^{−1/4} part) |
| 3 | `slopes` | α ∈ {0.75, 0.85, 0.9, 0.92, 0.95}: least-squares slope of log(X^{2−2α}\|M_D(X)\|²) over X ∈ [1e6, 1e8] within 1e-3 of 1 + β₀ − 2α |
| 4 | `threshold` | at α* = 0.9: the mean of dN/dlog X over one ripple period [X, 4X) is within 1e-4 relative of c² at X = 1e8, and closer to c² than at X = 1e5; N(1e8) − N(1e6) within 1e-3 relative of c² log 100 |
| 5 | `convergence` | α = 0.95: N(X) + c² X^{−0.1}/0.1 at 13 log-spaced X ∈ [1e5, 1e8] has relative spread ≤ 1e-4; panel widths h = 0.1 and 0.05 agree to 1e-10 |
| 6 | `tower` | α ∈ {0.8, 0.9, 0.95}, n up to 6400 (1600 in `--quick`): S_n at two FFT sizes agree to 1e-10; \|S_n/N_{2n} − 1\| ≤ 5e-3 (n = 50), 5e-4 (n = 400), 1e-4 (n = 1600), decreasing in n; for α ≠ α*, dyadic ratio (S_{4n} − S_{2n})/(S_{2n} − S_n) within 2e-3 of 2^{1+β₀−2α} for n ≥ 200; at α*, (S_{2n} − S_n)/(c² log 2) within 3e-3 of 1 for n ≥ 200 |
| 7 | `dh-mellin` | (full run only) \|f(ρ)\| ≤ 1e-12 after refinement; ratios at c − σ = 0.01, 0.003, 0.001 increase; ratio ≥ 0.98 at 0.001; linear extrapolation in c − σ from the last two within 1e-3 of 1 |
| 8 | `verdict` | prints the prediction → check table |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 8/8 in one pass.

The thresholds were set from the independently reported values (c = 9.22872, M_D(1e7) = 1.841206, slopes within
6e-5, dN/dlog X = 85.1714 vs c² = 85.1692, constancy ~4e-4, tower ratios 1.0021/1.0002/1.0000, dyadic 1.1490 vs
1.1487 and 0.9339 vs 0.9330, DH ratios 0.913/0.973/0.991). A short scouting run of the numerics (not of the checks)
came first. It is recorded below.

## Results and convergence log

Scouting (numerics only, before the checks were written):

- The Chebyshev interpolant of M_D on [0, 30] (numpy `interpolate`, degree 140, then 200) had a coefficient noise floor
  of about 1e-13. Values at the ends were off by up to 5e-13. A least-squares fit on 600 Chebyshev points at degree
  48 brings this to 2e-14.
- The direct Dirichlet sum first took its tail constants T_j from the float weights a_m/m. The 1e-16 rounding of the
  head sums, amplified by x^j/j!, gave errors of 1e-8 at x = 5000. The head sums are now formed from exact integers
  in mpmath, as in `hlr.MobiusSum`. The two routes then agree to 5e-15.

Full pass 1: 7/8. `leading-coeff` failed on its last item. x^{1/4}|M_D − Σ_k c_k x^{−p_k}| reached 8.1e-3 at
x ≈ 1.3e3, above the on-line amplitude 6.95e-3. The excess is the first trivial term (w = −1, coefficient −0.345,
size x^{−1}), which x^{1/4} turns into 1.9e-3 at x = 1e3. The criterion compared the remainder with the on-line part
alone, so it was mis-stated, not the numerics.

Amendment 1. The trivial terms x^{−1}, x^{−2}, … (residues at the trivial zeros, with the same factor
1/(1 − 2^{β₀−w})) are now also subtracted before the comparison. The bound stays 1.01 × the on-line amplitude. After
this change the maximum is 6.920e-3 ≤ 6.951e-3. The x^{−1/4} sum is close to coherent at its peak, and a triangle
inequality cannot be beaten.

Full pass 2: 8/8 in 34 s (`--quick`: 7/7 in 13 s, without `dh-mellin`, tower n ≤ 1600).

| Quantity | Predicted | Measured |
|---|---|---|
| c | Γ(0.1)/(2 log 2 · L(0.8, χ)) | 9.2287155283 (residue form 9.2287155282), sign + |
| M_D(1e7) | c·1e7^{−0.1} = 1.841371 | 1.841207 (−8.9e-5, the on-line x^{−1/4} part; ripple \|c_1\|/c = 5.8e-5) |
| composition vs Dirichlet sum / residue expansion | 0 | 5.3e-15 abs / 2.3e-15 rel |
| slopes α = 0.75, 0.85, 0.9, 0.92, 0.95 | 0.3, 0.1, 0, −0.04, −0.1 | +0.29998, +0.09998, −0.00002, −0.04002, −0.10002 |
| dN/dlog X at α*, X = 1e8 | c² = 85.16919 | 85.16967 (period mean), 85.1914 (pointwise) |
| N(1e8) − N(1e6) at α* | c² log 100 = 392.2186 | 392.2288 (ratio 1.000026) |
| N(X) + c² X^{−0.1}/0.1, α = 0.95, X ∈ [1e5, 1e8] | constant | 1794.0039 … 1794.0078 (spread 2.2e-6) |
| S_n/N_{2n}, α = 0.8, n = 50, 400, 1600 | → 1 | 1.00210, 1.00021, 1.00005 |
| dyadic ratio, α = 0.8, n = 200 … 1600 | 1.14870 | 1.14878, 1.14928, 1.14933, 1.14790 |
| dyadic ratio, α = 0.95, n = 200 … 1600 | 0.93303 | 0.93352, 0.93372, 0.93367, 0.93245 |
| (S_{2n} − S_n)/(c² log 2), α* = 0.9, n = 200 … 3200 | 1 | 0.99852, 0.99887, 0.99952, 1.00015, 0.99950 |
| DH ratio at c − σ = 0.01, 0.003, 0.001 | → 1 | 0.9132, 0.9728, 0.9908; linear extrapolation 0.99982 |

All tower FFT sizes (2^15 vs 2^16) agree to 5e-14. The residual oscillation of the dyadic ratios (up to 8e-4) comes from
the on-line zero terms and the log 4 ripple, which a factor-2 window does not average out.
