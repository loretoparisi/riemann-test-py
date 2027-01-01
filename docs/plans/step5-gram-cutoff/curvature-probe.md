# Curvature probe of the counterterm metric (numerical evidence only)

Code: `riemann_lab/step5_pick_curvature.py`. Test: `tests/test_step5_pick_curvature.py` (12 tests, about 7 s).
Data: `curvature-grid.json` (this directory), written by `python -m riemann_lab.step5_pick_curvature 40 <out.json>`.

## Set-up

- `C(α) = (1/2π) ∫ |H(1−α+iy)|² dy`, `H(s) = Γ(s)(1/D(1−2s) − 1/D(1))`, with `D = L(·, χ₋₄)`. For ζ, `H(s) = Γ(s)/ζ(1−2s)`,
  which is Lean `Hzeta = −2Γ(s+1)/ζ₁(1−2s)` (so this is `countertermZeta`).
- Metric `g = (log C)''`. It is read as the y-invariant conformal metric `g(α)(dα² + dy²)` on the strip, with curvature
  `K = −(log g)''/(2g)`.
- Planted models come from `t3_pick.Model`. The zero pair is `β₀ ± 8i`, plus its FE mirror `1−β₀ ± 8i`, for β₀ = 0.8
  and 0.7. This gives pole lines at α* = 0.9 and 0.85. The mirror lines (0.6 and 0.65) lie outside (3/4, 1).
- Derivatives are exact, with no finite differences in α. With σ = 1−α we have `∂σ²∫|f|² = 4∫|f'|²`. This gives
  C', C'', C''' and C'''' from ∫ products of H, H' and H''. H' and H'' come from a 24-point Cauchy rule on circles of
  radius ≤ dist(s, poles)/4.
- Checks:
  - the integration-by-parts identity `∫Re(H''H̄) = ∫|H'|²` holds to ≤ 5e-11 relative on every grid point;
  - C agrees with `t3_pick.counterterm` to 1e-14;
  - C' and C'' match central finite differences to O(h²);
  - K from cumulants matches a finite-difference K of the exact g (−85.65 vs −85.70 at α = 0.8);
  - the results do not move when Y goes from 12 to 20 or the Gauss–Legendre order goes from 12 to 24 (K at δ = 1e-4
    is stable to 1e-12).

## Hyperbolic reference (exact)

- Half-plane Pick kernel `1/(a+b)`, i.e. `C = c/(α − a₀)`: `g = (α−a₀)⁻²` is the Poincaré metric and **K = −1**.
- More generally, `C = (α−a₀)^(−p)` gives `K = −1/p`. The Bergman kernel `1/(a+b)²` gives −1/2.
- With the Kähler normalisation `∂∂̄ log C = g/4`, all of these values are multiplied by 4.
- Pole plus background, `C = A/t + B` with u = Bt/A:
  `K = −[2 + 2u²/(1+u)² − 4u²/(1+2u)²](1+u)²/(2(1+2u))`.
  This is always < 0. It tends to −1 as u → 0 and to −∞ like −3u/4 as u → ∞.

## Numbers (grid of 37–40 points per model, including δ = 1e-5, 1e-4, 1e-3 from every singular line)

| model | min g | K range | K at δ = 1e-5 from a pole line | K near α = 1 |
|---|---|---|---|---|
| χ₋₄ true | 3.83 | [−88.1, −0.748] | −1.0001 (α = 3/4) | −0.748 |
| χ₋₄ planted β₀ = 0.8 | 4.37 | [−151.5, −1.0000] | −1.0000 (3/4), −1.0010 (0.9±) | −11.7 |
| χ₋₄ planted β₀ = 0.7 | 4.22 | [−93.2, −1.0000] | −1.0000 (3/4), −1.0001 (0.85±) | −3.92 |
| ζ true | 3.48 | [−4.4e5, −0.2987] | −4.4e4 (still in the transition; residues ~e^−22) | −0.316 |

Shape of K along each model:

- True χ₋₄: K = −1.04 at δ = 1e-4, −2.7 at 1e-3 and −23 at 0.01. It reaches a trough of −88 at α ≈ 0.796, then rises
  monotonically to −0.75 at α → 1.
- Planted models: the same cusp-then-trough profile appears on both sides of α*. The troughs are −151 (β₀ = 0.8, at
  α = 0.868) and −144 (at 0.928).
- ζ: K is flat at about −0.30 on [0.77, 1]. The 3/4 cusp shows only for δ < 0.01, because the residues are tiny.

## Findings

1. **g > 0 everywhere, for every model, including the planted ones.** g never changes sign. It blows up like
   1/δ² at each pole line instead. This matches the structural fact in `t3_pick`: on every pole-free α-interval,
   C is a two-sided Laplace transform of a positive density, so it is log-convex there. The planted zero is visible
   only as a singularity of C at α* (C = ∞), not as a sign change of g.
2. **K < 0 everywhere, and K → −1 exactly at every singular line.** Each singular line is a hyperbolic cusp
   `C ≈ A/δ + B`. The true accumulation line α = 3/4 (GRH zeros, C ≈ Σ|R_γ|²/δ) and the planted line α* give the same
   profile, with the same universal constant −1.
3. **No bound on K separates the true L from the planted models.**
   - "K ≥ −1" fails for the true L as well (trough −88).
   - "K ≤ −1/2" holds for all models.
   - "K < 0" holds for all models.
   - The profile between two lines is just the u-interpolation of the pole-plus-background formula.
   - The only difference is the extra cusp at α* inside (3/4, 1). In other words, the hyperbolic length
     `∫√g dα` diverges at an interior point.

   That is the statement "C(α) < ∞ on (3/4, 1)", and that statement is GRH for the character.
4. K < 0 is not automatic for positive Laplace transforms. For `C = cosh α` (two atoms) K = +1. So the sign K < 0
   seen here is a numerical property of these C's and not a theorem. Even if proved, it would not exclude planted
   zeros.

## Verdict

**Negative.** No local curvature condition on (3/4, 1) holds for the true L and fails near planted zeros before g
changes sign:

- g never changes sign;
- every pole-free piece of the planted C is of the same type (positive Laplace transform) as the true C;
- the cusp curvature −1 is universal.

The only distinguishing feature is where the cusps are. "No cusp, i.e. finite hyperbolic length, inside
(3/4, 1)" is equivalent to C < ∞ on (3/4, 1). That is GRH-strength and not derivable from the Euler product.
