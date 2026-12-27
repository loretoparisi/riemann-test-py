# Step 2 U4: numerics for the ζ case (done criteria written before building the checks)

## The question

Step 2 U4 is the trivial-character case of the Hardy–Littlewood equivalence. Let

    M_ζ(x) = Σ_n μ(n)/n · e^{−x/n²} = Σ_k (−x)^k/(k! ζ(2k+1)).

There is no constant term: the would-be constant Σ μ(n)/n = 1/ζ(1) is 0, which is PNT strength. On −1 < Re s < 0 the
Mellin transform of M_ζ is

    H_ζ(s) = Γ(s)/ζ(1 − 2s) = −2Γ(s+1)/Z₁(1 − 2s),    Z₁(w) = (w − 1)ζ(w)  (Mathlib's `riemannZeta₁` form).

The second form follows from Γ(s) = Γ(s+1)/s and (1 − 2s − 1)ζ(1 − 2s) = −2s ζ(1 − 2s). Z₁ is entire with Z₁(1) = 1,
so the pole of Γ at s = 0 and the pole of ζ at w = 1 cancel: H_ζ is analytic at 0 with H_ζ(0) = −2.

Lean proves (Hardy–Littlewood 1918, L² form):

1. RH ⇔ ∫₀^∞ |M_ζ|² x^{1−2α} dx < ∞ for every α ∈ (3/4, 1);
2. the Step 1 threshold: a finite norm at α excludes zeros of ζ with Re w > 2α − 1.

The numerics below test the analytic input (S1), the Mellin identity (S2), the pointwise RH signature (S3), the norm
and its Plancherel form (S4), and the threshold on a planted off-line zero (S5). They are numerical evidence, not
proof. Every item that uses the zero expansion uses zeros that are on the line by computation (ordinates below 80),
so it tests the expansion and the identities, not RH.

## Predictions

Notation as in `hlr` and `uncond`. The residue expansion is M_ζ(x) = Σ_ρ c_ρ x^{−(1−ρ)/2} + Σ_{m≥1} t_m x^{−(1+2m)/2},
with c_ρ = Γ((1−ρ)/2)/(2ζ′(ρ)), t_m = Γ(m + 1/2)/(2ζ′(−2m)), A = Σ|c_ρ| = 2.934e-5 and Σ|c_ρ|² = 4.28e-10. The trivial
terms start at x^{−3/2}. The blow-up constant is B = (1/2)Σ|c_ρ|² = 2.140e-10, as in `combined`.

1. **S1, analyticity at 0.** Taylor: Γ(1+s) = 1 − γs + O(s²) and Z₁(1 + u) = 1 + γu + O(u²) (Stieltjes), so
   Z₁(1 − 2s) = 1 − 2γs + O(s²) and H_ζ(s) = −2(1 − γs)/(1 − 2γs) + O(s²) = −2 − 2γs + O(s²). Hence |H_ζ(s) + 2| = O(|s|), (H_ζ(s) + 2)/s → −2γ =
   −1.1544313298, with error O(|s|), from every direction. Z₁ computed independently from the Stieltjes series
   Z₁(w) = 1 + Σ_{n≥0} (−1)^n γ_n (w − 1)^{n+1}/n! must reproduce Γ(s)/ζ(1 − 2s) through the clean form.
2. **S2, Mellin.** ∫₀^∞ M_ζ(x) x^{s−1} dx = H_ζ(s) on −1 < Re s < 0, from the power series on [0, X₀] and the zero
   expansion in closed form beyond X₀ (as `hlr.mellin_strip`). This is a theorem. With the zeros on the line the
   integral also converges on 0 ≤ Re s < 1/4 (the RH side), and in particular ∫₀^∞ M_ζ(x) dx/x = H_ζ(0) = −2.
3. **S3, RH signature.** The Möbius sum agrees with the zero expansion up to x = 1e11 (as in U1). The decade maxima
   P_k = max_{[10^k, 10^{k+1})} x^{1/4}|M_ζ(x)| stay bounded: they fall from ≈ 0.76 (near x ≈ 3) while the trivial
   x^{−3/2} term dominates, and settle at ≈ A from x ≈ 1e7 on. The Möbius sum alone (no zeros), on a dense grid of
   1e2 ≤ x < 1e8, gives the same decade maxima. With the zeros on the line, x^{1/4}|M − trivial| ≤ A, its decade RMS
   is ≈ (Σ|c_ρ|²)^{1/2}, and the envelope slope of |M − trivial| is −1/4.
4. **S4, norms.** N(α) = ∫₀^∞ |M_ζ|² x^{1−2α} dx with c = 1 − α. ∫₀¹ converges for all α < 2 (M ~ −x/ζ(3) at 0), and
   with the zeros on the line the tail converges for α > 3/4. So N(α) is finite and independent of the cut X₀, and
   by Plancherel N(α) = (1/2π)∫|H_ζ(c + it)|² dt. The tail beyond X is ≈ Σ|c_ρ|² X^{3/2−2α}/(2α − 3/2). As α → 3/4⁺
   (h = 1/4 − c → 0), hN → B: in the closed-form tail the diagonal terms are |c_ρ|² X₀^{−2h}/(2h), so
   hN = (1/2)Σ|c_ρ|² X₀^{−2h} + O(h) = B + O(h). Because B = 2.1e-10
   is tiny next to the background N ≈ 1.25, the norm is flat until h ≈ h₀ = B/N_bg ≈ 2e-10 and then grows like B/h
   (known from `combined`, critical-blowup).
5. **S5, threshold (planted zero).** D(w) = ζ(w)(1 − 2^{β−w}) with β = 0.8. 1/D = (1/ζ)·Σ_k 2^{kβ}2^{−kw}, so
   M_D(x) = Σ_m a_m/m e^{−x/m²} = Σ_{k≥0} r^k M_ζ(x/4^k), r = 2^{β−1}. Unlike χ₋₄ (`converse`), μ(2) ≠ 0 here, but
   the composition identity does not need χ(2) = 0: it is the Dirichlet convolution with the powers of 2. Mellin:
   Γ(s)/D(1 − 2s) (still analytic at 0, value −2/(1 − r)), with a pole at p = (1 − β)/2 = 0.1, so
   M_D ~ c x^{−0.1}, c = Γ(p)/(2 log 2 · ζ(β)) = −1.54648. Then N_D(α) diverges for α ≤ α* = (1 + β)/2 = 0.9
   (logarithmically at α*, dN/dlog X → c²), converges for α > 0.9, while ζ's own norm is finite at α = 0.85 and
   0.9. Consistent with the Lean threshold: finite at α = 0.95 excludes Re w > 0.9 (β = 0.8 is allowed); a zero at
   β = 0.8 makes every α ≤ 0.9 infinite.

## Numerics

ζ zeros below height 80 (21 zeros) from `zeros.first_zeros`. M on [0, 100] from `hlr.Series`, at large x from
`hlr.MobiusSum` (N = 1e7, J = 3; N = 1e6 in `--quick`) and `hlr.ZeroExpansion`. Line norms from
`combined.line_norm_x` / `line_norm_mellin`; partial integrals and tails from `uncond`. M_D from `converse.MD` with
χ = None, cross-checked by a direct Dirichlet sum written for ζ (tails in mpmath). Quadratures are Gauss–Legendre
panels in u = log x or mpmath tanh-sinh.

A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| 1 | `analytic` | at 40 digits, \|s\| ∈ {1e-2, 1e-3, 1e-4, 1e-5, 1e-6}, 8 directions θ = kπ/4: \|H(s) + 2\| ≤ 1.5\|s\|; \|(H(s) + 2)/s + 2γ\| ≤ 5\|s\|; ratio of that error between consecutive radii in [5, 20] (≈ 10 per decade: O(\|s\|)); clean form −2Γ(s+1)/Z₁(1−2s) with Z₁ from the Stieltjes series (40 terms) equals Γ(s)/ζ(1−2s) to 1e-25 relative at the 40 points and at \|s\| = 0.1; the clean form at s = 0 is exactly −2 |
| 2 | `mellin` | s ∈ {−0.9, −0.7, −0.3, −0.5+3i, −0.05, −0.001}, X₀ ∈ {30, 50}: \|x side − H(s)\| ≤ 1e-14 relative; RH side s ∈ {0, 0.1, 0.2, 0.1+2i}: ≤ 1e-12 relative, in particular \|∫₀^∞ M dx/x + 2\| ≤ 2e-12 |
| 3 | `rh-signature` | series vs zero expansion at x ∈ {1, 10, 50, 100}: x^{1/4}\|diff\| ≤ 1e-10; Möbius sum vs zero expansion at 20 log-spaced x ∈ [1e2, 1e11] (1e9 in `--quick`): x^{1/4}(\|diff\| + budget) ≤ 1e-8; decade maxima P_k, k = 0 … 10 (8 in `--quick`): all ≤ 1 and, for k ≥ 7, within [0.99, 1.001]·A; Möbius-only dense scan (300 points per decade, 1e2 ≤ x < 1e8, N = 1e6): decade maxima / expansion-grid maxima in [0.98, 1 + 1e-6]; sup x^{1/4}\|M − trivial\| ≤ A(1 + 1e-6); decade RMS of x^{1/4}(M − trivial) over (Σ\|c_ρ\|²)^{1/2} in [0.8, 1.25]; log-log slope of the decade envelope of \|M − trivial\| within 0.02 of −1/4 |
| 4 | `norms` | α ∈ {0.8, 0.9, 0.95}: x side for X₀ ∈ {20, 30, 50} spread ≤ 1e-12 relative, x side vs line integral ≤ 1e-9 relative; partial integrals I(X), X = 1e3, 1e5, …, 1e11: I(X) + tail(X) = I(∞) to 1e-12, each segment > 0 and equal to tail(X_i) − tail(X_{i+1}) to 1e-8, tail(1e11)·X^{2α−3/2}(2α − 3/2)/Σ\|c_ρ\|² ∈ [0.5, 2]; c ∈ {0.05, 0.1, 0.15, 0.2, 0.24}: line integral finite and = x side to 1e-9; growth h = 1/4 − c ∈ {1e-1, …, 1e-12}: hN/B − 1 at h = 1e-12 ≤ 1e-2, error ratios per decade over the last three steps in [9, 11], quadratic extrapolation of hN to h = 0 within 1e-6 of B; line integral at h = 1e-2 (and 1e-9, not in `--quick`) = x side to 1e-9 |
| 5 | `planted` | composition M_D vs direct Dirichlet sum (N = 1e7; 1e6 in `--quick`) at x ∈ {1e3, 1e6, 1e9}: \|diff\| ≤ 1e-9; c closed form vs −lim (s − p)Γ(s)/D(1 − 2s) ≤ 1e-9 relative; α* = 0.9: period mean of dN/dlog X over [1e8, 4e8) within 1e-4 of c², (N(1e8) − N(1e6))/(c² log 100) within 1e-3 of 1; α = 0.95: N(X) + c²X^{−0.1}/0.1 relative spread ≤ 1e-4 over 13 points in [1e5, 1e8]; α = 0.85: log-slope of dN/dlog X on [1e6, 1e11] within 1e-3 of 1 + β − 2α = 0.1; ζ's own norm at α = 0.85 and 0.9 finite (x side = line integral to 1e-9) |
| 6 | `verdict` | prints the prediction → check table |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 6/6 in one pass.

The thresholds come from a short scouting run of the numerics (not of the checks), recorded below.

## Results and convergence log

Scouting (numerics only, before the checks were written):

- (H(s) + 2)/s at \|s\| = 1e-2: −1.127 … −1.182 depending on direction; at 1e-6: −1.1544286 … −1.1544341, against
  −2γ = −1.1544313. The second Taylor coefficient is ≈ −2.7.
- `hlr.mellin_strip` (it already supports ζ) at s = −0.3 … −0.001: relative error ≤ 4e-17. It cannot take s = 0
  (the c₀X₀^s/s term with c₀ = 0 is 0/0), so `zeta_u4` has its own version without the constant.
- x^{1/4}\|M\| decade maxima from the zero expansion on x ≥ 1: 0.757 (x ≈ 3.14), 0.476, 4.3e-2, 2.6e-3, 1.6e-4,
  3.3e-5, 2.96e-5, then 2.934e-5 ± 1e-8 (A = 2.9341e-5). The zero expansion diverges for x < 1 (the trivial series
  is asymptotic there), so x < 100 uses the power series.
- Line norms at c = 0.05, 0.1, 0.2, 0.24: 0.84888804706, 0.92296533485, 1.12053154820, 1.22286977983; X₀ = 20/30/50
  agree to 1e-16; line integral vs x side ≤ 2e-10 (c = 0.24).
- Growth: hN(1/4 − h)/B = 4.7e8 (h = 0.1), 5.8e3 (1e-6), 6.85 (1e-9), 1.58 (1e-10), 1.006 (1e-12). The line integral
  at h = 1e-9 took 21 s and matched the x side to 8e-11. `line_norm_x` takes c as a double: at h = 1e-12 that costs
  3e-5 relative in 2h, so `zeta_u4` forms the diagonal exponent from h directly.
- Planted: `converse.MD(None, …)` and `converse.Expansion(None, …)` work unchanged for ζ (they agree to 4e-16 at
  x = 50 … 1e6). c = −1.5464756687 (closed form) vs −1.5464756687 (residue); period-mean deviation at α* 8e-8 (1e8);
  (N(1e8) − N(1e6))/(c² log 100) = 0.99993; α = 0.95 spread 1.8e-5; α = 0.85 slope 0.100012.

Before the first run, while writing the checks, one criterion was reworded: the S1 radii were {1e-2, 1e-3, 1e-4,
1e-6} with a special ratio window for the two-decade step; a radius 1e-5 was added so that every step is one decade
and the window is [5, 20] throughout. No threshold was changed after any run.

Full pass 1 (`--quick`): 6/6 in 75 s. Full pass 1: 6/6 in 100 s. No criterion failed and none was amended after a
run; the numerics needed no fixes. Full output in `results/zeta_u4_report.txt`.

| Quantity | Predicted | Measured |
|---|---|---|
| max \|H(s) + 2\|/\|s\|, \|s\| = 1e-2 … 1e-6, 8 directions | ≤ 1.5, → 2γ = 1.1544 | 1.1818, 1.1572, 1.1547, 1.15446, 1.15443 |
| \|(H(s) + 2)/s + 2γ\| | O(\|s\|) | 2.738e-2, 2.729e-3, 2.728e-4, 2.728e-5, 2.728e-6 (ratio 10.03, 10.00, 10.00, 10.00; second Taylor coefficient \|a₂\| = 2.7283) |
| −2Γ(s+1)/Z₁(1−2s), Z₁ from 40 Stieltjes terms, vs Γ(s)/ζ(1−2s) | ≤ 1e-25 | ≤ 8.8e-37 (\|s\| ≤ 1e-2), 1.1e-41 (\|s\| = 0.1); exactly −2 at s = 0 |
| ∫₀^∞ M x^{s−1} dx vs H(s), −1 < Re s < 0 (6 points, X₀ = 30, 50) | ≤ 1e-14 | ≤ 1.1e-16 (≤ 1.3e-28 at the real points) |
| the same on the RH side s = 0, 0.1, 0.2, 0.1+2i | ≤ 1e-12 | ≤ 1.3e-27; ∫₀^∞ M dx/x = −2.000000000000000 |
| series vs zero expansion, x ≤ 100 (x^{1/4} units) | ≤ 1e-10 | 2.8e-13 |
| Möbius sum (N = 1e7) vs zero expansion, 20 points in [1e2, 1e11], incl. budget | ≤ 1e-8 | 2.5e-10 |
| decade max x^{1/4}\|M\|, k = 0 … 10 | bounded, → A = 2.93414e-5 | 0.757, 0.476, 4.35e-2, 2.58e-3, 1.58e-4, 3.34e-5, 2.964e-5, 2.9340e-5, 2.9323e-5, 2.9330e-5, 2.9336e-5 (k ≥ 7: 0.99937–0.99994 A); max on (0, 1] 0.4805 (at x = 1) |
| Möbius-only dense scan (N = 1e6, 300/decade, 1e2 … 1e8) / expansion-grid maxima | [0.98, 1] | 0.9998–1.0000; pointwise vs expansion 4.3e-12 |
| sup x^{1/4}\|M − trivial\| on [1e2, 1e11] | ≤ A | 0.999971 A |
| decade RMS / (Σ\|c_ρ\|²)^{1/2}; envelope slope of \|M − trivial\| | ≈ 1; −1/4 | 0.984–1.014; −0.2494 |
| N(α) = ∫₀^∞\|M\|²x^{1−2α}, α = 0.8 / 0.9 / 0.95 | finite, cut-independent | 1.120531548203 / 0.922965334852 / 0.848888047056; X₀ spread ≤ 2.2e-16 |
| line integral (1/2π)∫\|H(c+it)\|²dt vs x side | equal | ≤ 2.2e-16 (α = 0.8, 0.9, 0.95); c = 0.15: 1.0124962838, c = 0.24: 1.2228697796 (2e-10) |
| I(X) + tail(X) = N; segments vs tail differences | ≤ 1e-12; ≤ 1e-8 | ≤ 2.2e-16; ≤ 4.3e-15 |
| tail(1e11)·X^{2α−3/2}(2α−3/2)/Σ\|c_ρ\|² | ≈ 1 (RH rate) | 1.004 / 1.013 / 1.017 |
| N(3/4 + h), h = 1e-1 … 1e-12 | flat ≈ 1.25, then ~ B/h | 1.0125, 1.2229, 1.2481, 1.2507, 1.2510, 1.2512, 1.2531, 1.2724, 1.4649, 3.391, 22.65, 215.2 |
| hN/B at h = 1e-12; error ratios per decade; extrapolation | → 1; 10; B | 1.00585; 10.000, 10.000, 10.000; 2e-16 from B (B = 2.139767e-10, N_bg = 1.250969, h₀ = 1.7e-10) |
| line integral vs x side near 3/4 | ≤ 1e-9 | h = 1e-2: 0; h = 1e-9: 2.2e-16 |
| planted M_D: composition vs direct Dirichlet sum (N = 1e7), x ≤ 1e9 | ≤ 1e-9 | 6.7e-16 |
| c closed form vs residue | equal | −1.546475668714 both (1.2e-13, the O(h) of the difference quotient) |
| α* = 0.9: period mean dN/dlog X / c² − 1; (N(1e8) − N(1e6))/(c² log 100) | 0; 1 | 7.8e-8; 0.999933 |
| α = 0.95: N(X) + c²X^{−0.1}/0.1 spread; α = 0.85: log-slope | ≤ 1e-4; 0.1 | 1.8e-5 (N_D(∞) ≈ 21.9684); 0.100012 |

Nothing is left unconverged. Caveats, stated plainly:

- Everything on the RH side (S2 for Re s ≥ 0, S3's bound by A, S4's finiteness and blow-up) uses the 21 zeros below
  height 80, which are on the line by computation; zeros higher up carry weight |Γ((1−ρ)/2)| ≲ e^{−πγ/4} and are
  invisible in double precision at any reachable x. So these items test the zero expansion and the Plancherel
  identity, not RH. The Möbius sum is the only zero-free input in S3 (to 1e11 at points, densely to 1e8).
- The growth item hN → B is close to built into the x side (its closed-form tail is B·X₀^{−2h} + O(h) by
  construction). The independent confirmation is the line integral, checked against the x side at h = 1e-9, where
  hN = 6.85 B already shows the blow-up; `combined` (critical-blowup) took the line integral down to h = 1.9e-12.
- S5 is a model with an Euler-factor-type planted zero, not a function with an Euler product and a functional
  equation; it tests the threshold mechanism (finite at α > (1 + β)/2, infinite at α ≤ (1 + β)/2) only.

## Follow-up: ζ parity (Step 3 S3.2)

Lean now also proves for ζ the unconditional results that Step 2 and S3.1 proved for χ ≠ 1: the α = 1 endpoint
∫₀^∞|M_ζ|²x⁻¹dx = 𝓒_ζ(1) = (1/2π)∫|H_ζ(iy)|²dy with |1/ζ₁| polynomially bounded on 1 ≤ Re w ≤ 3, Majorana's tower for ζ
(bounded ⇔ finite norm, RH ⇔ bounded for every α ∈ (3/4, 1), Parseval at α = 1), the classical zero-free region with
|1/ζ| ≪ log t, and |M_ζ(x)| ≤ C exp(−c′√log x) with the matching truncated-norm bound. Their numerical checks and done
criteria are in [zeta_s32_done_criteria.md](zeta_s32_done_criteria.md) (`python -m riemann_lab zeta-s32`).
