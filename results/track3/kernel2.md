# Track 3 `kernel2`: a second positive kernel that does not presuppose GRH? (numerical evidence, not proof)

Driver `riemann_lab/t3_kernel2.py` (`run()` -> `kernel2.json`, `run_small()` -> `kernel2_small.json`,
`run_extra()` -> `kernel2_extra.json`, 209 s). Test: `tests/test_t3_kernel2.py` (9 tests, about 7 s; the last pins the K5a (0.7,6) sign in 40- and 60-digit mpmath).
Models: true chi4 and zeta; planted chi4 zeros (0.8, 0), (0.6, 0) (real), (0.7, 6), (0.55, 10) (pairs); zeta + (0.8, 0),
(0.7, 6); on-line control chi4 + (0.5, 8). `alpha* = (1+beta0)/2`. Nodes: `straddle` = 8 u-nodes on [0.755, 0.985]; `left` / `right` = 6
nodes on one side of alpha* only.

**Error model.** C relative error = 10 x |C(Y=55, n_gl=32)/C(Y=45, n_gl=24) - 1| + 1e-13 (about 2e-13 for every model).
The error on a scaled lambda_min is n x the relative entry error. This is a first-order perturbation estimate, not a
rigorous bound. For Delta_T = C - N_T, the entry error is rel(C) x C / |Delta_T|, so it grows as Delta_T becomes a small tail.
Verdicts are "PSD within error" (lambda_min >= err), "negative beyond error", or "inconclusive". A diagonal entry <= 0 is
reported as negative and is already a 1x1 failure. Model checks: inverse-Mellin f equals the Moebius f to 6e-16 (chi4) and
4e-7 (zeta, truncation Nmob = 5e4). The fitted planted residues match the 1/|alpha - alpha*| singularity to 3e-3, and g = f + R
matches a direct inverse Mellin to 3e-13.

The structural facts are the ones in `t3_pick.py`. On any alpha-interval with no crossed zero line, C is a Laplace
transform of a positive density, whatever the zeros are. Planted zeros are visible only across alpha*.

| Candidate | Statement | Implied by GRH? | True data verdict (error) | Real-zero plant | Pair plant | Notes |
|---|---|---|---|---|---|---|
| C-Pick (reference) | Pick[C((a_j+a_k)/2)] PSD | yes (Lean `counterterm_pick_psd_of_grh`) | chi4 straddle +2.4e-7 (err 1.6e-12): PSD | yes, straddle only (-16.5, -15.6) | yes, straddle only (-1.9, -0.26) | one-sided node sets are blind (PSD +1e-8 to +5e-6) |
| K1 local: N_T Pick | N_T(a) = int_0^T \|f\|^2 x^(1-2a) dx, Pick PSD | unconditional (Laplace of a positive density) | 8 nodes: about -1e-13 (err 8e-13), inconclusive; 4 nodes: PSD | no (every model is inconclusive at 8 nodes and PSD at 4) | no | an unconditional theorem, so blind by construction |
| K1 remote: one-sided bound | Re f(x) >= -K x^(-1/4), x >= 1 | only with simple zeros and sum\|r_gamma\| < inf added; then asymptotically with K ~ A = sum\|r_gamma\| | chi4: sup(-f x^(1/4))/A = 0.99, 0.996 on [1e6,1e9], [1e9,1e12]. zeta: 25803 A on [1,1e3] and 1.009 A on [1e6,1e9]. So K = A holds only asymptotically; at finite x, K is set by other terms | **sign-dependent**: flagged iff f -> -inf, i.e. residue r > 0 (chi4 plants here, 6e4 A); blind for D -> -D and for the zeta plant (r < 0) | yes: chi4 (0.7,6) 13 A, zeta (0.7,6) 2e4 A; chi4 (0.55,10) only 1.35 A at 1e12 (growth x^0.025) | see below |
| K2: C - N_T | Pick[Delta_T] = Pick[C] - Pick[N_T] PSD for all T | yes; the 1x1 case is Delta_T >= 0 for all T, which is exactly `grh_iff_counterterm`, so GRH-**equivalent** | chi4 straddle: +1.36e-5 to +1.37e-5 at T = 1e3, 1e6, 1e9 (err 2e-8, 5e-7, 1.1e-5): PSD. At T = 1e12: +1.6e-5 vs err 3e-4, inconclusive. zeta: inconclusive at every T (min Delta/C falls from 1.1e-7 at T = 1e3 to 1.7e-12 at T = 1e12, still above rel(C) = 2e-13, but the small tail magnifies the error: err 1.5e-5 to 0.93 vs \|lambda_min\| <= 8e-4) | yes, with one-sided (left) nodes: chi4 (0.8,0) from T = 10, (0.6,0) from T = 100, zeta (0.8,0) at T = 1e3 | left nodes: zeta (0.7,6) at T = 1e3; chi4 (0.7,6) PSD at 1e6, negative at 1e9; chi4 (0.55,10) **PSD up to 1e12** (Delta/C 0.018 -> 0.009, slowly decreasing) | right-side nodes are blind (theory). Straddle failures are inherited from C-Pick |
| K3a: cluster Hankel | Pick of C on 3-5 nodes spaced h <= 0.004 | unconditional inside a zero-free interval | PSD / inconclusive | no | no | local CM is automatic away from alpha* |
| K3b: 2-variable Gram | N_T((a+b)/2 + i(s-t)/2) Gram PSD | unconditional | lambda_min >= 1.4e-7 for every model | no | no | Gram matrix of x^(-a-is) f |
| K3 remote | #negative eigenvalues = #crossed lines | -- | 0 negative (chi4, zeta) | chi4 (0.8,0): 1, but **(0.6,0): 3** | chi4 (0.7,6): 1; zeta (0.7,6): 2 | **false**, as the remote found |
| K4 | E = C - sum\|r_gamma\|^2 / (2(a-3/4)) (minus the planted singular parts), Pick PSD | **no**: the density \|f\|^2 - sum\|r\|^2 x^(-1/2) is not positive | Pick -6e-13 (err 1.6e-9): inconclusive; uses only \|gamma\| <= 60 | diagonal < 0 (over-subtraction) | straddle -0.10, -2.4e-4 | heuristic only; it detects only on straddling sets, so it adds nothing over C-Pick |
| K5a: Lagarias Loewner | (F(x_j)+F(x_k))/(x_j+x_k) PSD, F = xi'/xi(1/2+z), x > 1/2 | GRH-**equivalent** (positive-real F) | 4 nodes +3e-7, +2.9e-6: PSD; 8 and 12 nodes: about -1e-15 in double (round-off), +1.1e-19 and +2.2e-33 in mpmath dps 40: PSD | yes: -0.052, -0.0014 (4 nodes), -0.067 (8 nodes) | (0.7,6): **yes, but tiny**: 4 nodes PSD; 8 nodes -6.7e-13, 12 nodes -1.14e-12 (mpmath dps 40 = 60, exact L'; double -4.9e-13, -8.6e-13 depends on the difference step); (0.55,10): **no**: 4 nodes PSD, 8 nodes +1.2e-19 in mpmath (double at round-off), negative only from 20 nodes at about -5e-48 | here a "plant" adds zeros to xi without compensating poles |
| K5b: Euler/Bochner | -(L'/L)(sigma + i(t-t'), chi chi'bar) Gram PSD, sigma > 1 | unconditional (Euler product) | +0.30 to +0.80 | negative at sigma = 1.2 | negative at sigma = 1.2 | **not specific**: the on-line control (0.5,8) fails too (-2.1), because plants are not Euler products |

**Conclusion.** No candidate is both unconditional and able to detect plants. The unconditional kernels (K1 local, K3a, K3b, K5b)
are blind, or (K5b) they detect "not an Euler product" rather than off-line zeros. The kernels that detect plants (C-Pick
across alpha*, K2, K5a, K1 remote; K5a detects the real-zero plants strongly, the (0.7,6) pair only at the 1e-12 level in high
precision, and the (0.55,10) pair not at all in practice) are implied by GRH (K1 remote only with extra assumptions on the zeros), and K2 and K5a are GRH-equivalent. K2 is the most sensitive test that
works with one-sided nodes. It does not give positivity independently of GRH: it is a reformulation of `grh_iff_counterterm`
with more nodes. The extra nodes do help in practice: for chi4 (0.6,0) at T = 1e3, left Pick lambda_min is -0.046 while every
diagonal Delta_T is still > 0.

**K1 remote, a sign remark.** C is invariant under D -> -D, but f -> -f. A real zero gives f ~ -r x^(-(1-beta)/2) with
r = -Gamma(s_rho)/(2 D'(rho)). A physical real zero (L(sigma) > 0 for sigma > beta, so L'(beta) > 0) has r < 0 and
f -> +inf, so the lower bound is blind to it. Our chi4 plant factor (w - b)/(w - 3) makes D(1) < 0, an unphysical sign,
so K1 flags it. The zeta plant has the physical sign and K1 is blind to it. Heuristically (Landau's theorem on the Mellin
transform of f + K x^(-1/4) >= 0, sketch only, not checked), the bound forbids off-line pairs unless a real zero with
f -> +inf dominates. That is "GRH up to an exceptional real zero", which fits the table.

**Agreement with the remote report.**
- K1 (K ~ A, kills pairs, blind to the real plant): we **agree** for the physical sign. Two caveats: K = A holds only for
  large x (zeta needs x >~ 1e6), and the beta0 = 0.55, gamma = 10 pair is detected only weakly (1.35 A at x = 1e12).
- K1' (the Pick form): **not reproduced**, because it is not implemented here.
- K3 is false: we **agree**.
- K2:
  - Holds on true data: we **agree** for chi4 up to T = 1e9. At 1e12 we can only say "not negative" (inconclusive). For zeta
    it is inconclusive at every T in double precision: the tail Delta_T/C (min 1.1e-7 at T = 1e3 down to 1.7e-12 at
    T = 1e12) stays above the 2e-13 error of C, but the relative error of the small tail C - N_T (1.9e-6 to 0.12)
    exceeds lambda_min.
  - Kills the real plants with one-sided nodes: we **agree**.
  - Kills the pair plants: we **agree** for beta0 = 0.7 (zeta from T = 1e3, chi4 from T = 1e9). We **disagree** for the
    beta0 = 0.55, gamma = 10 chi4 pair: our left nodes stay PSD up to T = 1e12.
  - The 1x1 case is equivalent to `grh_iff_counterterm`: we **agree**.
