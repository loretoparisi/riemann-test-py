# Step 5 / Gram cutoff: numerics (L(s, chi_{-4}), true and planted)

Numerical evidence only (no proof). Code: `riemann_lab/step5_gram_cutoff.py`; tests: `tests/test_step5_gram_cutoff.py`
(11 tests, 15.9 s). Planted model: D = L * R, R rational with zeros beta0 +- 8i (optionally the FE mirror
1 - beta0 +- 8i) and poles at Re w = 3 (resp. -2), so 1/D has no new singularity in the strip;
alpha* = (1 + beta0)/2 (0.9 for beta0 = 0.8, 0.85 for beta0 = 0.7).

## Identities checked

* Mellin-Parseval (1/2pi) int Gamma(c+iy) Gamma(c'-iy) x^{-iy} dy = Gamma(c+c') x^c/(1+x)^{c+c'}:
  agrees with graded Gauss-Legendre to ~1e-15 rel. at (c, c', x) = (0.1, 0.2, 0.5), (0.05, 0.15, 3), (0.02, 0.2, 10), (0.2, 0.24, 1).
* Closed form of the truncated Gram: G_N[j,k] = g_N(c_j + c_k),
  g_N(sigma) = Gamma(sigma) sum_{m,n<=N} b~_m b~_n (mn)^{2 sigma - 1} / (m^2 + n^2)^sigma,
  b~_n = mu(n) chi(n) [e^{-nt}], b~_1 = b_1 - 1/L(1). Hankel (depends on a_j + a_k only) and PSD. Matches direct
  quadrature of H_N(c_j + iy) conj H_N(c_k + iy) to < 1e-10 (N = 60, three distinct lines).
* FE: Lambda(w) = (4/pi)^{(w+1)/2} Gamma((w+1)/2) L(w) = Lambda(1-w) to 1e-26. In s (w = 1 - 2s) the mirror is
  s -> 1/2 - s (not s -> -s): line Re s = c <-> Re s = 1/2 - c, alpha <-> 3/2 - alpha.

## Task 1: does G_N -> P? (true L)

g_N(sigma) - C(1 - sigma/2), sharp cutoff:

| sigma (alpha=1-sigma/2) | C | N=1e2 | N=1e3 | N=1e4 | N=3e4 |
|---|---|---|---|---|---|
| 0.1 (0.95) | 0.08121 | +0.0241 | +0.0078 | -0.0035 | -0.0008 |
| 0.2 (0.90) | 0.08905 | +0.0268 | +0.0093 | -0.0031 | -0.0009 |
| 0.3 (0.85) | 0.09861 | +0.0322 | +0.0124 | -0.0001 | -0.0007 |
| 0.4 (0.80) | 0.11046 | +0.0413 | +0.0196 | +0.0155 | +0.0008 |
| 0.48 (0.76) | 0.12469 | +0.0503 | +0.0306 | +0.0637 | +0.0048 |

Convergence is slow and oscillatory (sign changes, no clean power law over 1e2..3e4; envelope roughly
N^{-1/2} at sigma = 0.1-0.2, much worse as alpha -> 3/4 where the error is still ~50% of C at N = 1e4).
Abel cutoff e^{-nt}: t = 3e-3 (N = 12000) at sigma = 0.2 gives error 0.0037 (4.2% of C), no better than the sharp
cutoff at N = 3e4. Consistent with theory: the double sum is not absolutely convergent (diagonal fine, off-diagonal
grows like N^{2-2 sigma} in absolute value), and G_N -> C for all alpha in (3/4, 1) is GRH-equivalent, so numerics can
only illustrate it. Every G_N is PSD (Gram) and Hankel.

Untruncated Gram vs Pick (quadrature, true L): |P - G| / max P < 1e-11 (nodes 0.82, 0.90, 0.96) and 8e-15 (nodes
0.80, 0.86, 0.895, 0.905, 0.94, 0.98): G = P exactly, because no pole of H lies in 0 < Re s < 1/4 (all zeros up to
height 120 on the line).

## Task 1: planted model

The truncation uses the mu(n) chi(n) coefficients of the true L (R is not a Dirichlet series), so G_N converges to
the Gram/Pick of the TRUE L, never to the planted P~. Its planted analogue H~_N = Gamma(s)(D_N(w)/R(w) - K~) has Gram
converging to the planted Gram G~ (PSD) which differs from P~ (G~_N is PSD for every N, by construction).

P~ - G~ is supported exactly on pairs straddling alpha* and equals the residue term: (G - P)_jk = -/+ 2 Re(R0 H(sigma - s0))
(R0 = Res_{s0} H, s0 = (1 - rho0)/2), agreement to < 1e-8 relative (pytest) on nodes 0.88, 0.896, 0.905, 0.93
(beta0 = 0.8): min scaled eigenvalue of P~ = -0.033 (not PSD), of G~ > 0 (PSD). With a pair whose midpoint is
alpha* (nodes 0.88, 0.895, 0.905, 0.93) the Pick entry is infinite: min eig of P~ = -5.6e7, of G~ = +8.2e-4.

Sign of P~ - G~ on straddling pairs (residue formula, alpha* + d1 vs alpha* - d2, d1 in [0.002, 0.09], d2 in
[0.002, 0.08], 98 pairs each): beta0 = 0.8: all 98 positive, range [6.3e-5, 4.7e-2]; beta0 = 0.7: all 98 positive,
range [6.8e-5, 5.1e-2]. So here P~ >= G~ entrywise (only one height gamma0 = 8 tested; not a proof of a sign).

## Task 2: FE-mirror node pairs (lines c and 1/2 - c)

The mixed Pick-type entry sits on the line (c_j + 1/2 - c_k)/2; for c_k = c_j it is the line Re s = 1/4
(Re w = 1/2), where the genuine zeros make C infinite. Off the diagonal it is finite, but the contour between the two
lines crosses Re s = 1/4, so P - G = sum of residues over ALL critical-line zeros (here |gamma| <= 120), even for the
true L. Results (P - G, quadrature vs residue formula):

| model | c_j | c_k | G | P | P - G | residue formula |
|---|---|---|---|---|---|---|
| true | 0.10 | 0.35 | 0.116499 | 0.117909 | +1.410e-3 | +1.410e-3 |
| true | 0.05 | 0.30 | 0.103857 | 0.104185 | +3.28e-4 | +3.28e-4 |
| true | 0.15 | 0.45 | 0.140918 | 0.142015 | +1.097e-3 | +1.097e-3 |
| true | 0.20 | 0.45 | 0.150894 | 0.151723 | +8.30e-4 | +8.30e-4 |
| planted 0.8 + mirror 0.2 | 0.05 | 0.30 | 0.149894 | 0.154516 | +4.62e-3 | +4.62e-3 |
| planted 0.8 + mirror 0.2 | 0.15 | 0.45 | 0.200860 | 0.208839 | +7.98e-3 | +7.98e-3 |
| planted 0.8 + mirror 0.2 | 0.20 | 0.45 | 0.215013 | 0.220966 | +5.95e-3 | +5.95e-3 |

(Agreement 1e-12 relative or better. The planted row with c_j = 0.1 is invalid: the line Re s = 0.1 passes through
the planted pole. Scaled (P - G)/sqrt(G_jj G_kk) is 0.3-1.2% for true L, 2.6-3.7% planted.)
In all valid mixed entries P - G > 0, for the true L as well: the mirror construction does not separate GRH from
its failure by the sign of P - G.

## Not done (time)

Full node-set sweep (lin/u-grids incl. u = -log(alpha - 3/4) near 3/4) of min eigenvalues for G_N at N = 1e4..1e5 and
the multiplier truncation H~_N: implemented in `run("matrices")` but not run to completion (about 40 min as written).
