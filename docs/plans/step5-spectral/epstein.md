# Step 5 spectral, candidate S3: lattice moduli (Epstein zeta / Eisenstein series). NEGATIVE (BLIND)

Honesty label: numerical evidence and classification only. Nothing here is certified, and nothing proves or
disproves GRH. Code: `riemann_lab/step5_spectral_epstein.py`. Tests: `tests/test_step5_spectral_epstein.py`
(11 passed in 34.9 s, `/workspace/claude-loop/logs/spectral-s3-pytest.log`).

## Set-up

`Lambda(s; tau) = pi^{-s} Gamma(s) Z(s; tau) = int_0^oo (theta_tau(t) - 1) t^{s-1} dt`, with
`Z(s; tau) = sum' y^s |m + n tau|^{-2s} = 2 zeta(2s) E(tau, s)`. It is computed from the Chowla–Selberg / Bessel-K
expansion `2 y^s Xi(2s) + 2 y^{1-s} Xi(2s-1) + 8 sqrt(y) sum_N N^{s-1/2} sigma_{1-2s}(N) K_{s-1/2}(2 pi N y) cos(2 pi N x)`.
Checks:
- Normalisation: `Z(s; i) = 4 zeta(s) L(s, chi_{-4})` (agreement to 1e-12).
- At tau = i, the zeros are the union of the zeros of zeta and of L(chi_{-4}): `N(30; i) = 13`, all of them on the line.
- At tau = i sqrt 5: `Z = 5^{s/2} [zeta L(chi_{-20}) + L(chi_{-4}) L(chi_5)]` (class number 2).

## Numbers (zeros of Lambda(.; iy) along the geodesic i -> i y)

| y | off-line zeros found (beta > 1/2, gamma < 30) | N(30) / on-line sign changes |
|---|---|---|
| 1 | none | 13 / 13 |
| 1.0515 | none: the L zero 12.988 and the zeta zero 14.135 have drifted to 13.46 and 13.57 | |
| 1.0525 | 0.59650 + 13.50758i (collision at y_c in [1.05176, 1.05195]) | |
| 1.06 / 1.07 / 1.1 | 0.874 / 1.110 / **1.75656 + 13.02378i** (beta > 1, where the Dirichlet series converges absolutely) | 14 / 10 at y = 1.1 |
| 1.6 | 0.65220 + 16.74730i, 0.94072 + 11.71570i, 0.65215 + 24.5505i, 1.12458 + 22.1806i | 18 / 10 |
| sqrt 5 (x² + 5y²) | **0.932970 + 15.668250i**, 0.93767 + 29.9834i | 22 / 18 |
| 7.055508 (= y*) | double zero at s = 1/2 (Bateman–Grosswald) | |
| 8 | real zeros 0.705504 and 1 - 0.705504 | |

At the sqrt 5 zero, the two Euler products cancel: `|zeta L(chi_{-20})| = |L(chi_{-4}) L(chi_5)| = 0.93341`.
Collision mechanism: because `Lambda(s; iy) = Lambda(s; i/y)`, tau = i is a critical point, so the zeros are stationary
there. They move at order (log y)². A zeta zero and an L(chi_{-4}) zero, which are independent at tau = i, approach
each other, collide, and leave the line with `beta - 1/2 ~ sqrt(y - y_c)`. They pass beyond sigma = 1 by y ≈ 1.066.

## Candidates and classification

| # | Candidate | Verdict | Reason (numbers) |
|---|---|---|---|
| C1 | tau-identities at i: `d_tau Lambda(s; i) = 0`, `Delta_tau Lambda = s(s-1) Lambda`, `s <-> 1-s`, reality on the line | **BLIND** | These are identities in tau, so the planted family `P(s) Lambda(s; tau)` also satisfies them. P is an entire factor with the quadruplet at 0.7 ± 8i, real on the line and symmetric, and it has an off-line zero for every tau. Relative Laplace residual: 5.4e-6 in both cases (finite differences, FD) |
| C2 | Hessian / second variation at i | **BLIND** (no sign) | Real s: saddle (`L_xx = -0.347 < 0 < L_yy = 1.569` at s = 2). At a zero of Lambda(.; i), `L_xx = -L_yy` (L_yy = 0.016034 at 1/2 + 6.0209i). This is forced by Delta, and it is the same for the planted family. The sign of the zero drift is not uniform: adjacent zeta and L zeros collide (above) |
| C3 | theta extremality, transferred by the Mellin transform: `theta_{iy} >= theta_i` (Montgomery; rectangular case = log-convexity of theta3), so `F_y = Lambda(.; iy) - Lambda(.; i)` has `F_y(sigma) > 0` and `abs(F_y(sigma+it)) <= F_y(sigma)`; also the hexagonal minimality of Rankin, Cassels, Ennola and Diananda | **BLIND** (vacuous) | It holds for every y, including y = 1.1, sqrt 5 and 8, where off-line zeros exist, even with beta > 1 or real. The consequence at a hypothetical zero of Lambda(.; i), `abs(Lambda(rho; iy)) <= F_y(beta)`, excludes no point with gamma >= 6: the ratio is <= 1.5e-3 at y = 2 and <= 1.4e-2 at y = 1.1. The planted family passes the same test (ratio <= 0.97). A Mellin transform of a positive function only bounds values by their values on the real axis |
| C4 | monotonicity of the off-line count along the geodesic through i | **BLIND**; numerically indicated **FALSE** | The window count of off-line zeros with gamma < 30 is 0, 4, 8, 4 at y = 1, 1.1, 1.6, sqrt 5, so it goes down. The zeros were not tracked across t = 30, so this is indicative only. Even if the count were monotone, it would be blind, because the planted factor shifts the count by a constant and cannot force a count of 0 at y = 1 |

No candidate is GRH-equivalent or equivalent to a zero-free half-plane. The only form equivalent to GRH is the tautology
"all zeros of Lambda(.; i) are on the line".

## Mechanism (why the lattice modulus cannot help)

1. Every exact positivity in tau, such as theta extremality, holds on an open set of tau. It is therefore shared by
   points arbitrarily close to i that have off-line zeros, at y = 1.0525 already at height 13.5. The zeros even reach
   beta > 1 by y = 1.07. A tau-local positivity therefore cannot even see the trivial zero-free region sigma > 1 at
   tau = i.
2. Every tau-differential identity commutes with multiplication by a factor P(s) that depends only on s. So the
   planted family satisfies all of them, including the critical point, the eigenvalue equation and the symmetries.
3. What protects tau = i (and tau = e^{2 pi i/3}) is arithmetic, not variational. Class number 1 gives an Euler
   product. At sqrt 5, the off-line zero comes from the cancellation of two genuine Euler products, one of which
   contains L(chi_{-4}). This is the Davenport–Heilbronn phenomenon again, and the critical-point property at i is
   only the symmetry y -> 1/y. This is O6 in a new form: the arithmetic input disappears as soon as you move off the
   CM point, and positivity in the modulus does not carry it.

## Reproduce

```
cd /workspace/claude-loop/wt/step5-spectral
OMP_NUM_THREADS=1 PYTHONPATH=$PWD flock /tmp/box-numerics-slot-2.lock /workspace/claude-loop/.venv/bin/python -m pytest -q tests/test_step5_spectral_epstein.py
```
The y-scan, the zero tracking, and the grid search for off-line zeros at 1.6 and sqrt 5 were exploratory runs, each
under 3 min. The tests re-derive every number in the table except the y = 1.1 count, which was 14 / 10.
