# Step 5, candidate S2: family positivity (1 Jan 2027). Result: NEGATIVE (density-only)

**Honesty label.** Exact scaling arguments plus light float numerics (numpy, not certified). This is not progress on
`PickHypF`, on a one-sided Landau bound, on `ZeroFreeRe` for any `beta < 1`, or on GRH for chi_{-4}. No Lean was changed.

## Candidate

Embed L(s, chi_{-4}) in a family and use a positivity that holds on average:

- (i) Hecke angular characters of Q(i), lambda_k((alpha)) = (alpha/|alpha|)^{4k}, k = 0..K. The k = 0 member is
  zeta_{Q(i)} = zeta * L(chi_{-4}). |F| ~ K, analytic conductor c ~ K^2, so |F| ~ c^{1/2} (kappa = 1/2).
- (ii) Twists chi_{-4} psi, psi mod a prime q. The psi_0 member has the zeros of L(chi_{-4}) in the strip.
  |F| = q - 1, c = 4q, so |F| ~ c (kappa = 1).

Family inputs: one-level density (Iwaniec–Luo–Sarnak style) for test functions phi with supp phi_hat in [-nu, nu];
mean values / large sieve sum_f |sum a_n f(n)|^2; zero-density estimates.

Question: can family positivity exclude an off-line zero rho0 = beta0 + i gamma0 of the single member chi_{-4}?

## What is known unconditionally (references as recalled, not re-verified here)

- The explicit formula holds for every member, unconditionally. Family one-level density asymptotics are
  unconditional in the orthogonality range for Dirichlet families (Hughes–Rudnick 2003, support (-2, 2) for
  characters mod q). For the Hecke family of Q(i), the one-level density was studied by Waxman (symplectic family);
  we do not rely on its exact support range.
- Consequences such as "at most x% of members vanish at 1/2" (ILS 2000, Hughes–Rudnick) use phi(gamma) >= 0. That
  holds only for real gamma, so those deductions assume GRH for the family.
- Large sieve (Montgomery–Vaughan): sum_{f in F} |sum_{n<=X} a_n f(n)|^2 <= (|F| + X) sum |a_n|^2 for these families
  (exact Plancherel for characters mod q; angles 4 m theta of Gaussian prime powers are >= 4/X apart).
- Zero density: Montgomery, Huxley, Gallagher (character families), and the Hecke analogues:
  sum_f N_f(sigma, T) << (|F| T)^{c(1 - sigma)} log^B. For one member this bound is >= 1 for every sigma < 1.
- Mollified family moments give non-vanishing at a point (for example Conrey–Soundararajan for L(1/2, chi_d)). They
  say nothing about where zeros lie.

## Exact mechanism (three facts)

1. **Linearity.** A family average of explicit formulas is a linear combination of the members' individual
   explicit formulas. It contains no information about f0 = chi_{-4} beyond f0's own identity, which is the Weil
   bounded-support form already classified last round (BLIND at each fixed support; `weil_support.md`). To isolate f0
   you must bound sum_{f != f0} D(f, phi) from below. With phi >= 0 that is GRH for the other members. Even then you
   only get D(f0) <= |F| (M + E), which is |F| times weaker than f0's own identity.
2. **Large sieve, one member.** Dropping the other members gives |P_{f0}(X)| <= sqrt((|F| + X) sum |a_n|^2)
   >= sqrt(X) log X up to constants. A planted zero contributes X^{beta0 - 1/2} / (|rho0 - 1/2|^2 log X). Its ratio
   to the bound is <= X^{beta0 - 1} -> 0 for every beta0 < 1. So the family can only exclude beta0 > 1, which is the
   trivial half-plane. Applied over the family, the same inequality counts members with large P_f. That is exactly a
   zero-density estimate, with no zero-free statement for any single member.
3. **One-level support gap.** With X = c^nu, the planted quartet shifts the family average by about
   c^{nu(beta0 - 1/2)} / |F|. The unconditional error is about c^{nu/2} / |F|: the pole of the k = 0 (zeta_{Q(i)})
   member, plus the edge of the trivial off-diagonal range. Detection needs c^{nu(beta0 - 1/2)} >~ |F| = c^kappa,
   so nu > nu_det = kappa / (beta0 - 1/2). Unconditional evaluation needs nu < nu_unc = 2 kappa.
   **nu_det > nu_unc iff beta0 < 1.** The two thresholds meet only at beta0 = 1. This is obstruction O6 again:
   averaging reaches the zero only in the limit where it already sits on Re s = 1.

## Numbers (float, `riemann_lab/step5_spectral_family.py`)

| Quantity | Value |
|---|---|
| Twist family, orthogonality error of the average coefficient (q = 13, 101, 1009) | <= 1e-13; family average = diagonal n = 1 (mod q) exactly |
| q = 101, X = 2e4: family mean P, sum \|P\|^2, single-member LS bound, P_{psi_0} | 0.0426, 506.84, 378.18, -0.628 |
| q = 1009, X = 2e4: sum \|P\|^2 vs LS bound | 6743 vs 1.49e5 |
| Hecke family X = 2e4: P_0 (zeta_{Q(i)} member), single-member LS bound (K = 10, 40, 160) | 53.68; 879.2–880.3 |
| Hecke family X = 2e4: mean of P_k over k = 1..K (K = 10, 40, 160) | 0.94, 1.67, 2.14 (small-angle primes) |
| Planted amplitude, gamma0 = 6.0209, X = 2e4, beta0 = 0.6 / 0.75 / 0.9 / 0.99 | 0.0075 / 0.033 / 0.146 / 0.354 |
| Planted amplitude, X = 1e12, beta0 = 0.75 | 0.997 (single-member LS bound ~ 1e6 · log) |
| planted / sqrt(X), beta0 = 0.9, X = 1e4, 1e8, 1e16 | 1.19e-3, 2.36e-4, 1.87e-5 (decays like X^{beta0-1}) |
| (nu_det, nu_unc), Hecke (kappa = 1/2), beta0 = 0.6 / 0.75 / 0.9 / 0.99 | (5, 1) / (2, 1) / (1.25, 1) / (1.02, 1) |
| (nu_det, nu_unc), twists (kappa = 1), same beta0 | (10, 2) / (4, 2) / (2.5, 2) / (2.04, 2) |
| One-level detection ratio (shift/\|F\|) / (c^{nu/2}/\|F\|), c = 1600, \|F\| = 40, nu = 0.5, beta0 = 0.99 | 0.0049; < 1 on the whole grid (3 families × nu in {0.5, 1, 1.9} × 4 beta0 × gamma0 in {0, 0.5, 6.02}) |
| Sign of the off-line shift, beta0 = 0.8, c = 4036, nu = 1, gamma0 = 0…1.5 | +2.55, +0.03, -1.52, +0.21, +0.16, -0.24 (indefinite) |

Observed |P_f| are O(1–5), far below the large-sieve bound. Those sizes are the members' own explicit formulas, that
is, the actual zeros. They are not unconditional information.

## Classification

- One-level density / family explicit-formula positivity, applied to one member: **BLIND** in the unconditional
  support range (nu_det > nu_unc for every beta0 < 1). Isolating the member needs **GRH for the other members**.
  Any positive-phi deduction is GRH-equivalent for the family.
- Mean values, the Hecke / character large sieve, and zero-density (Montgomery, Huxley, large values): **density-only**.
  For a single member they give N(sigma, T) << T^{c(1 - sigma)} log^B T >= 1, and no zero-free region beyond Re s > 1.
- The sign of the planted-zero shift is indefinite (table), so there is no one-sided Landau-type input either.

**Verdict: density-only. No unconditional input for `PickHypF` or for a one-sided Landau bound.**

## Files and tests

- `riemann_lab/step5_spectral_family.py`, `tests/test_step5_spectral_family.py`.
- Log: `/workspace/claude-loop/logs/spectral-s2-pytest.log`.
