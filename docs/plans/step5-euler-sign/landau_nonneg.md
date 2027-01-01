# O6 candidate `landau_nonneg`: Landau's theorem on nonnegative Euler-product series from zeta_{Q(i)}

Code: `riemann_lab/step5_euler_sign_landau_nonneg.py`. Test: `tests/test_step5_euler_sign_landau_nonneg.py`
(11 tests, about 6 s). Landau's theorem itself is already in Lean: `lean/RiemannLab/LandauNonneg.lean`
(`LSeries.abscissaOfAbsConv_le_of_real_ray`, `LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane`).

## Candidate

Find F(s) = sum c(n) n^{-s} such that (a) c(n) >= 0 provably, (b) F is singular at every zero rho of L(s, chi_{-4})
with Re rho > 1/2 *by construction* (F = Phi(zeta, L) for a fixed construction Phi, e.g. F = G/L with G fixed, so
that (b) is structural and not vacuous: under GRH, F = zeta(2s) satisfies a literal reading of (a)-(c)), and (c) F has no real singularity in (1/2, 1]. Then Landau's theorem gives sigma_c(F) <= 1/2, so F is
analytic in Re s > 1/2, and by (b) there are no zeros there: GRH for chi_{-4}. Searched family (real exponents):

    F = zeta(s)^a L(s)^b zeta(2s)^e L(2s)^f (1 - 2^{-s})^{c2} (1 - 3^{1-s})^{d3}.

This covers log-type and power-type constructions: zeta_K = zeta L (a = b = 1), zeta_K(s)/zeta_K(2s), zeta/L,
zeta^2/L, the (1 + chi)^2 and (1 - chi)^2 combinations, and Euler factors removed or shifted at 2 and 3. The
log-derivative family -(a zeta'/zeta + b L'/L) has coefficients Lambda(n)(a + b chi(n)) and the same analysis.

## Obstruction lemma (unconditional, elementary)

**Lemma.** Let S be a finite set of primes and let F = prod_{p in S} P_p(p^{-s}) * prod_{p not in S} (1-p^{-s})^{-a}
(1-chi(p)p^{-s})^{-b} (with arbitrary extra factors in p^{-2s}, p^{-3s}, ...). Suppose every Dirichlet coefficient is >= 0
and (a, b) != (0, 0). Then:
1. a >= |b| and a > 0, because c(q) = a + b chi(q) at primes q not in S, and both classes mod 4 contain such primes.
2. sigma_c(F) >= 1. The coefficients of F dominate those of the part over primes not in S (the S-part has nonnegative
   coefficients and constant term 1), and sum_{q not in S} (a + b chi(q))/q diverges because a > 0.
3. Hence, by Landau, F has a real singularity at sigma_c(F) >= 1, and Landau only proves analyticity in
   Re s > sigma_c >= 1. This says nothing about zeros with Re s <= 1.
4. The pole at 1 cannot be cancelled by a finite Euler factor. Each P_p has nonnegative coefficients and P_p(0) = 1, so
   P_p(x) >= 1 on [0, R_p) (Pringsheim). So (1 - 3^{1-s})^{d} with d > 0 is excluded, and numerically every such row fails.
   Likewise F - eps*zeta (subtracting the pole) has c(p) = -eps < 0 at p = 1 mod 4 for F = zeta/L.
5. If (a, b) = (0, 0), the remaining factors zeta(ks)^e L(ks)^f, k >= 2, are singular only at rho/k or at 1/k, never at
   rho itself. The rescaled problem G(ks) has the same obstruction: the singularity moves to 1/k, or nonnegativity again forces a_1 >= |b_1| > 0.

So within every Euler-product construction, conditions (a) and (b) force a real singularity at some s >= 1.

**General remark (why this is GRH-equivalent and not merely blocked).** For any F with (a), (b) (structural, as above) and (c), Landau
gives GRH. Without the structural reading of (b) the equivalence is only tautological. Conversely, producing such an F while proving (a) and (c) unconditionally is exactly as hard as proving GRH. The
natural candidate is zeta(s)/L(s) minus its pole part, which is not a Dirichlet series with nonnegative coefficients
(item 4). No candidate outside the Euler-product family is provided here.

## Numerics (all asserted in the test)

Grid: a, b in {-3, -2.75, ..., 3}, e, f in {-2, -1, -1/2, 0, 1/2, 1, 2}, c2 in {-1, 0, 1}, d3 in
{-1, 0, 1/2, 1, 2}: 459375 parameter tuples. Signs are checked for all n <= 10^5. By multiplicativity it is enough to
check prime powers, and for p >= 5 the local factor depends only on chi(p), so the primes 2, 3, 5, 7 suffice (exact
reduction). `full_coeffs` cross-checks several tuples on all n <= 10^5.

| quantity | value |
| --- | --- |
| tuples with c(n) >= 0 for n <= 10^5 | 33377 |
| ... that are also singular at the zeros of L (b not in Z_{>=0}) | 27513 |
| ... that are also analytic at s = 1 | **0** |
| min (a - \|b\|) over nonnegative tuples | 0.0 (so a >= \|b\| always) |
| every nonnegative tuple with (a, b) != 0 has a > 0 | True |
| max d3/a over nonnegative tuples | 0.0 (no pole cancellation at 3) |
| zeta/L: min c(n), n <= 10^5 | 0 (c(5) = c(13) = 0) |
| zeta/L: (1/x) sum_{n<=x} c(n), x = 10^5 | 1.27343 (residue 4/pi = 1.27324) |
| full-sieve rows zeta/L, zeta_K, zeta^2/L, zeta^{1/2}/L^{1/2}, zeta(s)/zeta(2s) | all min c(n) >= 0, all with a pole or branch point at 1 |

Real-axis picture of F = zeta/D on (1/2, 1]:
- (i) D = L(chi_{-4}), true: Res_{s=1} = 4/pi = 1.27324.
- (ii) D = L with planted zeros (t3_pick.Model factor): (0.8, 8) gives Res = 1.35197; (0.75, 20) gives Res = 1.28577.
- (iii) D = f_DH: Res = 1/f_DH(1) = 1.08366.

In all four cases min_{sigma in [0.52, 0.98]} D(sigma) > 0.6 (true 0.673, planted 0.615 / 0.663, DH 0.830). So the only
real singularity in (1/2, 1] is the pole at s = 1, with a positive residue. The Landau data (sigma_c = 1, one real
singularity at 1) are qualitatively identical (sigma_c = 1, a single positive pole at 1) with and without an off-line zero, and the planted zero leaves no trace on the real axis.
(A planted model is not a Dirichlet series, so "its coefficients" are not even defined. The criterion only sees the
coefficient sequence, and that sequence is the same.)

## Davenport-Heilbronn control

f_DH = sum a(n) n^{-s} with a periodic mod 5, equal to (1, kappa, -kappa, -1, 0), kappa = 0.28407. It is not
multiplicative: a(6) - a(2)a(3) = 1 + kappa^2 = 1.0807. So log f_DH and -f'/f are Dirichlet series whose coefficients
Lambda_f are **not supported on prime powers**. For n <= 3000, 906 of the 2533 non-prime-powers have Lambda_f(n) != 0,
for example Lambda_f(6) = 1.936. On prime powers about half are negative (0.496). So the reduction "nonnegative iff
nonnegative at prime powers", and the Lemma itself, have no analogue for DH.

This does not matter, because the obstruction is still visible empirically. Among zeta^a f_DH^b (a, b step 1/4 in
[-3, 3], n <= 600), 100 of 625 are nonnegative (87 with b != 0), and all of them have a >= |b| and a > 0. zeta/f_DH is
not nonnegative, but **zeta^2/f_DH has c(n) >= 0 for all n <= 3000 (min = 1)**. It is singular at the off-line DH zero
0.8085 + 85.699i, and it does not contradict Landau only because its double pole at s = 1 makes sigma_c = 1. This is
the cleanest demonstration of blindness: a function with a genuine (verified) off-line zero passes "nonnegative coefficients +
singular at the zeros" exactly as zeta^2/L does.

## Verdict: BLIND

Every nonnegative series obtainable from the Euler product of zeta_{Q(i)} (powers, shifts k*s, finite Euler-factor
modifications, log-derivatives) that is singular at zeros of L(s, chi_{-4}) has a >= |b| and a > 0. It
therefore has a real singularity at sigma_c >= 1, so Landau's theorem gives only the trivial region Re s > 1. The
statement is true unconditionally and is provable, but it cannot see off-line zeros. It behaves identically for the
true chi_{-4}, for planted off-line zeros, and for the Davenport-Heilbronn function: zeta^2/f_DH is nonnegative up to
3000. Removing the pole at 1 (the only way to reach (c)) would be GRH-equivalent, and no Euler-factor modification
achieves it (Lemma, item 4).

A possible Lean statement (< 150 lines, no new content for GRH): for an Euler-product multiplicative c with
c(q) = a + b chi(q) at primes q >= 5 and c >= 0, show a >= |b|. If a > 0, show that LSeries c is not summable at s = 1
(so `abscissaOfAbsConv >= 1`). This is a negative result only and is not worth formalising for the G1/G2 path.
