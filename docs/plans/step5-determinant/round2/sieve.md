# Round 2, candidate "sieve weights / non-negative weight lower bound" (2027-01-01)

Verdict: **FAILS.** The obstruction is the exact main term. Every sieve tool loses a constant
factor on a main term of size x/2 (the factor 2 is the parity barrier itself). A loss of that
kind cannot be repaired by the slack in Landau's criterion, which allows error C x^beta only.
Research evidence only; no Lean was built. Script: `scripts/sieve_gap.py`.

## 1. The exact one-sided inequality needed
Notation: chi = chi_-4, psi_chi(x) = sum_{n<=x} Lambda(n) chi(n), psi_K = psi + psi_chi (the
Chebyshev function of Q(i)), theta_a(x) = sum_{p<=x, p≡a (4)} log p. Fix 0 < beta < 1. Identities:
psi_K = 2 theta_1 + r(x) and psi_chi = theta_1 − theta_3 + r'(x), where |r|, |r'| <= 2.3 sqrt(x)
numerically, and O(sqrt x) trivially (the prime 2, inert squares, higher powers).

(A) Lean today (`zeroFree_chi4_of_psi_le`, LandauMellinPrimes.lean:168):
  `∃C, ∀n>=1, psi_K(n) <= n + C n^beta`, i.e. **theta_1(x) <= x/2 + C x^beta** (split primes).
  This gives ZeroFreeRe chi beta and zeta ≠ 0 on Re > beta. The mirror `ne_zero_of_partialSum_ge`
  takes psi_K >= n − C n^beta together with psi_K <= K n.
(B) Character-only form (main term 0): **psi_chi(x) >= −C x^beta** (or <= +C x^beta). This alone
  implies ZeroFreeRe chi beta. Proof sketch (Landau, classical): T(x) = psi_chi(x) + C x^beta >= 0
  has Mellin transform (1/s)(−L'/L)(s, chi) + C/(s − beta) on Re s > 1. chi is nonprincipal, so
  there is no pole at 1, and L(sigma, chi) > 0 for sigma > 0 [LEAN: `LFunction_chi4_real_ne_zero`].
  So the transform is holomorphic on the real ray (beta, ∞). Landau's theorem for non-negative T
  then puts the abscissa at or below beta, so −L'/L is holomorphic on Re > beta. Form (B) needs no
  information about zeta. It is a **[NEW] Lean lemma**: a signed-partial-sum variant of
  LandauMellinLower, about 200–300 lines, reusing the Abel-summation engine. Once stated it is the
  cleanest target, but it is still GRH-strength (up to epsilon it is equivalent to ZeroFreeRe chi beta).
(C) Inert-prime form (review E3): a lower bound on the inert count. **theta_3 >= x/2 − C x^beta**
  does *not* give (A) by itself: theta_1 = theta − theta_3 − log 2 needs **theta(x) <= x + C x^beta**
  (RH-type for zeta). It gives (B) only with the *opposite* bound theta_3 <= theta_1 + C x^beta.
  "An inert lower bound via the total prime count" therefore costs a zeta input with power saving.
  Unconditionally, theta(x) − x is known only to be O(x exp(−c (log x)^{3/5−ε})).

## 2. What each sieve tool gives unconditionally, and the gap
Target main terms: theta_1 ~ theta_3 ~ x/2. Required precision: relative error x^{beta−1}.
| Tool | Unconditional output | Loss |
|---|---|---|
| Brun–Titchmarsh (Montgomery–Vaughan) | pi(x;4,a) <= 2x/(phi(4) log(x/4)), so theta_a <= (1+o(1)) x | factor **2** on x/2 (parity) |
| Selberg Λ² (level z² <= x) | theta_a <= (1+o(1)) x · log x/(2 log z) >= x | factor >= 2; exactly 2 at z = sqrt(x) |
| Selberg lower-bound sieve / Rosser–Iwaniec beta-sieve | lower bound for primes is **0** (f(s)=0 for s<=2) | the full main term (parity) |
| Beurling–Selberg majorants/minorants | sharp ↔ smoothed counts; smoothed psi_chi = −sum_rho x^rho K̂(rho) + small | needs the zeros (circular). The large sieve only controls averages over q <= Q, and a fixed chi mod 4 cannot be isolated (same reason as the round-1 averaging verdict) |
| Bombieri asymptotic sieve | asymptotics for Lambda_k, k >= 2; not for Lambda_1 (parity) | needs Type II (bilinear) input; error only (log x)^{−A} |
| Friedlander–Iwaniec (x²+y⁴), Heath-Brown | beats parity with bilinear forms | savings (log x)^{−A} through Siegel–Walfisz, i.e. an ineffective zero-free *region*, not a strip |
| Vaughan / Heath-Brown identity for Lambda·chi | Type I: sum_d a_d chi(d) sum_{m<=x/d} chi(m) = O(D), trivial, since chi has period 4 | **Type II factorises**: sum a_m b_n chi(mn) = (sum a_m chi(m))(sum b_n chi(n)). Power-saving cancellation in the rough factors (mu·chi, Lambda·chi) *is* the target. Circular |

Parity, concretely. Sieve weights only use Type I data, sum over n ≡ 0 (d) of w(n), for d <= D < x.
Selberg's example: w± (n) = 1 ± lambda(n) (Liouville) have the same Type I sums up to
sum_{m<=x/d} lambda(m) = o(x/d). But w+ vanishes on primes and w− = 2 on primes. So no pure sieve
can give a prime upper bound better than factor 2, or a prime lower bound better than 0.

## 3. Can constant-factor losses be absorbed by the one-sided slack? No (rigorous)
The slack in Landau's criterion is on the *error*: C, and beta' > beta, are free. The *main term*
must be exact. Three independent arguments:
1. **Unconditional truth.** For every delta > 0, psi_K(x) <= (1+delta) x + C_delta holds by PNT.
   For delta >= 1.1 it holds by Chebyshev / Rosser–Schoenfeld (psi <= 1.04 x, |psi_chi| <= psi).
   Likewise psi_chi >= −delta x − C_delta. If a bound with loss delta implied ZeroFreeRe chi beta
   for some beta < 1, then quasi-GRH for chi_-4 would be unconditional, with the sieve contributing
   nothing. So an implication "lossy one-sided bound ⇒ strip" is itself a proof of the strip.
2. **The Landau mechanism.** S(x) <= (1+delta) x + C x^beta gives T = (1+delta)x + Cx^beta − S >= 0,
   and the Mellin transform of T has a pole at s = 1 with residue delta ≠ 0. Landau's theorem then
   only says the abscissa is 1: no information on Re s < 1.
3. **Abstract counterexample** (a non-negative sequence; it shows no general lemma exists):
   a(n) = 1 + delta cos(t log n), with 0 < delta <= 1 and t ≠ 0. Then a >= 0 and
   A(x) = x + delta Re(x^{1+it}/(1+it)) + O(1) <= (1 + delta/|1+it|) x + O(1).
   But sum a(n) n^{−s} = zeta(s) + (delta/2)(zeta(s−it) + zeta(s+it)) has poles at s = 1 ± it.
   A lossy one-sided bound does not even exclude singularities *on* Re s = 1.
   The same construction with the main term exact, a(n) = 1 + delta n^{−eps} cos(t log n), has
   A(x) <= x + C x^{1−eps} and poles at 1 − eps ± it. This is consistent with Landau: the
   exponent in the error is exactly what controls the strip.

The combination question: a lossy bound is harmless only when the loss multiplies an x^beta-sized
quantity. So one would need psi_K(x) − x (or psi_chi) written as a difference of non-negative
quantities, each O(x^beta), with the sieve bounding one of them. Sieves output bounds relative to
main terms of size x/log z, never relative to x^beta. To make the main terms cancel to relative
accuracy x^{beta−1} you need power-saving asymptotics for primes mod 4, which are equivalent (up to
epsilon) to the zero-free strip for zeta · L(chi_-4). Bilinear methods do not help for a fixed
chi, because Type II factorises (§2). **No combination avoids the parity barrier, and even a
hypothetical parity-free sieve with loss (1+eps) leaves error eps·x, not x^beta.** The reasoning in
the task statement is confirmed.

## 4. Numerics (x <= 10^6, exact primes; `scripts/sieve_gap.py 1000000`)
- min_{100<=x<=10^6} psi_chi(x)/sqrt(x) = **−1.327** (at x = 1583). The true psi_chi hugs 0 at
  the sqrt(x) scale.
- max (psi_K(x) − x)/sqrt(x) = **+1.733** (at x = 617537), matching interface.md.
- Sieve upper bound U for psi_K = 2·log x·(bound for pi(x;4,1)) + r(x):

| x | psi_K/x | U_BT/x | U_Sel/x | (psi_K−x)/√x | (U_BT−x)/√x | (U_Sel−x)/√x | sieve LB psi_chi/√x |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10^3 | 0.988 | 2.570 | 2.428 | −0.38 | 49.6 | 45.2 | −49.6 |
| 8227 | 1.002 | 2.387 | 2.492 | 0.22 | 125.8 | 135.3 | −125.9 |
| 67687 | 1.002 | 2.293 | 2.435 | 0.44 | 336.4 | 373.3 | −336.3 |
| 556881 | 1.000 | 2.237 | 2.454 | −0.04 | 923.0 | 1085.0 | −922.9 |
| 10^6 | 0.999 | 2.225 | 2.455 | −1.25 | 1225.2 | 1455.1 | −1225.5 |

Column notes:
- U_Sel: Selberg Λ² with |lambda_d| <= 1, a remainder of at most z², and z optimised.
- Sieve LB for psi_chi: psi − 2·(BT bound for theta_3) − 2 sqrt(x).

Reading the table:
- U/x → 2 (Brun–Titchmarsh tends to 2 from above, like log x/log(x/4); Selberg is stuck near 2.45
  because of the crude z² remainder).
- The gap (U − x)/sqrt(x) grows like ~1.2 sqrt(x), i.e. the gap is linear in x.
- The sieve lower bound for psi_chi is ≈ −1.2 x, against a needed −C x^beta and a true value
  >= −1.33 sqrt(x).
- The bound falls short by the full main term at every scale. No choice of C or beta < 1 can
  cover it, since (U − x)/x^beta → ∞ for every beta < 1.

## 5. Takeaways
- Record (B) as the sharpest Lean-side input for chi_-4: psi_chi(x) >= −C x^beta (or <=). It needs
  no zeta input. The missing lemma is a signed-sum Landau lemma [NEW, ~250 lines]. It is a
  reformulation, not progress: up to epsilon it is equivalent to ZeroFreeRe chi beta.
- Sieve / Λ² / Beurling–Selberg / asymptotic-sieve positivity is not a source of the needed
  one-sided bound. The published proof's positivity (the product formula on a non-zero determinant)
  gives a saving m·R with an *exact* main term h_main that cancels identically. That exact
  cancellation is precisely what sieves lack.
