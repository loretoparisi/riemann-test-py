# O6 candidate `weil_support`: Weil quadratic form on test functions of bounded support

Code: `riemann_lab/step5_euler_sign_weil_support.py`; test: `tests/test_step5_euler_sign_weil_support.py`
(7 passed, 10.6 s). Numerical evidence only (float64 Galerkin; a lambda_min on a finite span is an upper bound for
the infimum of the form, not a certified lower bound). Not a proof.

## Statement

chi = chi_{-4} is odd, q = 4, root number +1. For real f in L^2[-a/2, a/2] put g = f * f~ (so supp g lies in
[-a, a]) and h(r) = |fhat(r)|^2. The explicit formula reads

    W(f) = sum_rho h(gamma_rho) = A(f) + P(f),
    A(f) = g(0)(log(q/pi) + psi(3/4)) + 2 int_0^inf e^{-3u/2}(g(0) - g(u))/(1 - e^{-2u}) du     (archimedean)
    P(f) = -2 sum_{2 <= n < e^a} Lambda(n) chi(n) n^{-1/2} g(log n)                           (finite prime sum)

Since chi(2) = 0, **P = 0 for a < log 3**. The first prime term is n = 3, +2 (log 3/sqrt 3) g(log 3) (chi(3) = -1),
and g(log 3) has no fixed sign. lambda_min(a) := inf W(f)/||f||^2 over supp f in [-a/2, a/2]. It is computed on an
orthonormal Legendre span (N = 16..98), or on a span modulated by cos/sin(Omega x) to reach a high zero.

- Planted zero beta0 + i gamma0: add the quadruple term 4 Re fhat(z) fhat(-z), where z = gamma0 + i(beta0 - 1/2),
  on top of the true zero set.
- DH: the same finite-support formula, with q = 5 and b(n) the coefficients of -f_DH'/f_DH. These are not supported
  on prime powers (|b(6)| > 1.9), and b(2) = kappa log 2 != 0.

Questions:
- (i) Is W = A >= 0 for a < log 3 unconditional, and is it a conductor-4 sign?
- (ii) At what support does a planted zero drive lambda_min negative?
- (iii) Is "W >= 0 for all a" GRH-equivalent?

## Numerics

Consistency of the explicit formula for f = cos^2(pi x/a), comparing the arithmetic side with the sum over zeros
|gamma| <= 120:
- a = 1: 0.1473388310 vs 0.1473388221 (prime part 0).
- a = 3: 1.6239e-4 vs 1.6239e-4. This is a cancellation: A = -0.4283 and P = +0.4284.

(a) lambda_min(a) on the Legendre span (the N = 16 and N = 28 columns agree to about 3e-5 for a <= 1.6):

| a | A only, chi4 | W, chi4 (true) | A only, DH | W, DH |
|---|---|---|---|---|
| 0.5 | +0.7123 | +0.7123 | +0.9354 | +0.9354 |
| 0.8 | +0.3151 | +0.3151 | +0.5382 | +0.5198 |
| 1.0 | +0.1401 | +0.1401 | +0.3632 | +0.2992 |
| log 3 = 1.0986 | **+0.0696** | +0.0696 | +0.2927 | +0.2088 |
| 1.2 | +0.0054 | +0.0345 | +0.2285 | +0.1385 |
| 1.209 | +2.5e-5 | +0.0324 | +0.2232 | +0.1330 |
| 1.22 | -0.0064 | +0.0299 | +0.2167 | +0.1265 |
| 1.5 | -0.1476 | +2.02e-3 | +0.0756 | +1.67e-2 |
| log 5 + 0.01 | -0.1967 | +4.4e-4 | +0.0264 | +5.4e-3 |
| log 7 + 0.01 | -0.3098 | +1.6e-6 | -0.0867 | +7.5e-5 |
| 2.0 | -0.3224 | +6.5e-7 | -0.0992 | +3.5e-5 |
| 2.5 | -0.4384 | +1.4e-11 | -0.2153 | +9.6e-10 |

- For chi4, the Galerkin value of the archimedean form turns negative at about 1.21-1.22 (**a_arch ~ 1.209**), which is
  beyond log 3. This is uncertified float evidence: Galerkin values are upper bounds for the infimum, so a positive
  value certifies nothing. On the prime-free range the computed margin is 0.0696 at a = log 3 (N = 16, 28, 40 agree).
- For DH (q = 5), a_arch ~ 1.69.
- For a > a_arch, the chi4 form stays positive only because of the n = 3 term. If chi(3) = -1 is flipped to +1
  (W = A - P), the form goes negative: lambda_min = +0.0161 at a = 1.15, -0.0463 at 1.2, -0.182 at 1.3 and -0.435
  at 1.5. The true values are +0.0486, +0.0344, +0.0163 and +0.0020.
- Empirical fit: the true lambda_min collapses towards 0 like exp(-c a^2); at a = 3 the value (about 1e-16) is float
  noise.

(b) Planted zeros, Legendre span, N = 38:

| a | true | (0.6, 8) | (0.8, 8) | (0.6, 20) | (0.8, 20) | DH |
|---|---|---|---|---|---|---|
| 0.8 | +0.3151 | +0.3359 | +0.3316 | +0.3251 | +0.3252 | +0.5198 |
| log 3 | +0.0696 | +0.0899 | +0.0896 | +0.0745 | +0.0746 | +0.2087 |
| 1.5 | +2.0e-3 | +1.19e-2 | +1.20e-2 | +2.4e-3 | +2.4e-3 | +1.66e-2 |
| 2.0 | +6.3e-7 | +2.0e-4 | +1.2e-4 | +1.1e-6 | +1.1e-6 | +3.5e-5 |
| 2.2 | +5.0e-9 | +1.6e-6 | **-4.4e-5** | +2.4e-8 | +2.3e-8 | +7.1e-7 |
| 2.5 | +6.7e-13 | **-8.1e-5** | **-8.9e-3** | +3.6e-11 | +9.6e-12 | +5.3e-10 |
| 3.0 | -2.6e-16 | **-1.27e-2** | **-0.180** | **-2.1e-8** | **-4.2e-5** | +1.8e-15 |

In every tested case, on the prime-free range and well beyond it, a planted zero raised lambda_min (not a theorem:
the added rank-2 term is indefinite in general). For small delta*a the planted quadruple contributes approximately
4|fhat(gamma0)|^2 > 0 when the support is too short to resolve it.

(c) Detection support a_det(beta0, gamma0) = first a with lambda_min < -1e-6. Grid step 0.25 (0.1 at large gamma),
bisection to 0.02. Legendre span ("leg") and the span modulated at Omega = gamma0 with N = 20 ("mod"). Both are upper
bounds for the true threshold.

| (beta0, gamma0) | a_det (leg) | a_det (mod) | log gamma0 |
|---|---|---|---|
| (0.8, 8) | 2.08 | 2.08 | 2.08 |
| (0.6, 8) | 2.23 | 2.23 | 2.08 |
| (0.55, 8) | 2.45 | 2.44 | 2.08 |
| (0.8, 20) | 2.83 | 2.81 | 3.00 |
| (0.6, 20) | 3.08 | 3.03 | 3.00 |
| (0.8, 40) | 3.19 | 3.58 | 3.69 |
| (0.6, 40) | 4.61 | 4.64 | 3.69 |
| (0.8, 85.7) | - | in (5.0, 5.5) | 4.45 |
| (0.8, 150) | - | 5.04 | 5.01 |
| DH zero (0.8085, 85.699) | - | 3.725 | 4.45 |

- On the span modulated at Omega = 85.7, N = 20: the DH form has lambda_min = +1.45 at a = 3, +0.456 at 3.5, -0.671
  at 4 and -1.31 at 4.5. On the same span, true chi4 gives +1.71, +1.31, +1.04 and +0.031.
- The planted (0.8, 85.7) gives +0.121 at a = 4.5, +0.061 at 5 and -0.038 at 5.5.
- DH is detected earlier than a zero planted at the same height. Heuristic explanation: DH's off-line pair replaces
  on-line zeros, whereas the planted model adds 4 zeros on top of the full true set.
- Caveat: the DH explicit formula was not checked against the DH zeros (only chi4 has a zero-sum consistency check),
  and the DH zero sum includes its zeros with Re s > 1. So "positive" for DH means "no negative direction was found
  on these spans".

Empirically, **a_det ~ log gamma0 + O(1)**, growing as beta0 -> 1/2. The mechanism: fhat is of exponential type a/2.
While the local zero density (1/2 pi) log(q gamma0 / 2 pi) exceeds the Nyquist density a/(2 pi), the on-line zeros
near gamma0 form a sampling set. Then sum |fhat(gamma_j)|^2 dominates the planted term. That needs
a < log(2 gamma0/pi) roughly (= 1.63, 2.54, 3.23, 4.00 and 4.56 for the five heights). So each fixed support a is
blind to off-line zeros above height ~ (pi/2) e^a. This is a heuristic consistent with the table, not a proved bound.

## Verdict: GRH-EQUIVALENT (union over supports); each fixed support is BLIND (heuristic, numerical)

- (iii) "W(f) >= 0 for every f in C_c^infinity(R)" (or any class where the explicit formula holds; the Legendre
  basis with jumps at the endpoints is used here without a separate justification) (all a) is exactly Weil's criterion for L(s, chi_{-4}), which is equivalent
  to GRH for chi_{-4} (Weil 1952; Bombieri 2000; L is entire, so there are no pole terms). It is GRH-EQUIVALENT, not new.
- (i) For a < log 3, W = A. "A >= 0 for a <= log 3" is an unconditional **conjecture**, the conjectural conductor-4
  analogue of the Yoshida / Connes-Consani small-support positivity for zeta (prime-free range a < log 2). It is
  supported only by uncertified float Galerkin values (margin 0.0696 at a = log 3; sign change near 1.21). GRH implies
  it (W = A there); an unconditional proof would need Connes-Consani-type analysis.
  - chi(2) = 0 is what stretches the prime-free range from log 2 to log 3. But the sign itself is archimedean: it
    depends only on q and parity, not on the Euler product.
  - DH lacks nothing here. Its archimedean form is even more positive (q = 5, a_arch ~ 1.69). No negative direction
    of its full W was found up to a ~ 3.7 on the modulated span and positive on the Legendre span through a = 3, despite b(2) != 0 and
    non-prime-power b(n). So small-support positivity does not separate chi_{-4} from DH. It is not an Euler-product
    sign.
  - The one coefficient-level sign seen is chi(3) = -1. With chi(3) = +1 the form would fail at a = 1.2. The flipped form
    is not the explicit formula of any L-function; this is an illustration, not a result (GRH constrains the first
    coefficients, Odlyzko-Serre type). It does not detect zeros.
- (ii) A planted zero at (beta0, gamma0) is invisible for a below about log gamma0 (table c). In every tested case a
  planted zero increased lambda_min on the prime-free range, so, heuristically, any fixed support is BLIND to zeros
  high enough (not proved).
  - Positivity on [-a, a] for fixed a is, heuristically, a finite check: verified GRH up to height ~ C e^a plus the
    sampling argument. It carries no information about zeros above that height.
- No NEW-UNCONDITIONAL-AND-DETECTS input.

## Lean target?

The only candidate unconditional statement (a conjecture here, see (i)) is A_{4,odd}(f) >= 0 for supp f in [-a/2, a/2], with a <= log 3. As a Lean target
it is plausible but hard, and of low value because it is BLIND. It would need:
- the archimedean Weil distribution formalised: psi(3/4) and the improper integral with a (g(0) - g(u)) singularity
  at 0;
- a proof that the associated integral operator on L^2[-a/2, a/2] is positive. Connes-Consani needed prolate
  spheroidal analysis for zeta. A Galerkin route would need rigorous bounds for the truncation tail against the
  margin 0.0696.

Estimated difficulty: several thousand lines, multi-week, beyond the current Mathlib API (no digamma
special-values or Fourier-positivity infrastructure of this kind). Not recommended as an O6 deliverable. No Lean
statement is proposed.
