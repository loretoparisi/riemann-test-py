# O6 candidate `li_coeffs`: Li / Keiper coefficients of L(s, chi_{-4})

Module `riemann_lab/step5_euler_sign_li_coeffs.py`, test `tests/test_step5_euler_sign_li_coeffs.py` (5 tests, 4.8 s).

## Statement

xi(s) = (4/pi)^((s+1)/2) Gamma((s+1)/2) L(s, chi_{-4}), xi(s) = xi(1-s) (root number +1). Define

    lambda_n = sum_rho [1 - (1 - 1/rho)^n] = n [z^n] log xi(1/(1-z)).

Li criterion (Li 1997; Lagarias 2007 for automorphic L; Omar-Mazhouda): GRH for chi_{-4} <=> lambda_n >= 0 for all n.
Bombieri-Lagarias split at s = 1:

    lambda_n = (n/2) log(4/pi)                                   [conductor]
             + n sum_{k=1}^n C(n-1,k-1) g_k,  g_1 = -gamma_E/2, g_k = (-1)^k zeta(k)/(k 2^k)   [Gamma]
             + lambda_n^fin,  lambda_n^fin = -sum_m Lambda(m) chi_{-4}(m) m^{-1} L^{(1)}_{n-1}(log m)   [prime powers]

(L^{(1)} generalised Laguerre; from m^{-1/(1-z)} = m^{-1} exp(-z log m/(1-z)); the series converges conditionally
by the PNT for chi_{-4}, with no Siegel-zero issue for q = 4). lambda_1^fin = L'/L(1, chi_{-4}) = 0.245610.

Candidate questions: (Q1) does the prime-power part lambda_n^fin carry an unconditional sign (from chi(2)=0,
chi(3)=-1, ...)? (Q2) is lambda_n >= 0 for n <= n0 unconditionally provable, and what does it say about zeros?

## Numerics (Arb ball arithmetic via python-flint; every lambda_n is a certified interval)

(i) True chi_{-4}. Total computed from the Taylor series at s = 0 (Hurwitz zeta series) composed with
s = -z/(1-z); Gamma part exactly; lambda^fin = total - Gamma - conductor.

| n | lambda_n | Gamma part | prime part lambda_n^fin |
|---|---|---|---|
| 1 | 0.077784 | -0.2886 | +0.2456 |
| 2 | 0.310218 | -0.1660 | +0.2346 |
| 3 | 0.694570 | +0.2176 | +0.1146 |
| 4 | 1.226 | +0.7796 | -0.0364 |
| 8 | 4.684 | +4.098 | -0.380 |
| 60 | 98.0551 | | +1.21 |
| 1000 | 3023.353 | | |
| 3000 | 10701.143 | | |

- lambda_n > 0 certified for all n <= 3000 (min = lambda_1); radius < 2e-6.
- |lambda_n - (n/2)(log n - 1 + gamma_E - log(pi/2))| <= 0.076 sqrt(n) log n for 10 <= n <= 3000 (GRH asymptotic,
  Lagarias 2007 constant with q = 4).
- Cross-checks: zero side (64 zeros with gamma < 120 found by sign changes, gamma_1 = 6.0209489, plus smooth
  density tail) reproduces lambda_1, lambda_2, lambda_10 to 1e-3, lambda_60 to 0.04; truncated prime sum
  X = 10^6 gives lambda_1^fin = 0.2465 vs 0.2456 (convergence is slow: Laguerre weights grow in log m;
  at n = 3 the X = 10^6 truncation is still 0.05 off).
- **Prime-power part has no sign**: lambda_n^fin < 0 for n = 4..12 and 27..44, > 0 otherwise in n <= 60; it
  oscillates (GRH: O(sqrt n log n)), while positivity of lambda_n is carried by the Gamma part (n/2) log n.
  chi(2) = 0, chi(3) = -1 fix only the first few prime terms of a conditionally convergent, sign-changing series.

(ii) Planted zeros. An off-line zero rho = beta0 + i gamma forces the quadruple {rho, conj rho, 1-rho, 1-conj rho};
the mirrored pair grows like exp(r n), r = log|1 - 1/(1-rho)| ~ (2 beta0 - 1)/(2 gamma^2). First n with
lambda_n(true) + contribution < 0:

| beta0, gamma | r | first negative n |
|---|---|---|
| 0.8, 5 | 0.01184 | 568 (Arb array) |
| 0.8, 8 | 0.004663 | **1712** (Arb array to 3000; main-term estimate gives the same) |
| 0.6, 8 | 0.001556 | 6040 (main term) |
| 0.8, 20 | 0.000749 | 13823 (main term) |
| 0.6, 20 | 0.000250 | **46754** (main term) |

"Main term" = lambda_n replaced by the GRH asymptotic for n >= 1000 (error O(sqrt n log n), negligible against
the exponentially growing planted amplitude at the crossing). Adding only the pair rho, conj rho (no
functional-equation mirror) is bounded (|.| <= 3.78) and never makes lambda_n negative: the detection is
entirely through |1 - 1/(1-rho)| > 1, i.e. through the functional equation, not through the Euler product.

(iii) DH control (f_DH, conductor 5, same Gamma factor, root number +1, no Euler product). Same code:
lambda_n(DH) > 0 certified for n <= 2000 (lambda_1 = 0.097636, lambda_2000 = 6957.91 vs main term 6949.68).
Its verified off-line zeros 0.808517+85.699i, 0.650830+114.163i, 0.574356+166.479i, 0.724258+176.702i
(findroot, |f| < 2e-20) have r = 4.20e-5, 1.16e-5, 2.7e-6, 7.2e-6; the first one drives lambda_n(DH) negative
only near n ~ 3.3e5 (main-term estimate). So for every n0 reachable here, finite Li positivity holds for DH
exactly as for chi_{-4}: it does not separate an Euler product from its absence.

## Answers

Q1 (prime-power sign): **FALSE**. lambda_n^fin changes sign already at n = 4 (-0.036) and again on 27..44.
Any one-sided bound on it is a weighted prime-sum inequality (Landau / one-sided type, closed), and its
evaluation is a conditionally convergent limit (cutoff type, closed).

Q2 (finite positivity): **unconditionally provable for each fixed n0** - it is a finite certified computation of
Taylor coefficients of xi at s = 1 (done here for n0 = 3000 in Arb; Johansson did n <= 10^5 for zeta), and could be
formalised only with certified special-function evaluation in Lean (zeta(k), Hurwitz-zeta Taylor data), far more
than 400 lines. What it implies: if a single quadruple dominated, lambda_n >= 0 for n <= N excludes zeros with
beta - 1/2 >~ gamma^2 log(N log N / 8) / N (r n* ~ log(n* log n*/8) fits the table to ~10%); for N = 3000 this is
beta - 1/2 > ~0.0026 gamma^2, nontrivial only for |gamma| <~ 14 - a low-height window (cf. F. Brown, JNT 2005,
and Omar-Mazhouda for rigorous versions, constants not re-derived here). Rigorously, finite positivity does not
even exclude a single zero without a priori control of the other zeros' phases. This is a finite certified window
in disguise, far weaker than the known numerical GRH verification for q = 4 (Platt), and DH passes it too.

## VERDICT

- lambda_n >= 0 for all n: **GRH-EQUIVALENT** (Li / Lagarias); heuristically, the positivity mechanism is the Gamma factor plus
  the functional equation, not the Euler product (the equivalence itself says nothing about where positivity comes from).
- Prime-power part alone: **FALSE** (sign changes at n = 4).
- lambda_n >= 0 for n <= n0: provable but **BLIND** beyond a parabolic low-height window
  (beta - 1/2 >~ gamma^2 log N / N; heuristic, single-quadruple), passed identically by DH for n0 <= ~3e5. No new Lean statement proposed.
