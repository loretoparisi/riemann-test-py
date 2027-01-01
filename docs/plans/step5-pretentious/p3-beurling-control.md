# P3: Beurling generalized primes as the control for the pretentious scout

Scope: the multiplicative control (Euler product, no functional equation), complementing DH
(functional equation, no Euler product). Theory only. References cited from memory; anything
marked (unsure) needs a library check.

## 0. Setup and the obstruction O-Beurling

A Beurling system is a sequence 1 < p_1 <= p_2 <= ... tending to infinity. Its "integers" are
the formal products, N(x) = #{n <= x}, and zeta_P(s) = prod_p (1 - p^{-s})^{-1} = int x^{-s} dN(x).
- Axiom A_theta (integer regularity): N(x) = c x + O(x^theta) with c > 0 and theta < 1. Then
  zeta_P - c/(s-1) continues analytically to Re s > theta.
- [PROVED-literature] Landau (1903): A_theta implies the PNT with error
  x exp(-c sqrt(log x)), and hence a de la Vallee Poussin (dlVP) type region
  sigma > 1 - c/log|t|.
- [PROVED-literature] Diamond–Montgomery–Vorhauer (2006), "Beurling primes with large
  oscillation", Math. Ann. 334: they build a system satisfying A_theta for some theta < 1 with
  psi_P(x) - x = Omega(x exp(-c sqrt(log x))). So zeta_P has zeros rho_k = beta_k + i gamma_k
  with beta_k -> 1, and no strip Re s > beta (beta < 1) is zero-free.
- [PROVED-literature] Zhang (2007), "Beurling primes with RH and Beurling primes with large
  oscillation", Math. Ann. 337. Broucke–Debruyne–Vindas (2020), "Beurling integers with RH and
  large oscillation", Adv. Math.: the same phenomenon holds even when
  N(x) = c x + O(x^{1/2+eps}), i.e. "RH on the integer side". The exact Omega-exponent,
  possibly with a log log factor, is (unsure). So making the regularity of N stronger does
  not help.
- Background: Diamond–Zhang (2016), *Beurling Generalized Numbers*, AMS Surveys 213;
  Hilberdink (2005); Hilberdink–Lapidus (2006); Revesz (2021–23) on Beurling zero-density
  (unsure of exact titles).

**O-Beurling (the logic).** Let B be the class of pairs (P, f) with P satisfying A_theta (or
A_{1/2+eps}) and f multiplicative on P with |f| <= 1. Let T be an inequality about pretentious
distances, and D a deduction "T implies zeta_P (or L_P) != 0 on Re s > beta".
If T holds on all of B and D uses only multiplicativity, the Euler product and A_theta
(Perron, Halasz, contour arguments), then D(T) holds for DMV, contradicting beta_k -> 1.

So any route to a fixed beta < 1 must (a) use a T failing for some member of B, or (b) use
a deduction step failing in B.

Either way it needs arithmetic beyond "Euler product + regular N". This is a metatheorem about proofs, not a theorem in Lean. It is rigorous as soon as T and D
are stated and checked to transfer, which for the items in Section 1 is a routine read-through.

## 1. Pretentious tools that are Beurling-valid (Q1)

Write D(f,g;x)^2 = sum_{p<=x} (1 - Re f(p) conj g(p))/p, summing over the Beurling primes.
- **Triangle inequality** D(f,h) <= D(f,g) + D(g,h). [PROVED-classical] Purely formal; valid
  for any countable set with weights 1/p.
- **Mertens** sum_{p<=x} 1/p = log log x + M_P + o(1). [PROVED-literature] It follows from the
  Beurling PNT under A_theta, and in fact from much weaker hypotheses (Diamond–Zhang, ch. on
  Chebyshev/Mertens bounds).
- **Fixed-height repulsion** D(1, p^{it}; x)^2 >= log(1 + |t| log x) - O_T(1) for |t| <= T.
  [PROVED-literature, standard transfer] Proof sketch: the sum equals
  log log x - log|zeta_P(1 + 1/log x + it)| + O(1). Use zeta_P(s) ~ c/(s-1) near 1, and
  nonvanishing and continuity of zeta_P on the compact segment {1 + it : 0 < |t| <= T}. The
  Beurling PNT gives zeta_P(1+it) != 0. The repulsion between f and two twists
  (D(f, n^{it}) + D(f, n^{iu}) >= D(1, n^{i(t-u)})) and the real-character repulsion
  D(chi, n^{it}) >> log(...) for real chi then follow by the triangle inequality. All of this
  is Beurling-valid.
- **Halasz mean-value theorem.** [PROVED-literature] Zhang (1987), "A generalization of
  Halasz's theorem to Beurling's generalized integers and its application", Illinois J. Math.
  31. It requires A_theta or a similar integer hypothesis. The Diamond–Zhang book has versions
  too. I am fairly confident this exists; the exact hypotheses are (unsure).
- **Lipschitz / decay estimates** (Granville–Soundararajan (2003), "Decay of mean values of
  multiplicative functions"), the Granville–Harper–Soundararajan (2019) Halasz proof, and
  GS-style "zeros <-> pretentiousness" (a zero of zeta_P near 1 + i gamma iff mu_P pretends to
  be n^{i gamma}). [COND: expected to transfer] The arguments use only the Euler product,
  Perron and Plancherel in the t-variable, and the Mertens/Chebyshev estimates. I know of no
  published Beurling version (unsure).
- **Consistency check.** Koukoulopoulos (2013, Compositio) recovers the x exp(-c sqrt(log x))
  PNT error pretentiously: exactly the Beurling-optimal strength (DMV/BDV). This strongly
  suggests the pretentious machinery uses only Beurling axioms.

**Resolution remark** [heuristic, standard]. A single zero rho = beta0 + i gamma with beta0 < 1
fixed changes log|zeta(1 + 1/log x + i gamma)| by about log|1 - beta0 + 1/log x| = O_{beta0}(1).
Pretentious distances with O(1) error terms detect zeros only within about 1/log x of the
1-line. A fixed-beta strip is at (or below) the noise floor of the whole D-calculus. This is a
second obstruction, independent of Beurling.

## 2. Statements true for Z that fail, or are unknown, for DMV-type systems (Q2)

Each item below uses arithmetic of Z beyond multiplicativity + A_theta.
1. **Uniform-in-t upper bounds** |zeta(1+it)| << log|t|, and the Vinogradov–Korobov region
   1 - c (log t)^{-2/3} (log log t)^{-1/3}. In pretentious form:
   sum_{p<=x} cos(t log p)/p <= (2/3 + o(1)) log log |t| uniformly for |t| <= exp((log x)^{3/2-eps}).
   [PROVED-classical for Z] These use exponential sums sum n^{-it} over consecutive integers
   (van der Corput, Vinogradov MVT), i.e. *additive* structure. [NEGATIVE for Beurling]
   DMV/BDV zeros violate VK (beta_k >= 1 - C/log gamma_k, as I recall (unsure)); A_theta alone
   gives only polynomial bounds |zeta_P(1+it)| << |t| (partial summation).
   *Feeds a fixed beta?* No: even on Z it saturates at 1 - o(1).
2. **Mean values of Dirichlet polynomials**
   int_0^T |sum a_n n^{-it}|^2 dt = (T + O(n)) sum |a_n|^2 (Montgomery–Vaughan), large values,
   and hence Ingham/Huxley zero-density. [PROVED-classical for Z] Uses spacing
   log(n+1) - log n >= 1/(2n); Beurling integers may cluster. *Feeds a fixed beta?* No:
   density estimates count zeros, they do not exclude them.
3. **Additive correlations and short intervals**: sum f(n) conj f(n+h) (Elliott, Tao's
   logarithmic two-point Chowla and Elliott, Matomaki–Radziwill), and the large sieve with
   additive characters. [PROVED-classical for Z, partially] "n+1" is not even defined for
   Beurling integers, so these are genuinely outside B. *Feeds a fixed beta?* [OPEN] No known
   mechanism. Tao-type results give o(1) savings in averaged or logarithmic form, not power
   savings, and the resolution remark suggests power savings are what a strip needs.
4. **Functional equation / modularity** (completed Lambda(s, chi) = eps Lambda(1-s, chi-bar)).
   This fails for Beurling zetas but holds for DH, so it alone is blocked by the DH control.
   Euler product + functional equation = Selberg class: no GRH counterexample, no proof. [OPEN]

Only (Euler product) AND (functional equation or additive structure of Z) escapes both
controls; no known such input gives fixed-beta zero-freeness.

## 3. Character twists (Q3)

- **Beurling character**: a completely multiplicative chi on the integers of P, with values in
  the roots of unity together with 0, such that N_chi(x) = sum_{n<=x} chi(n) = O(x^theta'),
  theta' < 1. This is the analogue of orthogonality, giving L_P(s, chi) analytic on
  Re s > theta'. [PROVED-literature / standard] The Landau argument gives L_P(1+it, chi) != 0
  and dlVP-type regions, with the usual exceptional-zero issue for real chi.
- **Transfer construction** [COND: my sketch, not in literature I know]. Take P (DMV,
  zeros beta_k -> 1) and Q with "RH" (psi_Q = x + O(x^{1/2+eps}), N_Q regular; Zhang 2007 /
  BDV 2020). Let P' = P ⊔ Q (disjoint union, multiplicities allowed), with chi = +1 on P and -1 on Q. Then
  L_{P'}(s, chi) = zeta_P(s) zeta_Q(2s) / zeta_Q(s). The poles at s = 1 cancel, giving
  L(1, chi) = (c_P/c_Q) zeta_Q(2) != 0. Since zeta_Q is zero-free on Re s > 1/2, L is analytic
  on Re s > max(theta, 1/2 + eps) with polynomial growth. So N_chi = O(x^{theta''}) by
  smoothed Perron. L has the DMV zeros beta_k -> 1. Caveat: zeta_{P'} = zeta_P zeta_Q has a
  double pole (N_{P'}(x) ~ c x log x), unlike zeta_{Q(i)} = zeta L(chi_-4) with its simple
  pole. A simple-pole version needs density-1/2 systems with DMV-type oscillation; expected
  via the DMV/BDV discretization, not verified [OPEN].
- **Dedekind route.** A Beurling zeta_K is just a Beurling system (DMV already is one); a
  splitting zeta_K = zeta_0 L needs the construction above. So phrase the obstruction for zeta
  and transfer to L via P ⊔ Q. For statements about D(chi, n^{it}) alone, the double-pole
  version suffices: Section 1 never uses the pole order of the ambient zeta.

## Verdict

The Beurling obstruction essentially closes the pretentious scout as posed.
- Every unconditional pretentious inequality we can currently prove holds verbatim, or by a
  routine transfer, for Beurling systems with regular N(x) = c x + O(x^theta), even
  theta = 1/2 + eps. This covers the triangle inequality, Mertens, fixed-height and
  real-character repulsion, Halasz (Zhang 1987), the Lipschitz/decay estimates, and
  zeros <-> pretentiousness. The χ-twisted versions also hold, via Beurling characters and the
  P ⊔ Q transfer.
- DMV/Zhang/BDV systems have zeros with beta_k -> 1, so no chain of these inequalities plus
  Beurling-valid deductions yields L(s, chi) != 0 on Re s > beta for fixed beta < 1.
- Independently, the 1/p-weighted distance with O(1) errors cannot even resolve a fixed-beta
  zero: it sees only about 1/log x from the 1-line.

What escapes: input using additive structure/discreteness of Z or the functional equation:
VK/exponential-sum bounds uniform in t and Montgomery–Vaughan mean values/zero-density (known
to give only 1 - o(1) regions); shifted correlations sum f(n) conj f(n+h) (Tao,
Matomaki–Radziwill: o(1) savings, no known route to a strip); modularity (blocked by DH alone,
Selberg-class GRH open when combined with the Euler product).
Recommendation: [NEGATIVE] on the pure-pretentious route. Keep it open only if Hexley can
name a specific inequality of type 2.3 that gives power savings in x while using both the
Euler product and additive shifts. [OPEN] whether such an inequality is within reach.
