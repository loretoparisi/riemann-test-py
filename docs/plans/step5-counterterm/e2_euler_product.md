# E2: Euler-product approximants of the counterterm

**Verdict: GRH-equivalent (a reformulation). It does not prove PickHypF.**
Honesty labels: (A) and (B) below are proved on paper, not in Lean. (C) is a standard GRH estimate, given here as a
sketch. Everything else is numerical evidence (`e2_euler_product.py` writes `e2_results.json`, test
`tests/test_step5_ct_e2.py`).

## Setting

chi = chi_{-4}, H(s) = Gamma(s)(1/L(1-2s) - 1/L(1)), w = 1 - 2s, Re w = 2 alpha - 1, and
C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy. The approximant replaces 1/L by E_P and 1/L(1) by E_P(1):

| variant | E_P(w) | domain of holomorphy |
| --- | --- | --- |
| sharp | 1/L_P = prod_{p<=P}(1 - chi(p)p^{-w}) | entire (zeros on Re w = 0) |
| smooth | prod_p (1 - chi(p)p^{-w})^{exp(-p/P)} | Re w > 0 |
| ppow (Conrad-corrected) | exp(-sum_{n<=X} chi(n)Lambda(n)/(n^w log n)) = 1/L_X * exp(+sum_{sqrt X<p<=X} p^{-2w}/2 + ...) | entire, zero-free |
| gonek | the same with Selberg/Gonek weight v_X(n) on n <= X^2 | entire, zero-free |

## (A) Each approximant is genuinely log-convex. Proved.

H_P(s) = Gamma(s)(E_P(1-2s) - E_P(1)) is holomorphic on -1 < Re s < 1/4. The subtraction cancels the Gamma pole at
s = 0. On each vertical line, |E_P| is bounded (for example |1/L_P| <= prod(1 + p^{-sigma})), and Gamma decays like
e^{-pi|y|/2}. Mellin inversion gives one function f_P for the whole strip, and Plancherel on each line gives

  C_P(alpha) = int_0^inf |f_P(x)|^2 x^{1-2alpha} dx.

This is a Laplace transform of a positive measure in the variable 2 alpha, so it is log-convex by Hölder. For the
sharp product the formula is explicit: f_P(x) = sum_{n | prod p} (mu chi)(n)/n (e^{-x/n^2} - e^{-x}), and

  C_P = Gamma(2-2a) sum_{m,n} (a_m a_n)/(mn) [(m^-2+n^-2)^{2a-2} - (m^-2+1)^{2a-2} - (1+n^-2)^{2a-2} + 2^{2a-2}]

(`exact_CP`). Numerical checks:
- The closed form matches the line quadrature to about 1e-16 (P = 10, 30).
- The x-integral matches C_P to 1e-7 (test).
- Every pair on an 11-point grid in (0.7505, 0.999) satisfies the midpoint inequality (P = 30, closed form).
- Pick matrices on 7 u-nodes in [0.752, 0.99] are PSD: min scaled eigenvalue 1.0e-14 (P = 100) and 1.2e-11
  (P = 1e4). The min two-node defect is 1.7e-4 and 8.0e-4.

The finite-P step is blind to zeros: every local factor has its zeros on Re w = 0 (|chi(p)| <= 1). All the
information sits in the limit P -> infinity.

## (B) A bounded approximant at one point gives a zero-free half-plane. Proved, unconditional.

*Review note:* hypotheses (i) and (ii) are used below but never defined in this note. Read them as
(i) C_P(alpha) -> C(alpha) for every alpha in (3/4, 1) with C(alpha) < infinity, and (ii) limsup_P C_P(a) <= C(a) at
every such a. The reviewer checked steps 1–6 of the proof below and found them correct, with no use of GRH. The
ingredients are unconditional: the Mertens/PNT-in-AP limit 1/L_P(1) -> 1/L(1); (A); the sub-mean-value property;
Montel/Vitali; and the identity theorem applied to the meromorphic H.

**Lemma.** Let a be in (3/4, 1). If sup_P C_P(a) < infinity (for any of the variants), then L(w, chi) != 0 on
Re w > 2a - 1. Also C(alpha) <= liminf C_P(alpha) on (a, 1).

**Proof.**
1. Take b = 5/4. Then C_P(b) is bounded uniformly in P, because |1/L_P| <= zeta(1.5)/zeta(3) on Re w = 1.5, and
   1/L_P(1) -> 1/L(1) by PNT in arithmetic progressions.
2. By (A), C_P <= max(C_P(a), C_P(b)) on [a, b].
3. The mean value inequality for the subharmonic function |H_P|^2 turns this uniform line-L^2 bound into a locally
   uniform bound on the open strip. So {H_P} is a normal family there.
4. On the part of the strip with Re w > 1, H_P -> H pointwise. By Vitali, H_P -> G locally uniformly on the whole
   strip, with G holomorphic.
5. G = H on Re w > 1, so H continues holomorphically to Re w > 2a - 1. A zero w0 of L would give a pole of H at
   (1 - w0)/2, since Gamma never vanishes.
6. The last claim follows from Fatou's lemma.

**Corollary.** If L has a zero beta0 + i gamma0 with beta0 > 1/2, then sup_P C_P(a) = infinity for every
a < alpha* = (1 + beta0)/2. This includes all the points where C(a) is finite, which is every a except the countably
many lines that carry zeros. *Review correction:* the exceptional set where C(a) = infinity is Lebesgue-null and contains those
lines, but it need not be countable. High zeros that approach a line fast enough also make C infinite there. See the
matching correction in `e1_davenport_heilbronn.md`. The corollary is unaffected.

So an off-line zero does **not** leave C_P(alpha*) bounded while C(alpha*) = infinity. Instead the approximants blow
up on the whole interval to the left of alpha*. Their pointwise limit is still log-convex in [0, infinity] (it is
infinity there), but it is not C. Hypothesis (ii) (limsup C_P(a) <= C(a) at finite points) therefore fails, and
(ii) implies GRH directly, without using the Lean equivalence PickHypF <-> GRH.

## (C) GRH implies (i). Standard estimate, sketch.

Under GRH(chi), for sigma >= 1/2 + delta:
- psi(x, chi) << sqrt(x) log^2(qx) gives pointwise convergence of sum chi(n)Lambda(n) n^{-w}/log n.
- The classical estimate log L(w) - sum_{n<=x} chi(n)Lambda(n)/(n^w log n) << x^{1/2-sigma} log(q|t|)
  (Littlewood/Selberg type; Titchmarsh ch. 14, Montgomery–Vaughan ch. 13) gives |E_P(w)| <= |t|^A uniformly in P.
  For the sharp product this also uses the bounded square term.
- Dominated convergence against |Gamma|^2 then gives C_P(alpha) -> C(alpha) for every alpha in (3/4, 1).

Hence:

  **GRH(chi) <=> (i) <=> (ii) <=> sup_P C_P(a) < infinity for all a in (3/4, 1).**

The same argument with quasi-GRH works level by level: boundedness at a is equivalent to a zero-free half-plane
Re w > 2a - 1. The known zero-free regions contain no half-plane Re w > sigma with sigma < 1, so unconditionally
nothing can be said at any a < 1. Euler-product convergence in the strip is the Dirichlet-series abscissa statement:
sum chi(p) p^{-w} has abscissa exactly Theta = sup beta.

## Numerics (task 1)

The true C(alpha) comes from `t3_pick.counterterm`; a refinement check agrees to 1e-15. The approximants use Y = 36,
Gauss–Legendre panels of width 0.125, 16 nodes; refining to Y = 30 with panels of width 0.0625 agrees to 1e-15. The
table gives the relative error C_P/C - 1.

| alpha | C | sharp P=10 | 1e2 | 1e3 | 1e4 | 1e5 | ppow X=1e4 | ppow X=1e5 | gonek X=300 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.76 | 0.124691 | -0.29 | +0.89 | +0.70 | +0.83 | +0.62 | -0.009 | -0.0074 | -0.023 |
| 0.80 | 0.110461 | -0.36 | +0.32 | +0.18 | +0.16 | +0.080 | -0.003 | +0.0002 | -0.003 |
| 0.85 | 0.098606 | -0.42 | +0.001 | +0.014 | +0.0076 | +0.0027 | -0.006 | -0.0016 | -0.002 |
| 0.90 | 0.089046 | -0.45 | -0.13 | -0.019 | -0.016 | -0.0048 | -0.007 | -0.0018 | -0.002 |
| 0.95 | 0.081211 | -0.47 | -0.18 | -0.025 | -0.020 | -0.0054 | -0.006 | -0.0018 | -0.002 |

- **Sharp.** The rate is consistent with P^{1/2-sigma}, with oscillation from the zero sum. Fitted slopes of
  log|err| over P = 1e3..1e5 are -0.026, -0.17, -0.36, -0.30, -0.33, against the predicted -0.02, -0.10, -0.20,
  -0.30, -0.40. At alpha = 0.76 there is effectively no convergence within reach (about 2% per decade).
- **The sharp product has a bias near Re w = 1/2.** This is the Conrad sqrt(2)-type effect: 1/L_P overcounts the
  square terms p^{-2w}/2 for sqrt(P) < p <= P. At P = 1e5 the predicted |.|^2 factor at y = 0,
  exp(sum p^{-2sigma}), is 1.633. The observed ratio sharp/ppow is 1.632 at alpha = 0.76. At alpha = 0.8 the two are
  1.146 and 1.080.
- **ppow (task 4, sign-corrected).** Removing the bias gives errors below 1% at X = 1e4..1e5 for every alpha.
- **smooth (e^{-p/P}).** This is also biased near 1/2: +0.60 at alpha = 0.76 and -0.029 at alpha = 0.95 (P = 1e4).
  Smoothing does not help.
- **gonek.** This is the best per prime used (X = 300 uses n <= 9e4), with errors of 0.2–2.3%.

All of this is consistent with (i) holding for chi_{-4}, as GRH predicts. It cannot separate "GRH" from "the candidate
works", since by (B) and (C) they are the same statement.

## Planted control (task 3)

An off-line zero cannot be planted in a genuine Euler product; (B) shows why. Instead the control uses a fake local
factor with Ramanujan violated: D = L(w)(1 - c 2^{-w}) with c = 2^{0.8}. Then 1/D has poles on Re w = 0.8
(alpha* = 0.9). The approximants are the truncated local factor of 1/D, E_K = G_K/L with
G_K = sum_{k<=K}(c 2^{-w})^k. These are holomorphic in the strip, so each C_K is log-convex.

| alpha | C_D | C_K, K=128 | d log C_K / dK observed | predicted 2(0.8 - sigma) log 2 |
| --- | --- | --- | --- | --- |
| 0.80 | 355.4 | 2.2e17 | 0.27726 | 0.27726 |
| 0.85 | 773.1 | 1.6e10 | 0.13864 | 0.13863 |
| 0.88 | 2045 | 1.6e6 | 0.0562 | 0.0555 |
| 0.92 | 2105.5 | 2102.1 (rel. error 1.6e-3) | converges | |
| 0.95 | 829.96 | 829.96 (rel. error 3.6e-7) | converges | |

With a = 0.8699 and b = 0.9299 (midpoint alpha* - 1e-4):
- For C_D the two-node defect is -9.7e4, so PickHypF fails, as expected.
- For C_K it is +0.088, +0.80, +1.00 at K = 16, 64, 128.

The limiting identity fails exactly to the left of the off-line singularity. Log-convexity passes to the limit, and
that limit is infinity on (3/4, alpha*), not C_D. This is the mechanism of the corollary to (B).

## Conclusion

Euler-product approximants, whether sharp, smoothed, prime-power or Gonek-weighted, give a log-convex C_P for free.
But transferring log-convexity to C is exactly the statement that C_P stays bounded on the lines, and that is
equivalent to the zero-free half-plane. The candidate is a **GRH-equivalent reformulation** with no unconditional
content. It is not a proof and does not fail logically. Proving (i) or (ii) requires proving GRH(chi_{-4}).

Possibly useful by-product: the unconditional Lemma (B), "bounded approximant at a gives zero-free Re w > 2a - 1", is
a clean Lean target if Vitali and Montel are available in Mathlib. It would give a second, independent route for the
implication PickHypF-type bounds => GRH.
