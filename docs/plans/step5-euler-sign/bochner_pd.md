# O6 candidate `bochner_pd`: Bochner positive-definiteness of Euler-product functions in t

Code: `riemann_lab/step5_euler_sign_bochner_pd.py`; test: `tests/test_step5_euler_sign_bochner_pd.py` (18 passed, 1.1 s).

## Candidate statements

Let zeta_K = zeta * L(., chi_{-4}) (Dedekind zeta of Q(i)), Lambda_K(n) = Lambda(n)(1 + chi_{-4}(n)) >= 0.

- (C1) For fixed sigma, t -> phi_sigma(t) = Re log zeta_K(sigma+it) (or psi_sigma(t) = Re(-zeta_K'/zeta_K)(sigma+it))
  is positive-definite: every Toeplitz matrix [phi_sigma(t_j - t_k)] is PSD.
- (C2) The kernel K(s, w) = -zeta_K'/zeta_K(s + conj w) (or log zeta_K(s + conj w)) is PSD on node sets
  {s_j}; Toeplitz in t at fixed sigma is the special case s_j = sigma/2 + i t_j.
- (C3) Variants: L(., chi_{-4}) alone; pole removed ((s-1) zeta_K); Bohr-Jessen (Besicovitch B^2) version:
  the Bohr-Fourier coefficients M_t[phi_sigma(t) e^{-i t log n}] are >= 0.
- Question: does any of these extend from sigma > 1 into 1/2 < sigma <= 1, and does a planted off-line zero break it?

## What is true, and why

1. sigma > 1 (C1, C2 for Re(s + conj w) > 1): true and elementary. phi_sigma(t) = sum_n (Lambda_K(n)/log n) n^-sigma
   cos(t log n) is an absolutely convergent cosine series with nonnegative coefficients, so it is PD (Bochner for
   almost-periodic functions; Herglotz/Schur for the finite sums). The kernel is sum_n a_n n^-s conj(n^-w) with a_n >= 0.
   The statement is equivalent to a_n >= 0, i.e. it is a property of the coefficients, not of the zeros.
2. L(., chi_{-4}) alone is NOT PD at any sigma > 1: the coefficient of cos(t log 3) is chi(3)/3^sigma = -3^-sigma < 0.
   Only the norm form zeta * L(chi_{-4}) carries the sign. The Davenport-Heilbronn f behaves like L(chi_{-4}) alone
   (mixed-sign log coefficients), so at sigma > 1 PD separates zeta_K from DH only because DH is not a norm form,
   which is irrelevant to the zeros of L(chi_{-4}).
3. Pole removal kills PD: (s-1) zeta_K is not PD even at sigma = 2 (log|s-1| grows; a PD function satisfies
   |phi(t)| <= phi(0)). Removing the pole fails either way: s - 1 is not a Dirichlet series (log|s - 1| is unbounded), and Dirichlet-series
   factors such as 1 - 2^{1-s} bring negative log coefficients.
4. 1/2 < sigma < 1 (C1): FALSE unconditionally, for every function in sight, zeros irrelevant:
   - PD forces |phi(t)| <= phi(0) = log|zeta_K(sigma)| < infinity, but log|zeta_K(sigma+it)| is unbounded above
     (Bohr-Courant 1914 denseness of zeta(sigma+it) for 1/2 < sigma <= 1; joint universality of zeta, L(chi_{-4}),
     Voronin 1975 / Bagchi 1981). Numerically already at sigma = 0.75: max_{t<=60} log|zeta_K| / phi(0) = 1.889.
   - psi_sigma(0) = -zeta_K'/zeta_K(sigma) < 0 for sigma in (1/2, 1) (zeta < 0, zeta' < 0, L > 0, L' > 0 on the real
     segment), so psi is not PD for any sigma < 1.
5. (C2) in the strip: K(s, s) = -zeta_K'/zeta_K(2 Re s) < 0 for 2 Re s in (1/2, 1) (values -3.29, -4.95, -20.85 at
   x = 0.55, 0.75, 0.95; for L(chi_{-4}) alone -0.399, -0.320, -0.259). A 1x1 minor is negative: not PSD, unconditionally.
6. Bohr-Jessen / Jessen-Wintner variant (C3, B^2): for sigma > 1/2, log zeta_K(sigma+it) is B^2-almost periodic
   unconditionally (Borchsenius-Jessen 1948, using N(sigma, T) = o(T) from Bohr-Landau / Carlson; Bohr-Jessen 1930-32 is the value distribution), with Bohr-Fourier
   coefficients Lambda_K(n)/(n^sigma log n) >= 0. So "PD in the Besicovitch mean" (i.e. Bohr-Fourier coefficients >= 0, the same coefficient statement as item 1, not a new positivity) holds unconditionally, but it is
   BLIND: any set of zeros of density zero (in particular any finite set of off-line zeros, or even a zero-density-
   compatible infinite set) leaves the B^2 class and the coefficients unchanged. It cannot see beta0 = 0.8.

## Numerics (Toeplitz on t_j = 0.5 j, j < 201, so |t_j - t_k| <= 100; ratio lambda_min / max|lambda|)

f = Re log|F(sigma+it)|:

| sigma | zeta_K | zeta_K pl.(0.8,8) | zeta_K pl.(0.7,20) | (s-1)zeta_K | L(chi4) | L(chi4) pl.(0.8,8) | DH |
|---|---|---|---|---|---|---|---|
| 2.0  | +1.4e-07 | -6.1e-02 | -1.1e-01 | -0.24 | -1.00 | -1.00 | -0.92 |
| 1.2  | +1.9e-03 | -0.43 | -0.32 | -0.25 | -1.00 | -1.00 | -1.00 |
| 1.05 | +1.5e-02 | -0.46 | -0.34 | -0.25 | -1.00 | -1.00 | -1.00 |
| 0.95 | +1.6e-03 | -0.51 | -0.38 | -0.25 | -1.00 | -1.00 | -1.00 |
| 0.85 | -4.0e-02 | -0.63 | -0.45 | -0.25 | -1.00 | -1.00 | -1.00 |
| 0.75 | -8.3e-02 | -0.61 | -0.50 | -0.25 | -1.00 | -1.00 | -1.00 |
| 0.60 | -0.17 | -0.45 | -0.43 | -0.26 | -1.00 | -1.00 | -1.00 |

f = Re(-F'/F): zeta_K +2.5e-06, +2.2e-02, +0.19 at sigma = 2, 1.2, 1.05; -0.66, -0.33, -0.38, -0.57 at
sigma = 0.95, 0.85, 0.75, 0.6 (true zeta_K, no planted zero). DH: log|f_DH(sigma)| < 0 at t = 0 for sigma = 0.6..1.2
(phi(0) < 0 refutes PD outright).

Reading:
- (i) True chi_{-4}: zeta_K is PD for sigma > 1 (as proved); inside the strip the true zeta_K already fails
  (sigma <= 0.85 within the window; every sigma < 1 by Bohr). At sigma = 0.95 the window t <= 100 is still PSD only
  because phi(0) is inflated by the pole at s = 1; Bohr's theorem guarantees failure at larger t.
- (ii) Planted zeros (0.8, 8) and (0.7, 20): PD "breaks" even at sigma = 2. This is a modelling artifact: the
  rational planting factor (w - rho)(w - conj rho)/((w - a)(w - conj a)) is not a Dirichlet series, its log is a
  decaying bump with sign-changing Fourier transform. For a genuine Dirichlet series with Lambda_K >= 0, PD at
  sigma > 1 holds whatever its zeros are; so this is not detection of the zero.
- (iii) DH: not PD anywhere (like L(chi_{-4}) alone); no separation from L(chi_{-4}).

## Verdict: FALSE (pointwise C1/C2 in 1/2 < sigma <= 1); the only true extension (B^2 / Bohr-Jessen) is BLIND

- Pointwise PD in the strip fails unconditionally for the true zeta_K (unboundedness + negative diagonal), so it
  cannot be a zero-sensitive sign. At sigma > 1 it is exactly the coefficient sign Lambda_K >= 0 (already used
  everywhere, e.g. 3-4-1), i.e. it is a statement about the Euler product, not about zeros.
- The mean (Besicovitch) version is unconditional via zero density and blind to any density-zero set of off-line
  zeros. Nothing here is GRH-equivalent, and no new Lean statement is proposed (the sigma > 1 part is the trivial
  "nonnegative-coefficient cosine series is PD", not worth formalising for O6).
