# O6 candidate `polya_turan`: Polya- and Turan-type sign conditions for L(s, chi_{-4})

Module: `riemann_lab/step5_euler_sign_polya_turan.py`. Test: `tests/test_step5_euler_sign_polya_turan.py`
(6 tests, 4.4 s). Numerical evidence only. Nothing here goes into Lean.

## Candidate statements

**(P) Twisted Polya.** f(n) = lambda(n) chi_{-4}(n) is completely multiplicative with f(p) = -chi(p), and
sum f(n) n^{-s} = L(2s, chi_0)/L(s, chi_{-4}), where L(2s, chi_0) = (1 - 2^{-2s}) zeta(2s). The pole at s = 1/2 gives the
main term c sqrt(x), with c = 1/(2 L(1/2, chi_{-4})) = 0.748849. The statement is
`L_chi(x) := sum_{n<=x} f(n) >= 0 for all x >= 1` (or the weaker `L_chi(x) >= -C sqrt(x)`).

**(T) Turan.** `S_N(s) = sum_{n<=N} chi_{-4}(n) n^{-s} != 0 for Re s > 1 and all N >= N0`.

**(M) Twisted Mertens**, for the DH comparison: `M_chi(x) = sum mu(n) chi(n) = O(x^{1/2+eps})`.

## What is proved or known

- (P) implies GRH(chi_{-4}) by Landau's theorem. If L_chi has eventually one sign, then F(s) = L(2s,chi_0)/L(s,chi) is
  holomorphic for Re s > sigma_c, and its first real singularity is s = 1/2. So L(s, chi) has no zero with Re s > 1/2
  (and no real zero). The weak form `>= -C sqrt(x)` gives the same conclusion by applying Landau to L_chi + C sqrt(x).
  The converse fails: (P) is not implied by GRH. It is expected to be FALSE, as Polya's conjecture (Haselgrove 1958 proved it fails;
  the first counterexample, 906150257, is Tanaka 1980) and Turan's conjecture are.
- (T) implies GRH(chi_{-4}) (Turan 1948 for zeta; the same proof works here). The hypothesis of (T) is false.
  Montgomery (1983) proved that the partial sums of zeta have zeros with Re s > 1 + c loglog N/log N. The same
  Kronecker/Bohr argument works for S_N, because chi(n) n^{-it} runs over the same torus as the odd-n partial sum of
  zeta (only chi(2) = 0 matters). So (T) constrains nothing. Its torus is independent of chi: it sees only which n
  are in the support, never the zeros of L.
- (M) is GRH-equivalent in its O(x^{1/2+eps}) form (classical, Titchmarsh 14.25 analogue). It is a Landau one-sided /
  growth criterion, so it is closed under O6.

## Numerics

**(i) True chi_{-4}.** Segmented int8 sieve up to X = 10^9 (111 s, about 200 MB):
- `L_chi(x) >= 0` for every x <= 10^9. It has no negative value.
- inf L_chi/sqrt(x) (x >= 10) = 0.016288, at x = 637054 (L = 13). sup = 1.490021, at x = 127479.
- L_chi(10^9) = 6332.
- The twisted Mertens ratio M_chi/sqrt(x) stays in [-0.656, 0.905] up to 10^9. M_chi(10^9) = -14021.
- Explicit formula on the line, using the 50 zeros with gamma <= 100:
  - r_gamma = L(2rho,chi_0)/(rho L'(rho)), with 2|r_{6.02}| = 0.363.
  - The Fejer mass sum 2|r_gamma|(1 - gamma/T) is 0.655 at T = 60 and 0.7503 at T = 80. The T = 80 value is above
    c = 0.7488.
  - So under GRH + LI(gamma < 80), Ingham's method gives liminf L_chi(x)/sqrt(x) < 0, and (P) fails infinitely often.
  - If GRH fails, (P) fails by Landau. Either way (P) is false, conditionally on LI for the ordinates gamma < 80.
  - The 50-zero truncation predicts the dip at log x = 13.39 (value 0.092). The observed dip is at log 637054 = 13.36.
  - Its minimum for log x <= 200 is +0.017, at log x = 181. More zeros or lattice reduction (Odlyzko and te Riele
    style) would be needed to locate an actual crossing. That crossing is almost certainly far beyond 10^9.
- Turan at the torus point z_p = -1: T_N(1) = sum_{n<=N odd} lambda(n)/n stays > 0 for N <= 10^9. Its minimum is
  2.82e-5, at N = 998993953. So this particular point gives no zero.
- However, minimising over the whole torus (N = 800, sigma = 1.01, L-BFGS, then Newton on two angles) gives
  |P_sigma(z)| = 2.6e-16: a nondegenerate torus zero. So S_800(s) has zeros with Re s arbitrarily close to 1.01 > 1,
  an explicit failure of the hypothesis of (T).
  - At N = 400 the minimum over the torus is 0.0217 at sigma = 1.01, and 0 at sigma = 1.0.

**(ii) Planted zero.** The planted model D = L * (w - rho)(w - rhobar)/((w - a)(w - abar)) has no coefficient sequence,
so there is no arithmetic L_chi for it. We use the explicit-formula hybrid L_chi(x) + 2 Re(R x^rho), where
R = L(2rho,chi_0)/(rho D'(rho)).

| planted (beta0, gamma) | \|R\| | first negative x of hybrid | inf hybrid/sqrt(x) to 10^7 | log10 x* |
| --- | --- | --- | --- | --- |
| (0.8, 8) | 0.178 | 53 | -40.8 | 2.08 |
| (0.6, 20) | 0.062 | 415 | -0.20 | 10.84 |
| (0.55, 8) | 0.191 | — | — | 11.88 |
| (0.8, 1000) | 0.0013 | — | — | 9.18 |
| (0.51, 8) | 0.194 | — | — | 58.7 |

- x* is defined by 2|R| x^{beta0} = (c + 0.75) sqrt(x). Beyond x*, the planted term forces sign changes every
  period 2pi/gamma in log x.
- Below x*, it can still produce negatives earlier if its phase cooperates with the on-line dips. For (0.6, 20) that
  happens at x = 415.
- Rule of thumb: the oscillation grows like x^{beta0 - 1/2} relative to the main term. Finite data up to X can see a
  zero only if beta0 - 1/2 >~ log10((c + F)/(2|R|))/log10 X, where |R| ~ 1/(|rho| |L'(rho)|).
  - With X = 10^9 this covers large-beta0, low-gamma zeros. Those are already excluded by the verified zero list (the
    Lean de la Vallee Poussin region covers only beta0 near 1).
  - Zeros with beta0 - 1/2 < 0.05, or with large height, are invisible (x* = 10^12 up to 10^59).

**(iii) DH control.** The DH coefficients a(n) are periodic mod 5 and not multiplicative. lambda(n) = (-1)^Omega(n) uses
multiplicativity, and "chi^2" has no meaning for DH, so a true Liouville analogue does not exist. We use two stand-ins:
- b = a^{*-1} (series 1/f), the DH "Mobius";
- c = sum_{m^2 d=n} a(m) b(d) (series f(2s)/f(s)).

Both are computed by Dirichlet inversion up to N = 4*10^6. For chi the same pipeline gives mu*chi and L(2s,chi)/L(s,chi).

| | sup \|B\|/sqrt(x) on [X/4, X], X = N/64 … N (N = 4e6) | effective exponent |
| --- | --- | --- |
| DH, B (1/f) | 1.29, 1.91, 3.11, 4.45 | 0.80 (N = 4e6), 0.76 (N = 1e6) |
| DH, C (f(2s)/f(s)) | 1.46, 2.08, 3.28, 4.72 | 0.79 |
| chi_{-4}, B | 0.60, 0.64, 0.66, 0.50 | 0.46 |

The DH exponent of about 0.80 matches the off-line zero 0.8085 + 85.70i. DH also has zeros with Re s > 1
(Davenport–Heilbronn 1936; Saias–Weingartner 2009 for general periodic coefficients not of the form P(s) L(s,chi)).
Since the partial sums converge uniformly to f in sigma > 1, Hurwitz's theorem gives partial sums with zeros near those
zeros, so they fail (T) too.
There is no positive main term for DH, because f(2s) has no pole. The Polya sign question is empty for DH.

## Verdict

**GRH-EQUIVALENT / FALSE.**
- (P) in its growth form L_chi(x) = O(x^{1/2+eps}), like (M), is GRH-equivalent. This is a Landau one-sided
  criterion, already closed under O6. It does detect planted zeros and DH, but only as GRH itself.
- (P) in its strict sign form holds to 10^9, with a closest approach of 0.0163 sqrt(x) at x = 637054. It is
  numerically indicated (uncertified) to be conditionally FALSE (Fejer mass 0.7503 > c = 0.7488 at T = 80, a 0.2% margin;
  needs certified r_gamma and explicit-formula error terms; the Kronecker/Ingham step needs GRH, simple zeros and LI for
  gamma < 80). It is not provable and not a usable
  positivity.
- (T) is FALSE as a hypothesis: there is an explicit torus zero for N = 800 at sigma = 1.01, and Montgomery's theorem
  covers large N. It is also blind, because its torus does not depend on the zeros of L, and DH fails it in the same
  way.
- No new unconditional Lean statement comes out of this.
