# O6 candidate `hb_local`: local Euler-factor Hermite-Biehler / Pick structure

Code: `riemann_lab/step5_euler_sign_hb_local.py`; test: `tests/test_step5_euler_sign_hb_local.py` (5 passed, 2.9 s).
Numerical evidence only (mpmath, dps 15-30); not a proof.

## Setting and correct sign

chi = chi_{-4} is odd, conductor 4, root number +1. Lam(s) = (4/pi)^{s/2} Gamma((s+1)/2) L(s,chi) is entire of
order 1, Lam(s) = Lam(1-s), and the completed log-derivative is

    G(s) = Lam'/Lam(s) = (1/2) log(4/pi) + (1/2) psi((s+1)/2) + L'/L(s,chi),   Re G(s) = sum_rho Re 1/(s - rho).

The expression in the request, -L'/L - (1/2)log(4/pi) - (1/2)psi, is -G. Its positivity has the wrong sign: -G is
negative wherever G is positive. The Pick / Hermite-Biehler statement is

    (HB_sigma0)  Re G(s) > 0 for all Re s > sigma0.

## Candidate statements and status

1. **HB_{1/2} holds iff GRH for chi_{-4}.** If GRH holds, every term (sigma - 1/2)/|s - rho|^2 is positive. If some
   zero rho0 has beta0 > 1/2, then G ~ 1/(s - rho0) near rho0, so Re G < 0 at s = rho0 - eps, a point that still lies
   in Re s > 1/2. This is the Lagarias criterion, equivalently the de Branges/Hermite-Biehler property of
   E(z) = Lam(1/2 - iz). For any sigma0 in (1/2, 1), HB_sigma0 is equivalent to "no zero with beta > sigma0", which is a
   zero-free half-plane (already CLOSED).
2. **HB_1 holds unconditionally** (Hadamard product). It needs only that L has no zeros in Re s > 1, which
   follows from the absolutely convergent Euler product; zeros with beta = sigma0 are allowed (item 1). It is a
   (trivial) zero-free half-plane statement.
3. **Euler product plus archimedean factor only, no zeros.** |L'/L(s)| <= E(sigma) := sum_{n odd} Lambda(n) n^{-sigma}
   = -zeta'/zeta(sigma) - log 2/(2^sigma - 1). So Re G > 0 wherever
   A(s) = (1/2)log(4/pi) + (1/2) Re psi((s+1)/2) > E(sigma). Define sigma1(t) as the infimum of such sigma:

   | t | 0 | 10 | 100 | 1e4 | 1e8 |
   |---|---|---|---|---|---|
   | sigma1(t) | 2.2823 | 1.5649 | 1.3271 | 1.1828 | 1.0985 |

   sigma1(t) > 1 at every height and tends to 1 only like 1 + ~2/log t. **The absolute-value majorant |L'/L| <= E(sigma) gives sigma1(t); at t = 0 this bound is not sharp** (item 5
   proves L'/L(sigma) > 0 on the real axis directly). Without zero information nothing can
   be said for sigma <= 1: the series does not converge absolutely there.
4. **No local Pick structure.** Each local log-derivative d/ds log (1 - chi(p)p^{-s})^{-1} is periodic in t with period
   2 pi/log p. Its real part ranges over [-log p p^{-sigma}/(1 + p^{-sigma}), log p p^{-sigma}/(1 - p^{-sigma})], up to
   the chi(p) sign, and has t-mean 0. So no Euler factor is Herglotz in any half-plane, and no sign survives summing
   them. The only piece with a sign is (1/2) Re psi((s+1)/2) ~ (1/2) log(|t|/2), and that is exactly what item 3 uses.
   chi(2) = 0 removes the p = 2 factor (which is why the majorant drops log 2/(2^sigma - 1)). chi(3) = -1 makes the
   largest local term, +log 3 3^{-sigma}/(1 + 3^{-sigma}), push L'/L upward on the real axis.
5. **Real-axis signs (unconditional, BLIND).**
   - L(sigma,chi) = E[1/(1 + e^{-2X})] with X ~ Gamma(sigma,1), because L = Gamma(sigma)^{-1} int x^{sigma-1}/(2 cosh x) dx.
     So L > 0 and L' > 0 for every sigma > 0, i.e. **-L'/L(sigma,chi_{-4}) < 0 for all sigma > 0**. Values of -L'/L:
     -0.422 at 1/2, -0.320 at 0.75, -0.245 at 1.001.
   - Lam is strictly increasing on (1/2, inf). Reason: the theta kernel sum chi(n) n e^{-pi n^2 y/4} equals
     e^{-pi y/4} prod(1 - e^{-2 pi k y})^3 > 0 (Jacobi eta^3; the identity is checked to 2e-31). So Lam(1/2+z) is a
     cosh-transform of a positive density, and its Taylor coefficients in z^2 are all positive.
   Both are statements about the real axis. They cannot see a zero at height gamma != 0 (see below).

## Numerics

Planted model: Lam_pl = Lam (s-rho)(s-conj rho)(s-1+rho)(s-1+conj rho). It is entire, order 1, with the same
functional equation and no Euler product, and Re G_pl = Re G + sum of the 4 planted Re 1/(s - rho_j).
Grid for (i)-(ii): sigma in {0.52, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.2}, t in 0.25 + 0.5 Z, up to 29.75.

(i) **True chi_{-4}**: min Re G = +0.00313, at (0.52, 0.25); G(1/2) = 0 to 1e-15; Re G(0.7 + 85.7i) = +0.628.
    This is consistent with HB_{1/2}, i.e. with GRH up to this height.
(ii) **Planted (0.8, 8)**: Re G_pl(0.7 + 8i) = -7.880 and Re G_pl(0.9 + 8i) = +11.66. On t = 8 the region where
    Re G_pl < 0 is sigma in (0.5005, 0.7953], the whole segment from the critical line up to the planted zero. Grid
    min = -0.0927, at (0.6, 8.25).
    **Planted (0.6, 20)**: the negative set on t = 20 is sigma in (0.5005, 0.5954]. Elsewhere on the grid the min is
    +0.0033.
    On the real axis, Re G_pl(0.75) = +0.0545 > 0, so the real-axis statements stay true: they are blind.
(iii) **DH control** (zero at 0.808517 + 85.699348i, recomputed): Re G_DH(rho - 0.1) = -7.889 and
    Re G_DH(rho + 0.1) > 0. On t = Im rho, Re G_DH < 0 for sigma in (0.5005, 0.8052].
    The DH function still passes the blind statements:
    - Re G_DH(0.55) = +0.0098 > 0, and G_DH > 0 on the real axis right of 1/2.
    - f_DH(sigma) > 0 for sigma > 0: its generating function (e^{-x} + k e^{-2x} - k e^{-3x} - e^{-4x})/(1 - e^{-5x}) is
      positive.
    - Its theta kernel is positive: min over y in [0.3, 4] of theta/e^{-pi y/5} is 0.906.
    The one real-axis difference is f_DH'(5) = -0.0037 < 0, whereas L'(5,chi_{-4}) > 0. That comes from the first
    coefficients (a(2) = kappa > 0 versus chi(2) = 0, chi(3) = -1), not from the Euler product or the zeros.
    Note: DH fails HB_1 (Davenport-Heilbronn: f has infinitely many zeros in sigma > 1). But HB_1 for chi_{-4} is item 2,
    a zero-free half-plane, which is CLOSED.

## Verdict: GRH-EQUIVALENT (the unconditional remainder is BLIND)

- The half-plane Pick/Herglotz property of the completed log-derivative holds for sigma0 = 1/2 exactly when GRH holds
  (item 1). For 1/2 < sigma0 < 1 it is exactly a zero-free half-plane.
- Unconditionally:
  - sigma0 = 1 via Hadamard (needs only no zeros in Re s > 1, which is trivial);
  - the absolute-value majorant gives sigma1(t) (2.2823 at t = 0, not sharp there; -> 1+ as t grows).
  - Neither bound reaches below 1. Each local Euler factor has mean-zero real log-derivative, so no local Pick sign can
    be multiplied or summed into a global one.
- The real-axis signs (-L'/L(sigma) < 0 for sigma > 0; Lam increasing on (1/2, inf), via eta^3 > 0) are unconditional
  and plausibly Lean-provable, but BLIND: the planted zeros and the true DH zero leave them intact.
- A planted zero (0.8, 8) and the DH zero both produce the same signature, Re G < 0 on (1/2, beta0) at height gamma,
  and this is visible only to the GRH-equivalent statement.
- No NEW-UNCONDITIONAL-AND-DETECTS candidate. No Lean statement is proposed. The only clean Lean target would be
  `0 < deriv (fun σ => L σ χ₋₄) σ` for σ > 0, which is blind.
