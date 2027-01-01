# O6 candidate `theta_kernel`: Polya / de Bruijn-Newman kernel for conductor 4

Module `riemann_lab/step5_euler_sign_theta_kernel.py`, test `tests/test_step5_euler_sign_theta_kernel.py`
(4 tests, 2.9 s). This is numerical evidence only (numpy/scipy grids, mpmath at dps 20-50), not a proof.

## Statement

Let chi = chi_{-4} (odd, q = 4, Gauss sum 2i, root number +1) and theta_chi(x) = sum_{n>=1} chi(n) n e^{-pi n^2 x/4}.
The Mellin transform of theta_chi is xi(s) = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi), and theta_chi(1/x) = x^{3/2} theta_chi(x).
Substitute x = e^{2u}:

    Xi(t) = xi(1/2 + it) = int_R Phi(u) e^{itu} du,     Phi(u) = 2 e^{3u/2} theta_chi(e^{2u}),     Phi(-u) = Phi(u).

Jacobi's identity gives theta_chi(x) = sum (-1)^m (2m+1) e^{-pi(2m+1)^2 x/4} = eta(ix)^3 = e^{-pi x/4} prod (1 - e^{-2 pi n x})^3.
So **Phi > 0 holds exactly**, by the triple product. The DH kernel Phi_DH(u) = 2 e^{3u/2} theta_DH(e^{2u}) is built the
same way, with theta_DH = sum a(n) n e^{-pi n^2 x/5} and a = (1, k, -k, -1, 0) periodic mod 5. It is even because
f_DH satisfies the same functional equation with root number +1.

Heat flow: H_lam(t) = int e^{lam u^2} Phi(u) e^{itu} du, and Lambda_chi = inf{lam : H_lam has only real zeros}.
- Lambda_chi <= 0 if and only if GRH holds for chi_{-4} (GRH-equivalent).
- Lambda_chi <= 1/8 holds unconditionally, in this normalisation (Polymath's z = 2t gives 1/2). Proof: the zeros
  satisfy |Im t| < 1/2, and de Bruijn (1950) gives |Im t|^2 <= max(1/4 - 2 lam, 0) for the zeros of H_lam.
  Improving this bound needs a zero-free region plus a numerical verification up to some height (the Polymath 15
  method). That is a finite certified window, which is closed.
- Lambda_chi >= 0 is the Newman / Rodgers-Tao direction. Rodgers-Tao proved it for zeta, and Dobner extended
  the argument to a class of L-functions (A. Dobner, "A proof of Newman's conjecture for the extended Selberg class",
  arXiv:2005.05142, 2020; citation from memory, not re-checked; see also Stopple on quadratic characters). It is unconditional but points
  the wrong way.

## Numerics

(i) The kernel against the L-values. 2 int_0^oo Phi cos(tu) du equals xi(1/2+it) from `mp.dirichlet` to 1e-15 at
t = 0, 3, 12 (chi_{-4}) and t = 3 (DH). Xi(0) = 0.980714, Phi(0) = 0.906768. The series for Phi evaluated at u = -0.7
equals Phi(0.7) (this is evenness). theta(1.3) = eta(1.3 i)^3 = 0.359922.
The recomputed zeros are gamma_1 = 6.0209489047 and gamma_2 = 10.2437703042.

(ii) Positivity and Polya-type properties.

| property | chi_{-4} | DH (q = 5) |
|---|---|---|
| Phi > 0 on R | yes (eta^3 product) | yes (numerically on \|u\| <= 2.5; leading term + modularity) |
| max (log Phi)''(u), u in [0,3] | -3.89 (log-concave, PF_2) | -2.55 (log-concave) |
| max d^2/dv^2 log Phi(sqrt v) | -2.97 | -2.54 |
| PF_3 (det[Phi(x_i - y_j)] >= 0) | **fails**: det = -8.1e-5 (row-normalised) at x = (-0.165, -0.022, 0.240), y = (-0.186, -0.012, 0.163) | **fails**: -3.6e-3 |
| Turan gamma_m^2 - gamma_{m-1} gamma_{m+1} > 0, m < 20 (gamma_m = m! b_m/(2m)!) | yes (min rel. 0.0255) | yes (0.0266) |

Which sufficient conditions fail, and why:
- PF_infinity fails necessarily. By Schoenberg, a Polya frequency kernel has transform 1/Psi with Psi in the
  Laguerre-Polya class, so its transform has no zeros at all. Here PF_3 already fails.
- Log-concavity (PF_2), positivity and evenness do not imply real zeros. The DH kernel has all three, and DH has
  off-line zeros.
- The classical Polya / de Bruijn sufficient conditions need a closed-form kernel (exp(-a cosh u) type, or
  "universal factor" multiples of one) or a zero-location hypothesis (the Lambda <= 1/8 bound above). None of them
  applies to a theta-series kernel.

What is specific to conductor 4: only the exact product form theta_chi = eta^3, i.e. the exact positivity. It
comes from the triple product, a modular identity, not from the Euler product of L. Positivity itself is elementary
for both kernels: for x >= 1 the n = 1 term dominates, and modularity covers x < 1. Every other property in the
table (evenness, positivity, log-concavity, failure of PF_3, the low Turan inequalities) is shared by DH.

(iii) Planted zero. Replace the zeros +-gamma_1, +-gamma_2 by the quadruple +-8 +- i delta, i.e. beta0 = 1/2 + delta:
F = Xi R, with R = ((t-8)^2+delta^2)((t+8)^2+delta^2)/((t^2-gamma_1^2)(t^2-gamma_2^2)). F is entire, even, and real
on the real line. Its kernel is exact: Phi_F = Phi + A h_{gamma_1} + B h_{gamma_2}, where
h_a(u) = -(1/a) int_|u|^oo sin(a(v-|u|)) Phi(v) dv. This kernel reproduces F(t) to 1e-10 and vanishes at
t = 8 - 0.3i to 1e-10.

| planted (gamma, delta) | min_{\|u\|<2.5} Phi_F/Phi | sign of Phi_F |
|---|---|---|
| (8, 0.3), i.e. beta0 = 0.8 | 0.9489 (at u = 0.82) | **positive**, log-concave (max (log Phi_F)'' = -5.98) |
| (8, 0.49) | 0.9483 | positive |
| (8, 2.0), i.e. beta0 = 2.5, outside the strip | 0.9314 | positive |
| (8, 4.0) | 0.876 | positive |
| (20, 0.3) | 1.012 | positive |
| (3, 0.0), a **real** double zero at 3 | -0.079 | **negative** (min Phi_F = -0.0485 at u = 0.40) |

The Turan inequalities for m < 20 also still hold for (8, 0.3) (min 0.0255). So kernel positivity (and PF_2) does
not detect an off-line zero, even one outside the critical strip. Conditionally on GRH for chi_{-4}, it is also not necessary for real zeros: moving two zero pairs down to a real
double zero at 3 makes the kernel negative (unconditionally, a kernel with transform t^2 e^{-t^2} changes sign and
has only real zeros). Heuristic reading of these two examples: kernel positivity measures where the low zeros are,
not whether they are real.

Heat flow for the planted model (in this normalisation): the planted zero moves as
z(lam) = 7.987 - 0.2637i at lam = 0.01, 7.974 - 0.2218i at 0.02, and 7.949 - 0.0942i at 0.04, so
Im^2 ~ delta^2 - 2 lam (0.0695, 0.0492, 0.0089 against 0.070, 0.050, 0.010). It lands on the real axis at
**lam* = 0.04443**, compared with delta^2/2 = 0.045. Hence Lambda_F >= 0.0444 > 0, while Phi_F > 0. DH is the same:
it has the off-line zero 0.8085 + 85.70i, so Lambda_DH > 0, while Phi_DH > 0 and is log-concave.

Newman-direction number for the true chi_{-4} (Lehmer-pair method, window t <= 20): as lam decreases, the real
zeros 16.34 and 18.29 collide at **lam_c = -0.6563** (both at about 18.28). So Lambda_chi >= -0.656 numerically (float sign-change counting for t <= 20 on a uniform grid, umax = 3). This
is weaker than the Dobner / Rodgers-Tao Lambda >= 0.

## Verdict

- **Phi_chi > 0, even, double-exponentially decreasing: TRUE; log-concave: numerical only (61-point grid on [0, 3]);
  not separating.** Exact positivity comes
  from theta_chi = eta^3 (a modular triple product, not the Euler product of L). The DH kernel has the same properties
  numerically, and so does the planted beta0 = 0.8 kernel (numerically, on |u| < 2.5). Positivity is blind to off-line zeros and is not
  necessary for real zeros. It is not an Euler-product sign.
- **Polya-type sufficient conditions: NONE APPLIES.** PF_infinity is impossible (it would give a zero-free transform),
  PF_3 fails numerically for both kernels, PF_2 holds for DH too, and the closed-form Polya / de Bruijn kernels do
  not cover theta kernels.
- **Lambda_chi <= 0: GRH-EQUIVALENT.** Lambda_chi >= 0 is the unconditional Newman direction and does not help.
  Lambda_chi <= 1/8 is trivial (de Bruijn plus the strip). All known methods that improve the bound (Polymath 15 type) use a zero-free region
  plus a finite verification, which is a CLOSED type.
- O6 status for this candidate: **CLOSED** (the positivity is either modular-generic, or GRH-equivalent through
  Lambda). No Lean statement is proposed. The only formalisable fact is the triple-product positivity of eta^3,
  which carries no information about zeros.
