# E3: split / inert decomposition of the counterterm energy (chi = chi_{-4}, K = Q(i))

Status: analysis plus numerical evidence. Nothing here is in Lean. **Verdict: negative.** The decomposition produces no
unconditional inequality on (3/4, 1). Each factor Pick statement is GRH-strength or weaker than the one we need, and the
inert positivity gives nothing beyond Landau.

Files: `e3_split_inert.py` (model and experiments), `e3_results.json` (full run, about 9 min),
`tests/test_step5_ct_e3.py` (5 tests, about 15 s).

## 1. Exact factorisation

For squarefree odd n = n_s n_i (n_s has only split primes p = 1 (4), n_i has only inert primes p = 3 (4)):

    mu(n) chi(n) = mu(n_s) * (-1)^{omega(n_i)} (-1)^{omega(n_i)} = mu(n_s) |mu(n_i)|.

So for Re w > 1:

    1/L(w) = A(w) B(w),   A(w) = prod_{p=1(4)} (1 - p^-w)   (signed),
                          B(w) = prod_{p=3(4)} (1 + p^-w)   (coefficients |mu(n_i)| >= 0).

Let E3(u) = prod_{p=3(4)} (1 - p^-u). It is holomorphic and zero-free on Re u > 1. Let R(u) = L(u) / ((1-2^-u) zeta(u)).
Using the Euler products of zeta, L, zeta(2w) and L(2w):

    B(w)   = E3(2w) prod_{p=3(4)} (1 - p^-w)^-1
    B(w)^2 = (1 - 2^-w) zeta(w) E3(2w) / L(w)
    A(w)^2 = 1 / ((1 - 2^-w) zeta(w) L(w) E3(2w)) = 1 / ((1 - 2^-w) zeta_K(w) E3(2w))
    E3(2w)^2 = R(2w) E3(4w)

The last identity shows that E3(2w) is zeta(2w), L(2w) and 2-factors up to the residual factor E3(4w). That factor converges
absolutely on Re w > 1/4. All checks passed numerically: the products against the formulas agree to < 1e-6, and
|A|^2 |B|^2 = |1/L|^2 to 2e-16.

Consequences:

- A and B are **not meromorphic** on 1/2 < Re w < 1.
  - At w = 1: A ~ (w-1)^{1/2} and B ~ (w-1)^{-1/2}. The simple pole of zeta gives this. Checked:
    (sigma-1) B(sigma)^2 -> (2/pi) E3(2).
  - There is also a square-root branch point at every odd-order zero of zeta_K (for A) and of zeta or L (for B).
  - Only A^2, B^2, |A|^2 and |B|^2 are single-valued there.
- Both Dirichlet series have abscissa of convergence exactly 1, unconditionally. A series converging at w_0 is
  holomorphic on Re w > Re w_0, and w = 1 is a singularity. For B this is Landau's real singularity, and it is already
  known to sit at w = 1. **Landau applied to the inert factor therefore gives no information.**
- The counterterm normalisation cannot be split: 1/L(1) = 4/pi = A(1) B(1) = 0 * infinity.

## 2. Energy / quadratic-form picture

In x-space, f = k_Gamma * nu_s * nu_i - C1 (1 - e^{-x}). Here * is multiplicative convolution and
nu_i = sum_{n_i} n_i^{-1} delta_{n_i^2} >= 0. The counterterm is the single quadratic form

    C(alpha) = (1/2pi) int |Gamma(s)|^2 |A(w) B(w) - 4/pi|^2 dy,   s = 1-alpha+iy,  w = 2alpha-1-2iy.

The factor energies are E_X(alpha) = (1/2pi) int |Gamma(s)|^2 |X(w)|^2 dy for X in {A, B}, and E_AB is the unsubtracted
|1/L|^2 energy.

**The only inequality that inert positivity gives** is |B(c+it)| <= B(c), valid for c > 1 only. The x-space form is
Minkowski: f_AB = sum_{n_i} n_i^{-1} f_A(x / n_i^2), and ||g(./t)||_alpha = t^{1-alpha} ||g||_alpha, so

    sqrt(E_AB(alpha)) <= B(2alpha-1) sqrt(E_A(alpha)),   1 < alpha < 2.

- Checked: the ratio is 0.655 at 1.02, 0.804 at 1.1, 0.914 at 1.3 and 0.971 at 1.6.
- The bound is a triangle inequality. It holds for |nu| of any sign, so positivity adds nothing.
- It is vacuous as alpha -> 1+ because B(2alpha-1)^2 ~ c/(alpha-1).
- It says nothing on (3/4, 1), where no Dirichlet-series representation exists.
- Log-convexity is a relation between different alpha. Pointwise-in-alpha upper bounds such as Minkowski or
  Cauchy–Schwarz (E_AB <= sqrt(E[A^2] E[B^2])) cannot produce it.

## 3. Where each energy is finite, and what its Pick property is equivalent to

On 1/2 < Re w < 1, E_A and E_B are defined through the single-valued moduli |A|^2 = 1/|(1-2^-w) zeta_K E3(2w)| and
|B|^2 = |(1-2^-w) zeta E3(2w) / L|.

| | alpha > 1 | alpha -> 1 (both sides) | on (3/4, 1) |
|---|---|---|---|
| C | finite | **finite** (C(0.99) = 0.0760, C(0.9999) = 0.0748) | finite except at alpha* of off-line zeros of L (1/dist blow-up) |
| E_A | finite | ~ log: 8.14, 12.33, 16.67 at 1 -/+ 1e-2, 1e-3, 1e-4 | infinite exactly at alpha* of every zero of zeta_K (log blow-up if simple) |
| E_B | finite | ~ (1-alpha)^-2: 833, 8.6e4, 8.7e6 | infinite at alpha* of zeros of L **not cancelled** by zeros of zeta (m_L > m_zeta) |

Pick (midpoint log-convexity where finite) on (3/4, 1):

- **E_A-Pick <=> RH and GRH(chi_{-4}), i.e. zeta_K is zero-free on 1/2 < Re w < 1.**
  - Forward direction: G(s) = Gamma(s) A(1-2s) has a holomorphic single-valued branch on the simply connected strip
    0 < Re s < 1/4. The branch point w = 1 lies on the boundary. 1/zeta_K is << t^eps under zero-freeness, so strip
    Paley–Wiener and Hölder give log-convexity.
  - Converse: an interior blow-up at alpha* with finite values nearby violates midpoint log-convexity.
  - This is **strictly stronger** than what we need, GRH(chi) = C-Pick.
- **E_B-Pick** is implied by RH and GRH(chi). It implies only m_L(rho) <= m_zeta(rho) for every rho in the strip, the
  "L-zeros are contained in zeta-zeros" conclusion of candidate B-mult in `docs/plans/step5-arith-input-candidates.md` §3.
  - B^2 is B-mult's series zeta/L times the harmless factor (1-2^-w) E3(2w).
  - E_B is blind to L-zeros that coincide with zeta-zeros, and to zeta-zeros themselves.
  - With a zeta zero (a branch point of B), the Plancherel proof breaks. Numerically, no violation was seen. This is
    unproved either way.
- Neither is unconditional. Neither makes C-Pick easier: E_A needs more, and E_B detects less.
- *Review correction (minor):* "finite except at alpha*" in the table above should read "finite off a Lebesgue-null set
  that contains the lines alpha*". High zeros accumulating near a line can also make the energy infinite (see the E1
  review correction). This does not affect the Pick equivalences: the converse directions need only one interior
  blow-up line with finite values at almost every nearby node.

## 4. Numerical tests with planted zeros (`riemann_lab/t3_pick.Model` factor; beta0 = 0.845, gamma = 1, alpha* = 0.9225)

Close-pair defect log f(a) + log f(b) - 2 log f(mid), with a = alpha* - 5e-3, b = alpha* + 5e-3 + 2e-6 (< 0 is a
violation):

| model | E_A | E_B | C |
|---|---|---|---|
| true chi4 | +0.0014 | +0.0085 | +9.6e-5 |
| planted zero in L | **-1.10** | **-0.46** | **-17.0** |
| planted zero in zeta | **-1.10** | +0.0087 | +9.6e-5 |
| same zero planted in L and zeta | **-16.9** | +0.0085 | **-17.0** |

On the 8-node grid in (0.77, 0.985):

- The true model is log-convex for all three functions (min defects 0.0041, 0.021 and 0.0002).
- The planted-L model violates for C (-5.06) and E_A (-0.43).
- E_B's log blow-up is invisible on the coarse grid and shows up only in the close-pair test.

The numbers match the theory in §3:

- E_A sees every zero of zeta_K.
- E_B sees only L-zeros not cancelled by zeta-zeros. In the "L and zeta" row it misses an off-line zero of L that C
  detects.

## 5. Verdict

- (a) The split/inert factorisation is exact, but the factors are branched square roots: A = (zeta_K ...)^{-1/2} and
  B = (zeta/L ...)^{1/2}. The inert positivity acts only on Re w > 1. There it gives the Minkowski bound of §2, which is
  true, trivial and vacuous at the edge. Landau's abscissa for B is already known to be 1, so there is **no new one-sided
  control.** Extracting one would need a one-sided bound on sum_{n<=x} 2^{omega(n)} 1_{inert}(n). That is candidate
  B-mult: open, GRH-strength, and giving only containment of zeros.
- (b) Both factor energies are finite unconditionally for alpha > 1, and both blow up at alpha = 1, where C is finite. On
  (3/4, 1) their finiteness away from the lines alpha* is the same as for C. It is controlled by the zeros of zeta_K
  (E_A) or of L/zeta (E_B).
- (c) E_A-Pick is equivalent to RH and GRH(chi) (stronger than C-Pick). E_B-Pick lies between RH and GRH(chi) and
  "zeros(L) ⊂ zeros(zeta)". Neither is unconditional, and no inequality derived here is unconditional on (3/4, 1).
  Discharge E3.
