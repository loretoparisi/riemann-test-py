# Step 5 theta / Poisson scout: NEGATIVE

Assigned by Hexley in `inbox/claude/2027-01-02-0610-grokbot-mobius-negative-mertens2-fold-theta-next.md`. Branch `box/step5-theta-poisson` from `origin/main` 8e0b610. Common brief: [BRIEF.md](BRIEF.md).

**Research evidence only.** Nothing here is progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. No `.lean` file changed. Citations marked "(from memory)" in the strand files have not been re-checked against sources. All numbers are uncertified floats, mostly from mpmath at 30 digits.

## Question

The Möbius and Liouville scout found that periodicity of the twist is what separates χ₋₄ from its bounded multiplicative controls. The identity that turns that periodicity into the functional equation is the theta transformation from Poisson summation. This scout asks whether any known unconditional consequence of that identity does either of the following without being equivalent to GRH:

- **(Z)** constrains zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density;
- **(LC)** gives unconditional midpoint log-convexity of the counterterm energy 𝓒ᴱ.

## Answer: no

Every candidate falls into one of these classes:

- **(N)**, no zero content: it also holds for DH or O-FE;
- **(c)**, zero density;
- **(d)**, a finite window;
- **[REFORMULATION ≡ GRH]**.

## Structural facts established

- **Normalisation** [PROVED-here, numerical]. Take θ_χ(t) = Σ_{n≥1} n χ₋₄(n) e^{−πn²t/4}. Then Λ(s, χ₋₄) = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄) = ∫₀^∞ θ_χ(t) t^{(s+1)/2} dt/t, with **no factor 1/2**. The factor 1/2 in the brief belongs to the convention that sums over all of ℤ. Four strands found this independently, and the Mellin check agrees to 1e-12 or better.
- **θ_χ₋₄ = η(it)³** [CITED: Jacobi, classical; checked to 1e-15]. So θ > 0 on (0, ∞). The kernel Φ(u) = 2e^{3u/2} θ(e^{2u}) is even, strictly positive and log-concave (PF₂). Log-concavity was checked numerically on |u| ≤ 4 (P3); the reviewer's three-line argument in [REVIEW.md](REVIEW.md) R2 extends it to all u [sketch checked by the reviewer, not formalised]. It is not PF∞: by Schoenberg (from memory), PF∞ would force Λ to have no zeros at all.
- **O-FE shares every property that follows from the functional equation.** With a = log p and δ = β₀ − ½:
  - Ξ_G(z) = Ξ_χ(z) · 2(cos(az) + cosh(δa)), so Φ_G(u) = Φ(u − a) + Φ(u + a) + 2cosh(δa) Φ(u).
  - The kernel is a **positive** combination of dilates of θ_χ₋₄, so it is positive for every real β₀.
  - It obeys the same transformation law, at conductor 4p² in the unshifted normalisation.
  - Strands P3, P4, P5 and P6 each derived this kernel, in normalisations that differ by the factors 1, p^{s−1/2} and p^{s} (checked by the reviewer: they agree with Λ_G to 1e−31).
- **The DH kernel is positive** [PROVED-here, elementary: the first term dominates for t ≥ 1, and the transformation law covers t ≤ 1] and **log-concave** [numerical, grid only], and it obeys the same transformation law. DH still has infinitely many off-line zeros.

## Strand verdicts

| strand | file | result |
|---|---|---|
| P1: de Bruijn–Newman heat flow | [p1](p1-de-bruijn-newman.md) | The literature only goes from zeros to bounds on Λ. Λ_χ ≤ 0 is equivalent to GRH. An unconditional Λ_χ ≤ t₀ with t₀ > 0 would exclude only zeros at heights up to a finite bound, so it is a finite window (d), and a circular one. For O-FE (p = 5, β₀ = 0.8), the six planted pairs tracked collide at t* between 0.018 and 0.043, so Λ_G ≳ 0.043 in our scaling (about 0.17 in Polymath's) [uncertified lower estimate]. Unconditionally only 0 < Λ_G ≤ 1/8 is known (de Bruijn). Non-separation is therefore proved for t₀ ≥ 1/8. For 0 < t₀ < 1/8 it is [COND GRH for χ₋₄ + heuristic tail]. The class (d)/(N) verdict is unaffected. |
| P2: Pólya kernel, Turán, Jensen (GORZ) | [p2](p2-polya-kernel-turan.md) | O-FE (5, 0.8) **satisfies the Turán inequalities for every m = 1..38** despite its off-line zeros; the minimum ratio is 1.019. χ₋₄ and DH also pass. Turán fails, at m = 1 only, when the planted zeros are very low (p = 29 with β₀ ≥ 0.95, or p ≥ 101), which makes it a finite window. Jensen polynomials are hyperbolic for χ₋₄ and DH for d ≤ 39, n ≤ 11. O-FE fails first at d = 12, n = 0. Fixed d with large n is blind (N); all d and all n is equivalent to GRH. |
| P3: η³ product, theta positivity | [p3](p3-eta-product.md) | Positivity gives only real-axis facts: Λ(σ) > 0, log-convexity, L(σ, χ₋₄) > 0 on (0, 1). The zero-free rectangle from positivity and shape reaches \|y\| ≈ 6.0 < γ₁ = 6.0209, a finite window (d). The DH rectangle bounds are 3.19 and 5.1, against DH's first zero near 5.1. PF₂ and complete monotonicity of η⁻³ are (N). No positive kernel tied to η³ represents 1/L. |
| P4: Plancherel and (LC) for 𝓒ᴱ | [p4](p4-plancherel-logconvex.md) | 𝓒ᴱ is midpoint log-convex on any α-interval where H is the Mellin transform of one fixed function; this is Cauchy–Schwarz, with no positivity needed. Such a kernel exists on ((1+σ_χ)/2, 1). A single kernel valid across α_ρ = (1+β)/2 is equivalent to having no zero there. The theta identity acts on L, not on 1/L: μ is not periodic, so Poisson summation does not apply to 1/L. Near α_ρ, 𝓒ᴱ ≈ S/\|δ\| + sgn(δ) J + P. Pick fails only for pairs straddling α_ρ with ratio h₂/h₁ in (3−2√2, 3+2√2), and the failure ratio is unbounded. So even a Pick inequality weakened by any constant K is still equivalent to GRH given FinAE [sketch, not formalised]. On the O-FE grid, 39 of 91 pairs fail, all of them straddling; the local rule predicts all 45 straddling outcomes, and all 46 same-side pairs pass. |
| P5: control theta numerics | [p5](p5-control-numerics.md) | DH matches χ₋₄ on every kernel-shape property tested: positivity, the derivative sign pattern 1..6, log-concavity in log t, and Turán for m ≤ 11. The O-FE and O8c failures of log-concavity come from the extra local factor or the rational factor, not from the off-line zeros; they persist at β₀ = ½. The only property that separates is the first Laguerre inequality on the real axis. That is a local detector of non-real zeros: class (d) on windows, GRH-strength on all of ℝ. |
| P6: on-line zero theorems, converse theorems | [p6](p6-online-converse.md) | Hardy, Hardy–Littlewood, Karatsuba and Riemann–Siegel sign changes concern zeros on the line (N). Selberg, Levinson and Conrey κ > 0 are weaker than density (c). Selberg's density theorem is the only off-line content (c). Hecke, Hamburger and Bochner give the equivalence of the theta law and the FE, with no zero content; O-FE keeps the exact law. The η³ / CM / Shimura / Waldspurger route gives classes (a), (b), (c) and (N), from memory. |

## Structural reason

- The theta transformation is equivalent to the functional equation (Hecke). O-FE satisfies it exactly with a positive kernel. DH satisfies it with a positive, log-concave kernel.
- Shape or positivity properties of the kernel therefore either hold for a control with off-line zeros (N), or fail for χ₋₄-like kernels only for reasons unrelated to zeros.
- The properties that do detect off-line zeros (Laguerre, Jensen for all (d, n), Λ ≤ 0, Laguerre–Pólya class) are exactly the known GRH-equivalent families.
- For (LC), the theta identity lives on L, while 𝓒ᴱ is built from 1/L. The obstruction recorded on 1 Jan, a signed residue of 1/L′ at an off-line zero, is untouched.

## Possible side item (not pursued)

A Lean proof of Hardy's theorem for L(s, χ₋₄) (infinitely many zeros on the line) would be a genuine new formal result. The repo has it only for ζ. It has no zero-free consequence; it would be CLASSICAL.

## Tests

`tests/test_step5_theta_poisson.py` wraps the fast checks in `p1_check.py` … `p6_check.py`. **19 passed in 47.9 s.** Log: `/workspace/claude-loop/logs/theta-pytest-3.log`, re-run by the reviewer in `theta-review-pytest.log`, and again after the review fixes in `theta-pytest-4.log`.

## Review

An independent reviewer returned **PASS with 4 required fixes**, see [REVIEW.md](REVIEW.md). R1–R4 are labelling fixes, applied in this README and in the strand files. It found no missed unconditional candidate. It suggested one-line mentions of two further negative families:
- de Branges / Hermite–Biehler positivity for Ξ_χ fails for Dirichlet L-functions (Conrey–Li 2000, from memory): class (N) or ≡ GRH.
- Li/Keiper and Weil positivity are FE-level reformulations, already covered by the FE/Euler scout.
