# Independent review of counterterm candidates E1–E3 (Step 5)

**Honesty label: this is numerical evidence and obstructions. It is not progress on PickHypF or GRH.** Nothing here is
in Lean. The Lean equivalence PickHypF ⇔ GRH (`lean/RiemannLab/CountertermPickF.lean`) is unchanged, and no candidate
gives an unconditional inequality on (3/4, 1).

Tests: `tests/test_step5_ct_e1.py`, `tests/test_step5_ct_e2.py` and `tests/test_step5_ct_e3.py` give **15 passed in
25.4 s** (log: `logs/ct-pytest-review-E.log`). No test was changed: none was wrong, and none is a tautology.

## E1: Davenport–Heilbronn barrier (`e1_davenport_heilbronn.md`)

**Verdict: correct as numerics. The barrier is correct after a scope correction. Type: obstruction (a uniformity
barrier); it is not a route to GRH.**

I reproduced these independently (mpmath, dps 60; this is not the script's own code path):
- κ = 0.2840790438404122960… The FE Λ_f(s) = (5/π)^{(s+1)/2}Γ((s+1)/2)f(s) = Λ_f(1−s) holds to 1e-60 at two new
  points, s = 0.37+11.2i and 0.9+60i.
- ρ₁ = 0.808517182456637385553351960606844… + 85.699348485377592171929267708941…i. The residual is |f(ρ₁)| = 5e-66
  with `mp.dirichlet`, and 2e-60 with an independent Hurwitz-zeta evaluation. β₁ > 1/2 is genuine. The zero agrees
  with the classical list (Spira: 0.808517 + 85.699348i, 0.650830 + 114.163343i).
- |f′(ρ₁)| = 1.25575371757, A = 1.64351537225e-60 and α* = 0.904258591228318692776675980303, all matching the json.
- **The pole-window integration is valid.** I integrated the window |y + g/2| ≤ 1e-3 at δ = 1e-6 with the plain
  integrand |Γ(s)(1/f(1−2s) − 1/f(1))|², with no Taylor model, under the same tan substitution. The result
  8.21224739906e-55 agrees with the script's Taylor-model W = 8.212247399e-55 to 12 digits. At δ = −1e-4 the ratio to
  the Lorentzian is 1 + 1.5e-3, which is the expected O(δ) correction.
- Q(a) and Q(b) for the wide nodes, recomputed with mpmath quadrature over |y| ≤ 20, are 0.0288890596489779 and
  0.0273555869066995, matching the json to 1e-14. The wide violation C(m)² − C(a)C(b) = +2.37e-3 then follows from
  C(m) ≈ Q + A/ε = 2Q(α*).
- The argument-principle count is 1 in [80, 90] (test recomputation). The "lowest zero" claim is checked only for
  Re s > 0.501, as the note already says. The barrier does not need it.

Corrections made in the md (marked "Review correction:"):
1. **Finiteness.** The set of α with C_f(α) = ∞ is Lebesgue-null, but it is not necessarily countable: high zeros
   can approach a line fast enough. I added a Borel–Cantelli argument showing that almost every pair (a, b) in the
   open violating set is a rigorous finite violating triple. The printed nodes are finite only almost surely.
2. **Barrier scope.** f has conductor 5, not 4. At conductor 4 the data (i)–(iv) determine L(s,χ₋₄): an odd
   4-periodic a with a(1) = 1 is χ₋₄, and in general this follows from the Kaczorowski–Perelli degree-1
   classification. No DH analogue exists mod 4. The barrier therefore blocks only arguments that are uniform in the
   conductor over 𝒜. A proof must use something that separates L from f: the Euler product, or the exact conductor-4
   data, which implicitly encode it. The "finite violation suffices" logic is correct, since one finite violating
   triple falsifies PickHypF for f.

## E2: Euler-product approximants (`e2_euler_product.md`)

**Verdict: correct. Type: GRH-equivalent reformulation; not circular, not a proof.**

- (A) is correct. The Mellin kernel f_P, the Plancherel weight x^{1−2α} and the closed form all check out. Log-convexity
  follows from Hölder.
- (B) I checked the proof line by line and it is correct and unconditional. It uses:
  - the uniform bound on Re w = 3/2;
  - 1/L_P(1) → 1/L(1), the unconditional Mertens/PNT-in-AP limit;
  - (A), which gives C_P ≤ max(C_P(a), C_P(5/4));
  - the sub-mean-value property, |H_P(z)|² ≤ (πr²)⁻¹·4πr·M, which gives local uniform bounds;
  - Montel and Vitali, with pointwise convergence on the nonempty sub-strip 1 < α < 5/4;
  - the identity theorem for the meromorphic H, together with the fact that Γ never vanishes;
  - Fatou.
  The corollary's direction is right: a zero at β₀ forces sup_P C_P(a) = ∞ for every a < α*.
- (C) is a sketch. The uniform-in-P polynomial bound under GRH follows from the truncated explicit formula, which
  gives an O(x^{1/2−σ}log²(x|t|)) error uniformly in x ≥ 2, together with log L ≪ log|t| under GRH. That is adequate
  for a sketch.
- Reproduced:
  - C(0.9) = 0.0890464 and C(0.8) = 0.1104606.
  - sharp P = 1e3 at α = 0.9: −0.0189 (table −0.019).
  - sharp P = 1e4 at α = 0.8: +0.160 (table +0.16).
  - ppow X = 1e4 at α = 0.8: −0.0027 (table −0.003).
- Corrections made in the md:
  - a review note defining the hypotheses (i) and (ii), which the note used without defining;
  - the exceptional set is null rather than countable (same point as E1).

## E3: split/inert factorisation (`e3_split_inert.md`)

**Verdict: correct. Type: obstruction (negative).** E_A-Pick ⇔ RH ∧ GRH(χ₋₄), which is stronger than C-Pick. E_B-Pick
is implied by RH ∧ GRH and implies only "off-line zeros of L, with multiplicity, are zeros of ζ". Neither is
unconditional.

- I rederived by hand: μχ = μ(n_s)|μ(n_i)|; the formulas for B, B², A² and E3(u)² = R(u)E3(2u); the Minkowski bound
  (‖g(·/t)‖ = t^{1−α}‖g‖, with the sum giving B(2α−1) for α > 1); and 1/L(1) = 4/π.
- I checked independently with mpmath:
  - E3(2w)² / (R(2w)E3(4w)) − 1 = 3.5e-5 at w = 0.7+3i. The size is limited by the prime cutoff 2e6 at Re 2w = 1.4.
  - (σ−1)B(σ)² / ((2/π)E3(2)) = 1 + 1.48e-4 at σ − 1 = 1e-4, and 1 + 1.48e-6 at 1e-6. This confirms the square-root
    branch at w = 1.
- The blow-up rates as α → 1 are explained by the Γ pole at s = 0: E_A ~ log and E_B ~ (1−α)⁻² are consistent.
- Correction made in the md: a minor one, the same null-set point. It does not affect any equivalence.

## Files changed by this review

- `docs/plans/step5-counterterm/e1_davenport_heilbronn.md`: two review corrections (finiteness; barrier scope and
  conductor).
- `docs/plans/step5-counterterm/e2_euler_product.md`: a review note defining (i)/(ii) and recording the proof check,
  plus a null-set correction.
- `docs/plans/step5-counterterm/e3_split_inert.md`: a null-set correction.
- `docs/plans/step5-counterterm/review-E1-E3.md`: this file.
- `logs/ct-pytest-review-E.log`: the test log.
