# Step 5, candidate S1: Maass–Selberg / spectral positivity for PSL2(Z[i]) (1 Jan 2027). NEGATIVE

**Verdict: BLIND inside the critical strip. Taken as a whole it is equivalent to the zero-free half-plane
Re s >= 1 (Re s > 1 from the Euler product, plus Sarnak's Re s = 1).** It gives no input for `PickHypF` or for a
one-sided Landau bound. Numerical evidence and classification only; nothing is certified.

Code: `riemann_lab/step5_spectral_maass_selberg.py`. Tests: `tests/test_step5_spectral_maass_selberg.py`
(16 passed in 11.4 s, log `/workspace/claude-loop/logs/spectral-s1-pytest.log`).

## Setting and normalisation

Work on H^3 with Laplace eigenvalue s(2 − s). The unitary axis is Re s = 1. The Eisenstein series of
PSL2(Z[i]) has constant term y^s + φ(s) y^{2−s}, where

- φ(s) = ξ_K(s − 1)/ξ_K(s) = (π/(s − 1)) ζ_K(s − 1)/ζ_K(s),
- ξ_K(s) = 4^{s/2} Γ_C(s) ζ_K(s) = 2 Λ_ζ(s) Λ_χ(s),
- ζ_K = ζ · L(·, χ₋₄).

This is the Elstrodt–Grunewald–Mennicke form. The code checks it against mpmath to 1e-10. Because
φ(s)φ(2 − s) = 1 and |φ(1 + it)| = 1, the factor χ₋₄ enters through Λ_χ(s − 1)/Λ_χ(s). For Γ_0(4) with
nebentypus χ₋₄ the scattering entries are of the same shape, L(2s − 1, χ)/L(2s, χ) times Gamma factors, in the H^2
variable. The mechanism below carries over unchanged under s ↦ 2s − 1/2; it was not computed separately.

**Where the zeros go.** A zero ρ = β + iγ of ζ_K (or of L(χ₋₄)) does two things:

- It gives a **pole** of φ at s = ρ and at s = 1 − ρ̄, both with **Re s < 1**. This is the non-spectral (resonance)
  side.
- It gives a **zero** of φ at s = 1 + ρ and at s = 2 − ρ̄, with 1 < Re s < 2.

GRH is the statement that all poles sit on Re s = 1/2, or equivalently that all zeros of φ sit on Re s = 3/2.

**Maass–Selberg** (the cusp-area factor A > 0 is dropped). For s = σ + it, σ ≠ 1, T ≥ 1:

MS_T(s) = (T^{2σ−2} − |φ|² T^{2−2σ})/(2σ − 2) − Im(φ(s) T^{−2it})/t = ‖Λ^T E(s)‖²/A ≥ 0.

On the unitary axis this becomes MS_T(1 + it) = 2 log T + w(t) − Im(φ T^{−2it})/t, where
w(t) = −Re φ'/φ(1 + it) = 2 Re ξ'/ξ(1 + it).

## Which half-plane the positivity controls

1. **Re s < 1.** The |φ|² term enters with the sign +|φ|² T^{2−2σ}/(2 − 2σ). MS_T is therefore large and positive
   near every pole of φ, i.e. near every zero ρ, wherever ρ lies in the strip. No constraint.
2. **Re s > 1.** The inequality is an *upper* bound on |φ|. Zeros of ζ_K are zeros of φ here, and they only make
   |φ| smaller. No constraint. The inequality fails only at a pole of φ with Re s > 1, which means a zero of ζ_K
   with β > 1.
3. **Re s = 1.** By Hadamard, w(t) = Σ_ρ 2(1 − β)/((1 − β)² + (t − γ)²), minus the contributions of the poles of
   ξ at 0 and 1. Every zero with β < 1 contributes **positively**. This is Sarnak's mechanism: MS bounds E on the
   axis, and the nonconstant Fourier coefficients of E carry 1/ξ_K(s), so ξ_K(1 + it) ≠ 0.
4. **Variants.**
   - ⟨Λ^T E(s), Λ^T E(s̄)⟩ is holomorphic and not a norm, so it has no sign.
   - The residual spectrum is only the constants (the pole of φ at s = 2). Self-adjointness forces poles of E in
     Re s > 1 to be real, which is weaker than the Euler product.
   - The scattering term of the Selberg trace formula carries the positive spectral density w(t) from item 3, and
     it is blind for the same reason.

   Zeros inside the strip are **resonances**, not spectrum, so no self-adjoint positivity reaches them. The
   Pavlov–Faddeev and Lax–Phillips reformulations restate RH in this language but do not prove it.

## Numbers (double precision, Euler–Maclaurin Hurwitz)

- **Grid minima of MS_T.** The grid is σ ∈ [0.05, 0.95] ∪ [1.05, 1.95], t ∈ [0.5, 40] (t ∈ [0.5, 120] for DH),
  T ∈ {1, 1.25, 2, 4}. The minimum is positive for every model and is reached at T = 1, t = 0.5:

  | Model | Grid min | Unitary-axis min |
  |---|---|---|
  | ζ_K (genuine) | 0.066 | 0.074 |
  | χ₋₄ alone | 0.265 | 0.313 |
  | Planted ρ0 = 0.8 + 8i quartet, ξ_K·N | 0.084 | 0.094 |
  | Davenport–Heilbronn (mod 5) | 0.318 | 0.394 |

  At T = 10 the minima are 1.09 (ζ_K) and 1.15 (planted).
- **Planted quartet.** Near the poles ρ0 ± 0.01, MS = 1.3e4 and 1.5e4. At the zero 1 + ρ0 of φ, MS = 0.62. The
  planted zeros *raise* the axis density: w(8) goes from 0.611 to 13.119. The change is +12.51, against the
  Hadamard value of exactly 12.5 = 2(0.2)/0.04 + 2(0.8)/0.64.
- **DH.** The off-line zero 0.8085171825 + 85.6993484854i was refined with mpmath (|f| = 2e-31). Near it, MS is
  1.29e4 and 1.48e4, and at 1 + ρ it is 0.62. DH is positive everywhere tested. A separate exploratory scan found
  min |f| ≥ 0.18 on σ ∈ {1, 1.02, 1.05, 1.1} for t ≤ 3000, so no zero of DH with σ ≥ 1 is in range. Such zeros
  exist, as Davenport and Heilbronn proved, but higher up. DH fails MS only through them, that is, only through
  the Re s > 1 half-plane. This scan is not in the test file.
- **Control: a quartet at β = 1.1, γ = 8 (outside the strip).** The axis minimum of MS_1 is −17.45. At ρ + 0.01,
  MS_1 = −1169 and MS_4 = −855. So the positivity is FALSE exactly when there is a zero with β > 1.
- **χ₋₄ sanity check.** The first zeros are 6.020948905 and 10.243770304. The axis density there is about 4.2,
  which is positive.

## Classification

- **MS positivity in the strip: BLIND.** It holds under a planted off-line zero and under DH.
- **The full family of MS / spectral positivity statements: equivalent to the zero-free half-plane Re s ≥ 1.** It
  gives Re s > 1 (Euler product) and Re s = 1 (Sarnak), and nothing further.
- **The GRH-equivalent version** would be "all resonances lie on Re s = 1/2". That is a restatement with no
  positivity behind it.

This is the same as obstruction O6: no zero-free half-plane can be used as input beyond Re s ≥ 1. The analogues of
de la Vallée-Poussin-type regions, obtained by quantifying Sarnak's argument, give only the classical 1 − c/log t
region. That is the same kind of explicit zero-free region Step 5 already uses, not new input.
