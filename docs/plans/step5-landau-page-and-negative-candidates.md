# Step 5, 31 Dec 2026 evening: Landau–Page at low height (CLASSICAL) and two negative searches

This note extends `step5-arith-input-candidates.md` (§§1–15, the last two on PR #127). It is kept as a
separate file to avoid conflicts with PR #127.

## 1. Landau–Page-type region below height 1/2, uniform in N (CLASSICAL, Lean)

File `lean/RiemannLab/LandauPageExplicit.lean`, branch `box/step5-landau-page`. 0 sorry/admit/new
axiom/native_decide; the axioms are propext, Classical.choice and Quot.sound. Notation: `D = dvpD N = 400(log(11N+1)+10)`.

* `LFunction_zeroFree_low_of_sq_ne_one`: if χ² ≠ 1, every zero with |Im ρ| < 1/2 has
  Re ρ ≤ 1 − 13/(87 D).
* `LFunction_zeroFree_explicit_of_sq_ne_one`: if χ² ≠ 1, at every height,
  Re ρ ≤ 1 − 13/(87 D)/log(|Im ρ| + 3). This combines the previous theorem with `LFunction_zeroFree_explicit` from main.
* `LFunction_real_lowBox_card_le_one`, `LFunction_real_lowBox_zero_real`,
  `LFunction_real_lowBox_deriv_ne_zero`: for χ ≠ 1 with χ² = 1, the box |s − 1| ≲ 1/(4D) contains at
  most one zero, and that zero is real and simple.
* `LFunction_real_midHeight_zeroFree`: for χ ≠ 1 with χ² = 1, zeros with 1/(4D) ≤ |Im ρ| < 1/2 have
  Re ρ ≤ 1 − 3/(68 D). The proof uses 3-4-1 with χ² principal and Landau's lemma on (s−1)L(s, 1_N).
* `LFunction_real_lowHeight_zeroFree`: for χ ≠ 1 with χ² = 1, the region |Im| < 1/2, Re ≥ 1 − 1/(25 D)
  contains at most one zero. If that zero exists, it is real and simple.

**Honesty.** This is classical (Landau 1918, Page 1935), newly formalised and unconditional. It says
nothing about the size of an exceptional zero (no Siegel bound) and gives no zero-free half-plane.
It is not ZeroFreeRe, not PickHypF, and not RH or GRH.

Tests: `tests/test_step5_landau_page.py` (34 tests) checks the constants and the mpmath L-values on the
regions for characters mod 4, 5 and 7.

## 2. Negative: the published one-sided input, for fixed (d, M)

* The published `primeError` is R_{d,M}(x) = Σ_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − κ_{d,M}, where
  λ(ν) = 1_{ν≡1 (M)} Λ(ν)(1 − χ_d(ν)).
* Their bound (⋆′) is equivalent, up to ε, to R ≤ x^{β−1}. That is in turn equivalent to equal zero
  orders of the relevant L-functions on Re > β.
* For χ₋₄ the analogue is (B₄): Σ Λ(n)(1−χ₋₄(n))(1/n − 1/x) − log x − κ₄ ≤ x^{β−1}, with
  κ₄ = L′/L(1, χ₋₄) − γ − 1 = −1.3316060801. This is equivalent to ψ(x;4,3) = x/2 + O(x^{β+ε}), a
  power-saving prime number theorem in one progression, which is open for every β < 1.
* Elementary routes fail:
  * sieves hit the parity barrier, and their upper bounds lose a constant factor;
  * Chebyshev/Nair-type height methods never reach the main term (Pritsker 2005);
  * quadratic-form positivity is RH-equivalent.
* Numerics up to x = 10⁷ for (d, M) = (7,1), (23,1), (7,8), (23,8) and B₄ show that √x·R stays
  bounded, which is the GRH shape. A planted zero 0.8 + 3i breaks the bound near x ≈ 3.6·10³. Zeros
  above height about 5 are not detectable below 10⁷.
* **Verdict:** no candidate weaker than RH.

## 3. Negative: six new positivity candidates

| Candidate | Verdict |
|---|---|
| Degree-K nonnegative cosine polynomials (LP over K ≤ 40) | regions only. The constant c_K levels off at ≈ 0.0290, against 0.01436 for 3-4-1 (a gain of about 2×). The log t loss cannot be removed: Beurling primes satisfy every such positivity and still have zeros at 1 − β ≍ 1/log t. |
| Bochner/Toeplitz positive-definiteness of −ζ_K′/ζ_K(α+iτ) − 1/(α−1+iτ) | false for every α (Bochner uniqueness). Numerically, λ_min = −5.95 to −17.8. |
| Weil positivity with proved restricted support | detects nothing at the proved support. The support needed grows with the height of the off-line zero. |
| Convexity or monotonicity of \|ξ\| in σ | equivalent to zero-freeness on Re > β |
| Beurling–Nyman in L^p | equivalent to zero-freeness (Beurling 1955) |
| Li coefficients λ_n ≥ 0 for n ≤ N | finite height only. The planted zero is detected only once n is about 40 γ₀²/(2β₀−1). |

* The only spin-off is an optional classical improvement: replace 3-4-1 by
  (1+cos θ)²(3/10+cos θ)², which roughly doubles the explicit de la Vallée Poussin constant.
* Scripts are on the box under `/workspace/claude-loop/lessons/` (`s5new-2026-12-31/`, `pe_study-2026-12-31/`).
