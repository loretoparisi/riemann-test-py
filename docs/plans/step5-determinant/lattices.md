# Step 5, mechanism class "nonzero determinant + product formula" with SIMPLE lattices (2027-01-01)

Read-only study. Sources: `grh-compact/src/New/Main.lean` (spine docstring), `New/Heights/Heights.lean`,
`New/Heights/OneDeterminant.lean`, `New/Endgame/ShortAndEnough.lean`, and our notes
`step5-lessons-from-published-proof.md` and `step5-arith-input-candidates-2026-12-31.md`. No code was copied.
Scripts: `scripts/cm_taylor.py`, `scripts/cm_vals.py`, `scripts/gelfond_schnirelman.py` (venv python, single job).

**Verdict: NEGATIVE.** No single lattice, auxiliary polynomial or interpolation determinant over Q or Q(i)
gives a power saving. Each one fails at least one of the four requirements in section 1.

## 0. The target, restated in "height" language

Their criterion consumes `R(x) = Σ_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − κ ≤ x^{β−1}`.
- This is an **upper** bound on a Riesz-smoothed **Mertens-type** sum of non-split primes, with weights `1/ν`.
- In the product-formula picture, the divisibility that is guaranteed at the non-split primes is subtracted from
  the height: `heightPerRow ≤ h_main − m·rem + budget`, and the lower bound is `HeightLe.nonneg`.
- So the primes must appear as **places**, that is as guaranteed divisibility of a nonzero algebraic number.
  They must not appear as nodes or values.
- The valuation must be proportional to `a·(1/p − 1/x)` for `p ≤ x`, where `a` is a large order.

## 1. Four requirements that any determinant mechanism must meet

- **(R1) Primes as places.** If primes enter only as evaluation points (Vandermonde `Π(p_i − p_j)`, interpolation
  determinants at `p` or `log p`, Baker-type linear forms in `log p`), integrality only gives `|nonzero integer| ≥ 1`.
  That is gap information, not distribution information.
- **(R2) Weight `1/p` with a cutoff `x`.** The guaranteed `v_p` must be about `a/p` for `p ≤ x`. A weight like
  `1/p²` gives an absolutely convergent sum, which only carries information at `s = 2`.
- **(R3) Tightness.** Guaranteed divisibility plus the archimedean bound must agree to main order. The
  archimedean main term must be known **exactly**, with relative error `≪ x^{β−1}`. Any slack of the same size
  as the main term makes the inequality empty.
- **(R4) No floor noise.** Integrality always gives floors `⌊a/p⌋`. Their total error `Σ_{p≤x}{a/p} log p ~ x`
  must be `o(a·x^{β−1})`. This forces `a ≫ x^{2−β}`. Theirs is `a ≈ x·b` with `log b = x^ε`.

## 2. Candidates, ranked by plausibility

### C1 (closest to the published architecture). Taylor coefficients / jets of a CM form at τ = i

**(a) Construction.**
- Take `f = E_4`, level 1, and the CM point `i` of `Q(i)`.
- Define `f_[0] = f` and `f_[r+1] = ϑ f_[r] − r(k+r−1)/144 · E_4 f_[r−1]`, where `ϑ` is the Serre derivative.
  Since `E_2*(i) = 0`, `f_[r](i) = ∂^r f(i)`.
- Since `E_6(i) = 0`, `f_[2m](i) = a_m · E_4(i)^{1+m}` with `a_m ∈ Q`. This is the Villegas–Zagier normalisation.
- The determinant version is the Gram or Wronskian determinant of the jets `(∂^j f_ℓ(i))` over a basis `f_ℓ`.

**(b) Numerics** (exact rationals up to `n = 2m = 300`, `scripts/cm_vals.py`).
- Denominators involve only the primes 2 and 3.
- Archimedean size: `log|a_m| = log n! − 2.67 n + o(n)`. The Cauchy estimate on `|w| = 1 − δ` gives this with
  an `O(√n)` error, because `E_4` grows like `e^{c/δ}` at the boundary.
- Split primes (5, 13, 17, 29) show no extra divisibility.
- Inert primes show `v_7 = 12` and `v_11 = 4` at `n = 300`. This is consistent with `v_p ≈ 2n/(p²−1)`: the
  supersingular, height-2 formal group is seen at order `p²`.

**(c) Fatal obstructions.**
- It violates (R2): the inert weight is `log p/p²`, a convergent sum.
- It violates (R3): the guaranteed divisibility is about `0.2·n`, against a numerator of size about `n log n`.
  The slack is `Θ(n log n)`.
- It violates (R4): floor noise `Σ_{p≤√n} log p ~ √n` exceeds the prime-error contribution, which is
  `≈ n^{1/4}` even under GRH.
- Replacing the single coefficient by a Wronskian determinant does not help. The Wronskian of a basis of `M_k` is
  `c·Δ^e`, a closed form. The product formula then becomes an **identity** (explicit formula in disguise), not an
  inequality.

**What would repair it.** Exactly their Theorems A–C:
- jets of order `a ≈ xb` at "nominal weight" `a/x`, which is what produces the cutoff at `x`;
- Katz "acute" divisibility at inert primes, giving weight `1/p` rather than `1/p²`;
- an exact archimedean covolume, from seesaw and Siegel–Weil / Chowla–Selberg periods, which gives (R3).

### C2. Gelfond–Schnirelman / Chebyshev–Nair over Q, and the variant over Q(i)

**(a) Construction.**
- Take `P ∈ Z[x]` of degree `n`. Then `I_k = ∫_0^1 P^{2k}` is a nonzero rational with denominator dividing
  `lcm(1..N)`, where `N = 2kn+1`.
- Hence `ψ(N) ≥ −log I_k ≥ N·log(1/t)`, with `t = ‖P‖^{1/n}`.
- Over `Q(i)`, use the formal logarithm of `y² = x³ − x`. Its denominators are split `p` at order `p` and inert
  `p` at order `p²`, so the bound sees `ψ_split(N) + 2ψ_inert(√N)`.

**(b) Numerics.** `scripts/gelfond_schnirelman.py` checks the inequality exactly for 10 cases.
- The constant `−log I/N` is 0.696 for `x(1−x)`, 0.784 for degree 3, and 0.843 for degree 14.

**(c) Fatal obstruction: a proven ceiling.**
- The integer Chebyshev constant satisfies `t_Z[0,1] ≥ 0.4213 > 1/e` (Borwein–Erdélyi; Pritsker, who is cited in
  their `Main.lean`).
- So `ψ(N) ≥ 0.864 N` is the limit: a constant-factor loss, not a saving.
- The bound has the right sign (a lower bound on primes) but fails (R3), and the failure is structural.

### C3. Heights of CM points: Chowla–Selberg / Colmez with Bost's lower bound

**(a) Construction.**
- `h_Fal(E_CM) = −½ L'/L(0,χ_{−d}) + const`, and `h_Fal ≥ −c` (Bost). Averaged Colmez extends this to CM
  abelian varieties.

**(b) Balance.**
- The result is a one-sided bound on a **single number**, `L'/L(1,χ)`: a fully smoothed prime sum with no cutoff `x`.

**(c) Fatal obstructions.**
- It fails (R2): there is no `x`.
- At best it reaches Siegel-zero strength, and even that needs an abc-type **upper** height bound
  (Granville–Stark).
- Their `chowlaSelbergConst` is exactly this constant. It appears only as a main term that cancels, not as the
  source of the saving.

### C4. Siegel-lemma / Bombieri–Vaaler / Stepanov auxiliary polynomials with vanishing mod p

- For each prime `p` this gives Hasse–Weil type bounds: `|a_p| ≤ 2√p`, which is trivial for `Q(i)`.
- These are **local** statements. Summing local bounds gives only trivial global bounds.
- This is the function-field class, already marked NEGATIVE.

### C5. Interpolation determinants à la Laurent, or Vandermonde matrices, with primes (or `log p`) as nodes

- This fails (R1). The nonvanishing plus Liouville gives `|Δ| ≥ 1` or a Baker lower bound. Both encode
  separation of the nodes, not their density.

### C6. Hankel determinants of `Λ(n)χ(n)` or of `r_2(n)`

- The Hankel determinants of `Λ(n)χ(n)` are not integral after normalisation.
- Those of `r_2(n) = 4·(1*χ₋₄)` are integral, but they carry only product-of-L-function information. That is
  class D of the candidates file: no division by `L`.

## 3. Why the published proof needs √x theta lifts

From `star_inequality`: `m·rem ≤ log²b · budget`.
- With `budget = f·a·log³b` and `rem ≈ a·#thick·R(x)`, this gives `R(x) ≲ φ(N₀)·log⁶b / m`.
- With a single lattice (`m = 1`) it gives `R ≤ x^{O(ε)}`, which is trivial: Mertens already gives `R = O(1)`.

The lifts supply three things a single lattice over Q cannot:
1. **Amplification.** Each of the `m` lifts subtracts the same `rem`, with the same sign, while the error budget per
   row is fixed. The saving is exactly `1/m`, and `m ≤ 2√x` is limited by the real-place band limits.
2. **Tightness.** The rank is `x⁵` and the covolume is known exactly: `h_main = m·k·dirCost` appears on both sides
   and cancels. A single object has no computable main term at relative precision `1/m`.
3. **Weight `1/p` with cutoff `x`, without floor noise.** This comes from nominal weight `a/x` with `a ≈ xb`,
   together with inert divisibility through Hecke operators on the definite unitary group and Katz acuteness.
   Our test in C1 shows that the naive CM jet divisibility is only `≈ 2n/p²`.

Selmer control (the index `δ`) keeps the guaranteed divisibility from being swamped by unknown torsion.

## 4. Best candidate and its remaining assumption

The best candidate is C1 upgraded: a family of `Z[i]`-lattices `Λ_x` of rank `r`, spanned by CM jets of order `a`
at nominal weight `a/x`. It needs three things:
- guaranteed inert-prime divisibility `a·Σ_{p≤x, non-split, ≡1 (M)} log p·(1/p − 1/x)`;
- a covolume computable as `exp(r·h(x))`, with error per row at most `E`;
- the inequality `E ≤ a·x^{β−1}`.

**Remaining assumption:** an archimedean covolume formula with relative precision `x^{β−1}` for a single lattice.
- For any single lattice we know, this precision is at best `1/log` (C1, C2).
- Obtaining it is equivalent to (⋆) with `m = 1` plus an external exact main term. That is **circular / GRH-strength**.
- The only known route is amplification by `m ≈ √x` lifts.
