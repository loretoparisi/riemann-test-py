# Step 5 scout: the Granville–Soundararajan pretentious distance (NEGATIVE)

Bounded scout assigned by Hexley on 2027-01-01 at 20:25 Rome. This is research evidence only. It is not progress on
`PickHypF`, on `ZeroFreeRe` for any `β < 1`, or on GRH. There is no Lean change and no PR.

**Question.** Does an unconditional inequality for the pretentious distance
`D(f, g; x)² = Σ_{p≤x} (1 − Re f(p) ḡ(p))/p`, with `f = χ(n) n^{-it}` against `1`, or `χ` against a character of smaller
conductor, constrain zeros of `L(s, χ)` with `Re s` bounded away from 1? To count, the constraint must not be a closed type A/B/E
one-sided prime-sum bound, and it must fail for Davenport–Heilbronn.

**Answer: no.** Every consequence reduces to one of the outcomes that Hexley listed as stopping the scout:
(a) the classical zero-free region, Landau–Page or Siegel; (b) Deuring–Heilbronn or Vinogradov–Korobov-type regions near `Re s = 1`;
(c) zero density; (d) finite certified windows; (e) a statement equivalent to GRH up to ε, which is type A.

## Notes
| File | Strand | Verdict |
| --- | --- | --- |
| [p1-twist-nit.md](p1-twist-nit.md) | `χ n^{-it}` against 1; the Halász link | NEGATIVE; new obstruction O7 ("fake χ") |
| [p2-smaller-conductor.md](p2-smaller-conductor.md) | `χ` against `ψ n^{it}`, `cond ψ < cond χ`; pairing positivity | NEGATIVE; at best a finite window (d) |
| [p3-beurling-control.md](p3-beurling-control.md) | Beurling generalised primes (DMV 2006, BDV 2020) as a control | NEGATIVE; obstruction O-Beurling |
| [p4-numerics.md](p4-numerics.md) | `χ₋₄`, `x` up to `10⁷`, 15 zero ordinates, planted model term | blind for every fixed `β < 1` (uncertified floats) |

## Mechanism
- **Classical identity.** `D_t(x)² = log log x − log|L(1 + 1/log x + it, χ)| + O(1)`, uniformly in `t`.
- **What a zero contributes.** A zero `β + iγ` moves `D_t(x)²` only by `≍ x^{β−1}/(|1 + it − ρ| log x)`, which tends to 0 for every `β < 1`.
- **What the tools can see.** Every known pretentious inequality has error at least `(log x)^{-A}`: the triangle inequality, repulsion, Halász, the Granville–Soundararajan (2003) Lipschitz estimates, and Koukoulopoulos's PNT. At that accuracy the distance sees only zeros within about `1/log(q(|t|+2))` of `Re s = 1`, which is (a) or (b).
- **Strengthening D.** Pushing `D` to accuracy `x^{β−1}` is a power-saving prime-sum bound. One-sided, it is type A in the sense of `step5-arith-input-candidates.md` §1 and §8.1 (Landau's lemma on the raw series alone says nothing below `Re s = 1`), since the weights `1 − Re χ(p)p^{−it}` are nonnegative. At `t = 0` for `χ₋₄` it is literally type B: `D(χ₋₄, 1; x)² = 1/2 + 2 Σ_{p≡3 (4), p≤x} 1/p` exactly, the inert-prime weight. Two-sided, it is (e).
- **Smaller conductor.** For `ψ ≠ 1`, `D(χ, ψ n^{it})` is governed by `L(s, (χψ̄)*)`, a different L-function, so it does not see `L(s, χ)` at all. The pairing-positivity contradiction needs `1 − β < a₀(√r − 1)²/(C log(q(|γ|+2)))`.
  - The numerator is at most `(√2 − 1)² a₀ ≈ 0.1716 a₀`. For one-variable cosine polynomials with `a₀ ≤ a₁` this is `cosPoly_width_num_le` in `CosPolyCoeff.lean` (from `|a_j| ≤ 2a₀`). The multi-character polynomial of p2 §4 uses the same classical Fourier bound, but that case is not formalised.
  - So at fixed `β` this is only a finite height window (d), and at fixed height it is (a).
- **Controls.** The numerator bound and the controls below are the strongest reason for the verdict:
  - **O6 (Davenport–Heilbronn).** DH has a functional equation but no Euler product. D is undefined for DH. Its honest analogue fails for DH only at `σ ≥ 1`, so this says nothing about `1/2 < β < 1`.
  - **O7 (fake χ, new, in p1).** Take the real completely multiplicative `f`:
    - `f(p) = χ₋₄(p)` for `p ≢ 1 (mod 4)`;
    - `f(p) = 1 − c p^{β−1}(1 + cos(γ log p))` for `p ≡ 1 (mod 4)`.
    
    Then `|f| ≤ 1` and `D(f, χ₋₄; ∞) < ∞`, so `f` satisfies every pretentious statement `χ₋₄` does, up to O(1). Yet, for `c ∈ (0, 1]` and `β < 1`, its Dirichlet series has branch-type zeros at `β` and `β ± iγ`, on slit neighbourhoods (a local continuation only; see p1 §5). It has an Euler product but no functional equation. Any valid input must therefore use **both** the Euler product and the functional equation, or the additive structure of ℤ.
  - **O-Beurling (p3).** The DMV/BDV systems have an Euler product and `N(x) = cx + O(x^θ)`, with `θ < 1` (in BDV `θ = 1/2 + ε`), but zeros with `β_k → 1`. Pretentious inequalities that use only multiplicativity and the regularity of `N(x)` hold for them, so they cannot imply a strip.
    - Halász's theorem for Beurling integers is attributed to Zhang (1987). The citation is from memory and the hypotheses are unchecked.
    - The Granville–Soundararajan Lipschitz estimates for Beurling integers are [COND].

## Numbers (p4, uncertified floats)
- **Halász relation.** `D² − (log log x − log|L(1 + 1/log x + it)|)` has mean 0.291 → 0.277 and max deviation from the mean 0.165 → 0.123, for `x = 10⁴ → 10⁷`.
- **At the zero ordinates.** `D²(x, γ) − log log x` is stable in `x` to about `10⁻³`. It ranges from 0.356 to 1.050 across the 15 ordinates.
- **Planted model term.** The term is `x^{β−1}/((1−β) log x)`, compared with the spread of `D²` over `t` (standard deviation 0.231, independent of `x`). At `x = 10⁷` the ratio is:
  - 0.001 at `β = 0.6`;
  - 0.019 at `β = 0.75`;
  - 0.54 at `β = 0.9`;
  - 23 at `β = 0.99`, which is a small-`x` effect: at `β = 0.99` the shift is 0.043 at `x = 10¹⁰⁰`.
- **Growth.** `min_{t∈[1,60]} D² = log log x − 0.338` at `t = 43.35`, for every `x`.

## What escapes
Only inputs that combine the Euler product with either the functional equation or the additive structure of ℤ get past O6, O7 and
O-Beurling together. Examples of the additive side are exponential sums and shifted correlations. No known input of that kind gives
zero-freeness on a fixed strip `Re s > β`, `β < 1`. The scout stops here, as instructed. It is not a hold.
