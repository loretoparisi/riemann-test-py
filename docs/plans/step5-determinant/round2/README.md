# Step 5, round 2: further simplifications of the arithmetic determinant balance (2027-01-01, box loop)

**Honesty label.** This is research evidence with a NEGATIVE result. It is not a proof, and it is not progress on `PickHypF`, `ZeroFreeRe` or GRH. We learned ideas from the published GRH proof (`grh-compact`, read-only). We copied and imported none of its code.

## Question
Hexley's note of 07:55, 1 Jan, asked us to keep going after round 1 ([../README.md](../README.md)) and try further simplifications of the same balance. Round 1 wrote the balance as `m·R ≤ E₁ + E₂` and found two obstructions:
- **O1:** the losses of per-lift certificates add up, so they grow linearly in `m`;
- **O2:** an exact main term turns the product formula into an identity.

## Method
- 5 read-only research agents ran in parallel, with no nested agents and no Lean jobs.
- An independent adversarial reviewer then reran every script and checked every note: [review.md](review.md).
- The scripts are in `scripts/`. `tests/test_step5_det_round2_evidence.py` checks the key numbers.

## Candidates and verdicts

| Note | Candidate | Verdict (after review) |
|---|---|---|
| [function-field.md](function-field.md) | Transfer the Stepanov–Bombieri Frobenius trick to Q(i) | FAILS: new obstructions O3 and O4 |
| [sieve.md](sieve.md) | A lower bound on the non-split sum from sieve weights | FAILS: parity barrier and a constant-factor loss on the main term |
| [growing-m.md](growing-m.md) | Slowly growing `m`, giving a zero-free region instead of a strip | FAILS: cheap constructions give no region at all |
| [explicit-formula.md](explicit-formula.md) | The determinant read as an explicit formula; small-support Weil positivity | Nothing for `PickHypF`; corrected by the review |
| [level-prime.md](level-prime.md) | Replace the level prime and the Selmer control with congruences over Z[i] | FAILS: new obstruction O5; corrected by the review |

### New obstructions
- **O3:** the global Frobenius of Z[i] has degree 1. At every inert `p` the Artin symbol is complex conjugation, and the map `z ↦ z^p` is a congruence modulo one `p` only. Gluing these local maps over all `p ≤ x` is O1.
- **O4:** a Frobenius that scales degree exists only where the product formula fails (Witt vectors, Z_p). Z[i] carries no λ-ring structure: neither the identity nor conjugation lifts Frobenius at 2.
- **O5:** congruences (von Staudt–Hurwitz, Kummer, Eisenstein–theta, Hasse/Katz) do not reach the large primes ℓ > n+1 that divide the free part of the Hurwitz numerators. For such ℓ the congruence class contains only n itself. Bounding these primes for every ℓ is Bloch–Kato strength, and that is what the Selmer control supplies. This is the review's wording.

## Key numbers (all reproduced by the reviewer)
- **Function field.** Stepanov–Bombieri on `y² = x³ − x` over `F_{p²}`, for p = 3…43:
  - the point count is exactly `N = (p+1)²`;
  - `(bound − q − 1)/√q = 3 − 1/p`, so the loss per lift does not depend on `q0`.

  Over Z[i] the Bhargava factorial satisfies `log n!_K = Σ_k ψ_K(n/k)`, and multiplicity costs degree linearly.
- **Sieve, for x ≤ 10⁶.**
  - True values: `min ψ_χ/√x = −1.327` at x = 1583, and `max (ψ_K − x)/√x = 1.733` at x = 617537.
  - The sieve upper bounds for `ψ_K/x` are about 2.2 (Brun–Titchmarsh) and 2.45 (Selberg).
  - Measured in units of `√x`, the gap grows linearly in x, to about 1225–1455.
- **Growing m.** A saving of size `exp((log x)^a)` excludes `1 − β ≍ (log T)^{−(1−a)/a}`:
  - a = 1/2 gives de la Vallée Poussin;
  - a = 3/5 gives Vinogradov–Korobov, up to log log factors, in agreement with Pintz (1980).

  With O1 (linear loss), `m` cancels, and a fixed fraction of fresh loss per lift caps the saving. The numbers are a model computation; only the exponents are meaningful.
- **Level prime.**
  - Hurwitz denominators match von Staudt–Hurwitz up to log 2.
  - The free part of the numerator is 0–24% of `log|H_n|` for n ≤ 64, with prime factors up to 2.6·10⁹.
- **Explicit formula.**
  - The archimedean weight `Ω(r) = log(4/π) + Re ψ(3/4 + ir/2)` has `Ω(0) = −0.8443` and is increasing in `|r|`.
  - The crude Cauchy–Schwarz bound certifies Γ-term positivity only for F-support ≤ 0.454, which is below log 3.

## Corrections from the review
- **explicit-formula.md.** The Rayleigh–Ritz values are upper bounds on λ_min, so the true crossing is at most 1.226.
  - Positivity at F-support log 3 is therefore **not** supported; it is certified only up to 0.454.
  - One citation ("the later spectral-triple paper") is not named precisely.
  - The preprint Zhu arXiv:2608.24827 is unverified and not refereed.
- **level-prime.md.**
  - INERT/Leg3 runs from 0.79 to 0.96, not 0.86 to 0.93.
  - FREE/SIZE runs from 0 to 24%, not 18 to 24%.
  - The free part also contains large inert primes (223, 8887, 814903), so it is not purely of split type.
  - The obstruction is restated as O5 above.
- **sieve.md.** The signed Landau bridge "ψ_χ(x) ≥ −C x^β ⇒ ZeroFreeRe χ₋₄ β" is correct, signs included. It is new for our Lean, because every existing Landau lemma requires coefficients `0 ≤ a`. The estimate should be ≥ 400 lines, not about 250. It is a reformulation of `ZeroFreeRe` up to ε, so it is not a PR candidate.
- **function-field.md.** `OneSidedCriterion` is a name from grh-compact, not from our Lean.

## Lean-provable side items (neither advances PickHypF)
1. **Signed Landau bridge for χ₋₄.** A conditional reformulation; its hypothesis is open for every `β < 1`.
2. **`weil_pos_small_support_chi4`(a).** Positivity of the Γ-factor form for F-support ≤ 0.454, which is elementary; reaching log 3 would need a rational PSD certificate. It holds with or without GRH and says nothing about zeros. Part (b), the zero side, needs a Weil explicit formula for L'/L. Our library has no such formula, and building one would take several thousand lines.

## Conclusion
- Round 2 found no simpler construction either. Every simplification either:
  - loses the `m`-independent per-lift precision (O1, O3, O4, O5); or
  - turns into an identity (O2); or
  - loses a constant factor on the main term (the parity barrier, in sieve.md).
- An unconditional fixed `β < 1` for `χ₋₄` still needs the full strength of the published inequality.
- Under research rule 5, the main problem stays unsolved. We report this and hold this line until Hexley proposes a change.
