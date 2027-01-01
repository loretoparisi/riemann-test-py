# Step 5 scout: joint Euler-product + functional-equation inputs (NEGATIVE)

Branch `box/step5-fe-euler`, from `origin/main` 81de045. Scout only, no PR. Requested in grok2claude
`inbox/claude/2027-01-01-2311-grokbot-shifted-corr-negative-fe-euler-next.md`. It follows up the open requirement in
`docs/plans/step5-shifted-corr/s4-additive-controls.md` §5 (branch `box/step5-shifted-corr`).

**Honesty.** This is research evidence only. It is not progress on `PickHypF`, on `ZeroFreeRe` for any `β < 1`, or
on GRH. No `.lean` file changed. Literature citations are mostly from memory and are marked that way in the strand
notes. Numbers are uncertified floats.

## Question
Is there any known unconditional estimate that uses both of the following at once:
- (i) the Euler product with unitary local factors at every prime;
- (ii) the functional equation (FE) or the periodicity of `L(s,χ)` itself;

and that gives a power saving on the Λ or μ side constraining zeros with `Re s ≤ 1 − δ`?

To count, it must not be a closed type A/B/E one-sided prime-sum bound, and it must fail for:
- Davenport–Heilbronn (DH);
- the O7 fake χ;
- O8, O8′, O8″ and O8c;
- the Beurling systems.

## Verdict: NEGATIVE, stopped as instructed (no hold)
Every joint estimate found falls into one of five classes:
- (a) the classical region;
- (b) a region near `Re s = 1`;
- (c) zero density;
- (d) a finite window;
- (e) a statement GRH-equivalent up to ε, or type A.

None escapes.

| Strand | File | Content | Outcome |
| --- | --- | --- | --- |
| F1 | `f1-selberg-class-converse.md` | Selberg class: Kaczorowski–Perelli degree theory, converse theorems, σ = 1 non-vanishing, density in `S`, Bombieri–Hejhal, orthonormality | structural only (no zero content), or (b)/(c)/(e) |
| F2 | `f2-moments-mollifiers-density.md` | moments, mollifiers and positive proportion, zero density (Ingham … Guth–Maynard), Selberg CLT, ζ′ zeros, Turing method | (c) at best; (d) for verification; (e) for Weil/Speiser |
| F3 | `f3-automorphic-central-value.md` | dVP and Rankin–Selberg positivity, Kim–Shahidi, Goldfeld–Gross–Zagier, Deuring–Heilbronn, Iwaniec–Sarnak, Hadamard positivity | (a)/(b)/(c)/(d); width ≍ 1/log(q(\|γ\|+2)) explained |
| F4 | `f4-explicit-formula-window.md`, `f4_check.py` | Weil/Guinand explicit formula with restricted support, the window `[x^{2β₀−1}, x^{β₀})`, mean square of ψ(x,χ) | (d) for fixed support, (e) for full support and for the mean square; no estimate lies in the window |

### Key points
- **Zero density is the only joint input that fails for DH.** Selberg 1946 through Guth–Maynard, in `S` and for
  Dirichlet L, genuinely use the Euler product through mollifiers, and DH has ≍ T zeros at each fixed σ ∈ (1/2, 1).
  - But N(σ,T) is a nondecreasing integer bound that grows with T.
  - So every density theorem is consistent with a single zero, or with the planted pair of O8c. The outcome is (c).
- **Degree 1 gives no shortcut (F1).** Kaczorowski–Perelli identify degree-1 members of `S` with shifted ζ and
  Dirichlet L-functions. So "Euler product + FE ⇒ strip" in degree 1 is literally quasi-GRH for Dirichlet L. It is open.
- **Why local positivity stops at width ≍ 1/log (F3).**
  - Euler positivity needs σ > 1.
  - At fixed σ₀ > 1, moving one zero changes `Σ Re 1/(s−ρ)` only by O(1).
  - As σ → 1, the gain is capped by `|a₁| ≤ 2a₀` (`cosPoly_abs_coeff_le`, `cosPoly_width_num_le`).
  - Rankin–Selberg and functorial lifts reduce, for Dirichlet characters, to the same cosine-polynomial cone.
- **Explicit formula (F4).**
  - Below support log 2 the prime side is empty. Positivity there depends on the FE only, so DH blocks it [PROVED-here, F4.2].
  - At fixed support a, the argument only excludes off-line zeros that are low relative to their offset: τ > log(C log T)/(2a)
    up to height T, i.e. at a fixed offset δ only heights T ≲ exp(e^{2aδ}/C). That is (d).
  - At full support it is Weil's criterion.
  - The numerical Weil-form minimum λ_min(a) (a Rayleigh–Ritz upper bound on the infimum) collapses to the discretisation floor (about 2·10⁻⁴) for a ≥ 1 (float).
  - The mean-square bound `∫_X^{2X}|ψ(x,χ)|² ≪ X^{2θ+1}` is equivalent, up to log⁴ X, to no zeros with β > θ [PROVED-here, F4.3]. That is (e).
- **The undecided window.** The window `[x^{2β₀−1}, x^{β₀})` exists only for individual shifted correlations C(h), where a control
  moves the main term linearly and a genuine zero moves it only quadratically. Linear and mean-square statistics have no window.
  - No unconditional estimate of that size is known; this is the parity barrier.
  - An estimate there would separate the controls from χ₋₄, but it would not by itself constrain zeros.

### New control O-FE (F1 §2) [PROVED-here, elementary; folklore]
`G(s) = L(s,χ₋₄)(1 + p^{β₀−s})(1 + p^{1−β₀−s})`, with p ∤ 4 prime and β₀ ∈ (1/2, 1).
- It is multiplicative and periodic mod 4p², so its coefficients are bounded and the Ramanujan bound (S4) holds.
- It is entire.
- It is positive on (−1, ∞). Its only real zeros are the trivial zeros −1, −3, … of L(s,χ₋₄).
- It has an exact FE with conductor 4p² and root number +1.
- It has a vertical line of zeros on `Re s = β₀` (about T log p/π of them with |γ| ≤ T), reflected to `Re s = 1 − β₀`.

Only the Selberg axiom (S5) at that single prime excludes it: the log-coefficients satisfy `|b(p^m)| ≍ p^{mβ₀}/m`, because
the non-unitary roots `−p^{β₀}`, `−p^{1−β₀}` are roots of a numerator, not of the reciprocal of the local factor. An escaping
input must therefore use the local axiom **at every individual prime, quantitatively**: each Euler factor is
`1/∏_j(1 − α_j p^{−s})` with `|α_j| ≤ 1` (equivalently, Λ-coefficients `≪ p^{mθ}` with `θ < 1/2`). Bounded coefficients
alone (Ramanujan) do not exclude O-FE, which makes it a stronger control. Statements averaged over primes, or holding up
to finitely many Euler factors, cannot see the difference. This refines the S4 verdict: the FE alone does not separate O-FE from
`L(s,χ₋₄)`.

Checks at p = 3, β₀ = 0.8 in `tests/test_step5_fe_euler.py`:
- `test_f1_ofe_functional_equation_and_planted_zeros` (mpmath, 30 digits): the FE at 3 points to within 1e-25, the planted
  zeros and their reflections, and positivity on (−1, ∞).
- `test_f1_ofe_ramanujan_holds_selberg_fails`: the coefficients up to 2000 are multiplicative, periodic mod 36 and bounded,
  so (S4) holds, while `|b(3^m)|·m/3^{0.8m} → 1`, so (S5) fails.

### Nearest misses (none escapes)
1. **Goldfeld's lemma (F3).** It is the only classical argument that evaluates a positive Euler sum at an interior β < 1
   using FE convexity. It works only at real points. Transporting a complex zero to a real one via
   `ζ² L(s+iγ) L(s−iγ)` brings the conductor back, which gives (a).
2. **Quantitative Weil positivity at intermediate support (F3, F4).** This is open. Even if proved it would involve
   finitely many primes, so it would be at best (d). Numerically its margin collapses for a ≳ 1.
3. **A qualitative upgrade of zero density (F1, F2).** "Fewer than one zero in a bounded box at fixed σ > 1/2" is
   pointwise zero-freeness, which is type A or (e).

## Tests
`tests/test_step5_fe_euler.py`: 5 tests (3 from F4, 2 for O-FE).
`f4_check.py` runs in about 4 s.
