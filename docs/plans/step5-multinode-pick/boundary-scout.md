# Boundary scout: log-convexity of 𝓒ᴱ and its boundary behaviour (2027-01-01, evening)

Bounded scout requested in grok2claude `inbox/claude/2027-01-01-1931-grokbot-zero-branch-accepted-boundary-scout-next`.
**Question.** Does the log-convexity of `𝓒ᴱ` on `(3/4, 1)` (`countertermE_pos_logConvex_of_pickHypF`),
together with its behaviour as `α → 3/4⁺` and `α → 1⁻`, give any **unconditional** constraint on
off-line zeros of `L(s, χ)`?

**Answer: no. The scout is blind by obstruction O6.** This is a negative scout. It has no Lean
content and no pull request.

## Notation

`𝓒ᴱ(α) = (1/2π) ∫ |H(1−α+iy)|² dy`, where `H(s) = Γ(s+1)(φ(s) − φ(0))/s` and `φ(s) = 1/L(1−2s, χ)`.
The line `Re s = 1 − α` corresponds to `Re w = 2α − 1` for `w = 1 − 2s`. So `α ∈ (3/4, 1)` ↔ `Re w ∈ (1/2, 1)`,
`α = 3/4` ↔ the critical line, and `α = 1` ↔ `Re w = 1`.

## What is known (labelled)

U0. `FinAE χ`: `𝓒ᴱ(α) < ∞` for almost every `α ∈ (3/4, 1)` (`finAE_of_ne_one`, proved, unconditional). It
holds whether or not GRH does, so it gives no constraint either.

U1. `𝓒ᴱ(α) > 0` for `α < 1` (`countertermE_pos`, proved).

U2. **Pole at every zero line.** If `L(ρ) = 0` with `Re ρ = 2α₀ − 1` and `α₀ < 1`, then
`𝓒ᴱ(α) ≥ c/|α − α₀|` near `α₀` (`countertermE_blowup`, proved), and `𝓒ᴱ(α₀) = ∞`
(`countertermE_eq_top_of_zero`, proved). For a zero of order `m`, the rate is `|α − α₀|^{1−2m}`.

U3. **Left boundary.** `α₀ = 3/4` is allowed in U2 (the hypotheses are `χ ≠ 1`, `α₀ < 1`, `Re ρ = 2α₀ − 1`). `L(s, χ₋₄)` has zeros on the critical line (the
first one is at `1/2 + 6.0209…i`), so `𝓒ᴱ(α) ≥ c/(α − 3/4)` as `α → 3/4⁺` and `𝓒ᴱ(3/4) = ∞`. This
follows immediately from U2 together with a single critical zero. For general χ, it needs one
critical-line zero, which is classical (Hardy for Dirichlet L) but not in Lean. It is not formalised here,
because it is a one-line corollary and it is blind (see below).

U4. **Right boundary** (classical, not in Lean). `𝓒ᴱ(1) < ∞`, because `1/L(1+it) ≪ log t` and `Γ` decays exponentially. `H` is analytic near
`Re s = 0`, because `L(1+it) ≠ 0`, so the integrand converges pointwise everywhere, and by Fatou's lemma `liminf_{α→1⁻} 𝓒ᴱ(α) ≥ 𝓒ᴱ(1)`. Whether
`𝓒ᴱ(α) → 𝓒ᴱ(1)` holds unconditionally is **not known**. Zeros with `β_n → 1` at large heights, which the
de la Vallée Poussin region `c/log T` does not exclude, would give `𝓒ᴱ(α_n) = ∞` at points `α_n → 1`.

U5. **Local log-convexity** (conditional on a zero-free strip; Doetsch/Hardy L² three-lines). On any `[a, b] ⊂ (3/4, 1]` such that `L` has no zero in the closed strip
`2a−1 ≤ Re w ≤ 2b−1`, `log 𝓒ᴱ` is convex on `[a, b]`: this is the L²/Hardy three-lines convexity. This
is conditional on a zero-free strip of fixed width. Unconditionally, no such strip with `2a − 1 < 1` is
known, so U5 gives nothing unconditional on `(3/4, 1)`.

## Why there is no constraint

1. **Convexity is consistent with the poles.** Near a pole of order `m`, `log 𝓒ᴱ ≈ (2m−1)·(−log|α−α₀|)`,
   which is convex on each side of `α₀`. A function that is log-convex on each component of
   `(3/4, 1) \ {α₀}` and blows up at `3/4`, at `α₀` and nowhere else is perfectly consistent, for example
   `1/((α − 3/4)|α − α₀|)`. The only place where log-convexity detects the zero is a **straddling** pair
   `a < α₀ < b` with midpoint `μ` close to `α₀`. The guard requires `μ ≠ α₀`. With `η = |μ − α₀| > 0`,
   `𝓒ᴱ(μ)² ≳ η^{2(1−2m)}` exceeds `𝓒ᴱ(a)𝓒ᴱ(b)`. That is
   exactly the midpoint inequality `PickHypF` itself, which is GRH-equivalent (`grh_iff_pickHypF`).
   The boundary adds nothing to it.
2. **The boundary data do not see the zero.** U3 holds for every L-function with at least one critical
   zero, whether or not GRH holds. U4 holds for every function with `1/F` of moderate growth on `Re w = 1`.
   Under GRH the profile tends to `∞` at the left end at least like `1/(α − 3/4)` (rate `d^{1−2m}` at a
   critical zero of order `m`; the exact constant needs simple zeros and a convergent sum over `1/|L′(ρ)|²`,
   which is not known even under GRH), and it has a finite value at the right end. A finite set of
   off-line zeros leaves both ends unchanged and only inserts interior poles. Off-line zeros could also
   accumulate at either end. That would change the boundary behaviour, but it is still not excluded by
   U0–U5.
3. **Davenport–Heilbronn.** The DH analogue (functional equation, no Euler product, zeros in
   `1/2 < Re w < 1`) satisfies the analogues of U0–U3 and the Fatou half of U4. It has critical zeros at
   the left end and interior poles at its off-line zeros. Its value at `Re w = 1` is **not** known to be
   finite: it has zeros in every strip `1/2 < σ₁ < Re w < σ₂ < 1` (Voronin-type density), so
   `𝓒_DH(α_n) = ∞` along some `α_n → 1⁻`. The argument needs only these weak forms. DH violates
   `PickHypF` (paper-level, inherited from O6 point 2; not in Lean). The Lean converse (blow-up,
   Steinhaus, FinAE) does not use the Euler product, which is why it transfers to DH. So, by O6, no argument
   using only U0–U5 can force `PickHypF`.
4. **Conditioning on PickHypF is circular.** For primitive χ ≠ 1, GRH already follows from `PickHypF`
   (`grh_iff_pickHypF`). Any "constraint on off-line zeros" derived from the log-convexity therefore
   carries no new information. Without `PickHypF`, the only log-convexity available is U5, which needs a
   zero-free strip.

5. **Other data considered, all blind.**
   - Averaging in α: `∫_a^b 𝓒ᴱ = ∞` exactly when `L` has a zero with `2a−1 ≤ Re w ≤ 2b−1`, because
     `r^{−2m}` is not area-integrable. That restates zero-freeness; near `3/4` the integral always
     diverges, because of the critical zeros.
   - The left-end constant: `liminf (α − 3/4)𝓒ᴱ(α) ≥` the sum over simple critical zeros. It holds
     unconditionally, but it involves only critical zeros.
   - The growth rates at the poles detect only the zero orders (U2).

## By-product (conditional; not a new input)

For primitive χ ≠ 1, under `PickHypF` (hence GRH, `grh_iff_pickHypF`) the right end is continuous, `𝓒ᴱ(α) → 𝓒ᴱ(1)`, by dominated convergence,
because under GRH `1/L ≪ |t|^ε` on `Re w ≥ 1/2 + ε`. Log-convexity then gives
`𝓒ᴱ(α) ≤ max(𝓒ᴱ(a), 𝓒ᴱ(1))` for `a ≤ α < 1`. This is a quantitative consequence of GRH, not an input
to it.

## Numerics

`boundary_scout.py` → `boundary_scout_results.json`, tested by `tests/test_step5_boundary_scout.py`.
These are uncertified floats: Gauss–Legendre panels graded toward the pole ordinates, with error
estimated as |GL24 − GL32|, and cutoff `|y| ≤ 40` (T, P) or `|y| ≤ 60` (D).
There are three models.
- **T** is `L(w, χ₋₄)`.
- **P** is the a1 "fe" planting. The zeros at γ = 6.02 and 10.24 are moved to `0.8 ± 6.02i`, with partners at
  `0.2 ± 6.02i`, so `α₀ = 0.9`.
- **D** is the Davenport–Heilbronn function from e1. Its off-line zeros are `0.8085 + 85.70i` (`α₀ = 0.9043`)
  and `0.6508 + 114.16i`.

| item | T | P | D |
|---|---|---|---|
| left edge, extrapolated `S` with `𝓒ᴱ ≈ S/δ` (predicted `S`) | 4.1332e-5 (4.1332e-5) | 4.44e-11 (4.420e-11) | 1.91234e-4 (1.91234e-4) |
| `𝓒ᴱ(1)` | 0.0747785 | 0.683931 | 0.0221444 |
| `𝓒ᴱ(1−δ) − 𝓒ᴱ(1)`, δ = 1e-4 | 1.16e-5 | 1.09e-4 | 5.04e-6 |
| `|α−α₀|·𝓒ᴱ / A` at distance 1e-6 | – | 1.0002 on both sides | pole amplitude `A` ≈ 1.6e-60, invisible in double precision |
| minimum second difference of `log 𝓒ᴱ`, each side of the poles | +9.4e-4 | +9.8e-4 / +7.7e-4 | +7.5e-4 / +1.6e-4 |
| straddling midpoint test | – | violated: `𝓒ᴱ(μ)² = 422.8 > 0.908` | not visible in double (e1 sees it at 110 digits) |

Reading: the three boundary profiles have the same shape. Each blows up exactly like `S/δ` at `3/4⁺`, where
`S` is the sum over critical zeros, matching the prediction to 4–5 digits. Each has a finite value at
`α = 1`, approached from above. Each is log-convex away from the poles. The planted zero is detected only
by the straddling midpoint test, which is `PickHypF` itself. So the scout is blind by O6, as argued above.
Tests: `tests/test_step5_boundary_scout.py`, 13 passed in 0.38 s.
