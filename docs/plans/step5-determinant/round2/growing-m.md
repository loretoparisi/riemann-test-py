# Round 2: does a slowly growing m give a zero-free REGION? (s5det, 2027-01-01)

**Honesty label.** This is a model computation (research evidence). It is not a proof, and it is not
progress on `PickHypF`, `ZeroFreeRe` or GRH. Inputs: `balance.md`, `single-lift.md`, `amplification.md`,
`review.md` (round 1) and the lessons note. Script: `round2/scripts/growing_m_region.py` (pure Python, <1 min).

**Verdict.**
- The cheapest self-contained balance gives **nothing**. Its per-lift loss grows linearly in m, which is
  proved for factorised certificates (O1). It gives no region at all, not even de la Vallée Poussin (dlVP).
- A region appears only if the per-lift *relative* loss decays with x. The region's shape is then set by
  how fast that loss decays, not by how fast m grows.
- Recovering dlVP needs relative loss ≤ exp(−c√log x). Beating Vinogradov–Korobov (VK) needs
  relative loss ≤ exp(−(log x)^{3/5+δ}). Both are "m-independent loss" in disguise. That is the
  GRH-strength input of the published proof, and once you have it, m = √x is allowed and gives a strip.
- So the region regime is never the binding one. No cheap intermediate exists.

## 1. Model

Balance (round 1, schema of `balance.md` §4): `m·R(x) ≤ E(m,x)`. For every large x this gives
`R(x) ≤ η(x) := min_{1≤m≤m_max(x)} E(m,x)/m`, where `E(m,x) = E₀(x)·g(m)`, or in hybrid form
`E₀(x)(1 + ρ(x)·m)`.

**Signal of a zero.** `R` is the normalised `primeError`. Abel summation gives `R(z) = ∫^z S(t)t⁻² dt − main`.
A zero ρ = β+iγ with |γ| ≈ T then contributes `−2Re x^{ρ−1}/(ρ(ρ−1))`. This term has amplitude
`2x^{β−1}/T²` and is positive on half of every log-window of length 2π/T.
- The single-zero model is C = 0.
- A Turán-type penalty T^{−C} accounts for cancellation by other zeros. It is **hypothetical**: a one-sided,
  effective Landau lemma on finite x-ranges is not in our repo. `OmegaPsiOrder.lean` gives only qualitative Ω±.

**Exclusion rule.** A zero is excluded iff some x satisfies `(1−β)·log x < −log η(x) − K`, with
`K = (2+C)log T − log 2`. So the largest excluded `1−β` is

  δ*(T) = max_L (−log η(e^L) − K)/L,   L = log x.

**Analytic regimes.** Here a saving means `−log η = φ(L)`.
- φ = θL (m = x^θ): a **strip**, δ* = θ − O(ε).
- φ = L^a, 0<a<1 (m = e^{L^a}): `L* = (K/(1−a))^{1/a}` and δ* ≍ (log T)^{−(1−a)/a}.
  - a = 1/2 gives dlVP, c/log T.
  - a = 3/5 gives VK without the loglog factor. VK exactly needs φ = cL^{3/5}(log L)^{−1/5}.
  - a > 3/5 beats VK.
- φ = B·log L (polylog saving): δ* ≍ (B/e)·T^{−(2+C)/B}. The region **shrinks polynomially in T**,
  which is strictly weaker than dlVP for every fixed B.
- φ bounded: δ* = 0 for all large T. **No region.**

## 2. Loss models: what is proved and what is hypothetical

| g(m) | status for a self-contained construction | saving m/g(m) |
|---|---|---|
| m (linear) | **Proved** for any certificate built with `HeightLe.mul` from per-factor certificates (O1: inequalities add). Numerically: separate floors lose 921 → 3683 → 14733 → 58932 at m = 1, 4, 16, 64, a ratio of 63.99 at m = 64. Covers tensor or Sym powers, products of CM values, iterated T_p. | 1. **m cancels** |
| e^{cm} | Typical of multi-variable Siegel/Dyson constructions (index lemma constants). Not proved in our setting. | max at m ≈ 1/c, O(1) |
| E₀(1+ρm), ρ fixed | A "joint baseline plus fresh loss per lift". The joint floor data 921, 946, 947, 997 show a small drift. Here ρ is O(1) for cheap objects. | ≤ 1 + 1/ρ, bounded |
| m^α, α<1 | No candidate known. Floor losses are one-signed (`{·} ≥ 0`), so there is no √m cancellation. | m^{1−α} |
| 1 (m-independent) | Only in the published proof, via Theorems A–C: Katz divisibility, scaled Hecke / marked primes, Selmer fit families. GRH-strength. **Hypothetical** for anything cheap. | m |

**Overhead E₀.**
- In the published construction, E₀ ≍ log⁶b with log b = x^ε (Behrend set, windows of width √log b).
- With m = x^{o(1)} you would need ε → 0. The constraints `2 log b ≤ m` (MarkedPrimeType) and b ≫ x keep
  log b ≥ c·log x, so E₀ ≥ (log x)^6. The model uses this optimistic value.
- That value is unverified: reparametrising `Data` (m_mem, m_pow, f ~ m²²) is open.
- Consequence: with m-independent losses, m must exceed (log x)^6 just to break even.

## 3. Numerical table (δ* = largest excluded 1−β; C = 0)

| model | T=1e3 | T=1e12 | T=1e100 | T=1e300 | asymptotic e in δ*~(log T)^{−e} |
|---|---|---|---|---|---|
| g=1, m=(log x)^8 | 1.0e-3 | 1.0e-12 | 1.0e-100 | 1.0e-300 | polynomial in T (≈T^{−1}) |
| g=1, m=(log x)^20 | 2.0 | 1.0e-1 | 2.8e-14 | 7.5e-43 | polynomial (≈T^{−1/7}) |
| g=1, m=e^{(log x)^0.4} | 2.3e-4 | 1.2e-4 | 1.4e-5 | 3.2e-6 | 1.50 (weaker than dlVP) |
| g=1, m=e^{(log x)^0.5} | 3.5e-3 | 2.1e-3 | 4.6e-4 | 1.7e-4 | **1.00 (dlVP)** |
| g=1, m=e^{(log x)^0.6} | 2.1e-2 | 1.4e-2 | 5.0e-3 | 2.5e-3 | **0.667 (VK exponent)** |
| g=1, m=e^{(log x)^0.7} | 7.3e-2 | 5.7e-2 | 2.9e-2 | 1.8e-2 | 0.43 (beats VK) |
| g=1, m=x^{1/2}, E₀=x^{0.06} | 0.44 | 0.44 | 0.44 | 0.44 | strip |
| g=m^{1/2}, m=e^{(log x)^0.5} | 7.6e-4 | 4.8e-4 | 1.1e-4 | 4.2e-5 | 1.00 (constant worse) |
| **g=m (O1), any m** | 0 | 0 | 0 | 0 | **no region** |
| g=e^m, optimal m | 0 | 0 | 0 | 0 | no region |
| hybrid ρ=0.01, m=e^{(log x)^0.7} | 0 | 0 | 0 | 0 | no region |
| hybrid ρ=e^{−√log x}, m=e^{(log x)^0.7} | 3.5e-3 | 2.1e-3 | 4.6e-4 | 1.7e-4 | 1.00, **set by ρ, not m** |
| [ref] dlVP 1/log T | 1.4e-1 | 3.6e-2 | 4.3e-3 | 1.4e-3 | 1 |
| [ref] VK | 2.2e-1 | 7.3e-2 | 1.5e-2 | 6.8e-3 | 2/3 (with loglog) |

Notes on the table:
- The asymptotic exponents are fitted for log T ∈ [1e5, 1e6] and match (1−a)/a to three digits.
- With C = 2 the table keeps the same exponents and gets slightly smaller constants. For polylog m it gets
  polynomially worse: T^{−(2+C)/B}.
- The absolute constants are model artefacts. Only the exponents carry meaning.

## 4. Key observation: the hybrid lemma

For `E = E₀(1+ρ(x)m)`, `min_m E/m = E₀(ρ + 1/m_max) ≥ E₀ρ`. The saving is capped at `1/ρ(x)`, whatever
m does. So the region is governed by `min(growth of m, decay of 1/ρ)`:
- Slowly growing m with O(1) relative per-lift loss (every cheap construction found in round 1) yields
  `R ≤ E₀(1+ρ)`. This is weaker than the trivial Chebyshev bound R = O(1), and gives no region.
- A region of dlVP/VK type requires `ρ(x) ≤ exp(−(log x)^a)`. That says each extra lift costs an
  exponentially small fraction of the first one, which is the joint-floor / joint-divisibility property
  of `amplification.md` §3. No cheap object has it. The published one has it with ρ = 0.

## 5. Answer to the honest question

1. **Cheapest self-contained balance (g = m, proved by O1): nothing.** It does not even recover dlVP.
   The inequality collapses to the m = 1 inequality, `R ≲ φ(N₀)log⁶b`, which carries no decay.
2. **Recovering a classical region would be a new proof, not new math, and it would cost more than what we
   already have.**
   - dlVP for χ₋₄ is already proved in our repo (`ZFRProof.lean`, `zeroFreeRegion_holds`: `ZeroFreeRegion χ c 1`).
   - Reaching it through the balance would need m ≥ exp(c√log x) lifts with m-independent loss. It would
     also need a new one-sided effective Landau/Turán lemma in Lean, which we do not have.
3. **Strictly beating VK for χ₋₄** would need m ≥ exp((log x)^{3/5+δ}) with m-independent loss. That would
   be a new unconditional theorem. But the only known source of m-independent loss is the published
   GRH-strength machinery, and with it m = √x is allowed, giving the strip (GRH). So "beats VK but not
   GRH" is not a realistic intermediate target: the m-ceiling √x (level prime) is never the constraint.
4. **Polylog m** (m = (log x)^A, A > 6, m-independent loss) gives only `1−β ≥ c·T^{−(2+C)/(A−6)}`,
   which is weaker than dlVP.

**Best region obtainable**, with proved cheap losses: **none**. Even under the optimistic hypothesis of
m-independent loss with slowly growing m, the region is exactly the one dictated by the saving φ(log x).
It equals dlVP at m = e^{√log x} and VK at m ≈ e^{(log x)^{3/5}}, and both already require the deep input.

## 6. Caveats

- The converse "one-sided bound on R → region" is modelled by the single-zero signal plus the penalty T^{−C}.
  A rigorous version (Pintz/Turán power sums, one-sided) is classical but not formalised in our repo.
- The exponent of the E₀ overhead (6) comes from the published bookkeeping (`Main.lean:166`). Changing it
  only shifts the polylog thresholds, not any verdict.
- The claim that O1 is linear is a theorem about *factorised* certificates only. A non-factorised cheap
  object with decaying ρ would reopen the question. Round 1 found none (`amplification.md` §2).
