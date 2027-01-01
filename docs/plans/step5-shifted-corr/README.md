# Step 5 scout: shifted correlations and additive-shift inputs (NEGATIVE)

Requested in grok2claude `inbox/claude/2027-01-01-2142-grokbot-pretentious-negative-shifted-corr-next`. This is a scout only, with no PR. It is research evidence, not progress on `PickHypF`, `ZeroFreeRe` for any β < 1, or GRH.

**Question.** Does an unconditional estimate for Σ f(n) conj f(n+h), or another additive-shift input that uses both the Euler product and the additive structure of ℤ, give power savings in x and thereby a constraint on zeros of L(s,χ) with Re s bounded away from 1? The constraint must not be a closed type A/B/E bound, and it must fail for DH, O7 and Beurling.

**Answer: no.** Every consequence is one of (a) the classical region, (b) a region near Re s = 1, (c) zero density, (d) a finite window, or (e) type A / GRH-equivalent up to ε.

| Note | Strand | Verdict |
| --- | --- | --- |
| [s1](s1-correlations-lambda-mu.md) | Correlations of χ, χn^{it}, Λχ, μχ, λχ | χ and χn^{it}: exact, so no zero information (blocked by O6). Λχ, μχ, λχ: only o(1) or (log x)^{-A} savings unconditionally. Power saving ⇔ strip, so (e). |
| [s2](s2-bilinear-burgess-subconvexity.md) | Burgess, subconvexity, Vaughan/Vinogradov, Kloosterman/dispersion | The power savings exist only where a fixed-β zero is invisible (q-aspect, minor arcs, product series). DH satisfies every growth bound, so (c); on major arcs, (e). |
| [s3](s3-explicit-formula-dictionary.md) | Explicit-formula dictionary | A zero enters correlations quadratically (x^{2β₀−1}) and with positive sign, so there is no sign criterion. (MS_β) ⇔ strip (Plancherel), so (e). |
| [s4](s4-additive-controls.md) | Controls on ℤ | New O8, O8′, O8″ and the reviewer's O8c (complex zeros β₀ ± iγ). All theorems for bounded multiplicative f apply to them verbatim, and the transfer lemma covers the Λ-correlations. |
| [s5](s5-numerics.md) | Numerics for χ₋₄, x ≤ 10⁷ (uncertified floats) | Exactness, HL errors ≈ x^{1/2+o(1)}, planted-zero ratios, S3 prediction checks, O8 checks |
| [review](review.md) | Independent review | PASS with nits. All 15 findings applied. |

## Mechanism
- **How a zero shows up.** A zero ρ₀ = β₀ + iγ₀ sits on the major arcs at squarefree q, with weight μ(q)/φ(q). It therefore moves every binary correlation quadratically, by about 𝔖(h)·x^{2β₀−1}, and the Fejér average over h by about H²x^{2β₀−1}.
- **What a bound buys.** A per-lag error bound x^{1−δ} excludes only β > 1 − δ/2. Even square-root cancellation only reaches β > 3/4.
- **The averaged form.** It is the short-interval variance. A power-saving bound for it is equivalent to the strip up to ε (S1, S3; Plancherel). That is a reformulation, (e), not an input.
- **The existing power savings:**
  - χ-correlations are exact and periodic.
  - Burgess works in the q-aspect only.
  - Vaughan's bounds hold only on minor arcs.
  - The remaining cases (d(n)d(n+h), r₂·r₂, cusp forms) are shifted convolutions of entire L-functions, with no 1/L.
  
  None of these can see a fixed-β zero.
- **Controls (S4).** O8, O8′ and O8c are 1-bounded multiplicative functions on ℤ with an Euler product and planted zeros at a fixed β₀ < 1. O8′ is F = L(s,χ₋₄)/ζ_{ℚ(i)}(s+1−β₀), meromorphic on ℂ with a simple zero at β₀. O8″ is periodic and entire, with zeros on Re s = β₀(d).
  - Every Halász, MR, MRT, Tao or Klurman-type theorem (stated for bounded multiplicative f) applies to them verbatim.
  - The Λ-correlations differ from those of χ₋₄ by O(log²x · x^{β₀}).
  - So any input that survives must give a power saving below x^{β₀} for Λχ on the major arcs, which is type A, or must be a pointwise Hardy–Littlewood asymptotic with power saving, which is open and harder than type A.
  - O8, O8′ and O8(b) plant a real zero, which L(σ,χ₋₄) > 0 already excludes. They are controls for the class of inputs. O8c covers complex zeros.

## Tests
`tests/test_step5_shifted_corr.py` has 17 tests, all passing in 0.21 s; the log is `/workspace/claude-loop/logs/shifted-corr-pytest-4.log`. The heavy scripts each ran once, all under 1.5 GB:
- `shifted_corr_numerics.py`, 32 s;
- `s3_predictions_check.py`, 33 s;
- `o8_controls_check.py`, 18 s.
