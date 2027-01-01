# Round 2: explicit-formula positivity from the determinant (candidate verdict)
Date: 2027-01-01. Read-only research. No Lean was run. Light numerics are in `scripts/`.
**Honesty label:** evidence and analysis only. Nothing here is a proof of GRH, of `PickHypF`, or of `ZeroFreeRe`.
The published proof (`grh-compact`) was read for ideas only.

## 0. Verdict
- **NEGATIVE for Step 5.**
- **(1) Product formula vs. explicit formula.** The product formula is not an instance of the Weil explicit
  formula for any nonzero algebraic `X`. The two share a *shape*, a sum over places. Only the explicit formula
  has a spectral (zeros) side.
- **(2) Small-support Weil positivity.** This is unconditional and cheap, but it is zero-blind. Our Pick
  condition restricted to finite node sets or node windows does **not** correspond to a small-support Weil
  condition. The two positivities are dual, not equal:
  - Pick is Laplace/Hankel positivity along the real σ-axis.
  - Weil is Fourier/Toeplitz positivity along vertical lines.
- **(3) Numerics.** They confirm the explicit formula for `L(s, χ₋₄)` to 6 digits. The archimedean-only form
  appears positive up to `F`-support about `[−1.22, 1.22]`, which is past `log 3 = 1.0986`, the first prime
  that `χ₋₄` sees.
- **Lemma candidate** (§5): Lean-provable "small-support Weil positivity for χ₋₄"; new formal content, does **not** advance `PickHypF`; not a Step 5 PR.

## 1. Product formula as an explicit formula: made precise
- **Weil's analogy (1952).** The explicit formula says: for a test function `F` on `ℝ` (in `u = log x`),
  `Σ_ρ h(γ_ρ) = Σ_v W_v(F)`.
  - `W_p(F) = −Σ_k log p · χ(p)^k p^{−k/2} (F(k log p) + F(−k log p))`.
  - `W_∞` is the Γ-factor term.
  - The product formula is `Σ_v log|X|_v = 0` for `X ∈ K^*`.
  - Formally, the product formula is the explicit formula *with empty spectral side*, for the "test function"
    `δ_{log|X|}` on the norm group.
- **Tate's thesis (where the product formula really enters).** `|x|_A = 1` on `K^*` is the input to adelic
  Poisson summation, hence to the functional equation and to the Γ-factor. It is a *structural* input to every
  explicit formula, not a specialisation of one.
- **Concrete `X` over `Q(i)`.**
  - **Gaussian primes `π` and Hecke Grössencharacter values `ψ(𝔭) = π`:** `Σ_v log|π|_v = 0` reads
    `log p − log p = 0`. This is the single-prime Euler-factor identity. It does not involve `F`.
  - **Gauss/Jacobi sums** (`J(χ,χ) = ψ_{Q(i)}(𝔭)`, `p ≡ 1 mod 4`): `|J|² = p` at ∞ plus Stickelberger at `p`; again one-prime identities, no zeros.
  - **CM values / Chowla–Selberg / Colmez:** the Faltings height of `E: y² = x³ − x` (j = 1728) is a sum over
    places. It equals `−½ L'(0,χ₋₄)/L(0,χ₋₄) + const` (Γ(1/4) via Lerch). This is the closest match: it is the
    explicit formula evaluated at one *point* `s = 0` (a non-compact test function, `F(u) = e^{−|u|/2}`-type),
    and it is an **identity**, not an inequality (obstruction O2 of `amplification.md`). It has no sign.
- **Answer to (1).**
  - The product formula for a single `X` coincides with an explicit-formula identity only for test functions
    that give no zero sum: delta-type at one `log p`, or regularised point evaluations of `L'/L` off the
    critical strip.
  - The published proof's saving does not come from that coincidence. It comes from the *inequality* (UP)
    with m-fold amplification (`balance.md` §4).
  - So "product formula = explicit formula" gives no positivity on the zeros side.

## 2. Small-support Weil positivity (known results)
- **Definitions.** Weil functional `W(F) := Σ_v W_v(F) = Σ_ρ h(γ_ρ)`, where `h = F̂` and the sum runs over zeros with
    multiplicity (unconditional identity). GRH for `χ` ⟺ `W(f * f̃) ≥ 0` for all `f ∈ C_c^∞(ℝ)` (Weil; Bombieri's survey in *Rend. Lincei* 2000).
- **The fixed-support mechanism.** If `supp F ⊂ [−L, L]` and `e^L < p₀`, where `p₀` is the smallest prime power
  with `χ(p₀) ≠ 0`, then there are no prime terms, and `W(F) = W_∞(F) = (1/2π) ∫ |f̂|² Ω(r) dr`.
  - For `χ₋₄`: `p₀ = 3`, so `L < log 3`, and `Ω(r) = log(4/π) + Re ψ(3/4 + ir/2)`.
  - For ζ: `p₀ = 2`, so `L < log 2`, and there are extra positive pole terms.
- **What is known for ζ.**
  - Yoshida (1992, "On Hermitian forms attached to zeta functions"): positivity for small support.
  - Connes–Consani treat the archimedean place (arXiv:2006.13771). Their later spectral-triple paper reports
    two things: positivity at `λ = √2`, i.e. `supp F ⊂ [−log 2, log 2]`, shown with numerical analysis; and
    that the archimedean part alone loses positivity near `log λ² ∈ [log 2 − 0.2, log 2 + 0.2]`, with the
    prime 2 restoring it.
  - Zhu (arXiv:2608.24827, 2026, not refereed, not checked by me) claims a *certified* positivity
    `Q(f) ≥ 8.9·10⁻¹⁸‖f‖²` for `supp f ⊂ [−0.8, 0.8]` (F-support 1.6 > log 2, primes included). He also claims
    `λ_min(L)` decays super-exponentially, and he argues this route cannot reach RH without new input.
  - No published `χ₋₄` statement found; §3 gives evidence (uncertified) for F-support `≥ log 3`.
- **Why it is zero-blind.**
  - `f̂` lies in the Paley–Wiener space `PW_{L/2}`, so it cannot localise near one zero `γ₀` better than
    scale `~1/L`.
  - An off-line pair `ρ = ½ ± δ + iγ₀` contributes `f̂(γ₀ − iδ) conj f̂(γ₀ + iδ)`. For fixed L this is
    dominated by the `~L⁻¹ log γ₀` nearby on-line zeros.
  - Fixed-L positivity therefore implies no zero-free region. Only the family over all `L` is GRH, and the
    margin `λ_min(L) → 0` very fast (§3, and Zhu).

## 3. Numerics (scripts: `scripts/weil_small_support_chi4.py`, `conv_check.py`, `conv_check2.py`, `crude_bound.py`)
- **Explicit formula check.** I used 2072 zeros of `L(s,χ₋₄)` (γ ≤ 2099.5, from `s5mech2/rmt/chi4_zeros.npy`)
  plus a density tail, and random `f` in a sine basis on `[−L/2, L/2]`.
  Formula side vs zero side: L=1: 0.005815 / 0.005815; L=2: 0.032327 / 0.032327; L=3: 0.076008 / 0.076007.
  This confirms the normalisation: `Ω` as above, and prime term `−Σ Λ(n)χ(n) n^{−1/2}(F(log n)+F(−log n))`.
- **Rayleigh–Ritz `λ_min` per `‖f‖²`.** K = 10 sine modes. These are upper bounds on the true `λ_min`.

  | F-support L | λ_min(A) (∞ only) | λ_min(W) (full) | primes seen |
  |---|---|---|---|
  | 0.50 | +0.740 | +0.740 | – |
  | 1.00 | +0.164 | +0.164 | – |
  | log 3 − 10⁻³ | +0.093 | +0.093 | – |
  | 1.25 | −0.0017 | +0.030 | 3 (inert, helps) |
  | 1.50 | −0.127 | +0.0030 | 3 |
  | 2.00 | −0.305 | +2·10⁻⁶ | 3, 5, 7 |
  | 3.00 | −0.508 | +0 (≤10⁻⁶) | ≤ 19 |

- **Observations.**
  - **Basis convergence at `L = log 3`:** `λ_min(A)` = 0.1217, 0.0979, 0.0891, 0.0845, 0.0798, 0.0773 for
    `K = 4, 8, 12, 16, 24, 32`. It converges slowly to about 0.07 > 0.
  - **Crossing of `λ_min(A)`:** `L_A ≈ 1.241` (K=12) and `1.226` (K=24). The limit is probably `≈ 1.21`, still
    `> log 3`.
  - **Signs:** all as predicted by GRH. The full `λ_min(W)` collapses super-exponentially in `L`, consistent
    with Zhu's claimed law. This is the zero-blindness: the margin vanishes exactly where zeros would start to
    be visible.
  - **Crude proof-friendly bound** (`crude_bound.py`). It uses `|f̂|² ≤ 2c‖f‖²` and the monotonicity of `Ω`
    (`Ω(0) = −0.8443`, `Ω(1.564) = 0`). It gives `A ≥ 0` only for F-support `[−0.454, 0.454]`. Reaching
    `log 3` needs a finite-matrix PSD certificate plus an envelope for the symbol tail (Zhu-style).

## 4. Does Pick / `PickHypF` restrict to a small-support Weil condition? No.
- **The Pick form as an integral.** `𝓒ᴱ(α) = (1/2π)∫|H(1−α+iy)|² dy`, with `H = Γ(s+1)·dslope(1/L(1−2s))`.
  Where `H` is the Mellin transform of `m` on the line, Plancherel gives
  `𝓒(α) = ∫_0^∞ |m(x)|² x^{1−2α} dx`. Hence
  `Σ ξ_j ξ_k 𝓒((a_j+a_k)/2) = ∫ |m(x)|² |Σ_j ξ_j x^{−a_j}|² x dx`.
- **The Pick "test function" is not compactly supported:** `u ↦ Σ ξ_j e^{−a_j u}` lives on all of `ℝ`
  (`u = log x`), with Mellin poles at `s = a_j`; a node window restricts the real part (horizontal). Weil small
  support restricts `supp F` in `log n`, making `F̂` entire of exponential type (vertical).
- **`𝓒_Y`** (`CountertermPickTrunc.lean`) cuts frequency `|y| ≤ Y`: band-limited, not small support.
- **Different objects.**
  - Pick concerns `1/L` (the `μχ` side, with residues `1/L'(ρ)`). Weil concerns `−L'/L` (the `Λχ` side, with
    multiplicities).
  - The library's explicit formula (`UncondExpansion.lean`, `ContourShift.lean`) is the `M̃_χ`/`1/L` version.
    There is no Weil (`L'/L`) explicit formula in `lean/RiemannLab`.
- **Finite node sets already behave like zero-free regions.** Pick on a finite node set with
  `min_j (2a_j − 1) > θ` is implied by `ZeroFreeRe χ θ` (`counterterm_pick_psd_of_zeroFree`). It is what
  `Chi4PickTruncAllHeights` proves near `α = 1`. If it could be pushed to `α` below the known zero-free region
  on *all* node sets, it would imply zero-freeness there (the blow-up plus Steinhaus argument of
  `grh_of_pickHypF_finAE` is local in `α`). So every nontrivial restriction of `PickHypF` is a zero-free-region
  statement. Small-support Weil positivity is weaker than *any* zero-free region.
- **Conclusion.** No restriction of `PickHypF` is equivalent to, or implied by, small-support Weil positivity.

## 5. Candidate lemma (new formal result, but NOT Step 5 progress)
- **Lemma `weil_pos_small_support_chi4` (candidate).**
  - **Setting:** `χ = χ₋₄`.
  - **Hypotheses:** `f : ℝ → ℂ` smooth (or `C¹`), with `supp f ⊂ [−c, c]` and `2c < log 3`.
  - **Definition:** `W_∞(F) := (1/2π) ∫ |f̂(r)|² (log(4/π) + Re ψ(3/4 + ir/2)) dr`.
  - **Conclusion (a), unconditional:** `0 ≤ W_∞(f*f̃)`.
  - **Conclusion (b), unconditional, needs the Weil explicit formula:**
    `Σ_ρ m(ρ) f̂((ρ−½)/i) · conj f̂((conj ρ−½)/i) = W_∞(f*f̃) ≥ 0`, for zeros `ρ` of `L(s,χ₋₄)` in the strip,
    summed symmetrically by height.
- **What it would use.**
  - For (a), only Plancherel (Mathlib) and monotonicity/lower bounds of `Re ψ(3/4 + ir/2)` on vertical lines
    (Mathlib has `Real.Gamma` log-convexity; the complex digamma is not available and needs the series
    `ψ(z) = −γ + Σ (1/(n+1) − 1/(n+z))`).
  - The easy version is provable with `c = 0.227` (crude bound, §3).
  - Reaching `2c = log 3` needs a rational PSD certificate (LDLᵀ, `decide +kernel`) for a sine-basis matrix,
    plus an analytic envelope for the high modes.
  - For (b), a Weil explicit formula for `L(s,χ₋₄)`. This is absent from our library, and building it needs
    the Hadamard product / `N(T)` machinery (`ZeroCount.lean`, `EdgeBoxCount.lean` give counts) and the
    functional equation (`Arg.LFunction_chi4_conj`, completed L). It is several thousand lines.
- **Honesty.**
  - (a) is a statement about Γ only.
  - (b) is zero-blind. It holds whether or not GRH is true, because `W_∞ ≥ 0` is a Γ-fact.
  - Neither implies `ZeroFreeRe chi4 β` for any `β < 1`, nor any instance of `PickHypF` beyond what
    `Chi4PickTruncAllHeights` gives.
  - Recommendation: do not open as a Step 5 PR. It is at most a side result (a "Weil/Yoshida small-support
    positivity for χ₋₄") if Loreto wants formal content for its own sake.
- Next step (curiosity only): certify `λ_min(A) > 0` at `L = log 3` in python-flint interval arithmetic. Step 5 stays on hold (rule 5).
