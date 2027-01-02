# P1: de Bruijn–Newman heat flow for Ξ_χ (χ = χ₋₄)

Strand P1 of the Step 5 theta / Poisson scout ([BRIEF](BRIEF.md)). No subagents, no Lean, no git.
Numerics: `p1_check.py` (≈4 s, deterministic, uncertified floats), log `/workspace/claude-loop/logs/theta-p1-check.log`.

## 1. Set-up and normalisation [PROVED-here, elementary; checked numerically]

Put s = 1/2 + iz and θ_χ(t) = Σ_{n≥1} n χ₋₄(n) e^{−πn²t/4}. Term-by-term Mellin inversion gives

  Λ(s, χ₋₄) = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄) = ∫_0^∞ θ_χ(t) t^{(s+1)/2} dt/t.

With the sum over n ≥ 1 there is **no factor 1/2**. The brief's 1/2 is right for the sum over n ∈ ℤ, since nχ(n) is even.
Substituting t = e^{2u} and using θ_χ(1/t) = t^{3/2} θ_χ(t):

  Ξ_χ(z) := Λ(1/2+iz) = ∫_ℝ Φ(u) e^{izu} du,  with Φ(u) = 2 θ_χ(e^{2|u|}) e^{3|u|/2}.

Φ is even. It satisfies Φ(u) ≍ e^{3u/2 − πe^{2u}/4}, which is super-exponential decay. It is **strictly positive**, because θ_χ(t) = η(it)³ (the Jacobi identity in the brief). Numerically, the trapezoid rule for this integral agrees with mpmath's Ξ_χ at z = 0 and z = 3 to about 1e-12 relative error.

Heat flow: H_t(z) := ∫ e^{tu²} Φ(u) e^{izu} du, which satisfies ∂_t H_t = −∂_z² H_t.
- A zero ρ = β + iγ of L corresponds to z = γ − i(β − 1/2).
- **Scaling warning.** Polymath uses z_P = 2z, which forces t_P = 4t and Λ_P = 4Λ_ours. In our scaling, de Bruijn's trivial bound is 1/8 and Polymath's 0.22 corresponds to 0.055.

**The O-FE kernel.** For G(s) = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}), multiply by p^{s−1/2}. With a = log p and δ = β₀ − 1/2:

  Ξ_G(z) = Ξ_χ(z) · 2(cos(az) + cosh(δa)),  Φ_G(u) = Φ(u+a) + Φ(u−a) + 2cosh(δa) Φ(u).

So the O-FE kernel is a finite combination of dilates and translates of the χ₋₄ kernel, as the brief expected.
- It is even, **positive**, and has the same super-exponential decay.
- It is an admissible Pólya / de Bruijn / Newman kernel in every respect that Φ_χ is.
- Its zeros are the L-zeros plus z = (2k+1)π/a ± iδ, at all heights. For p = 5, β₀ = 0.8 the residual at the first planted zero is 2e-15 (checked numerically).

## 2. The classical theorems (cited)

- **de Bruijn 1950** [CITED, from memory]. Let Φ be even, with super-Gaussian decay, and let all zeros of H_0 lie in |Im z| ≤ Δ. Then the zeros of H_t lie in |Im z| ≤ √max(Δ² − 2t, 0), so H_t is real-rooted for t ≥ Δ²/2.
  - Mechanism [PROVED-here, heuristic ODE]: ż_k = 2Σ_{j≠k} 1/(z_k − z_j). For a conjugate pair this gives d(y²)/dt = −2 from the partner alone. Every real zero adds a further pull toward the real axis.
  - For χ₋₄ we have Δ = 1/2, so Λ_χ ≤ 1/8 in our scaling (1/2 in Polymath's).
- **Newman 1976** [CITED, from memory]. There is Λ ∈ [−∞, ∞) such that H_t is real-rooted iff t ≥ Λ; for Riemann's Φ, Λ > −∞. The same argument applies to Φ_χ, Φ_G and the DH kernel. The set {t : real-rooted} is closed, so **Λ ≤ 0 ⇔ all zeros of H_0 are real ⇔ RH** (here GRH for χ₋₄).
- **Lower bounds** [CITED, from memory].
  - Csordas–Norfolk–Varga 1988; Saouter–Gourdon–Demichel 2011 (Λ ≥ −1.1·10⁻¹¹).
  - **Rodgers–Tao 2020, Λ ≥ 0** for ζ.
  - Analogues for L-functions: Stopple (Lehmer pairs and Λ-type bounds for quadratic-character L-functions, ≈2014–17); Andrade–Chang–Miller, "Newman's conjecture in function fields" (≈2015); Dobner, "Newman's conjecture in function fields" and the extension of Rodgers–Tao to a general / extended Selberg class (≈2020–21), which covers Λ_χ ≥ 0 for χ₋₄. Exact scope is from memory.
- **Upper bounds** [CITED, from memory].
  - Ki–Kim–Lee 2009: Λ < 1/2, and for every t > 0 only finitely many zeros of H_t are non-real.
  - Polymath 15 (2019): Λ ≤ 0.22.
  - Platt–Trudgian (2021): Λ ≤ 0.2.

**How Polymath 15 proved Λ ≤ 0.22** [CITED, from memory]. The output is Λ ≤ t₀ + y₀²/2 = 0.2 + 0.02, a de Bruijn step started from time t₀, once H_{t₀} is shown to have no zeros with Im z ≥ y₀. The inputs are:
1. Large x: an effective approximate-functional-equation expansion of H_t at t > 0, H_t ≈ B_t(x) Σ_n b_n^t n^{−s*} with Re s* ≈ (1+y)/2 + (t/4) log(x/4π) → ∞, so the n = 1 term dominates and there are no off-line zeros.
2. Moderate x: a "barrier" numerical computation in a thin strip, with the argument principle in t, which excludes zeros entering from infinity.
3. Small x: Platt's RH verification up to a finite height X.

Input 1 uses only the Dirichlet series, the Γ-factor and the FE, with no Euler product. Input 3 is a **finite window (d)**.

## 3. Direction of implication (the core question)

- **Zeros ⇒ Λ (forward) is the only direction in the literature.** A strip or zero-free information for H_0 gives an upper bound on Λ (de Bruijn). A finite-window verification plus FE-level large-x asymptotics gives Λ ≤ t₀ for some t₀ > 0 (Polymath). A lower bound Λ ≥ 0 says that GRH, if true, is "barely true". None of these excludes an off-line zero.
- **Does Λ_χ ≤ t₀ restrict the zeros of H_0?**
  - For t₀ ≤ 0 it is GRH [REFORMULATION ≡ GRH].
  - For t₀ > 0 it only says that every off-line pair collapses by time t₀. A pair at offset δ and height T, surrounded by real zeros of density ≈ log T/2π, has collapse time τ(δ, T) with τ ≤ δ²/2 (de Bruijn). Heuristically τ ≈ δ/(c log T) once δ log T ≫ 1, because each nearby real zero adds a drift of −2y/((x−x_j)²+y²) and their sum is ≈ −log T. [CONJ-heuristic; a rigorous lower bound on τ needs control of all neighbouring zeros, which is the Rodgers–Tao machinery, and we know of no theorem giving one.]
  - So Λ_χ ≤ t₀ can exclude at most zeros with δ ≳ c t₀ log T. That is vacuous above T ≈ exp(1/(2c t₀)): a **finite height window (d)**.
  - The window is also circular: proofs of Λ ≤ t₀ need GRH verified up to a height at least that large.
  - **No backward strip theorem is known** [from memory]. The heat flow is smoothing forward in t, so backward from t₀ to 0 real zeros can split into complex pairs with an offset that is not controlled by t₀ at large height.
- **Controls.** Every control has finite Λ > 0.
  - O-FE: its zeros lie in |Im z| ≤ 1/2, so Λ_G ≤ 1/8; its off-line zeros give Λ_G > 0.
  - DH: a bounded-coefficient Dirichlet series has zeros in a bounded vertical strip, so Λ_DH < ∞ [from memory for the strip]; infinitely many off-line zeros give Λ_DH > 0.
  - O8c with a planted pair at height T₀: Λ ≲ δ/(c log T₀) → 0 as T₀ → ∞ [heuristic].
  - Ki–Kim–Lee's "finitely many non-real zeros for t > 0" is FE-level, so it holds for O-FE too, even though O-FE has infinitely many off-line zeros at t = 0. Numerically, the planted pairs of O-FE collapse within t ≤ δ²/2.
  - Hence for every t₀ > 0 some control satisfies Λ ≤ t₀: the statement does not separate (N). Only t₀ = 0 separates, and that is GRH.
- **(LC).** Heat flow acts on Ξ_χ, a function of L, and not on 1/L. 𝓒ᴱ is built from H(s) = Γ(s+1)(φ(s) − φ(0))/s with φ(s) = 1/L(1−2s) (`lean/RiemannLab/GRHToNorm.lean`, `CountertermConverse.lean`).
  - Laguerre / Turán inequalities hold for H_t with t ≥ Λ_χ, which is a different function. At t = 0 they are equivalent to Laguerre–Pólya membership, that is GRH.
  - There is no semigroup identity that carries e^{tu²} positivity back to 1/L′ residues. Those residues at an off-line zero are exactly the signed obstruction recorded in the brief.
  - Positivity of the kernel (η³ > 0) cannot be the missing positivity: Φ_G > 0 too, and O-FE violates (LC)'s conclusion through its off-line zeros.

## 4. Light numeric: O-FE, p = 5, β₀ = 0.8 (δ = 0.3), [uncertified float]

Method: track the planted zero z_k(0) = (2k+1)π/log 5 + 0.3i by Newton's method as t increases in steps of 0.002, then solve H_t = ∂_z H_t = 0 on the real axis for the collision point (x, t*). The integral is computed with the trapezoid rule on the full line. The pure-pair de Bruijn value is δ²/2 = 0.045.

| k | γ_k | collision x | t* (ours) | t* (Polymath scale ×4) |
|---|-----|-------------|-----------|------------------------|
| 0 | 1.952 | 1.925 | 0.0427 | 0.171 |
| 1 | 5.856 | 5.710 | 0.0274 | 0.110 (next to the L-zero at 6.021) |
| 2 | 9.760 | 9.614 | 0.0354 | 0.142 |
| 3 | 13.664 | 13.685 | 0.0373 | 0.149 |
| 4 | 17.568 | 17.484 | 0.0365 | 0.146 |
| 5 | 21.472 | 21.511 | 0.0180 | 0.072 |

Reading:
- Every t* is below δ²/2, consistent with de Bruijn. The pull from neighbours shortens collapse, and most strongly next to an L-zero.
- The trend at these low heights fluctuates with the local zero configuration. The asymptotic τ ≈ δ/(c log T) decay is not visible yet.
- Hence Λ_G ≳ 0.043 (ours), about 0.17 in Polymath scale [uncertified lower estimate from the six pairs tracked]. Unconditionally only 0 < Λ_G ≤ 1/8 is known (de Bruijn).
- That is below the trivial 1/8. So an unconditional bound "Λ_χ ≤ t₀" with t₀ ≥ 1/8 is provably satisfied by this O-FE. For 0.043 ≤ t₀ < 1/8 this is [COND GRH for χ₋₄ + heuristic tail] (review R1). The O-FE, which has infinitely many zeros on Re s = 0.8.
- Larger p or other δ moves Λ_G, but for any t₀ > 0 a control with Λ < t₀ exists, for example O8c at large height.

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Φ_χ > 0, even, super-exponential decay (η³ structure) | N | O-FE (Φ_G > 0 explicitly), O8/O8c-type modifications whenever Φ stays positive | Admissibility conditions for de Bruijn/Newman; they are FE-level and carry no zero content |
| de Bruijn: strip \|Im z\| ≤ Δ ⇒ Λ_χ ≤ Δ²/2 | N (forward only) | all (DH, O-FE, O7, O8*, Beurling with FE) | Converts zero information into Λ; gives nothing back |
| Λ_χ ≥ 0 (Rodgers–Tao / Dobner analogue) | N | all controls (they have Λ > 0) | A lower bound; excludes no off-line zero |
| Λ_χ ≤ t₀ for an unconditional t₀ > 0 (Polymath-type) | (d) at best; N as a separator | O-FE (Λ_G ≤ 1/8 proved; ≈ 0.043 ours is an uncertified lower estimate), O8c at large height, DH (finite Λ) | Proved from finite-window verification plus FE-level asymptotics. Backwards it excludes at most δ ≳ t₀ log T, a finite window |
| Λ_χ ≤ 0 | REFORMULATION ≡ GRH | none | Real-rootedness of H_0 |
| Ki–Kim–Lee: for t > 0 only finitely many non-real zeros of H_t | N | O-FE, DH | Uses only the Dirichlet series and the FE; holds even with infinitely many off-line zeros at t = 0 |
| Laguerre/Turán inequalities for H_t, t > 0 ⇒ (LC) for 𝓒ᴱ | N | — (no transport) | Heat flow acts on Ξ_χ, not on 1/L; at t = 0 ≡ GRH |

**Strand verdict:** negative. The de Bruijn–Newman theory only goes from zeros to Λ. Every unconditional statement about Λ_χ with t₀ > 0 is either FE-level (shared by O-FE and DH) or a finite window; t₀ = 0 is GRH. No (Z) or (LC) input survives the controls.
