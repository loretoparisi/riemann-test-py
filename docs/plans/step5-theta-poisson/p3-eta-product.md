# P3: the product structure θ_χ₋₄ = η³ and theta positivity

Strand P3 of the Step 5 theta / Poisson scout ([BRIEF](BRIEF.md)). Script: `p3_check.py` (float64 numpy with a few mpmath values, about 25 s, deterministic). Log: `/workspace/claude-loop/logs/theta-p3-check.log`. All numbers are **uncertified floats**.

## 1. Identity, normalisation, positivity

- **Jacobi.** For odd n = 2k+1, χ₋₄(n) = (−1)^k. So θ_χ(t) = Σ_k (−1)^k (2k+1) e^{−π(2k+1)²t/4}. With q = e^{−2πt} (τ = it), q^{(2k+1)²/8} = e^{−π(2k+1)²t/4}. Jacobi's identity Σ(−1)^k(2k+1)q^{(2k+1)²/8} = q^{1/8}∏(1−qⁿ)³ then gives
  **θ_χ₋₄(t) = η(it)³ = e^{−πt/4} ∏_{n≥1}(1−e^{−2πnt})³ > 0 for every t > 0** [PROVED-here, using CITED Jacobi 1829 (from memory)]. Numerically the relative error is ≤ 5.2e−15 on t ∈ [e^{−3}, e^{3}] (`p3_check.py`).
- **Transformation.** The identity η(−1/τ) = (−iτ)^{1/2}η(τ) gives θ(1/t) = t^{3/2}θ(t), which agrees with the brief.
- **Mellin normalisation (correction to the brief).** Term by term, ∫_0^∞ n e^{−πn²t/4} t^{w} dt/t = Γ(w)(4/π)^{w} n^{1−2w}, with w = (s+1)/2. Hence
  **Λ(s) := (4/π)^{(s+1)/2} Γ((s+1)/2) L(s,χ₋₄) = ∫_0^∞ θ_χ(t) t^{(s+1)/2} dt/t**, with **no factor 1/2**. The brief's 1/2 belongs to the convention that sums over all n ∈ ℤ. The numerical relative error is 5.5e−13 at four points, s = 0.5, 0.2, 0.5+3i, 0.8+4i.
- **Even kernel.** Because θ(t) ~ e^{−πt/4} as t → ∞ and θ(t) ~ t^{−3/2}e^{−π/(4t)} as t → 0, the integral converges absolutely for all s. With u = log t and s = 1/2 + z:
  Λ(1/2+z) = ∫_ℝ Φ(u) e^{uz/2} du, where Φ(u) = θ(e^u)e^{3u/4} > 0.
  Φ is even (this is the FE, checked to 1.7e−15), and it decays double-exponentially in both directions.

## 2. What positivity gives unconditionally

1. **Real axis.** For real σ, Λ(σ) = ∫Φ(u)cosh(u(σ−1/2)/2)du > 0. So L(σ,χ₋₄) ≠ 0 for every real σ that is not a pole of Γ((σ+1)/2), and in particular **L(σ,χ₋₄) > 0 on (0,1)**: χ₋₄ has no Siegel zero [PROVED-here; classical]. Numerically Λ(1/2) ≈ 0.98071.
2. **Log-convexity.** σ ↦ log Λ(σ) is convex by Hölder, because Λ is a two-sided Laplace transform of a positive measure. It is even about 1/2 and increasing in |σ − 1/2| [PROVED-here].
3. **Zero-free rectangle from positivity.** Write ρ = 1/2 + x + iy. Then
   Re Λ(1/2+x+iy) = ∫Φ(u)cosh(ux/2)cos(uy/2)du.
   Since Φcosh ≥ 0 and cos v ≥ 1 − v²/2:
   Re Λ ≥ F(x) − (y²/2)F″(x), where F(x) = Λ(1/2+x).
   So there is **no zero for |y| < Y_q(x) := √(2F/F″)** [PROVED-here; the two moments are float-evaluated].

   | x = Re s − 1/2 | Y_q(x), quadratic bound | first sign change of Re Λ (exact kernel, grid 0.01) |
   |---|---|---|
   | 0 | 3.580 | 6.03 (this is γ₁ = 6.0209, since Λ is real on the line) |
   | 0.25 | 3.567 | 5.99 |
   | 0.5 | 3.528 | 5.87 |

   Only x ∈ [0, 1/2] matters (the FE, and the Euler product for x > 1/2). Because the first zero 1/2 + 6.0209i lies on the line, **no region of this kind can reach γ₁**. Positivity *alone*, with no shape information, gives nothing at any y > 0: a positive even kernel concentrated near u = ±π/y has a zero at height y. Any certified version of these rectangles is a finite-height computation, so **class (d)**.
4. **Product structure.** log θ(t) = −πt/4 − 3g(t), with g(t) = Σ_m σ_{−1}(m)e^{−2πmt}, and g is completely monotone (CM). It follows that:
   - −log θ is convex, i.e. **θ is log-concave in t** [PROVED-here; numerically max (log θ)″ ≈ 5e−15, which is 0 up to rounding];
   - 1/(e^{πt/4}θ(t)) = ∏(1−qⁿ)^{−3} = Σ p₃(m)e^{−2πmt} is **CM** [PROVED-here; p₃ counts 3-coloured partitions];
   - θ itself is **not** CM and not monotone: it rises from 0 at t = 0+.

   In u = log t the kernel is log-concave: numerically max (log Φ)″ = −0.97 on |u| ≤ 4. So **Φ is PF₂** [numerical on |u| ≤ 4; for all u see the reviewer's sketch in REVIEW.md R2, not formalised].
5. **Total positivity.** Φ is **not PF∞**. By Schoenberg's theorem [CITED: Schoenberg 1951 (from memory): Φ is PF∞ iff its bilateral Laplace transform is 1/Ψ with Ψ in the Laguerre–Pólya class, hence zero-free in its strip of convergence], PF∞ fails here because ∫Φe^{uz/2}du = Λ(1/2+z) is entire and has zeros. I did not compute the first order k at which PF_k fails.
6. **Weight 3/2 structure.** η³ = Σχ₋₄(n) n q^{n²/8} is a *unary* weight-3/2 theta series. Its Shimura lift is Eisenstein [CITED (from memory): unary weight-3/2 theta series are the "non-cuspidal" part of the Shimura correspondence]. So the modular structure brings in no second L-function and no new Euler product beyond L(s,χ₋₄) itself.

## 3. Controls

- **DH.** Take f = ½(1−iκ)L(s,χ₅) + ½(1+iκ)L(s,χ̄₅), where χ₅(2) = i and κ = (√(10−2√5)−2)/(√5−1). Its coefficients a(n) = 1, κ, −κ, −1, 0 (by n mod 5) give the kernel θ_DH(t) = Σ n a(n)e^{−πn²t/5}.
  - θ_DH(1/t) = t^{3/2}θ_DH(t) holds exactly in floats.
  - **θ_DH > 0**: min 3.3e−6 on [e^{−3}, e^{3}]; θ_DH divided by its leading term is ≥ 1 on [1, e³]; small t follows from the FE.
  - **Φ_DH is log-concave**: max (log Φ)″ = −0.64.
  - The same rectangle argument gives Y_q(0) = 3.19, and Re Λ_DH first changes sign at 5.1 (the first DH zero).

  DH has infinitely many off-line zeros [CITED: Davenport–Heilbronn 1936; e.g. a zero near 0.8085 + 85.70i, Spira / Bombieri–Ghosh (from memory)]. **So positivity, log-convexity on the real axis, and PF₂ (log-concavity) of the kernel are all compatible with off-line zeros: class (N).**
- **O-FE.** G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}). Here Λ_G(1−s) = p^{2s−1}Λ_G(s), so p^{s}Λ_G(s) is symmetric. Its kernel is
  p^{−1}θ(t/p²) + (p^{β₀}+p^{1−β₀})θ(t) + p²θ(p²t),
  a combination of dilates with **positive coefficients**, so it is **positive** [PROVED-here].
  - Its Φ is *not* log-concave: it is trimodal for large p (max (log Φ)″ = 0.80 for p = 3 and 6.1e3 for p = 101).
  - The rectangle bounds are consistent with its zeros at β₀ + i(2k+1)π/log p. For β₀ = 3/4 (x = 0.25): Re changes sign at 2.8 (p = 3) against a zero at 2.86, and at 0.68 (p = 101) against a zero at 0.681. The quadratic bounds are 1.63 and 0.50.

  So positivity does not separate O-FE from χ₋₄ (it follows from the FE structure plus positive dilates). Log-concavity *does* fail for O-FE, but DH (log-concave, with off-line zeros) shows that log-concavity carries no zero constraint.
- **O8-type planted zeros.** L·(s−ρ₀)(s−1+ρ̄₀)…/(…) with polynomial factors does not keep a positive even kernel in general. This does not matter, because no zero statement is derived from positivity beyond the finite window.
- **Beurling.** There is no theta transformation, so this is not applicable. The statements above would only matter if they had zero content, and they have none.

## 4. (LC): 𝓒ᴱ against a positive η³ kernel?

𝓒ᴱ(α) = (1/2π)∫|H(1−α+iy)|²dy, with H(s) = Γ(s+1)·dslope(1/L(1−2·))(0)(s) (`GRHToNorm.lean`, `CountertermConverse.lean`). It is built from **1/L** on Re w = 2α − 1. Three facts block a positive η³ kernel:

- The Plancherel kernel of H is the inverse Mellin transform of H. That is a smoothed Mertens sum of μχ₋₄ with signed coefficients, not θ.
- 1/Λ is not a Mellin transform of any positive function on a vertical strip that contains zeros. A positive kernel would make |transform| ≤ transform(σ) < ∞ there, which forces 1/Λ to be holomorphic, i.e. it assumes the zero-free strip.
- The only positive product attached to η³ is η^{−3} = Σp₃(m)q^{m−1/8}. It has weight −3/2 and a pole at the cusp, so its Mellin transform diverges and is not 1/L.

So a positive kernel for 𝓒ᴱ exists exactly where 1/L is holomorphic, which is the already-recorded obstruction. An η³-derived kernel would have to be valid across an off-line zero, where the residue of 1/L′ is signed, and positivity of θ says nothing there. **(LC): no; (N) / the known obstruction.**

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| θ_χ₋₄ = η³ > 0 (Jacobi) ⇒ Λ(σ) > 0, L(σ) > 0 on (0,1) | N (real axis only) | DH, O-FE (positive dilates), any positive-kernel FE function | statement about the real axis; shared by DH, which has off-line zeros |
| log-convexity of Λ(σ) on ℝ (Hölder) | N | DH, O-FE | same: holds for any positive kernel |
| zero-free rectangle \|y\| < √(2F/F″) ≈ 3.5 (or up to ≈ 5.9–6.0 with the exact kernel) | d (finite window) | DH (3.19 / 5.1), O-FE (bounds below π/log p) | bounded height, necessarily below γ₁ = 6.02; content is numerical |
| log-concavity of θ in t, of Φ in u (PF₂); CM of −log θ − πt/4 and of η^{−3} | N | PF₂ holds for DH (with off-line zeros); fails for O-FE, but that is no zero constraint | no theorem moves PF₂ / CM of the kernel to zeros; DH is a counterexample to "PF₂ ⇒ no off-line zeros" |
| total positivity PF∞ (Pólya–Schoenberg) | fails for χ₋₄ itself | — | PF∞ ⇔ Laplace transform = 1/(LP function), which is zero-free; Λ has zeros |
| η³ modular / CM weight-3/2 structure | N | — (DH, O-FE are not products) | unary theta, Eisenstein Shimura lift; no known zero mechanism; only property failing for the controls, but it yields no zero statement |
| (LC) 𝓒ᴱ as an integral against a positive η³ kernel | N / known obstruction | — | 𝓒ᴱ is built from 1/L; a positive kernel exists only where 1/L is holomorphic |

**Strand verdict:** nothing of class (Z) or (LC). The η³ product is the one property the controls lack, but none of its consequences (positivity, log-concavity, CM) constrains off-line zeros. DH has a positive, log-concave kernel and off-line zeros.
