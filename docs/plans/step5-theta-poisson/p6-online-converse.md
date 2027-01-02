# P6: theta-based zero theorems and converse theorems for L(s, χ₋₄) (scout, NEGATIVE)

Strand P6 of the Step 5 theta / Poisson scout (`BRIEF.md`). No subagents, no Lean, no git.
Check script: `p6_check.py` (mpmath floats, uncertified, about 5 s). Log: `/workspace/claude-loop/logs/theta-p6-check.log`.

**Repo status.** `lean/RiemannLab/Hardy.lean` + `Hardy/{Decay,ImagAxis,Strip,ThetaCusp,Main}.lean` prove Hardy's theorem
**for ζ only** (`hardy_theorem`). There is no χ₋₄ version and no Selberg / Levinson file in Lean. The classical-route note
`docs/plans/classical-route/riemann-siegel-hardy-levinson.md` (2027-01-01) already covers Riemann–Siegel, Hardy,
Hardy–Littlewood, Selberg, Levinson, Conrey, BCY and the DH test for ζ. Its verdict is that all of these say nothing
about zeros off the line. This strand cites that note, carries it over to χ₋₄, and adds only what comes from the theta kernel.
Selberg-class converse and degree classification: FE-Euler scout F1 (`step5-fe-euler/f1-selberg-class-converse.md`) and F3 (automorphic). Cited, not redone.

## 0. Kernel facts used below [PROVED-here, elementary; checked numerically]

- θ(t) := Σ_{n≥1} n χ₋₄(n) e^{−πn²t/4} satisfies θ(1/t) = t^{3/2} θ(t) (check 1: error 2e−31).
- **Normalisation correction to BRIEF:** with the sum over n ≥ 1, Λ(s) = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s,χ₋₄) = ∫₀^∞ θ(t) t^{(s+1)/2} dt/t, **with no factor 1/2**.
  The 1/2 belongs to the sum over n ∈ ℤ, because nχ(n) is even in n. Check 3 agrees to 15 digits at s = 0.2, 0.5, 0.9, 2.
- θ(t) = η(it)³ = e^{−πt/4} ∏(1−e^{−2πnt})³ > 0 (Jacobi; check 2).
- **O-FE kernel** [PROVED-here]. G = L(s,χ₋₄)(1+p^{β₀−s})(1+p^{1−β₀−s}) has coefficients χ(n) + c·χ(n/p) + p·χ(n/p²), with
  c = p^{β₀}+p^{1−β₀}. Its theta kernel is Θ_G(t) = θ(t) + c p θ(p²t) + p³ θ(p⁴t), which satisfies
  Θ_G(1/(p⁴t)) = p³ t^{3/2} Θ_G(t) **exactly** (a three-line computation; check 4: relative error 1e−31 for p = 3, β₀ = 0.7).
  For real β₀ we have c > 0, so **Θ_G > 0 on t > 0 as well**. It is a finite combination of dilates of θ, as the BRIEF expected.

## (a) On-line zero theorems: Hardy, Hardy–Littlewood, Selberg, Levinson, Conrey, Karatsuba

- [CITED (from memory): Hardy 1914; the Landau form is in the repo for ζ] Hardy's argument works for χ₋₄ without change. It needs only three things.
  First, Λ(1/2+it) e^{−iarg} is real: the root number is 1 and the character is real.
  Second, the Mellin pair above. Third, the infinite-order vanishing of θ at the cusp, which is automatic here because η³ is a cusp form.
  Hardy for L(s, χ₋₄) is **not** in the repo (a possible Lean target, with no zero-free content).
- [CITED (from memory): Hardy–Littlewood 1921; for Dirichlet L, e.g. Titchmarsh/Prachar-type expositions] N₀(T,χ) ≫ T.
- [CITED (from memory): Selberg 1946, *Contributions to the theory of Dirichlet's L-functions*] A positive proportion of zeros of L(s,χ) lie on the line.
  The same paper gives the density bound N(σ,T,χ) ≪ T^{1−(σ−1/2)/4} log T (uniform in q).
- [CITED (from memory): Levinson 1974; Conrey 1989 for ζ] The Levinson–Conrey method carries over to individual primitive Dirichlet L-functions and gives κ > 1/3, and more with longer mollifiers.
  [flag: I do not recall a precise published κ for a single fixed χ]. On average over χ mod q: Conrey–Iwaniec–Soundararajan (2013, from memory) get > 56%.
- [CITED (from memory): Karatsuba 1989–90] For DH, N₀^{DH}(T) ≥ T(log T)^{1/2−ε}. DH still has ≍ T zeros in 1/2 < σ₁ < σ < σ₂ < 1
  (Voronin; Kaczorowski–Kulas 2007, from memory; F1 row 4).
- [CITED (from memory): Bombieri–Hejhal 1994, COND GRH + spacing] For DH-type combinations, 100% of zeros lie on the line.

**Does counting (N − N₀) give off-line content beyond density?** No.
1. N(T) − N₀(T) ≤ (1−κ)N(T) bounds the number of off-line zeros by a positive proportion of all zeros. That is weaker than Selberg's density.
   Selberg's bound already puts all but o(N(T)) zeros inside |σ−1/2| ≤ Φ(T)/log T for any Φ → ∞.
2. Levinson's inequality is literally a mollified zero count. Littlewood's lemma applied to the mollified G·ψ over a box to the left of the line
   gives N(T) − N₀(T) ≤ (const/R)·(log of a mollified mean value). This is class (c) by construction.
   The only place the Euler product enters is the mollifier mean value, so the off-line content is exactly a mollified density statement.
3. Selberg's density theorem is the **only** off-line content of the whole family, and it is class (c).
   A single planted zero (O8) or planted pair (O8c) satisfies every density bound. Even κ = 1 would be consistent with them.
4. Control behaviour: DH and **O-FE** both **violate** Selberg's density. O-FE has (log p/π)·T zeros on Re s = β₀,
   while T^{1−(β₀−1/2)/4} log T = o(T). So density does use the Euler product beyond the FE, but it is a rejected class (c) outcome.
   The plain Hardy / Hardy–Littlewood statements hold for DH (Karatsuba) and for O-FE, so they are class (N).

## (b) Hecke / Hamburger / Weil converse theorems

- [CITED (from memory): Hecke 1936; Hamburger 1921; Weil 1967] The theta transformation plus growth is equivalent to the FE plus meromorphy
  (Hecke's correspondence). This is a **uniqueness / structure** statement with no zero content.
  The O-FE computation in §0 shows the reason. The transformation law θ(1/t) = t^{3/2}θ(t) is preserved under
  θ ↦ θ + c p θ(p²t) + p³θ(p⁴t) (at conductor 4p²), so the FE class is not rigid once the conductor grows.
  At fixed conductor 4 without an Euler product, the relevant Hecke group G(λ) has λ > 2 (translation τ ↦ τ+8 in the q^{1/8} variable).
  It is of the second kind, so the solution space is infinite-dimensional [CITED (from memory): Hecke; Bochner 1951], and DH-type combinations exist.
  Weil's converse needs all twists. That adds the Euler-product / twist structure and lands in the F1 degree-1 classification.
- [CITED: F1 rows 3–5, Conrey–Ghosh 1993, Kaczorowski–Perelli 1999/2011, from memory] Degree-1 S consists of Dirichlet L(s+iθ, χ).
  F1 already records that in degree 1 the axioms determine L(s,χ) exactly, so any axiomatic zero statement **is** quasi-GRH. There is no shortcut.
- Theta-specific addition. Theta positivity (η³ > 0, or positivity of the kernel of any FE-twin with c > 0) gives
  **Λ(σ) > 0 for every real σ, so L(σ,χ₋₄) > 0 for σ ∈ ℝ, σ > −1** [PROVED-here from the Jacobi product and the Mellin formula; classical].
  It also gives |Λ(σ+it)| ≤ Λ(σ).
  This is real-axis content only, class (N): O-FE (Θ_G > 0) satisfies both statements. It says nothing at Im s ≠ 0.

## (c) Riemann–Siegel integral / approximate FE from theta (Siegel 1932)

- [CITED (from memory): Siegel 1932; for Dirichlet L, Davies 1965 and Deuring 1967] A Riemann–Siegel formula for L(s,χ) holds,
  with Gauss-sum factors and a C₀-type correction. The Z_χ(t) sign changes detect zeros **on** the line only.
- Off-line use exists only through finite-window verification: Turing's method, or argument-principle counts against N(T,χ).
  [CITED (from memory): Platt, GRH verified for q ≤ 400 000 up to height about 10⁸/q] This is class (d).
- The approximate FE used as a mean-value input is F2 (moments / density), which is already closed.
- DH and O-FE have Riemann–Siegel formulas of the same shape (classical-route note §2.3). Class (N) or (d).

## (d) The modular-form side: η³ and CM forms

- [CITED (from memory): Shimura 1973; Serre–Stark / unary theta] η(8z)³ = Σ χ₋₄(n) n q^{n²} ∈ S_{3/2}(Γ₀(64)) is a **unary theta series** of weight 3/2.
  Its Shimura lift is, I believe, **Eisenstein**, with L-function ≈ L(s,χ′)L(s−1,χ₋₄) [flag: from memory, character bookkeeping unchecked].
  So the theta lift sends χ₋₄ to degree-2 Eisenstein data and adds no new cuspidal object.
- The weight-2 CM form of level 32, η(4z)²η(8z)² (the curve y² = x³ − x), has L(E,s) = L(s, ψ) for a Hecke character ψ of ℚ(i).
  χ₋₄ enters only as the quadratic character of the CM field, not as a factor of L(E,s).
  The weight-1 link is θ(z)² = Σ r₂(n)qⁿ ↔ ζ_{ℚ(i)} = ζ·L(s,χ₋₄).
- Known unconditional zero theorems for these objects: the classical zero-free region for Hecke L-functions,
  the absence of Siegel zeros for GL(2) L-functions (Hoffstein–Lockhart, Goldfeld–Hoffstein–Lieman, from memory), and density.
  These are classes (a), (b) and (c); see F3 §2.2 and §2.5. Waldspurger / Kohnen–Zagier tie weight-3/2 coefficients to **central values** L(1/2, f⊗χ_D), which is class (N).
- I know of no theorem from theta liftings that constrains zeros of L(s,χ₋₄) off the line unconditionally.
  Statements of GRH strength (e.g. through Rankin–Selberg or symmetric-power positivity) are [CONJ] or reduce to F3's class (b).

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Hardy, infinitely many zeros on the line (χ₋₄ version, not in repo) | N | DH, O-FE, O8, O8c, O7 (if FE) | on-line only; inputs are the FE and cusp vanishing |
| Hardy–Littlewood N₀ ≫ T; Karatsuba's DH bound | N | DH (Karatsuba), O-FE, O8/O8c | on-line count |
| Selberg / Levinson / Conrey κ > 0 (N − N₀ ≤ (1−κ)N) | c (weaker than density) | O8, O8c; DH and O-FE fail only via density | mollified Littlewood count = density |
| Selberg density N(σ,T,χ) ≪ T^{1−(σ−1/2)/4} log T | c | O8, O8′, O8″, O8c, Beurling-type finite plants | rejected density outcome; DH and O-FE violate it |
| Hecke / Hamburger / Bochner converse | N (structure) | O-FE (exact transform at conductor 4p², §0), DH | FE ⇔ theta law; no zeros |
| Weil converse + degree-1 classification (F1) | REFORMULATION (degree 1: axioms ≡ L itself) | — | cited from F1 |
| Theta positivity η³ > 0 ⇒ L(σ,χ₋₄) > 0 on ℝ, \|Λ(σ+it)\| ≤ Λ(σ) | N (real axis) | O-FE (Θ_G > 0) | real-axis only |
| Riemann–Siegel / Z_χ sign changes / Turing | N, or d | DH, O-FE | on-line / finite window |
| η³ unary theta, Shimura lift, CM form of level 32, Waldspurger | N / a / b | — | Eisenstein lift; central values; classical regions |

**Strand verdict: NEGATIVE.** No theta-based on-line or converse theorem gives (Z) or (LC).
The only off-line content anywhere in the family is Selberg-type (mollified) zero density, which is class (c).
Theta positivity gives only real-axis information, and O-FE shares it: its kernel is positive and satisfies the same exact transformation law.
