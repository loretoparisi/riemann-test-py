# Cheaper sources of m-fold amplification? (s5det, 2027-01-01)

Inputs: `balance.md`, `lattices.md`, `single-lift.md` in this directory. The external proof (read-only
`/workspace/external-rh/grh-lean/grh-compact/src`) was used for ideas only; no code was copied.
Scripts: `scripts/amp_*.py` (venv python, single job, each under a minute).

**Verdict: NEGATIVE.** None of the candidates gives all three of:
- (a) a divisibility gain linear in m at the inert primes of Q(i), summed over all p ≤ x with weight about 1/p;
- (b) an error budget that does not grow with m;
- (c) an exactly computable main term.

Every candidate falls into one of two failure modes, set out in section 1.

## 1. Two structural obstructions

**O1. Factorised certificates are homogeneous.**
- Suppose `X = Π_{j≤m} X_j` and the height certificate of `X` is built from certificates of the factors with
  `HeightLe.mul`, each of the form `ht(X_j) ≤ H_j − R_j + E_j`.
- Then the combined inequality is `Σ_j R_j ≤ Σ_j (E_j + E'_j)`. This is a sum of the single-factor
  inequalities, so it is never stronger than they are.
- The saving appears only if the **per-factor error is ≈ E/m** while the per-factor gain stays ≈ R.
- This is exactly what the published proof does on the lower side. Each lift-volume ratio has error
  `log b · B₀` with `B₀ = budget/(m k)`: the fit-family / Selmer denominator bound (`Rows/LiftVolumeHeight.lean:103`,
  `Selmer/FitTwists.lean:250`).
- On the upper side it uses a **joint** p-adic statement about one vector `B_μ φ`. Its index loss `allowedLoss(p)`
  does not depend on m (`Curve/LiveSum.lean:28,39`).
- Floor noise shows the gap concretely (`amp_floor_noise.py`, x = 2000, a ≈ 10⁶):

  | m | loss with m separate floors, `m⌊a/p⌋` | loss with one joint floor, `⌊ma/p⌋` |
  |---|---|---|
  | 1 | 921 | 921 |
  | 4 | 3683 | 946 |
  | 16 | 14733 | 947 |
  | 64 | 58932 | 997 |

  Separate floors lose linearly in m. One joint object of order m·a loses O(θ(x)).

**O2. An exact archimedean main term comes with an exact p-adic side.**
- Among classical CM objects, the archimedean size is known exactly (to relative precision 1/m) only through an
  L-function identity: Chowla–Selberg / Colmez, the Kronecker limit formula, Gross–Zagier.
- The same identity then also fixes the finite places exactly.
- So the product formula becomes an **identity**: R cancels identically and no inequality is left.
- When instead only a lower bound for the divisibility is "guaranteed", the archimedean side is known only up to
  slack, which is Θ(n log n) for jets (see C1 in `lattices.md`). That slack swamps the gain.
- The external proof escapes this with **two independent exact computations of the same main term**
  `h_main = m k 𝖴`: Weyl norms of jets on the upper side, and Hecke L-value ratios on the lower side. On top of
  that it has only an *inequality* for the divisibility.

## 2. Candidates

| Candidate | (a) gain ∝ m at inert p ≤ x | (b) error independent of m | (c) exact main term | Reason |
|---|---|---|---|---|
| Tensor / symmetric powers `Sym^m Λ` of one CM lattice | no (pure power) | no | yes (trivially) | O1. `det Sym^m G = det(G)^{m(m+1)/2}`, checked for m ≤ 6 in `amp_sym_power.py`, and `ht(X^k) = k·ht(X)`. The extra saturation index `Π_k binom(m,k)` is Legendre/Chebyshev data with no χ₋₄ dependence. |
| m-fold products of CM values / Hecke-eigenvalue determinants | yes | no: m·E | only for Galois norms | O1 for arbitrary products; O2 for norms (see the singular-moduli row). |
| Iterating T_p m times | only at the single prime p | — | yes, identity | On the level-32 CM newform η(4z)²η(8z)², an inert p gives `a_{p^{2r}} = (−p)^r` and `a_{p^{odd}} = 0` (p = 3, 7, 11; `amp_hecke_iter.py`). So v_p = m/2 while the archimedean size is exactly p^{m/2}. The product formula is an identity, and the information is local (a_p = 0 ⇔ p inert). In general `det(A^m) = det(A)^m`, so O1 applies. |
| Rankin–Cohen brackets `[f,g]_n` at τ = i | no | no | no | They are binomial combinations of products of jets, so they inherit C1: inert weight about 1/p², slack Θ(n log n), and binomial floor noise. |
| m auxiliary CM points / orders Z[f i] (best partial) | weight correct, but as an **identity** | — | yes | See below. Failure is O2; adding m conductors adds m identities (O1). |
| Singular moduli / Gross–Zagier `1728 − j(τ_d)` | exact valuations | — | yes | For the 8 class-number-one d, every prime factor is ≤ d and non-split in Q(i) and Q(√−d). Example: d = 163 gives `2⁶3⁶7²11²19²127²·163`. `log|1728 − j| = π√d + O(e^{−π√d})`, exact. An identity, encoding class-number sums rather than prime error (`amp_singular_moduli.py`). |
| Resultants / discriminants of division polynomials of y² = x³ − x | no | — | yes | Support is only on primes dividing 2nm. `Res(ψ₃,ψ₅) = 2⁴⁸`, `Res(ψ₅,ψ₇) = 2²⁸⁸`, `disc ψ₇ = −2⁵⁵²7²³` (`amp_divpoly.py`). Reduction is injective on prime-to-p torsion, so there is no distribution information. |
| Roth/Dyson m-variable Siegel lemma (own addition) | no | yes, via concentration of index | — | This is the classical non-homogeneous amplifier. It amplifies approximation exponents at finitely many fixed places (Ridout), and primes never enter with weight 1/p (fails R1/R2). |

**The best partial candidate: CM by orders of conductor f.**
- Verified numerically: `amp_orders.py` checks 10 conductors, including f = 2310 with h = 1536, to about 1e-16:

  mean_{[Q] of disc −4f²} log(|η(τ_Q)|⁴ Im τ_Q) − (f = 1) = −log f + Σ_{p|f} (1−χ₋₄(p))/(p−χ₋₄(p)) · log p.

  This is the Nakkajima–Taguchi formula for Faltings heights.
- With f = ∏_{p≤x} p, it produces **exactly** the non-split Mertens weight 2/(p+1) with cutoff x, and split primes
  get weight 0. So it meets (R2) and (c).
- But it is an identity in elementary local Euler factors of ζ_{O_f}/ζ_{O_K}. Both sides are exact, so there is no
  inequality and no global prime-distribution content.

## 3. Remaining assumption (why no cheap route exists)

A usable amplifier needs one m-fold object that has all of the following:
- a *joint* p-adic lower bound at the inert primes with loss `Σ_p loss(p) log p ≤ E`, with E independent of m
  (the joint-floor behaviour of O1);
- archimedean size equal to the sum of m exactly known per-factor main terms, up to O(E);
- an independent lower certificate (L-value divisibility) whose per-factor error is ≤ E/m.

Together these are (⋆), `m·R ≤ E`, with m = x^θ. That already gives a zero-free strip Re s > 1 − θ + O(ε) for
L(s, χ₋₄). No such strip is known for any L-function, so any classical CM construction that appeared to satisfy
(a)–(c) would hide an error. Inside the published proof this content sits in Theorems A–C (Katz acuteness,
scaled Hecke / marked primes, Selmer fit families): GRH-strength, not cheap.
