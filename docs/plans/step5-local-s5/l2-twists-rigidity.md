# L2: degree-classification machinery and per-prime rigidity (scout, NEGATIVE)

Research-scout note, 1 Jan 2027. Theory only: no Lean change, no PR, not committed. It complements, and does not redo,
`docs/plans/step5-fe-euler/f1-selberg-class-converse.md` (branch `box/step5-fe-euler`; "F1" below, rows "F1.n").
Citations marked [from memory] were not re-checked against the source, and their exact hypotheses may be off.

Labels: [PROVED-lit] (with reference), [PROVED-here] (with proof), [COND X] (proved assuming conjecture X), [HEURISTIC], [CONJ].

## 0. Question
Hexley's scout question, restricted to strand L2. Does any known unconditional result from the degree-classification
machinery, or from the rigidity theory of local factors:
- use the **quantitative unitary local axiom (S5)** at **every individual prime**, together with the FE;
- and give a constraint on zeros with `Re s` bounded away from 1 that is stronger than zero density (F1.10);
- and fail for all the controls (DH, O7, O8/O8′/O8″/O8c, O-FE, Beurling)?

For each item, the note records:
- whether its proof uses `|α_j(p)| ≤ 1` (or `θ < 1/2`) at individual primes, or only (S4) or averages over `p`;
- whether its output says anything about zeros beyond F1's rows;
- whether it excludes O-FE, and whether that exclusion carries any zero information.

It also asks whether any "local–global zero statement" is known, that is, a theorem of the form "an off-line zero of a
degree-1 `F ∈ S` forces something at an individual Euler factor".

## 1. Survey table

| # | Result | Reference | Uses S5 per prime? | Zero content |
| --- | --- | --- | --- | --- |
| 1 | Invariants: degree `d_F`, conductor `q_F`, `ξ_F = η_F + iθ_F`, root number `ω*_F`. They are well defined (independent of the chosen Γ-data) | Kaczorowski–Perelli (KP), *Structure of the Selberg class* I–VII, Acta Math. 182 (1999) etc.; Conrey–Ghosh, Duke 72 (1993) [PROVED-lit] | **n**: they come from (S3) via Stirling and Mellin analysis, and they exist on `S#` | none (Riemann–von Mangoldt counting, F1.7) |
| 2 | Standard twist `F(s,α) = Σ a(n) e(−n^{1/d}α) n^{-s}`: entire unless `α ∈ Spec(F)`, with at most a simple pole at `s₀ = (d+1)/(2d) − iθ_F/d` and residue `∝ \bar a(n_α)`, `n_α = q_F d^{-d} α^d` | KP, *Acta Arith.* 116 (2005) [PROVED-lit, from memory] | **n**: FE + (S1)/(S2) through Mellin–Barnes and hypergeometric transforms; valid on `S#` | none. The poles are poles of the *twist*, at `Re s = (d+1)/(2d)` (that is, `s = 1` for `d = 1`); they encode the coefficients `a(n_α)`, not zeros of `F` |
| 3 | General nonlinear twists `F_d(s; α, κ)`, the spectrum, and the "twist transfer" used for `d ∉ (1,2)` | KP, Ann. of Math. 173 (2011); KP, *J. reine angew.* (2010s) [from memory] | **n**: still `S#`. EP enters only algebraically in corollaries, as in F1.3–F1.5 | none (structural) |
| 4 | `S#_d = ∅` for `0 < d < 1`; `S#_0` = Dirichlet polynomials (Conrey–Ghosh; KP I) | Conrey–Ghosh 1993; KP 1999; Soundararajan, *Expo. Math.* 23 (2005) [PROVED-lit] | **n**: no EP at all | none |
| 5 | `S#_1` = Dirichlet-polynomial combinations `Σ_χ P_χ(s) L(s+iθ,χ*)` | KP, Acta Math. 182 (1999) [PROVED-lit] | **n** | none. It contains DH and O-FE |
| 6 | `S_1 = {ζ(s+iθ), L(s+iθ,χ)}`, `χ` primitive | KP 1999; Soundararajan 2005 [PROVED-lit] | **y, at finitely many primes**: after EP + periodicity force `a(n)n^{iθ} = χ(n)` for `(n,q) = 1`, the Euler factors at `p \| q` are modified by an FE-compatible multiplier, and (S5) with `θ < 1/2` kills it (Lemma L2.1) [from memory on how exactly the published proofs phrase this step; the lemma itself is PROVED-here] | none beyond F1.4. It removes **local** zeros only |
| 7 | Strong multiplicity one: `F, G ∈ S` with `a_F(p) = a_G(p)` (or `F_p = G_p`) for all but finitely many `p` ⇒ `F = G` | M. R. Murty – V. K. Murty, C. R. Acad. Sci. 319 (1994) [PROVED-lit, from memory] | **y, at the finitely many exceptional primes** (same mechanism as Lemma L2.1); (S4)/(S5) also enter at the other primes | none. It compares two functions and says nothing about where the zeros of either lie |
| 8 | Strong multiplicity one with a sparse or mean-square exceptional set | KP, C. R. Acad. Sci. 332 (2001); Soundararajan, Canad. Math. Bull. 47 (2004) [from memory; exact hypotheses uncertain] | **n** (averages over `p`): the proofs run through `σ = 1` prime-sum or mean-value arguments | none ((b)-strength tools) |
| 9 | Polynomial Euler product results: the form of `F_p` (degree `∂_F`; `∂_F ≥ d_F`?; `∂_F = d_F` conjectured); linear independence and unique factorisation in subclasses | Kaczorowski–Molteni–Perelli, *Linear independence in the Selberg class*, C. R. Math. Rep. Acad. Sci. Canada (1999); *Unique factorization results for semigroups of L-functions* (2002); *A converse theorem for Dirichlet L-functions*, Comment. Math. Helv. 85 (2010) [from memory] | **partly**: they use (S4)/(S5) locally to control the shape of `F_p` (for example a Cauchy–Hadamard argument as in F1 §0), and SOC or `σ = 1` averages for independence [COND SOC: the independence / unique-factorisation results that use the Selberg orthonormality conjecture are conditional on it] | none. The outputs are algebraic statements about local factors, whose zeros (S5) already puts in `σ ≤ θ` |
| 10 | Hamburger (1921), Bochner, Chandrasekharan–Narasimhan: a ζ-type FE + finite order + one pole ⇒ `F = cζ` | Hamburger, Math. Z. 10 (1921) [PROVED-lit] | **n**: no Euler product is used at all; per-prime data never enters | none. It identifies `F`, as in F1.1 |
| 11 | "Local–global zero statement": off-line zero of `F ∈ S_1` ⇒ a defect at some individual `F_p` | — | — | **no such result is known** (§2.5). The statement "all `F_p` unitary ⇒ no off-line zero" is GRH for `S_1` [CONJ] |
| 12 | Nearest relatives of #11: Connes' semilocal trace formula for a finite set of places; Weil/Burnol/Haran local distributions `W_v`; the Bombieri–Lagarias prime-by-prime split of the Li coefficients | Connes, Selecta 1999; Connes–Consani, Selecta 2021 (archimedean place, support `⊂ [2^{-1/2}, 2^{1/2}]`); Burnol (1998–2002); Haran (1990); Bombieri–Lagarias, JNT 77 (1999) [from memory] | **y** in form: each `W_p` is written from `α_j(p)` alone | the proved part is (d): the support is below `log 2`, so the prime side is empty and DH blocks it (F4.2). The full statement is (e) (Weil/Li positivity). No per-prime positivity that adds up to a zero statement is known |

## 2. Analysis

### 2.1 Twists and invariants use only (S1)–(S3) [PROVED-lit for the statements; PROVED-here for the consequence]
KP prove all the analytic properties of the standard and nonlinear twists (rows 1–3) on `S#`. These are continuation,
the pole at `s₀`, the residue formula, and the characterisation of the spectrum by non-vanishing coefficients. The
inputs are the FE, the growth axiom and absolute convergence. The Euler product is never used.

**Consequence [PROVED-here].** Let `T` be any statement proved for all `F ∈ S#_1` from (S1)–(S3). It holds for DH, which
lies in `S#_1`. By Davenport–Heilbronn (zeros in `σ > 1`), and by Voronin and Kaczorowski–Kulas 2007 (`≍ T` zeros in
every strip `1/2 < σ₁ < σ₂ < 1`, F1.10 [PROVED-lit, from memory]), `T` cannot imply:
- any zero-free region `σ > 1 − δ` (δ > 0 fixed);
- even `N(σ,T) = o(T)`.

The same holds for O-FE, which also lies in `S#_1` and has `≍ T` zeros on `Re s = β₀`.

So the invariants `d, q, ξ, ω*` and the spectrum carry **no information about zeros**. The poles of `F(s,α)` are
located by `θ_F` and `d`, not by any zero of `F`.

One further remark. For `d = 1` and `F = L(s,χ₋₄)`, the standard twist is a finite combination of `L(s, χ ψ)` and
Hurwitz-type series with additive characters. Its pole at `s = 1` for `α ∈ Spec(F)` is the Gauss-sum residue. That is
a fact at `σ = 1`.

### 2.2 Per-prime rigidity: the one place where (S5) is used prime by prime
**Lemma L2.1 (FE-compatible local multipliers) [PROVED-here; the mechanism of Murty–Murty strong multiplicity one].**
Let `F ∈ S#` have an Euler product. Let `E` be a finite set of primes, and let
`H(s) = ∏_{p∈E} H_p(p^{-s})`, where each `H_p` is a rational function with `H_p(0) = 1`. Suppose:
- `G = F·H` satisfies an FE with the same Γ-data (possibly a different `Q` and `ω`);
- both `F` and `G` satisfy (S5) with exponent `θ < 1/2`.

Then `H ≡ 1`.

*Proof.*
1. Write `H_p(X) = ∏_i(1 − r_i X) / ∏_k(1 − s_k X)` in lowest terms. The `p`-part of `log G − log F` has coefficients
   `b(p^m) = (Σ_k s_k^m − Σ_i r_i^m)/m`.
2. (S5) for both `F` and `G` gives `|b(p^m)| ≪ p^{mθ}`. By Newton's identities and Cauchy–Hadamard (the generating
   function `log H_p` has singularities exactly at the `1/r_i` and `1/s_k`), this gives `max(|r_i|, |s_k|) ≤ p^θ`.
3. A zero or pole of `1 − r p^{-s}` has `Re s = log|r|/log p ≤ θ`. The zero and pole sets of `H` are contained in the
   union of those of the `H_p(p^{-s})` (cancellation can only remove points). So all zeros and poles of `H` lie in
   `σ ≤ θ`.
4. Dividing the two FEs gives `H(s) = c (Q′/Q)^{1−2s} \bar H(1−s)`. So the zero/pole set is symmetric under
   `σ ↦ 1 − σ`, and lies in `σ ≥ 1 − θ` as well.
5. Since `θ < 1/2 < 1 − θ`, `H` has no zeros and no poles. `H` is a product over several primes, not a rational
   function of a single `p^{-s}`, so a zero of `H_p(p^{-s})` could a priori cancel a pole of `H_q(q^{-s})`. This does not
   happen at infinitely many points:
   - every root `r` of the numerator or denominator of `H_p` gives a vertical progression
     `s = log|r|/log p + i(arg r + 2πk)/log p`, `k ∈ ℤ`, of zeros or poles of `H_p(p^{-s})` (in lowest terms, zeros and
     poles of `H_p` do not cancel among themselves);
   - two such progressions for distinct primes `p ≠ q` meet in at most one point: two common points would give
     `2π(k−k′)/log p = 2π(l−l′)/log q` with `k ≠ k′`, i.e. `log q/log p ∈ ℚ`, contradicting the ℚ-linear independence of the
     `log p`;
   - there are finitely many progressions in total, so if some `H_p` is non-constant, infinitely many points of one of its
     progressions are uncancelled zeros or poles of `H`. Contradiction.

   Hence every `H_p` is a rational function with no zeros or poles and `H_p(0) = 1`, i.e. `H_p ≡ 1`, and `H ≡ 1`. ∎

**Sharpness [PROVED-here].**
- At `θ = 1/2` the lemma fails. `G(s) = ζ(s)(1 − p^{1/2−s})` satisfies
  `Λ_G(s) = −Λ_G(1−s)` with `Λ_G = (p/π)^{s/2} Γ(s/2) G(s)`.
  - The mpmath check at `p = 3` gives `|Λ_G(s)/Λ_G(1−s) + 1| ≈ 2·10^{-31}` at `s = 0.3+2.7i`, `0.9−11.2i` and `1.7+0.4i`.
  - Its coefficients are bounded (`a(p^k) = 1 − √p`), so (S4) holds. But `b(p^m) = (1 − p^{m/2})/m`, so `θ = 1/2` exactly.
  - Its planted zeros lie *on* the critical line.
- For `θ > 1/2`, O-FE (F1 §2) is the family of multipliers `(1 − αX)(1 − βX)`, with `αβ = p` and `|α| = p^{β₀}`. The FE
  forces the root set to be invariant under `r ↦ p/\bar r`.

So within multiplicative `S#_1`, **the axiom `θ < 1/2` is exactly the condition that excludes O-FE-type controls**.

**Where it enters the classification [from memory for the published route; the logic is PROVED-here].** The route
from `S#_1` to `S_1` (row 6) goes in three steps:
1. FE structure (row 5) + EP (multiplicativity) + periodicity give `a(n)n^{iθ} = χ*(n)` for `(n,q) = 1`.
2. The primes `p \| q` remain, where `F = L(s+iθ,χ*)·H`, with `H` an FE-compatible multiplier supported on `p \| q`.
3. Lemma L2.1 gives `H ≡ 1`.

This is the *only* place in the degree-1 theory where (S5) is used at an individual prime. It is used at finitely many
primes, those dividing the conductor.

### 2.3 Does this exclusion of O-FE carry zero information? No [PROVED-here].
The exclusion is decided by a finite local computation.
- The FE-compatible multiplier `H` is an explicit rational function in `p^{-s}`.
- Its zeros lie on vertical lines `Re s = log|r|/log p`, computable from the local factor alone.
- (S5) places them in `σ ≤ θ`. The FE reflects them, and θ < 1/2 empties the set.

The zeros of the "global" part `L(s+iθ,χ*)` play no role in the proof: they are common to `F` and `G` and cancel in
`H = G/F`. Formally, let `Z_glob(F)` be the zeros of `F` that are not zeros of any local factor or multiplier. Then
`Z_glob(G) = Z_glob(F)`, whether or not GRH holds for `L(s,χ*)`.

So rigidity (Lemma L2.1, strong multiplicity one, row 6) is **blind to the zeros of `L(s,χ₋₄)`**. It says "you cannot
plant zeros through finitely many Euler factors in `S`". That is a statement about *local* zeros only, and the local
zeros of a unitary factor lie in `σ ≤ 0` trivially.

The same argument covers O8″: there `P_d` is not even self-reciprocal, so `F_d ∉ S#`, and its exclusion is also local.

### 2.4 Rows 7–10: nothing new
- **Strong multiplicity one with finitely many exceptions (row 7)** is Lemma L2.1 with `H = ∏_{p∈E} G_p/F_p`. For
  unitary `F_p, G_p`, the zeros and poles of `H` lie in `σ ≤ 0`, the FE reflects them to `σ ≥ 1`, so `H ≡ 1`. It uses
  (S5) per prime at the primes of `E`, and it has no zero content for `F`.
- **Relaxed versions (row 8)** replace the finite set `E` by averages over `p`. As F1 §2 notes, averaged statements are
  blind to a single prime. Their tools are `σ = 1` prime sums, with (b)-strength output.
- **Polynomial Euler product / KMP (row 9).** The local-shape results derive the form of `F_p` from (S4)/(S5). This is
  a Cauchy–Hadamard argument on each `p`-series, which is per prime but purely local.
  - The converse theorem for Dirichlet L-functions (KMP 2010) and the independence / unique factorisation results
    (the latter [COND SOC] where they rely on Selberg orthonormality) identify functions or factorisations.
  - None of them constrains `Z_glob`.
- **Hamburger (row 10)** uses no Euler product. Per-prime data never enters, and the output is `F = cζ`.
  - The "per-prime" versions in the literature, such as Hamburger-type theorems for `L(s,χ)` with a prescribed
    conductor (KMP 2010, [from memory]), use EP only to fix the local factors at `p \| q`, exactly as in §2.2.

### 2.5 Is a "local–global zero statement" known? No.
I know of no theorem of the form "if `F ∈ S` (degree 1) has a zero with `Re ρ ≠ 1/2`, then some individual Euler
factor `F_p` violates (S5) or unitarity" [absence: to the best of my knowledge].

*Why none is expected from this machinery.*
- In degree 1, `S_1 = {L(s+iθ,χ)}` (F1.4). The local factors of `L(s,χ₋₄)` are known exactly, and they are unitary at
  every prime.
- So the contrapositive "all `F_p` unitary ⇒ no off-line zero", restricted to `S_1`, is literally GRH for Dirichlet
  L-functions [CONJ].
- A weaker version, "unitary at every `p` ⇒ no zero in `σ > 1 − δ`", is quasi-GRH. It is of type (e) in strength.

*What is known in a "per-place" form (row 12).*
- Weil's criterion writes the explicit formula as `Σ_v W_v(f * f̃)`, with each finite `W_p` built only from
  `α_j(p)` and `log p`.
- Connes' semilocal trace formula, for a finite set `S` of places, is the natural setting for a "local → global"
  positivity.
- **Proved:** only `S = {∞}` with support in `[2^{-1/2}, 2^{1/2}]` (Connes–Consani 2021). There the prime side is empty,
  so DH is not excluded (F4.2), and the outcome is (d).
- No individual finite `W_p` has a sign on the relevant cone that is both proved and useful. The full sum is the
  criterion itself (e). (Trivially, an individual `W_p` vanishes on `f` supported in `(−log p, log p)`, since it only
  samples `f(m log p)`, `m ≥ 1`; at larger support it is `−2Σ_m Λ(p^m)Re(…)p^{−m/2}f(m log p)`, whose sign follows that of
  `f(m log p)` and is indefinite on `f = g * g̃`. So per-prime positivity is empty at small support and sign-indefinite at
  large support.)
- The Bombieri–Lagarias arithmetic formula splits the Li coefficients `λ_n` into an archimedean term and a sum over
  primes. Its individual prime terms have no sign, and `λ_n ≥ 0 ∀n` ⇔ RH. This is (e).

Finally, the Λ-side form of O-FE shows the same thing directly. A zero at `β₀` can be "explained" by one prime (O-FE,
with `Λ_G(p^m) ≍ p^{mβ₀}`) or by none (DH, O8c: the defect is spread over all primes, or the Euler product is
absent). For the genuine `L(s,χ₋₄)` the local data are fixed. So a local–global statement would have to exclude the
spread-out case, and that is exactly what the closed classes (a)–(e) cannot do.

## 3. Control check

| Result (row) | DH | O7 | O8 / O8′ / O8c | O8″ | O-FE | Beurling | Outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Invariants, standard and nonlinear twists (1–3) | **holds** (DH ∈ `S#_1`) | n/a (no FE) | n/a (no FE) | n/a (`F_d ∉ S#`) | **holds** (O-FE ∈ `S#_1`) | n/a | structural, no zero info |
| `S#_d = ∅` for `0 < d < 1`; `S#_1` structure (4–5) | holds | n/a | n/a | n/a | holds | n/a | structural |
| `S_1` classification (6) | excluded (no EP) | n/a | n/a | excluded (not in `S#`) | **excluded by (S5) at one prime** | n/a | the exclusion is local (§2.3): no zero info |
| Lemma L2.1 / strong multiplicity one (7) | n/a (no EP) | n/a | n/a (no FE) | excluded (locally) | **excluded** (`θ = β₀ > 1/2`) | n/a | no zero info |
| SMO with sparse or averaged exceptions (8) | n/a | blind | blind | blind (one prime) | blind (one prime) | blind | (b) |
| Local Euler-factor shape / KMP (9) | n/a | n/a | local check only | excluded locally | excluded locally | n/a | no zero info |
| Hamburger (10) | excluded for ζ-type FE (DH has a different FE) | n/a | n/a | n/a | n/a (its FE is not ζ-type) | n/a | identification only |
| Local–global zero statement (11) | — | — | — | — | — | — | not known; GRH-strength [CONJ] |
| Semilocal trace formula / Weil `W_v` / Li split (12) | DH passes the proved part (support `< log 2`) | — | — | — | — | — | (d) proved, (e) in full |

No row both (i) gives a zero constraint and (ii) fails for every control. The rows that exclude O-FE (6, 7, 9) do so by
a local check whose conclusion concerns only local zeros.

## 4. VERDICT
**NEGATIVE: strand L2 adds zero information beyond F1.**
- **Twists and invariants (degree, conductor, `ξ_F`, root number, spectrum, poles of `F(s,α)`)** are proved on `S#`
  from (S1)–(S3) alone. They never use (S5), and they hold for DH and O-FE. So they cannot constrain zeros, not even
  to density `o(T)` [PROVED-here, §2.1].
- **Per-prime rigidity** (Lemma L2.1 = the Murty–Murty strong multiplicity one mechanism; the `p \| q` step of the KP
  and Soundararajan classification of `S_1`) is the one place where (S5) is used **at individual primes**, and
  `θ < 1/2` is sharp for it (example `ζ(s)(1 − p^{1/2−s})`, §2.2).
  - It excludes O-FE.
  - But the exclusion is a finite local computation: the FE-compatible multiplier has zeros on explicit vertical lines,
    which (S5) plus reflection empties.
  - The global zeros cancel in `G/F`. So it gives no information on the zeros of `L(s,χ₋₄)` [PROVED-here, §2.3].
- **Relaxed strong multiplicity one, KMP local-shape / independence / converse results, and Hamburger** use averages,
  local algebra, or no Euler product at all. They have no zero content.
- **Local–global zero statement:** none is known. In degree 1 it would be GRH (or quasi-GRH) for Dirichlet L itself
  [CONJ]. The nearest per-place framework (Connes semilocal / Weil local distributions / Bombieri–Lagarias) is (d)
  where proved and (e) in full.

**Answer to the scout question for L2:** there is no known unconditional result in this machinery that uses (S5) at
every individual prime together with the FE and constrains zeros with `Re s` bounded away from 1 beyond zero density.
The quantitative unitary axiom enters, per prime, only to kill FE-compatible local multipliers. Its content is
exhausted by excluding controls of O-FE type, and it is blind to the zeros of `L(s,χ₋₄)`.
