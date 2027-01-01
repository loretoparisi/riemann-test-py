# E1: the Davenport–Heilbronn analytic-data barrier for PickHypF

**Status: numerical evidence / obstruction, not progress on GRH.** Script: `e1_davenport_heilbronn.py`, which writes
`e1_results.json` (about 150 s, dps 110). Test: `tests/test_step5_ct_e1.py` (5 tests, about 2 s).

## Control function

Let χ be the character mod 5 with χ(2) = i, and κ = (√(10−2√5) − 2)/(√5 − 1) = 0.2840790438… (Titchmarsh §10.25). Then

f(s) = ((1−iκ)/2) L(s,χ) + ((1+iκ)/2) L(s,χ̄) = Σ a(n) n^{−s},  a = (1, κ, −κ, −1, 0), period 5.

* **Parity and gamma factor.** χ(−1) = χ(4) = −1, so χ is odd. We checked to 1e-110 at three points that
  Λ_f(s) = (5/π)^{(s+1)/2} Γ((s+1)/2) f(s) = Λ_f(1−s), with root number +1. The even-type factor Γ(s/2) fails (ratio
  error about 1.41). So f has the **same gamma-factor shape Γ((s+1)/2) as L(s,χ₋₄)**. The conductor is 5 instead of 4.
* f is entire of order 1. Its coefficients are real, bounded and periodic, with a(1) = 1. It has **no Euler product**:
  a(2)a(3) = −κ², but a(6) = 1.
* **Normalisation.** f(1) = 0.92280187… ≠ 0, so the 1/f(1) in H_f is well defined. f is real and positive on
  [1/2, 1.05].

## Off-line zeros (the β > 1/2 ones)

We applied the argument principle to f on the rectangles 0.501 < Re s < 1.05, T₀ < Im s < T₀+10, for T₀ = 0, 10, …, 110.
The largest phase step was 0.1 rad, and |f| on the boundary was at least 1.3e-3. The counts are 0 for every rectangle
below height 80, and 1 each in [80, 90] and [110, 120]. We refined both zeros with `findroot` at dps 110 (|f(ρ)| < 3e-112):

* ρ₁ = 0.80851718245663738555… + 85.69934848537759217…·i. This is the **lowest zero with β > 1/2**, at least within
  Re s > 0.501. The full 100-digit values are in the json.
* ρ₂ = 0.650830080609737… + 114.163342730757…·i (pole line α = 0.82541504).

ρ₁ gives the pole line α* = (1+β₁)/2 = 0.90425859122831869277667598030342…, which lies in (3/4, 1). The poles of H_f are at
s₀ = (1−ρ₁)/2 = 0.0957 − 42.8497i and at its conjugate. The residue is R = −Γ(s₀)/(2f′(ρ₁)), with |Γ(s₀)|² = 1.0367e-59 and
|f′(ρ₁)| = 1.2558. So

C_f(α) = C_reg(α) + A/|α − α*| + O(1e-50),  A = |R|² = 1.6435e-60.

## Counterterm and the Pick violation

We write C_f = Q + 2W:

* Q is a double-precision Gauss–Legendre sum over |y| ≤ 60. It agrees with mpmath quadrature to 1e-14 relative at α = 0.9.
  Truncation costs about e^{−60π}.
* W is the window |y ± g/2| ≤ 10⁻³, computed in mpmath at dps 110. It uses the Taylor expansion of f at ρ₁ and the
  substitution u = |δ| tan θ, which makes the integrand smooth. The check W·(Lorentzian)⁻¹ − 1 = O(δ) passed at
  δ = 1e-6, 1e-20, −1e-40 and 1e-62.

We set Q(α*) = 0.0281037 and ε = A/Q(α*) = 5.848e-59. The nodes are given to 90 digits in the json.

| test | a − α* | b − α* | m − α* | C(a) | C(b) | C(m) | 1 − C(m)²/(C(a)C(b)) |
|---|---|---|---|---|---|---|---|
| wide | −0.01 | +0.01 + 2ε | ε | 0.0288891 | 0.0273556 | 0.0562074 | **−3.00** (violation) |
| tight | −ε | +3ε | ε | 0.0562074 | 0.0374716 | 0.0562074 | **−0.50** (violation) |
| one-sided control | +0.001 | +0.02 | 0.0105 | 0.0280273 | 0.0266418 | 0.0273191 | +4.9e-4 (passes) |
| straddle, midpoint 1e-4 off | −0.01 | +0.0102 | 1e-4 | 0.0288891 | 0.0273410 | 0.0280960 | +5.9e-4 (passes) |
| true L(s,χ mod 5), wide nodes | | | | 0.040980 | 0.039140 | 0.040027 | +1.1e-3 (passes) |

In the wide test, C(m)² − C(a)C(b) = +2.369e-3. All three values are finite, so this is an explicit instance where
PickHypF fails for f. For the wide pair (a, b), the violation needs |m − α*| < A/(√(C(a)C(b)) − Q(m)) = 2.0e-55. So β₁
must be known to at least about 56 digits to place the midpoint. We used 100 digits.

One caveat: finiteness of C(a) and C(b) assumes that no zero of f lies exactly on the lines Re w = 2a−1 or 2b−1 at some
large height. The set of α where this happens is countable, and any zero high up adds less than e^{−πg/2} to C.

*Review correction:* the exceptional set is not just the countable set of lines through zeros. C_f(α) can also be
infinite when infinitely many high zeros approach the line Re w = 2α−1 fast enough (a limsup set, possibly uncountable).
What is true, and enough, is that this set is Lebesgue-null. Since N_f(T) ≪ T log T (f is a fixed combination of two
L-functions), Borel–Cantelli gives, for a.e. α, |2α−1−β_ρ| ≥ γ_ρ^{−2} for all but finitely many zeros ρ. The local
factorisation log|f(w)| ≥ Σ_{|γ−t|<1} log|w−ρ| − O(log t) then gives |1/f| ≤ e^{O(log² t)} on that line, which
|Γ|² dominates. The violation holds on an open set of pairs (a, b), the ones with a, b near the wide nodes and
|(a+b)/2 − α*| < 2e-55. So almost every such pair is a rigorous violating triple with C(a), C(b), C(m) all finite,
up to the numerics. The specific printed nodes are finite only "almost surely", not provably.

## Barrier statement

Let 𝒜 be the class of functions D with these properties:
(i) D is entire of order 1 (or has only a pole at 1);
(ii) D(s) = Σ a(n)n^{−s} for Re s > 1, with bounded (indeed periodic) coefficients and a(1) = 1;
(iii) D has the odd functional equation with gamma factor (q/π)^{(s+1)/2}Γ((s+1)/2), |root number| = 1;
(iv) D(1) ≠ 0, and D has polynomial growth in vertical strips.

Then PickHypF, the midpoint inequality C_D((a+b)/2)² ≤ C_D(a)C_D(b) for a, b ∈ (3/4, 1) with all three values finite, is
**false** for the Davenport–Heilbronn function f ∈ 𝒜 (q = 5). So **no argument that proves PickHypF for L(s,χ) using
only (i)–(iv)** can be correct. This covers arguments that also use Gamma-decay estimates, Plancherel on the lines,
Hadamard factorisation, Phragmén–Lindelöf, or the periodicity of the coefficients, because f has all of these too. A valid
proof must use an input that f lacks: multiplicativity of the coefficients, meaning the Euler product of L(s,χ) and its
consequences (log L as a Dirichlet series over prime powers, a zero-free region near Re s = 1 derived from it, and so on).

Two further points about this barrier:

* **It cannot be avoided by restricting the nodes.** f violates PickHypF only for midpoints within about 2e-55 of α*,
  because of the factor e^{−πg/2} at g ≈ 85.7. Every test on nodes at spacing of about 1e-3 passes for f, just as it does
  for L (table, rows 3–5). A hypothetical proof of PickHypF through finite-precision or "generic node" arguments would
  therefore also "prove" it for f.
* *Review correction (scope of the barrier).* The barrier blocks only arguments that are **uniform over 𝒜**, that is,
  arguments that would apply verbatim to every conductor q. It does **not** block an argument that uses (i)–(iv) with
  q = 4 exactly. For q = 4 these data already determine the function. An odd-type FE forces odd coefficients, and an
  odd 4-periodic a with a(1) = 1 must be χ₋₄ (a(0) = a(2) = 0 and a(3) = −a(1)). Without the periodicity assumption,
  the Kaczorowski–Perelli classification of the degree-1 extended Selberg class gives the same uniqueness: odd
  parity, conductor 4, a(1) = 1 ⇒ D = L(s,χ₋₄). There is no Davenport–Heilbronn analogue at conductor 4, because it
  needs two primitive characters of the same parity mod q. The DH example therefore needs q = 5, and f does **not**
  have the same conductor as L(s,χ₋₄). So the correct conclusion is this: a valid proof must use some property that
  separates L(s,χ₋₄) from f. That can be multiplicativity (the Euler product). It can also be the exact conductor-4
  data, which by the uniqueness above carry the Euler product implicitly. The step "(i)–(iv) cannot prove PickHypF" is
  valid only with q left free.
* **It is consistent with the Lean equivalence.** The direction "off-line zero ⇒ ¬PickHypF" uses only analytic data, so
  it applies to f, and f confirms it. The barrier concerns the other direction, proving PickHypF itself.
