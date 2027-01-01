# Round 2: function-field transfer (Stepanov-Bombieri -> chi_{-4}) (2027-01-01)

**Verdict: FAILS.** The function-field amplifier is the Frobenius x -> x^q as a *global ring
endomorphism of degree q*. Over Q(i) the global Frobenius (Artin symbol) has degree 1, and the
degree-p power map exists only locally (mod p, on Z_p, on W(Z)), where there is no product
formula. Every substitute we looked at either loses the degree scaling (O3, new) or exists only
one prime at a time, so gluing over p <= x falls into O1. The one survivor is already in the
published proof, at the local level only.
Read-only sources: round-1 notes (`docs/plans/step5-determinant/*.md`) and `grh-compact/src/New/TwistedHecke`, `New/Curve`. No code copied.
Script: `scripts/ff_transfer.py` (venv python, < 5 s). It found no counterexample to the claims below.

## 1. Stepanov-Bombieri on the (PF)/(NZ)/(UP)/(LOW) template

Setup: curve C/F_q of genus g, q = q0^2, rational point P0, L(n) = L(nP0), N = #C(F_q).
- Take a basis u_i of L(m) whose pole orders are distinct, with **m < q0**. For v_i in L(n), put
  - f = sum u_i^{q0} v_i^q, and its "shadow" g = sum u_i^{q0} v_i, which lies in L(q0 m + n).
- At every rational P != P0 we have v_i(P)^q = v_i(P), so f(P) = g(P).
- Impose g = 0 as a function. This is (m+1-g)(n+1-g) unknowns against q0 m + n + 1 - g linear
  conditions, so a nonzero solution exists when the first number is larger.

| template | function field | role of Frobenius |
|---|---|---|
| (PF) | deg div(f) = 0: sum_{P != P0} ord_P f = pole order at P0 | none (all places finite, integral) |
| (NZ) | f = (sum u_i v_i^{q0})^{q0} != 0: the pole orders ord u_i + q0·ord v_i are distinct mod q0 because m < q0 | q0-power; F additive |
| (LOW) = gain | ord_P f >= q0 at each of the N-1 rational points, since f is a q0-th power vanishing at P | multiplicity q0 is **free**, because Hasse derivatives kill q0-th powers |
| (UP) = cost | pole order <= q0 m + q n | the main term q·n comes from v^q, exactly |
| balance | q0(N-1) <= q0 m + q n, so **N <= 1 + m + q0 n** | |

- With m = q0 - 1 and n minimal, n ~ q0 + 2g, this gives N <= q + (2g+1)√q + O(g^2).
- Script check on E: y^2 = x^3 - x over F_{p^2}, p = 3, ..., 43 inert:
  - N = (p+1)^2 exactly (E is a maximal curve, since Frob^2 = -p);
  - bound - (q+1) = 14, 20, ..., 128, so (bound - q - 1)/√q -> 3 = 2g+1;
  - gain <= cost in every case.
- Saving: there are q0 "lifts" (the multiplicity), but only about q0 m + n linear conditions, not
  q0·(m + q0 n). So the per-lift loss is ~ (2g+1), independent of q0. This is exactly the m-independent
  loss that round 1 could not get over Q(i).
- RH then follows from the rationality of Z(C,T): it has 2g roots, and |sum alpha_j^r| <= C q^{r/2}
  for all r gives |alpha_j| <= √q. That is a cheap one-sided step, and the published proof has its
  number-field analogue (Landau, `OneSidedCriterion`). **The Landau step transfers. The point count does not.**

Why neither O1 nor O2 bites in the function-field case:
- **Not O1.** f is one q0-th power with a *joint* floor: one linear condition buys multiplicity q0
  at all N points simultaneously. It is not a product of q0 separately certified factors.
- **Not O2.** The exact identity v^q = v holds pointwise on an *unknown* set, the F_q-points. The
  identity fixes the main term q·n but not N. Over Q(i), the exact identities of round 1
  (Chowla-Selberg, Nakkajima-Taguchi) are global and already contain the answer.

## 2. The ingredient with no analogue over Q(i)

Frobenius gives four properties, F1-F4. Over K = Q(i), with the primes p <= x as the "points":
- **F1 (additive).** x -> x^q is a ring endomorphism, so a q-power of a linear form is a linear
  form in q-powers, and the conditions stay linear of dimension ~ m.
  - Over Z[i], the only ring endomorphisms are id and conj (they fix or negate i).
  - z -> z^p is additive only mod p.
- **F2 (fixes every point at once, with degree q).** v^q = v on all rational points simultaneously,
  while the pole order is multiplied by q.
  - The global Frobenius at inert p is Frob_p = conj (script: z^p = conj z mod p for p = 3, 7, 11),
    and at split p it is id.
  - It is global, but it has **degree 1**: it does not scale |.|_inf or heights.
  - The degree-p map that scales heights (|x^p|_inf = |x|_inf^p) fixes residues only mod the one prime p.
  - **Split verdict: the global Frobenius has no degree, and the map with a degree is not global.**
- **F3 (free multiplicity).** In char p, order q0 at P costs one condition. Over Z[i], vanishing
  mod P^k on all residues costs degree >= k(N(P) - 1), which is linear in k.
  - Bhargava: v_P(n!_K) = sum_j floor(n/N(P)^j) <= n/(N(P)-1). Asserted in the script for N(P) = 5, 9.
  - The script also checks log n!_K = sum_k psi_K(n/k) up to n = 3000.
  - So "Stepanov over Z[i]" without Frobenius is Chebyshev/Gelfond-Schnirelman with m = 1: a
    constant factor, no saving (round 1).
- **F4 (no archimedean place).** In a function field all places are finite and degrees are
  integers, so (PF) is exact counting.
  - Over Q(i), the size side is archimedean. The main term x of psi_K(x) has to be produced
    analytically, twice and to relative precision 1/m. This is O2's escape in the published proof.
  - Nothing Frobenius-like acts at inf.

**New obstruction O3 (degree-1 global Frobenius).** Any global endomorphism of the arithmetic base
that certifies vanishing at all p <= x at once has degree 1, so the gain does not scale. Any
Frobenius of degree p is local to p. Gluing the local ones over p <= x means a product over primes
of separately certified objects, which is O1.

## 3. Candidate substitutes

| candidate | degree scaling? | global over all p <= x? | product formula? | verdict |
|---|---|---|---|---|
| Adams ops / lambda-rings | on Z: psi^p = id (degree 1) | yes, trivially | yes | **O3**. Z[i] has no Lambda-structure at all: neither id nor conj lifts Frobenius at 2 (i - i^2 = 1+i and -i - i^2 = 1-i are not in 2Z[i]; script C). |
| Borger F_1 (Lambda = descent to F_1) | psi_p scale only on W(Z) / big Witt vectors | yes on W(Z) | **no**: no heights or Riemann-Roch on W(Z), and no Spec Z x_{F_1} Spec Z surface | **O4 (new)**: Frobenius exists only where (PF)/(UP) do not. |
| p-adic Frobenius lift on Z_p[[q]], canonical lift at the CM point i, inert p | yes, locally | **no**: one p at a time | local only | Per-prime gain is fine. Summing over p means gluing a product, which is **O1**. |
| Dwork Frobenius / U_p on overconvergent forms | slope data at one p | no | no | The CM form at inert p has a_p = 0, which is local information and an identity (round-1 "iterating T_p" row): **O1/O2**. |
| Frobenius at inf (Deninger flow, Connes-Consani scaling) | conjectural | would be global | the positivity is Weil's criterion | **circular**: the needed positivity is equivalent to RH. |

**Key observation (the survivor, already used).** The published proof does use
Stepanov + Frobenius, but only locally:
- `New/TwistedHecke/RootLemma.lean`:
  - `stepanov_count`: a nonzero Φ divisible by (X - ι x)^E at every x of a local ring with q residue
    classes has E·q <= deg Φ;
  - `root_lemma`: Frobenius-twisted Levi frames.
- `FrobeniusFactors.lean`: the P^d-th power generic matrices.
- `Counting.lean`: "Frobenius amplification", citing Bombieri, Sém. Bourbaki 430.
- These bound the elementary divisors of the Frobenius-twisted Hecke operator above each inert p
  (`Columns/TwistedHeckeType.lean`: "using it once per theta lift ... costs little index").
- `Curve/KatzDivisibility.lean` adds the sharpness of Katz divisibility on the CM formal group at each p.

So the function-field mechanism is what keeps **allowedLoss(p) independent of m at each p**, inside
(UP). The **global** m-fold amplification, one object seen by every p <= x at once, still comes from
the chain of m ~ √x theta lifts, and the exact main term still comes from the Weyl-norm and
L-value computations. The transfer therefore succeeds locally and fails globally, for the reasons in §2.

## 4. Falsifiable inequality

**No candidate survives**, so there is no new inequality to test. We state the one a global
Frobenius substitute would have to satisfy; this is equivalent to a zero-free strip.

> **(FF-Q(i)).** For every large x there are q0 = q0(x) -> inf, θ < 1, and a nonzero f in Z[i] built
> *without reference to the primes*, for example as a Siegel-lemma kernel element of a "shadow" map. It
> must satisfy both
> (gain) v_P(f) >= q0 for every prime ideal P with N(P) <= x, the analogue of order q0 at every
> rational point; and
> (cost) 2 log|f|_inf = log N(f) <= q0 · (x + O(x^θ)).
> By (PF) for Z[i], sum_P v_P(f) log N(P) = log N(f). So q0·theta_K(x) <= q0·(x + O(x^θ)), which is
> theta_K(x) <= x + O(x^θ), the sign the Lean interface needs. The content sits in "(cost) without
> knowing the primes". Here f = prod_P pi_P^{q0} satisfies the bound trivially but encodes the primes
> (that is O2), and Bhargava-type constructions cost degree ~ k·N(P) per order k (that is F3).

- Through the Lean interface (`zeroFree_chi4_of_psi_le`, after theta -> psi), this is a zero-free
  strip Re s > θ'. So the statement is falsifiable but GRH-strength.
- Its m = 1 version (q0 = 1) is exactly the Bhargava/Chebyshev regime. The script shows the
  multiplicity cost grows linearly in k, with no q0 discount: F3 fails.
- No construction is known, and we do not claim one.

## Honesty
- This is a negative result. We made no Lean changes and made no claim toward `PickHypF` or GRH.
- The new obstructions are O3 (the global Frobenius has degree 1) and O4 (the degree-scaling
  Frobenius lives only off the product formula).
- The positive lesson: the Landau step and the local Frobenius loss control do transfer. The global
  joint object does not.
