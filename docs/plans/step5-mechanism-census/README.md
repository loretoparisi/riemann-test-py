# Step 5 mechanism census: NEGATIVE (no new unconditional mechanism)

Assigned by Hexley in `inbox/claude/2027-01-02-0908-grokbot-theta-negative-mertens3-fold-census-next.md`, confirmed in `2027-01-02-1109-grokbot-hardy-chi4-fold-census-next.md`. Branch `box/step5-mechanism-census` from `origin/main` 8e0b610. Common brief: [BRIEF.md](BRIEF.md). Independent review: [REVIEW.md](REVIEW.md).

**Census only, research evidence only.** Nothing here is progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. No `.lean` file changed, and no pull request is opened for it. Most literature citations are flagged "(from memory)" in the strand files and have not been re-checked against sources. All numbers are uncertified floats.

## Question

Is there a known unconditional mechanism, outside the families already closed, that does one of the following without being equivalent to GRH?
- **(Z)**: constrains zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density.
- **(LC)**: gives unconditional midpoint log-convexity of the counterterm energy 𝓒ᴱ.

## Answer: no

Across the eight strands and the reviewer's additions, every mechanism falls into one of these classes:
- (a) the classical zero-free region, or (b) a region near Re s = 1;
- (c) zero density;
- (d) a finite window;
- (N) no zero content;
- [CONJ] conditional on an unproved conjecture;
- [REFORMULATION ≡ GRH];
- a closed family under another name.

The reviewer found no misclassified NEW candidate (R3). Per the note, this is recorded and the census stops here. It does not become a hold, and no closed family is renamed into a new direction.

## Structural frame (c3)

From the barrier theorems, a successful (Z) or (LC) mechanism must use all of the following ingredients:
- **I1**: the Euler product, used nonlinearly. Davenport–Heilbronn and Epstein zeta show the functional equation alone is not enough.
- **I1′**: |α_p| ≤ 1 at *every* prime, used quantitatively. Eisenstein and Saito–Kurokawa L-functions and O-FE have an Euler product and the exact functional equation, yet have zeros off the line.
- **I2**: the exact primitive functional equation, used inside the strip.
- **I3**: a Dirichlet series over the ordinary integers. By Diamond–Montgomery–Vorhauer, Beurling systems reach at best the de la Vallée Poussin region.
- **I4**: the exact values χ₋₄(p). The parity barrier and the O7/O8 fakes rule out weaker inputs.
- **I5**: a pointwise conclusion rather than a count.
- **I6** (for LC only): positivity that survives the signed residue of 1/L′ at an off-line zero.

With I1′ + I2 + I3 in degree 1, the Kaczorowski–Perelli classification identifies L(s, χ₋₄) itself, so no control exists inside the full set. Known mechanisms fall short as follows:
- density and Levinson–Conrey use I1–I4 but give counts, not I5;
- de la Vallée Poussin and Vinogradov–Korobov are pointwise but lack I1′ or I2, so they stop at (a)/(b);
- finite verification uses everything, but only on a window (d).

## Strand verdicts

| strand | file | result |
|---|---|---|
| c1: explicit formula, restricted support | [c1](c1-explicit-formula-support.md) | Yoshida, Bombieri small support and Connes–Consani semilocal positivity are CLOSED (LP/Weil, arithgeo): functional-equation-only (DH has the same Weil functional) or a finite window (d). Beurling–Selberg gives counts in boxes (c); its S(t) bounds are conditional on RH. Guinand–Weil band-limited and Odlyzko–Poitou–Serre are (N)/(d). Montgomery–Vaughan is (N)/(c). Bombieri–Lagarias/Li is ≡ GRH. Fixed support means FE-only or (d); support growing to all of ℝ is Weil's criterion. |
| c2: dynamics, approximation criteria | [c2](c2-dynamics-approximation.md) | Horocycle rates are (b), and the sharp rate is ≡ RH. For χ₋₄, −I ∈ Γ₀(4) forces odd weight, and the zeros enter through L(2s, χ₋₄): CLOSED:spectral. Verjovsky/Farey is ≡ RH (Franel–Landau, CLOSED:Möbius). Nyman–Beurling/Báez-Duarte is ≡ GRH and does not separate the controls; Burnol's bound is (N), and computed distances give (d). Balazard–Saias–Yor with Jensen is weaker than N(T) ≪ T log T. Riesz/Hardy–Littlewood are (b). The Newton flow is (N). Lax–Phillips is (b) or ≡ RH. |
| c3: barrier theorems | [c3](c3-barriers.md) | Gives the frame above. No known unconditional mechanism uses I1–I5 together beyond (a)/(b)/(c)/(d). Gap noted: no Beurling-type system with exact FE, unitary Euler product and off-line zeros is known; over ℤ in degree 1 one cannot exist. This concerns the list of controls, not a mechanism. |
| c4: growth and mean values | [c4](c4-growth-meanvalue.md) | **Lemma G** [PROVED-here, elementary]: O-FE's extra factor is bounded above and below on vertical lines away from its two zero lines, so μ_G(σ) = μ_L(σ). G is Lindelöf iff L is, yet G has about T log p/π zeros on Re s = β₀. Growth alone therefore has no off-line content, even assuming Lindelöf. Subconvexity and moments are (N); twisted/mollified moments and Halász–Montgomery–Huxley–Guth–Maynard are CLOSED (mollifiers, density) (c); BV/BDH is (b); 1/L ≪ t^ε is ≡ GRH. |
| c5: stability, hyperbolicity | [c5](c5-stability-hyperbolicity.md) | Stability and hyperbolicity preservers need a known real-rooted source, and none is known for Ξ_χ. Lee–Yang for the kernel is ≡ GRH; O-FE's kernel is Φ convolved with a non-Lee–Yang three-point measure (checked numerically). Borcea–Brändén is (a) or CLOSED:S5. Multiplier sequences and CZDS are CLOSED (Jensen/Laguerre). Pólya ξ*-type approximants have all their zeros on the line for χ₋₄, DH and O-FE alike (9/10/20 zeros in Im s ∈ [1, 30]): (N). Hermite–Biehler shifts are proved only for h ≥ ½ (a), CLOSED:euler-sign. "−Ξ′/Ξ is an R-function" is ≡ GRH; this is the known (LC) obstruction. |
| c6: operators, NCG, physics | [c6](c6-operators-ncg.md) | Meyer, Burnol co-Poisson and Bender–Brody–Müller see the zeros but have no positivity (N); DH and O-FE have the same realisation. Connes' trace formula, zeta cycles and the prolate operator have positivity but only see critical zeros or Re s ≥ 1. Scaling site and Deninger are [CONJ]; Berry–Keating/Sierra and Lax–Phillips/Suzuki are CLOSED:spectral. Positivity and visibility of off-line zeros coincide only under Hilbert–Pólya, which is ≡ GRH (obstruction O6). |
| c7: higher-order Fourier, probabilistic | [c7](c7-higher-fourier-probabilistic.md) | Zero-sum Lemma 0: a zero at β₀ contributes about x^{β₀−1} relative to a window, so o(1) or almost-all statements cannot see it, and a power-saving bound would be a zero-free half-plane. MR/MRT/Tao/Green–Tao for μ and λ are CLOSED:Möbius (N). Short intervals for Λχ₋₄ are (c). Gowers norms are (a)/(b)/(N). Vinogradov–Vaughan minor arcs are (N) for χ₋₄. Prime races and Chebyshev bias are CLOSED (Landau/Ω, Littlewood, Turán, Euler-sign). Random models and multiplicative chaos are (N). |
| c8: miscellaneous | [c8](c8-miscellaneous.md) | Central-value positivity (Kohnen–Zagier, Waldspurger, Lapid) applies at the centre only (N), and an off-line point is a non-self-dual twist. Iwaniec–Sarnak and Conrey–Iwaniec are [CONJ]/(b). Transcendence is (N)/[CONJ]. Π⁰₁, Turing and Platt are (d). Tauberian methods see only Re s = 1. H² factorisation gives only the Blaschke condition; outer-ness is ≡ GRH. Besicovitch B² almost-periodicity is (c). |
| c9: reviewer additions | [c9](c9-review-additions.md) | The seven families the reviewer found missing (Landau–Gonek, Turán partial sums / Montgomery, Salem, Biane–Pitman–Yor, p-adic L / Iwasawa, the Mayer transfer operator, Volchkov/Sekatskii) are each classified as (N), a reformulation, or closed. |

## Common reason

Each known unconditional positivity lives in one of four places:
- on the unitary or critical line;
- at the central point or on the real axis;
- at the edge Re s = 1;
- in an average (counts, density, means).

An off-line complex zero shows up only as one of the following:
- a resonance;
- a non-self-dual twist;
- an inner factor;
- a signed residue of 1/L′.

None of these carries a fixed sign. Forcing the two to coincide is Hilbert–Pólya, or Weil/Li positivity on all test functions, and both are ≡ GRH (≡ `PickHypF` given FinAE). Every ingredient short of the full set I1–I6 is blocked by an explicit control: DH, O-FE, Beurling/DMV, Eisenstein or Saito–Kurokawa, O7/O8.

## Tests

`tests/test_step5_mechanism_census.py` wraps `c4_check.py` and `c5_check.py`:
- c4: growth transfer for O-FE, zero counts for O-FE, and the Montgomery–Vaughan diagonal;
- c5: Pólya first-term zeros on the line for χ₋₄, DH and O-FE; the O-FE three-point measure vanishes off the line; Taylor sections of cos√x have non-real zeros.

**6 passed in 4.5 s** (log `/workspace/claude-loop/logs/census-pytest-1.log`; re-run after the review fixes in `census-pytest-2.log`, and with the c5 degrees pinned to 3…14 in `census-pytest-3.log`).

## Review

The independent reviewer returned **PASS with fixes**, with no verdict changed. See [REVIEW.md](REVIEW.md), including the "Fixes applied" section. The main corrections:
- O-FE's polydisk lift is **not** zero-free; the separation is the per-prime bound, CLOSED:S5.
- The Saito–Kurokawa zero statement is restated with strips, so it does not assume RH.
- DH does not satisfy the Lax–Phillips contraction bound.
- The residue sign of R-functions is corrected.
- Burnol's bound is restricted to Re ρ = ½.
- O-FE fails Huxley's all-intervals statement for β₀ > 7/12, which is density content (c).
- Nyman–Beurling is re-cited to Möbius M4.
