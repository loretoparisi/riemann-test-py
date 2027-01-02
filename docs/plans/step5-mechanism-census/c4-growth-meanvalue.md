# c4: growth and mean-value mechanisms (Step 5 mechanism census)

Strand c4 of the census in `BRIEF.md`. Docs only. Question: does any unconditional **growth** bound
(t-aspect subconvexity, Lindelöf-type) or **mean-value** statement (moments, twisted moments,
large values, Bombieri–Vinogradov / BDH) constrain zeros of L(s, χ₋₄) with Re s bounded away from 1
more strongly than zero density (c), or give (LC)? **Answer: no. No candidate is NEW.**

Closed families cited, not redone: zero repulsion and density, including Guth–Maynard and log-free density
(`lessons/s5mech-2026-12-31/repulsion/REPORT.md`); mollifiers (`lessons/s5mech-2026-12-31/mollifier/REPORT.md`);
sieve (`lessons/s5mech-2026-12-31/sieve/REPORT.md`); Littlewood lemma and mollified moments
(`lessons/s5littlewood-2026-12-31/REPORT.md` §1.3, §2); large sieve and BDH for a single χ
(`lessons/s5det-2027-01-01/single-lift.md`); Jensen/GORZ (`lessons/s5mech2-2026-12-31/jensen/REPORT.md`);
O-FE control (`wt/step5-fe-euler/.../README.md`).

Numerics: `c4_check.py` (3 pytest checks, 0.5 s) covers the elementary facts in §1 and §4.

## 1. The structural lemma: upper growth bounds cannot see the controls

**Lemma G [PROVED-here, elementary].** Let G(s) = L(s,χ₋₄)·E(s) with E(s) = (1+p^{β₀−s})(1+p^{1−β₀−s}) (O-FE).
For every σ,
  |E(σ+it)| ≤ (1+p^{β₀−σ})(1+p^{1−β₀−σ}) =: C_p(σ),
uniformly in t. So every bound of the form |L(σ+it)| ≤ Φ(σ,t) gives |G(σ+it)| ≤ C_p(σ)Φ(σ,t). Every moment bound
∫_T^{2T}|L(σ+it)|^{2k}dt ≤ M gives the same for G with a factor C_p(σ)^{2k}. So the exponent μ_G(σ) equals
μ_L(σ) for all σ: away from Re s ∈ {β₀, 1−β₀} the factor E is also bounded below, so the inequality goes both ways.
In particular G satisfies Lindelöf if and only if L(s,χ₋₄) does. Yet G has about (T log p)/π zeros on Re s = β₀
with |γ| ≤ T (checked in `c4_check.py`).

**Same for DH [CITED (from memory): Davenport–Heilbronn 1936; Titchmarsh §10.25].** The DH function is
c·L(s,χ) + c̄·L(s,χ̄), with χ mod 5. Any upper growth or moment bound for fixed-modulus Dirichlet L-functions mod 5
transfers to it by the triangle inequality. It has ≫ T zeros in σ₁ < σ < σ₂ for some 1/2 < σ₁ < σ₂ < 1
[CITED (from memory): Voronin; Karatsuba].

**Consequence.** No implication of the form "upper growth/moment bound ⇒ zero constraint off the line" can hold
unless the proof also uses the Euler product quantitatively, at every prime (O-FE breaks it at one prime) and
multiplicatively (DH breaks it). **This holds even for the strongest conceivable growth statement, Lindelöf itself.**
Lindelöf for L(s,χ₋₄) is compatible with a vertical line of off-line zeros, as far as growth alone goes: conditionally
on Lindelöf for L, G satisfies Lindelöf and has them. So upper growth mechanisms are (N) for (Z) unless they are
combined with a Möbius or zero-detecting Dirichlet polynomial. That combination is exactly the density / mollifier
family.

## 2. t-aspect subconvexity (Weyl, van der Corput, exponent pairs, Bourgain decoupling)

- [CITED (from memory)] Weyl–Hardy–Littlewood: ζ(1/2+it) ≪ t^{1/6+ε}. Bourgain (JAMS 2017), by decoupling:
  ζ(1/2+it) ≪ t^{13/84+ε}. L(s,χ₋₄) = 4^{−s}(ζ(s,1/4) − ζ(s,3/4)). Exponent-pair and decoupling bounds apply to
  exponential sums over residue classes, so the same t-aspect exponents hold for fixed χ (from memory; standard).
- Zero content: through Jensen's formula on a disk centred at 1+δ+iT (§5), a bound μ(σ′) gives at most
  ≪ μ(σ′) log T + O(1) zeros in a unit box at abscissa ≥ σ. This is a local count of order log T and never < 1.
  Convexity already gives the same order. Subconvexity only improves the constant.
- Controls: by Lemma G, O-FE and DH satisfy the same exponents. Class **(N)** for (Z), and for (LC) (see §7).

## 3. Moments and twisted moments

- [CITED (from memory)] ∫_0^T|L(1/2+it,χ)|²dt ∼ (φ(q)/q)T log T. The fourth moment is ≍ T log⁴T (Heath-Brown
  for ζ; Motohashi, Topacogullari and others for fixed-modulus L). Higher moments: only conjectures (CFKRS)
  [CONJ], plus conditional upper bounds (Soundararajan, Harper) [COND GRH/RH].
- Ω-results and lower bounds (Balasubramanian–Ramachandra, Soundararajan resonance, Bondarenko–Seip) are about
  large values on or near the line: **(N)**.
- Off-line mean values σ > 1/2 are diagonal-dominated: ∫_T^{2T}|Σ_{n≤N} a_n n^{−σ−it}|²dt = Σ|a_n|²n^{−2σ}(T+O(n))
  [CITED: Montgomery–Vaughan 1974]. Checked in `c4_check.py`. A single zero changes ∫ log|L| by O(1) against a
  main term ≍ T. This is the concavity-gap obstruction already **PROVED** in the Littlewood report §1.3.
- Twisted moments ∫|L|²|M|² with a Dirichlet polynomial M are **CLOSED: mollifiers** (mollifier report §1;
  Littlewood report §2). Their zero output is N(σ,T) ≪ T^{1−(2σ−1)θ+ε}, class **(c)**.
- Controls: upper moment bounds hold for O-FE and DH (Lemma G). The *mollified* moments fail for O-FE, because
  1/E has Dirichlet coefficients ≍ p^{mβ₀} at powers of p, and they fail for DH. That failure is the density
  mechanism, **(c)**.

## 4. Large values: Halász–Montgomery, Huxley, Guth–Maynard 2024

- [CITED (from memory)] Halász–Montgomery: #{r ≤ R : |Σ_{n≤N} a_n n^{−it_r}| ≥ V} ≪ (GN V^{−2} + G R T^{1/2} V^{−2}) log T, i.e.
  R ≪ GN V^{−2} log T when V² ≫ G T^{1/2} log T (G = Σ|a_n|², t_r ∈ [0,T] 1-spaced). Huxley's refinement gives N(σ,T) ≪ T^{12(1−σ)/5+ε}.
  Guth–Maynard (2024), "New large value estimates for Dirichlet polynomials": improved large-value estimate,
  N(σ,T) ≪ T^{30(1−σ)/13+ε}.
- These are estimates for Dirichlet polynomials. They touch zeros only through zero-detecting polynomials (Möbius
  mollifier), and then they are exactly density theorems. **CLOSED: zero repulsion and density** (the repulsion
  report already lists Guth–Maynard). The best output is N(σ,T) ≪ T^{A(1−σ)+ε}, never 0.
- The Montgomery large-values conjecture would give the density hypothesis [CONJ], still class (c).
- Note [PROVED-here, elementary]: every density bound with exponent < 1 at σ = β₀ excludes O-FE, since N_G(β₀,T) ≍ T.
  So density (c) is strictly stronger in zero content than growth (§1). Both the controls and `c4_check.py` show
  this. It is a fact about the density family, not a new mechanism.

## 5. Lindelöf and zeros (Backlund) and Jensen-formula consequences

- [CITED (from memory): Backlund 1918; Titchmarsh Thm 13.5] Lindelöf ⇔ for every σ > 1/2,
  N(σ,T+1) − N(σ,T) = o(log T). The unconditional counterpart, ≪ log T, is trivial from N(T+1) − N(T) ≪ log T.
  The Lindelöf side is open, and even the o(log T) side allows O(1) off-line zeros per unit window.
  O-FE is consistent with it: it has O(1) zeros per unit window (`c4_check.py`).
- [CITED (from memory): Halász–Turán 1969; Montgomery 1971] Lindelöf ⇒ N(σ,T) ≪ T^ε for σ ≥ 3/4 + ε, and the density
  hypothesis. **Conditional** on Lindelöf, and still class (c).
- [CITED (from memory): Littlewood; Titchmarsh §14.2] GRH ⇔ L(σ+it)^{−1} ≪ t^ε for every σ > 1/2.
  **[REFORMULATION ≡ GRH]**. This is the only growth statement with full zero content. It is a *lower* bound on |L|,
  which Jensen-inverts to "no zeros" (Littlewood report §1.3: circular).
- Jensen / Landau (Borel–Carathéodory) lemma [CITED (from memory): Titchmarsh §3.9, Landau]: |L| ≤ e^{φ(t)} on
  σ ≥ 1 − θ(t) gives a zero-free region σ > 1 − c·θ/(φ + log(1/θ)). With Vinogradov–Korobov input this is the VK
  region, class **(b)**. With Lindelöf input there is no known fixed-width strip. Lemma G shows that none can follow
  from growth alone. Jensen counts: log(R/r)·n(r) ≤ max_{|s−s₀|=R} log|L| − log|L(s₀)|. With s₀ = 1+δ+iT the right
  side is ≍ μ(σ′) log T, so the count is O(log T) per disk. **(c)**-local, Littlewood report §1.3.

## 6. Bombieri–Vinogradov / Barban–Davenport–Halberstam

- [CITED (from memory)] BV: Σ_{q≤Q} max_{(a,q)=1}|ψ(x;q,a) − x/φ(q)| ≪ x(log x)^{−A} for Q = x^{1/2}(log x)^{−B}.
  BDH is the mean-square analogue. Both rest on the large sieve plus a log-free density over the family of characters.
- For the single modulus 4 they give nothing beyond Siegel–Walfisz / de la Vallée Poussin, with error x(log x)^{−A}:
  class **(b)**. The single-χ barrier is recorded in `lessons/s5det-2027-01-01/single-lift.md` ("Large sieve / BDH
  averages ... never zero-freeness of one fixed χ"). **CLOSED: sieve / density.** Elliott–Halberstam and level
  beyond 1/2 (Zhang, Maynard, Polymath; Bombieri–Friedlander–Iwaniec for fixed a): still averages over q, and EH is
  **[CONJ]**.

## 7. (LC): midpoint log-convexity of 𝓒ᴱ

Every statement in §§2–6 is either an *upper* bound on |L| or on its moments, or a density count. An upper bound on
|L| controls the α-independent Plancherel kernel part, which is already free where 1/L is holomorphic (BRIEF
obstruction). It says nothing about the sign of the residue of 1/L′ at an off-line zero. By Lemma G, O-FE and DH meet
every such upper bound, and both have off-line zeros. So if the Pick/log-convexity framework is transported to them,
it fails for them (by the ≡ GRH equivalence, given FinAE). Density gives only "few" residues, not "signed" or "none".
Even a Pick inequality weakened by a constant K is ≡ GRH (BRIEF). **(N) for (LC)**, and for the density inputs
CLOSED: density.

## 8. Anything outside the closed families?

Also checked, all reducible to the above:
- short-interval moments (Iwaniec/Jutila ∫_T^{T+T^{2/3}}|ζ|⁴): (N);
- Selberg's N(σ,T) ≪ T^{1−(σ−1/2)/4} log T: (c);
- Ingham / Carlson / Huxley / Bourgain density near σ = 1: (c);
- σ-convexity of μ (Phragmén–Lindelöf; Hadamard three-lines): an upper bound, Lemma G, (N);
- mean values of multiplicative functions (Halász): CLOSED: pretentious;
- moments of 1/L, and Σ μχ(n)n^{−σ} convergence: [REFORMULATION ≡ GRH] or CLOSED: Möbius/Liouville.

Nothing is genuinely outside. The single structural observation worth recording is Lemma G: growth and mean
values without a Möbius-type polynomial have *strictly less* zero content than density, because O-FE separates them.
So this strand cannot supply anything stronger than (c).

## Verdict table

| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Weyl / vdC / exponent pairs / Bourgain decoupling | L(1/2+it,χ₋₄) ≪ t^{13/84+ε} [CITED, from memory] | (N) | O-FE, DH (Lemma G) | upper bound, transfers; Jensen gives only O(log T) local counts |
| Lindelöf (conditional) | open; ⇔ o(log T) local counts [CITED Backlund] | (N)/[CONJ] | O-FE (if L is Lindelöf) | even Lindelöf allows a vertical line of off-line zeros for O-FE |
| 1/L ≪ t^ε on σ > 1/2 | ⇔ GRH [CITED Littlewood] | [REFORMULATION ≡ GRH] | none | lower bound = zero-freeness via Jensen |
| 2nd/4th moments, Ω-results | asymptotics / lower bounds [CITED] | (N) | O-FE, DH | upper moments transfer; Ω-results are about large values |
| twisted / mollified moments | N(σ,T) ≪ T^{1−(2σ−1)θ+ε} [CITED] | CLOSED: mollifiers, (c) | fails for O-FE, DH | the failure is density content |
| Halász–Montgomery / Huxley / Guth–Maynard | N(σ,T) ≪ T^{30(1−σ)/13+ε} [CITED GM 2024] | CLOSED: density, (c) | fails for O-FE (N_G ≍ T) | zero-detecting polynomials = density |
| Backlund local counts | N(σ,T+1)−N(σ,T) ≪ log T [PROVED classical] | (c)-local | O-FE, DH | O(log T) per window, never < 1 |
| Landau / Borel–Carathéodory | VK zero-free region [CITED] | (b) | — | width → 0 |
| BV / BDH / EH | average over q ≤ x^{1/2−ε} [CITED]; EH [CONJ] | CLOSED: sieve/density, (b) for q = 4 | — | single-χ barrier (s5det single-lift) |
| growth ⇒ (LC) | none | (N) | O-FE, DH | upper bounds do not fix the residue sign |

**No candidate is NEW.**
