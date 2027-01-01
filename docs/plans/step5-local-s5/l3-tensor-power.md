# Step 5 local-(S5) scout, strand L3: tensor powers, Rankin squares and amplification (NEGATIVE)

This is a theory-only scout note. It is research evidence only. It makes no Lean change and no claim toward `PickHypF`,
`ZeroFreeRe` for any `β < 1`, or GRH. Literature citations are from memory, unless stated otherwise, and the exact
constants have not been re-checked. The numbers come from `l3_check.py` (mpmath, 30 digits, uncertified floats, under 1 s).

**Labels.**
- [PROVED-lit]: a published theorem, cited with its reference.
- [PROVED-here]: a short argument given in this note.
- [HEURISTIC]: a heuristic argument, not a proof.
- [CONJ]: a conjecture.

**Outcome classes.** These are the same as in `step5-fe-euler/README.md`:
- (a) the classical region;
- (b) regions near σ = 1;
- (c) zero density;
- (d) a finite window;
- (e) statements GRH-equivalent up to ε, or type A/B/E prime-sum bounds.

**Controls.**
- O-FE: `step5-fe-euler/f1-selberg-class-converse.md` §2.
- DH, O7, O8/O8′/O8″/O8c: `step5-shifted-corr/s4-additive-controls.md` §3.
- Beurling systems: DMV/BDV.

## 0. Question

Is there a known unconditional estimate with both of the following properties?
- It uses the quantitative unitary local axiom (S5) at every individual prime, together with the FE.
- It constrains zeros with `Re s` bounded away from 1 more strongly than zero density does.

Strand L3 covers the places where per-place unitarity is genuinely used:
- tensor powers (Deligne, Weil I);
- symmetric powers and Rankin–Selberg bounds toward Ramanujan (Langlands, Serre, Luo–Rudnick–Sarnak, Kim–Sarnak);
- positivity at each prime: de la Vallée Poussin and Ingham, Kim–Shahidi, Moreno, Hoffstein–Ramakrishnan;
- amplification (Iwaniec, Duke–Friedlander–Iwaniec, Burgess).

## 1. Survey

| # | Mechanism | Where per-place unitarity enters | Direction of the inference | Output |
| --- | --- | --- | --- | --- |
| 1 | Deligne, Weil I, §3 "méthode de Rankin" [PROVED-lit, Deligne 1974, Publ. IHÉS 43] | `tr(F_x^{⊗2k}) = tr(F_x)^{2k} ≥ 0` at every closed point x (F real). The pole of `L(U,F^{⊗2k},T)` comes from `H²_c` = coinvariants, whose weight is fixed by the big monodromy | **global ⇒ local**: purity of each `F_x` | local purity. The global weights then follow from Künneth on `X^{2k}` plus Lefschetz pencils (§2.2) |
| 2 | Langlands' Sym^k trick [PROVED-lit conditional on holomorphy, Langlands 1970 "Problems…"] | local factor `∏_j(1−α_p^j β_p^{k−j} p^{−s})^{−1}`, with nonnegative log-coefficients of `Sym^k ⊗ Sym^k` | holomorphy of `L(Sym^k)` in σ > 1 ⇒ `|α_p| ≤ p^{1/k}` → Ramanujan | **(S5) as output** |
| 3 | Luo–Rudnick–Sarnak 1995/99, Kim–Sarnak 2003 (7/64), Serre's Sym^k equidistribution [PROVED-lit] | Rankin–Selberg `L(π×π̃⊗χ)` nonnegativity and pole only at s = 1. Averaging over twists | global ⇒ local: `θ ≤ 1/2 − 1/(n²+1)`, then 7/64 | bounds on local parameters; σ = 1 non-vanishing of Sym^k (Serre's criterion) |
| 4 | dVP `3+4cos+cos2`, Ingham's cosine polynomials, Stechkin, Kadiri [PROVED-lit] | `P(θ_p) ≥ 0` for unitary `e^{iθ_p} = χ(p)p^{−iγ}` at every p (F3 §1 (E)) | local + pole + Hadamard ⇒ zero-free | **(a)** |
| 5 | Rankin–Selberg/functorial positivity: Moreno, Goldfeld–Hoffstein–Lieman, Hoffstein–Ramakrishnan, Kim–Shahidi `Sym^m × Sym^n` [PROVED-lit] | nonnegative log-coefficients of isobaric sums `Π ⊠ Π̃` at every p | same as 4 | (a), and (b) (no Siegel zeros for GL(2)) |
| 6 | Amplification: Iwaniec; Duke–Friedlander–Iwaniec; Burgess 1962 [PROVED-lit] | Hecke relations and positivity of the amplified family sum; Burgess uses Weil's RH for curves over each F_p (a per-prime Deligne-type input) | subconvexity at `Re s = 1/2` | bounds on `|L(1/2+it,χ)|`. Lindelöf would give only the density hypothesis: **(c)** |

**Key structural fact [PROVED-here, elementary].** Mechanisms 1–3 run **from global analytic data to local
parameters**. The inputs are a pole or holomorphy in σ ≥ 1, the FE, and coefficient positivity. The output is (S5) or
an approximation of it.
- They **prove** the quantitative local axiom; they do not **consume** it.
- For a Dirichlet character (S5) is free: `|χ(p)| = 1`. So for degree 1 the output of 1–3 is vacuous.
- Only mechanisms 4–5 consume per-prime unitarity to constrain global zeros. They give (a), and (b) for real zeros.

## 2. Analysis

### 2.1 The χ₋₄ computation: all admissible products, and the width

Let χ = χ₋₄. It is real, so `χ^k = χ₀` (principal mod 4) for k even and `χ^k = χ` for k odd. Suppose
`L(ρ,χ) = 0` with `ρ = β₀ + iγ` and `β₀ > 1/2`.

The general product is `F(s) = ∏_k L(s + ikγ, χ^{a_k})^{m_k}`. Its log has nonnegative Dirichlet coefficients at every
`p^j` iff `Σ_k m_k Re[χ^{a_k}(p^j) p^{−ijkγ}] ≥ 0` for every p and j [PROVED-here].
- The characters `χ^{a_k}(p)` are unimodular. So with `e^{iθ} = χ(p)p^{−iγ}` and the natural choice `a_k = k`, the
  bracket is `P(jθ)` with `P(θ) = Σ_k m_k cos kθ`.
- The admissible cone is exactly the nonnegative cosine polynomials. The real parts are symmetric in ±k, so F3 §2.2
  (Fejér–Riesz) applies: no other choice of the `a_k` enlarges the cone.
- The inequality uses `|χ(p)| = 1` at every p: `P(jθ)` must be evaluated on the unit circle. For `|z| ≤ 1` this is the
  Poisson extension (F3 §1). For `|z| > 1`, which is O-FE at p, it fails (§3).

Three inputs then give the F3 §1 inequality:
- (E): `−Σ m_k Re L'/L(σ+ikγ, χ^k) ≥ 0` at `σ > 1`;
- (H): Hadamard with conductor `Q_K ≍ 4(K|γ|+2)` for the shifts up to `K = deg P`;
- (P): the pole of `L(s,χ₀) = ζ(s)(1−2^{−s})` at s = 1, coming from the k = 0 term only. For k even, k ≠ 0, the pole is
  at `1 − ikγ`, away from the real axis.

The resulting inequality is `m₁/(δ+1−β₀) ≤ m₀/δ + C·Σ_{k≥1} m_k log Q_K + O(1)`. Its output is
`β₀ ≤ 1 − c/log(|γ|+2)`, with `c ≍ (√m₁−√m₀)²/(C Σ m_k)`. The numerator is at most `(√2−1)² m₀`
(`cosPoly_width_num_le`).

Numerically (explicit-region literature, [PROVED-lit, Kadiri 2005, from memory: R ≈ 6.4 for q ≥ 3]), the width at
the first zero height (`|γ| ≈ 6.02`, q = 4) is of order `1/(6.4·log 24) ≈ 0.05`. That means β₀ ≤ ~0.95, far from
anything interior. Class **(a)**.

**Growth in K does not help [PROVED-here].** Raising the degree K of P (the "tensor power" in degree 1) has two effects:
- it cannot raise `m₁/m₀` above `2cos(π/(K+2)) < 2` (Fejér–Egerváry–Szász, [PROVED-lit]);
- it increases `log Q_K` to `≍ log(K|γ|)`.

So the width is bounded above uniformly in K and decreases once `log Q_K` grows. There is no amplification: the signal
from the zero is bounded while the noise grows with K. This is the opposite of Deligne's situation (§2.2).

### 2.2 Why the tensor-power trick works over F_q(t) and gives only (a) over Q

**Weil I, schematically** [PROVED-lit, Deligne 1974, §§3–6; Katz's Bourbaki exposé]. Let X/F_q be smooth projective,
and let α be an eigenvalue of Frobenius on `H^i(X)`. There are three steps.
1. **Local purity (the Rankin step).** Take a Lefschetz pencil `X̃ → P¹`. The vanishing-cycle sheaf F on `U ⊂ P¹` is
   real and symplectic, with big monodromy (Kazhdan–Margulis).
   - `L(U, F^{⊗2k}, T)` has nonnegative log-coefficients at every closed point x (per-place positivity).
   - It is **rational**: `det(1−FT|H¹_c)/det(1−FT|H²_c)`.
   - Its poles come only from `H²_c`, whose weight `2k·n + 2` is known from invariant theory.
   - By Landau, each local factor converges in the disc of the global one. So `|α_x|^{2k} ≤ q^{deg x (kn+1)}`, and
     letting k → ∞ gives `|α_x| ≤ q^{deg x·n/2}`.
2. **Trivial global bound with an O(1) defect.** With local purity, the Euler product over the 1-dimensional base
   converges for `|T| < q^{−(n/2+1)}`. So every eigenvalue on `H¹_c` is at most `q^{n/2+1}`. Through the pencil this
   gives weights ≤ i + 1 on `H^i(X)`.
   - This is the exact analogue of "L(s,χ) ≠ 0 for σ > 1": Re ρ ≤ 1 where 1/2 is expected.
   - The defect (+1, i.e. +1/2 per half-weight) **does not depend on dim X**.
3. **Global tensor power (Künneth).** α^{2k} is an eigenvalue on `H^{2ki}(X^{2k})`. Step 2 applied to `X^{2k}` gives
   `|α|^{2k} ≤ q^{(2ki+1)/2}`, so `|α| ≤ q^{i/2 + 1/(4k)}`. Let k → ∞, and use Poincaré duality for the lower bound.

**Transport to Q and χ₋₄ [PROVED-here for each step's status, and HEURISTIC for "no substitute"].**
- **Step 1.** This is the only step that uses positivity at every place. It proves (S5). For χ, (S5) is trivially
  true, so the step is empty.
- **Step 2.** Absolute convergence in σ > 1 gives `β₀ ≤ 1`. Adding σ = 1 non-vanishing and the dVP positivity of §2.1
  gives (a). The defect is 1/2, as in Deligne.
- **Step 3 is missing.** It needs an object `M_k` with the following properties:
  - (i) the zeros of L(M_k) contain the "k-fold products" of zeros of L(χ). In the additive normalisation this is
    `k(ρ − 1/2) + 1/2`;
  - (ii) a trivial bound with the same defect, uniform in k.

  Given such `M_k`: `k(β₀ − 1/2) + 1/2 ≤ 1`, so `β₀ ≤ 1/2 + 1/(2k)` → GRH. So (i)+(ii) is GRH-strength, and it is
  class (e) as a hypothesis.

  Over F_q(t), (i) is Künneth. It is available because the zeros of L are Frobenius eigenvalues on a
  **finite-dimensional** cohomology, i.e. L is a polynomial of bounded degree (rationality). Tensor products of
  cohomology then realise products of zeros.

  Over Q, the arithmetic tensor operations act on **Satake parameters** only: `χ ⊗ χ = χ²`, Sym^k, Rankin–Selberg.
  Their zeros bear no relation to sums of zeros of L(χ).
  - Example (`l3_check.py`): `γ₁(χ₋₄) = 6.0209…`. At `1/2 + 2iγ₁` we have `|ζ| = 1.245` and `|L(χ₋₄)| = 1.466`,
    not 0.
  - The number of zeros up to T grows like `(T/π) log(qT/2πe)`. So a putative "H¹" of L(χ) is infinite-dimensional
    (Deninger's conjectural picture [CONJ]).
  - Its "tensor power" would have a trivial-bound defect that grows with k, because the density of zeros grows. So
    even a formal Künneth loses uniformity in (ii).

  This is the L-function side of the earlier, closed obstructions:
  - **O3**: the global Frobenius of Z[i] has degree 1;
  - **O4**: a degree-scaling Frobenius exists only off the product formula (Witt vectors, F_1).

  (Both are in `step5-determinant-positivity/docs/plans/step5-determinant/round2/function-field.md` §§2–3; we do not
  redo them.) Deninger's flow and Connes–Consani scaling would supply step 3 [CONJ]. Their needed positivity is
  Weil's criterion: (e), circular.
- **Summary.** Over function fields, per-place positivity (step 1) is a lemma feeding a global amplification (step 3)
  that uses rationality. Over Q the lemma is free and the amplification is absent. What remains is step 2: (a).

### 2.3 Rankin squares and (S5) as a detector of local, not global, zeros

**Lemma L3.1 [PROVED-here].** For any finite set S of primes, `L^S(s,χ) = L(s,χ)∏_{p∈S}(1−χ(p)p^{−s})` has the same
zeros as `L(s,χ)` in σ > 0.

*Proof.* Each unitary local factor is zero-free and pole-free on σ > 0. ∎

So no statement that depends on finitely many local factors sees a zero in the strip. The zeros of L(χ) are
**global**: they are not zeros of any local factor.

(S5) at a prime p is a statement about the local factor `L_p`, namely that it is zero-free and pole-free on σ > θ.
The Rankin square detects violations of (S5) exactly when the violation is local (§3): a numerator root of modulus
`p^{β₀}` produces a local pole of the square at σ = 2β₀ > 1. For L(χ) the square is `L(s,χχ̄) = ζ(s)(1−2^{−s})`. It
contains no information about the zeros of L(χ) (F3 §2.10), so it cannot be turned into a constraint on them.

## 3. Control checks

**O-FE** (`p = 3`, `β₀ = 0.8`, planted zero at `0.8 + 2.8596i`, where `|G| = 8·10⁻³²`). The local power sums are
`c_m = χ(3)^m − α^m − β^m`, with `α = −3^{0.8}` and `β = −3^{0.2}`.

- **Per-prime positivity fails at p = 3 [PROVED-here, numerics float].** The dVP bracket
  `3 + 4Re(c_m 3^{−imt₀}) + cos(2mt₀ log 3)` at `t₀ = π/log 3` takes the values −6.6, −21.4, −55.6, −136, −328 for
  m = 1,…,5. It is about `3 − 4·3^{0.8m} − ...`, so it is negative and growing.
  - The p = 3 part of the dVP sum is −16.5 at σ = 1.001 and −12.7 at σ = 1.05. For L(χ) it is +4.39 and +4.05.
- **But it is a bounded perturbation at σ → 1⁺ [PROVED-here].** `|c_m| p^{−mσ} ≤ 3·p^{m(β₀−σ)}`, so the p-part is
  `O_p(1)` uniformly for σ ≥ 1. It is absorbed into the O(1) of the F3 §1 inequality.
  - Total dVP combination D(σ) = `−3ζ'/ζ(σ) − 4Re G'/G(σ+it₀) − Re L₀'/L₀(σ+2it₀)`: for O-FE it is 2978, 279 and
    42.5 at σ = 1.001, 1.01 and 1.05; for L(χ) it is 2999, 299 and 59.3.
  - So the (a)-argument goes through for O-FE, with a p-dependent constant, and (a) is true for O-FE: its zeros sit
    at fixed β₀ < 1.
- **The global positivity failure is in the wrong place.** D(σ) for O-FE is **negative** on about σ ∈ [1.51, 2.74]
  (float; the sign changes are located by root finding in `l3_check.py` at σ ≈ 1.5088 and 2.7438): +0.0198 at 1.5,
  −0.074 at 1.55, −0.133 at 1.6, −0.192 at 1.8, −0.154 at 2.0, −0.037 at 2.5, then +0.017 at 2.9 and +0.025 at 3.
  This is inside the half-plane of absolute convergence. For L(χ), D > 0 for all σ > 1 (2.16 at σ = 2).
  - So one non-unitary prime breaks the positivity globally. But the contradiction-producing regime of every
    dVP/Ingham argument is σ → 1⁺, where the break is O(1).
- **Rankin square.** The local series `Σ_m |c_m|² 3^{−mσ}/m` converges at σ = 1.7 (2.592). At σ = 1.6 it grows
  logarithmically (4.90, 5.59, 6.28 at M = 50, 100, 200). At σ = 1.5 and 1.1 it explodes (1.8·10⁸ and 6·10⁴⁵ at
  M = 200). For L(χ) it is bounded (≤ 0.36).
  - So the local factor of the Rankin square has a pole on Re s = 2β₀ = 1.6 > 1, and Landau's lemma detects O-FE.
  - By Lemma L3.1 and §2.3 this is detection of a **local** zero. It does not translate into a constraint on the zeros
    of L(χ₋₄), whose zeros are global.

**Other controls.**

| Control | Per-prime positivity (E) | FE / (H) | Rankin square holomorphic in σ > 1 | Outcome of §2.1 / §2.3 |
| --- | --- | --- | --- | --- |
| DH | fails (zeros in σ > 1) | holds | n/a (no Euler product) | detected, but only as "not an Euler product" |
| O7, O8, O8′, O8c | holds (`|f| ≤ 1` ⇒ Poisson extension ≥ 0) | fails | holds (`|f(p)|² ≤ 1`) | (a) holds for them. Per-prime positivity alone cannot exclude the planted fixed-β₀ zeros (O8c: complex pair, `|f| ≤ 1`) |
| O8″ | fails at p = 2 (d-bonacci numerator root) | twisted FE | pole at σ = 2β₀ at p = 2 | same as O-FE: local detection only |
| O-FE | fails at p = 3 (above) | holds exactly | pole at σ = 2β₀ | local detection only; (a) still true |
| Beurling (DMV/BDV) | holds | none | holds | (a) is sharp for them: zeros approach 1 at rate ≍ 1/log t |

O-FE violates positivity and has an FE; O8c has positivity and no FE. Excluding both at once needs "FE + unitary
Euler product at every prime". In degree 1 that characterises `L(s+iθ,χ)` [PROVED-lit, Kaczorowski–Perelli 1999;
F1]. Any theorem valid for the whole class is therefore a theorem about Dirichlet L-functions. The only known ones are
the F3 list, (a)–(e). So the combination does not create a new mechanism; it just names the target.

## 4. VERDICT

**NEGATIVE. No L3 mechanism escapes.**

1. **Deligne, Langlands, LRS/Kim–Sarnak and Serre** use per-place positivity to **prove** local unitarity (S5) from
   global pole or holomorphy data (global ⇒ local). For χ₋₄, (S5) is trivially true, so they are vacuous [PROVED-here].
2. **The global amplification in Weil I** is Künneth on `X^{2k}`, i.e. zeros as eigenvalues on finite-dimensional
   cohomology (rationality), with a dimension-independent trivial-bound defect. It has no Q-analogue.
   - The zeros of L(χ^k), Sym^k and Rankin–Selberg lifts are unrelated to sums of zeros of L(χ) (numerical example,
     §2.2).
   - A substitute satisfying (i)+(ii) is GRH-strength (e), or conjectural (Deninger, Connes–Consani) and circular.
   - This is the L-function form of the closed obstructions O3/O4.
3. **Degree-1 tensor powers (dVP/Ingham/Kim–Shahidi, §2.1)** give exactly (a), `β₀ ≤ 1 − c/log(|γ|+2)`, with `c ≈ 1/R`
   (`R ≈ 6.4`, from memory), i.e. a zero-free width `1/(R log(q|γ|)) ≈ 0.05` at the first zero height. Raising the degree K gives no gain: the signal is bounded (`m₁/m₀ < 2`) and the noise is
   `log Q_K`.
4. **O-FE does violate the per-prime positivity.** The dVP bracket is negative at every power of 3, the total dVP
   combination is negative on σ ≈ [1.51, 2.74] (float), and the Rankin-square local factor has a pole at σ = 2β₀ = 1.6.
   - But the violation is O(1) in the σ → 1⁺ regime where the arguments work.
   - It is detected only as a **local** singularity, and local factors cannot see the global zeros of L(χ₋₄)
     (Lemma L3.1).
   - So it yields no zero constraint stronger than (a).

**Answer to the scout question (L3 strand).** No known unconditional estimate in this family uses quantitative (S5)
at every prime together with the FE to constrain zeros with Re s bounded away from 1 beyond (a). Per-place unitarity is
used either to produce (S5), which is vacuous in degree 1, or as coefficient positivity at σ > 1, which gives (a). The
nearest miss is Weil I step 3, which is blocked by the absence of a Künneth formula for zeros (O3/O4).

Files:
- `docs/plans/step5-local-s5/l3-tensor-power.md` (this note);
- `docs/plans/step5-local-s5/l3_check.py` (float check, under 1 s).
