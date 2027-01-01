# Step 5 scout F3: automorphic and arithmetic inputs that use the Euler product and the FE together (NEGATIVE)

This is a theory-only scout note for the FE+Euler strand (branch `box/step5-fe-euler`). It is research evidence only.
It has no Lean change, no PR and no progress on `PickHypF` or GRH.

**Labels.** [PROVED-lit] means a published theorem, cited from memory unless stated otherwise; the exact constants and
hypotheses have not been re-checked. [PROVED-here] means a short argument given in this note. [COND] means conditional,
and [CONJ] means conjectural.

**Outcome classes** (as in `step5-pretentious/README.md`):
- (a) the classical region `1 − c/log(q(|t|+2))`, or Landau–Page;
- (b) regions near `Re s = 1` (Vinogradov–Korobov, Deuring–Heilbronn, Siegel), or statements about real or exceptional
  zeros only;
- (c) zero density;
- (d) a finite certified window;
- (e) equivalent to GRH up to ε, or a type A/B/E one-sided bound.

**Question.** Is there a known unconditional estimate that uses both the unitary Euler product and the FE of `L(s,χ)`
(or of its Rankin–Selberg or symmetric-power lifts), gives a power saving on the Λ/μ side, constrains zeros with
`Re s ≤ β < 1`, and fails for DH, O7, O8/O8′/O8″/O8c and Beurling systems?

## 1. The common mechanism, and why the width is ≍ 1/log(q(|γ|+2))

Every local-positivity argument below has the same three inputs:
- **(E) Euler positivity at `σ > 1`.** This is a nonnegative cosine polynomial `P(θ) = Σ_k a_k cos kθ`, applied
  prime by prime. For unitary Satake parameters `χ(p)p^{−it} = e^{iθ_p}` it gives
  `Σ_k a_k · (−Re L'/L)(σ + ikt, χ^k) = Σ_n Λ(n) n^{−σ} P(θ_n) ≥ 0`.
  The same holds for any `|f(p)| ≤ 1`: for `|z| < 1`, `Σ_k a_k Re z^k` is the Poisson (harmonic) extension of `P` to the
  disc, hence ≥ 0, and `|z| = 1` is `P` itself.
- **(H) Hadamard and FE.** For primitive `L` of conductor `q`, with `Q = q(|t|+2)`:
  `−Re L'/L(s) = ½ log Q − Σ_ρ Re 1/(s−ρ) + O(1)`, and `Re 1/(s−ρ) ≥ 0` for `Re s > Re ρ`.
  This is the only place the FE (the Γ-factor, order 1, and the conductor) enters.
- **(P) The pole.** `−ζ'/ζ(σ) = 1/(σ−1) + O(1)`.

Keep one zero `ρ = β + iγ` and discard the rest. With `σ = 1 + δ` and `η = 1 − β` this gives
`a₁/(δ+η) ≤ a₀/δ + C log Q`. Optimising over δ, this is a contradiction exactly when
`η < (√a₁ − √a₀)²/(C log Q)` (`posWidth_width`, `PositivityWidth.lean`).

**Numerator bound (Lean, 0 sorry).** `cosPoly_width_num_le` (in `step5-shifted-corr/lean/RiemannLab/CosPolyCoeff.lean`,
§19 of `step5-arith-input-candidates.md`) gives `(√a₁ − √a₀)² ≤ (√2 − 1)² a₀ ≈ 0.1716 a₀` for every nonnegative cosine
polynomial of any degree. The sharp Fejér–Egerváry–Szász version (`a₁ ≤ 2a₀ cos(π/(n+2))`) is not formalised.

So the width is (bounded numerator) / (bound for the discarded log-derivative). The `log Q` is intrinsic to this scheme, for three
reasons (1 and 2 elementary [PROVED-here]; the conclusion of 3 is a heuristic about the scheme, not a theorem):
1. **Only `σ > 1` is usable.** (E) is coefficientwise positivity, so it holds only where the Dirichlet series converges.
   By Landau's lemma the positive series has its real singularity at `σ = 1` (the pole (P)), so it cannot be continued
   with its sign into the strip.
2. **Fixed `σ`: a Poisson-kernel zero count with `O(1)` error.** At fixed `σ₀ > 1`, (E) gives only `|L'/L| ≤ |ζ'/ζ(σ₀)|`.
   Combined with (H) this is `Σ_ρ Re 1/(σ₀+it−ρ) = ½ log Q + O_{σ₀}(1)`. Moving a single zero from `β = ½` to
   `β = 0.9` changes the left side by `O(1)`, which the error absorbs. Fixed `σ₀` therefore sees zero counts, never the
   position of one zero.
3. **`σ → 1`: a signal bounded by the numerator, against noise `log Q`.** The zero's signal `a₁/(δ+η)` beats the pole's
   `a₀/δ` by at most the factor `a₁/a₀ ≤ 2`. The discarded sum `Σ_{ρ'≠ρ} Re 1/(s−ρ')` is `≍ log Q`, because the zeros
   near height `t` have density `(1/2π) log Q`.
   - Replacing `C log Q` by a sharper bound `B(Q)` for `|L'/L(1+δ+it)|` gives width `≍ 1/B(Q)`. This is exactly how the
     Vinogradov–Korobov regions arise, with `B = (log t)^{2/3}(log log t)^{1/3}`: outcome (b).
   - Even under GRH, `L'/L(1+it) = Ω(log log t)` [PROVED-lit, from memory], so the method would give width
     `≍ 1/log log t`, not a fixed strip.
   - A fixed strip `Re s > β` needs `B = O_β(1)`, which is false. So this local Euler-product positivity scheme
     should not give a fixed strip, whatever the quality of its input [heuristic about the scheme, not PROVED].

**Controls for the mechanism.**
- **DH.** (H) holds. (E) fails, since DH has zeros in `σ > 1` [PROVED-lit, Davenport–Heilbronn 1936] and
  `≫ T` zeros in every strip `½ < σ₁ < σ < σ₂ < 1` [PROVED-lit, Voronin; from memory]. So every argument that uses (E)
  fails for DH, as required.
- **O7, O8, O8′, O8c.** They satisfy (E) and (P), but not (H) globally. The conclusion (a) is still **true** for them,
  because their planted zeros sit at a fixed `β₀ < 1`, inside any region of width `c/log Q`. So the controls do not
  refute (a). Rather, (a) is too weak to see them. This confirms that nothing of type (a) can constrain a fixed `β`.
- **Beurling (DMV 2006).** There are systems with an Euler product and `N(x) = cx + O(x^θ)` whose zeros approach 1 at
  rate `≍ 1/log t` [PROVED-lit, Diamond–Montgomery–Vorhauer]. So (E)+(P) plus growth gives exactly (a), and that is
  sharp. Adding the FE only improves the constant in `log Q`.

## 2. Strand-by-strand

### 2.1 de la Vallée Poussin / Mertens `3 + 4cos θ + cos 2θ`, and explicit versions
- **What is proved** [PROVED-lit]: Mertens' inequality `ζ(σ)³|ζ(σ+it)|⁴|ζ(σ+2it)| ≥ 1`, and its Dirichlet analogue.
  Explicit regions use Stechkin's and Kadiri's refinements: `R ≈ 5.56` for ζ (Mossinghoff–Trudgian 2015,
  Mossinghoff–Trudgian–Yang 2024), and `R ≈ 5.60`–`6.4` for Dirichlet L (Kadiri 2005/2018, McCurley). All from memory.
- **Ingredients:** (E)+(H)+(P).
- **Class:** (a). The project already has the effective uniform version (§10).
- **Controls:** fails for DH (good); consistent with O7/O8/O8c/Beurling. **Does not escape.**

### 2.2 Rankin–Selberg positivity (Moreno, Jacquet–Shalika, Shahidi, Hoffstein–Ramakrishnan, Goldfeld–Hoffstein–Lieman, Sarnak)
- **What is proved** [PROVED-lit, from memory]:
  - nonvanishing of `L(s,π)` on `Re s = 1` for cuspidal π on GL(n) (Jacquet–Shalika 1976, Shahidi 1981);
  - an analytic proof with zero-free regions for Rankin–Selberg L (Moreno 1977, 1985);
  - no Siegel zeros for `L(s, sym² f)` (Goldfeld–Hoffstein–Lieman 1994);
  - no Siegel zeros for GL(2) cusp forms, and for some GL(3) (Hoffstein–Ramakrishnan 1995);
  - effective `|ζ(1+it)|`, `|L(1+it,π)| ≫ (log|t|)^{−A}` or `|t|^{−N}` (Sarnak 2004, via Eisenstein series and
    Maass–Selberg; Gelbart–Lapid 2006; Brumley 2006);
  - standard and Siegel-type regions for `L(s, π×π')` (Humphries–Thorner, about 2022).
- **Ingredients:** an auxiliary `D(s) = L(s, Π×Π̃)` with Π an isobaric sum, nonnegative coefficients, a pole of order
  `m` at 1, and FE/convexity for `D`. The GHL lemma says `D` has at most `m` real zeros in `[1 − c/log Q_D, 1]`.
- **The GL(1) reduction** [PROVED-here].
  - For χ Dirichlet, every isobaric `Π = ⊕ χ^{k_j}|·|^{it_j}` has `L(s,Π×Π̃) = Π_{j,l} L(s + i(t_j−t_l), χ^{k_j−k_l})`.
  - Its log-coefficients are `Λ(n)|Σ_j χ^{k_j}(n) n^{−it_j}|²`, a squared trigonometric polynomial in `θ_n`.
  - By Fejér–Riesz every nonnegative cosine polynomial is `|q|²` for some trigonometric polynomial `q`, but isobaric Π only
    give `q` with nonnegative integer coefficients. So, for Dirichlet characters, **Rankin–Selberg positivity is a subcone
    of dlVP positivity**: the same numerator bound, nothing new.
  - For χ₋₄, the GL(2) objects in reach are dihedral CM forms from Hecke characters of ℚ(i). Their angles are those of
    the Gaussian primes, which again gives trigonometric positivity in `(θ_p, arg π_p)`, the multi-variable case of
    p2 §4 (not formalised).
- **Complexification trick** [PROVED-here]. Take `D_γ(s) = ζ(s)² L(s+iγ,χ₋₄) L(s−iγ,χ₋₄)`, which is
  `L(s,Π×Π̃)` with `Π = 1 ⊞ χ₋₄|·|^{iγ}`, up to the factor at 2.
  - `D_γ` has nonnegative coefficients and a double pole at 1.
  - A zero `β + iγ` of `L(s,χ₋₄)` is a **real** double zero of `D_γ` at β. So complex zeros become real zeros of a
    positive family.
  - But `Q_{D_γ} ≍ (|γ|+2)²` on the real axis, so the GHL lemma gives back (a), with width `≍ 1/log(|γ|+2)`. This is the mechanism of
    §1 seen from the family side.
- **Class:** (a), and (b) for exceptional zeros.
- **Controls:** fails for DH (no Π). **Does not escape.**

### 2.3 Hadamard-product positivity `Re Σ 1/(s−ρ) ≥ 0`
- **What is proved:** [PROVED-lit] classical; in the project, the zero sums of §18.
  `Re 1/(s−ρ) ≥ 0` holds only for `Re s ≥ Re ρ`. It is a positivity to the right of the zeros being tested, so using it
  at `σ < 1` presupposes the zero-free region it is meant to prove.
- **At `σ > 1`:** it is §1 (H). Combined with the Euler bound it gives the Poisson zero count `½ log Q + O(1)` (§1.2).
- **Class:** (a). **Does not escape.**

### 2.4 Deuring–Heilbronn repulsion (Linnik)
- **What is proved** [PROVED-lit]: if `β₁ = 1 − λ₁/log Q` is exceptional, every other zero has
  `β ≤ 1 − c log(c/λ₁)/log Q`. This is Linnik's method, and Knapowski's and Jutila's quantitative versions.
- **Ingredients:** (E) for `ζ(s)L(s,χ₁)L(s,χ)L(s,χχ₁)`-type products, and (H).
- **Mechanism.** The Siegel zero makes χ₁ pretend to be `μ`-like, which effectively raises the numerator. The effect is
  proportional to `log(1/λ₁)`, and it vanishes unless `1 − β₁ = o(1/log Q)`.
- **Class:** (b). For χ₋₄, `L(σ,χ₋₄) > 0`, so there is no exceptional zero and the input is vacuous.
- **Controls:** the controls have no Siegel zero near 1, so the statement is irrelevant to them. **Does not escape.**

### 2.5 Siegel, Landau–Page, and the Goldfeld lemma (the one "interior-point" use)
- **What is proved** [PROVED-lit]: Landau–Page (at most one exceptional zero), which is (a); and Siegel's ineffective
  `L(1,χ) ≫_ε q^{−ε}`.
- **Goldfeld's 1975 proof.** For `F = ζ·L(χ₁)L(χ₂)L(χ₁χ₂)` (nonnegative coefficients, residue λ at 1) and
  `β ∈ (9/10, 1)`: `F(β) > ½ − Cλ(1−β)^{−1} Q^{8(1−β)}`.
  - The proof shifts a Mellin contour to `Re(β+w) = ½` and bounds `F` there by **convexity from the FE**.
  - It is the one classical argument that uses Euler positivity and the FE to evaluate something at an interior point
    `β < 1`.
- **Why it is limited** [PROVED-here].
  - The positivity input is `Σ a_n n^{−β} e^{−n/x} ≥ a₁ e^{−1/x}`, valid only at **real** β. At complex `s` the smoothed
    sum has no sign.
  - The output concerns real zeros only.
  - Complexifying via `D_γ` (§2.2) turns the conclusion into `|L(1+iγ,χ)|² ≫ (1−β)(|γ|+2)^{−c(1−β)}`. This is true but
    vacuous at fixed β for large γ, since `|L(1+iγ)| ≫ 1/log|γ|`.
- **Class:** (b), real zeros only. For χ₋₄ it is already known (the alternating series).
- **Controls:** O8′ plants a real zero, but it has no FE/convexity, so the lemma does not apply to it. That is
  consistent, but the statement cannot reach complex zeros, and O8c is untouched. **Does not escape.**

### 2.6 Goldfeld–Gross–Zagier (effective class number)
- **What is proved** [PROVED-lit]:
  - if some `L(E,s)` vanishes to order `g ≥ 3` at `s = 1` (Goldfeld 1976), then
    `h(−D) ≫_ε (log D)^{g−2−ε}` (up to local factors), i.e. `L(1,χ_{−D}) ≫ (log D)^{1−ε}/√D`;
  - Gross–Zagier (1986) supply E of conductor 5077 with rank 3 (made explicit by Oesterlé 1985).
- **Ingredients:** the Euler products and FEs of `L(E,s)` and `L(E⊗χ_D,s)`, plus a central zero of high order.
  Mechanism: if χ_D has a near-Siegel zero, χ_D pretends to be `λ`-like, which forces the central zero of
  `L(E,s)L(E⊗χ_D,s)` to be lower than its actual order.
- **Consequence:** since `L(1,χ_{−D}) ≪ (1 − β) log² D`, effective `1 − β ≫ (log D)^{−1−ε}/√D` for a real zero. That is (b), and much weaker than (a).
- **Why it is structurally (b)** [PROVED-here]. The leverage is the near-identity `χ_D ≈ −1` on small primes, which a
  zero at fixed distance `1 − β ≍ 1` does not create.
- **Controls:** DH has no Euler product and O7 has no FE, so both are outside the hypotheses. But the conclusion is
  about real near-1 zeros of a family, not about a fixed χ₋₄. **Does not escape.**

### 2.7 Central values: Iwaniec–Sarnak, Conrey–Soundararajan
- **What is proved** [PROVED-lit, from memory]:
  - `L(½,χ) ≠ 0` for at least ⅓ of χ mod q (Iwaniec–Sarnak 1999; later improvements to about 0.34);
  - `L(σ,χ_{8d}) > 0` for all `σ ∈ (0,1)` for at least 20% of d (Conrey–Soundararajan 2002), i.e. no real zeros;
  - [COND] if a fixed proportion above ½ of `L(½, f⊗χ_D)` (f in a family) were `≫ (log D)^{−A}`, there would be no
    Landau–Siegel zeros (Iwaniec–Sarnak 2000).
- **Ingredients:** the approximate FE (FE) and mollifiers (the Euler product, through μ).
- **Class:** family statements. Their zero content is (b), real or Siegel zeros only, or (c). Nothing is said about a
  specific χ, and nothing about complex zeros off the line.
- **Controls:** the real-zero content is blocked by O8c, which has no real zero. **Does not escape.**

### 2.8 Numerics for specific characters (Rosser, Watkins, Platt)
- **What is proved** [PROVED-lit, from memory]:
  - no real zeros in (0,1) for small q (Rosser 1949/50), and for `|D| ≤ 3·10⁸` (Watkins 2004);
  - GRH verified for `q ≤ 400 000` up to height `≈ 10⁸/q` (Platt 2016, rigorous interval arithmetic).
- **Class:** (d). The project's truncated-Pick windows (§8.3, §13) are the same kind of result. **Does not escape.**

### 2.9 Langlands functoriality (Kim–Shahidi, Newton–Thorne) and zero-free regions
- **What is proved** [PROVED-lit, from memory]:
  - automorphy of `sym³` (Kim–Shahidi 2002), `sym⁴` (Kim 2003), and all `symⁿ` for level-1 and then general
    holomorphic f (Newton–Thorne 2021);
  - hence standard regions `1 − c/(n·log Q)`-type, used for effective Sato–Tate (Thorner and others).
- **For a Dirichlet χ, functoriality is empty** [PROVED-here]. `symⁿ χ = χⁿ` and every lift is isobaric in GL(1), which
  reduces to §2.2's GL(1) reduction (Fejér–Riesz). The positivity cone is not enlarged and the numerator bound stands.
- **Class:** (a). **Does not escape.**

### 2.10 `L(s,χ×χ̄) = ζ(s)L(s,χ²)` (up to bad factors)
- For χ₋₄ this is `ζ(s)` times the factor at 2. It is tautological and does not contain `L(s,χ₋₄)` at all.
- The zeros of `L(χ)` enter only through twisted pairs, which is `D_γ` of §2.2. **Class:** (a).

### 2.11 Weil explicit-formula positivity (the canonical Euler+FE combination), for completeness
- **What is proved** [PROVED-lit, from memory]:
  - GRH for `L(s,χ)` ⇔ `W(g * g̃) ≥ 0` for all test functions g (Weil 1952);
  - unconditionally `W ≥ 0` for supp g in a small interval (Yoshida 1992, Bombieri 2000), roughly support below log 2.
- **Why the unconditional part is blind** [PROVED-here].
  - For support below log 2, the prime side vanishes identically (no `n ≥ 2` in range). The positivity is then purely
    archimedean, from the FE, and it holds verbatim for DH, whose `−F'/F` coefficients also start at `n ≥ 2`.
  - Any fixed support `[−a,a]` uses finitely many prime powers. It is a finite-information statement, at best (d),
    and cannot exclude a zero at fixed β: compare the theta-kernel closure.
  - Full support is (e).
- **Class:** the known part is blocked by DH; the full statement is (e).

### 2.12 Mollified density (Selberg, Montgomery, Huxley, Jutila), for completeness
- **What is proved** [PROVED-lit]: `N(σ,T,χ) ≪ T^{A(σ)(1−σ)} log^B T` with `A < 3` (Huxley: `12/5`). This uses the FE
  (approximate FE or convexity) and the Euler product (mollifier `Σ μχ(n)n^{−s}`, large sieve).
- **Against the controls.**
  - It **fails for DH** [PROVED-lit, Voronin: `≫ T` zeros in strips], so it genuinely uses the Euler product.
  - It is a count `o(T)`, which cannot exclude one or finitely many zeros (O8c plants two).
- **Class:** (c). **Does not escape.**

## 3. Summary table

| Input | Euler | FE | Constrains fixed β<1? | Class | Fails for DH | Fails for O7/O8/O8c/Beurling |
| --- | --- | --- | --- | --- | --- | --- |
| dlVP / Mertens, explicit R | yes | via (H) | no | (a) | yes | no (consistent) |
| RS positivity, GHL, HR, Moreno, Sarnak | yes | yes | no | (a)/(b) | yes | no |
| `D_γ` complexification | yes | yes | no, width 1/log γ | (a) | yes | no |
| Hadamard `Re 1/(s−ρ) ≥ 0` | at σ>1 | yes | circular below 1 | (a) | — | no |
| Deuring–Heilbronn / Linnik | yes | yes | only if a Siegel zero exists | (b) | yes | vacuous |
| Siegel / Goldfeld lemma | yes | convexity | real zeros only | (b) | yes | O8c untouched |
| Goldfeld–Gross–Zagier | yes | yes | real, near 1 | (b) | n/a | n/a |
| Iwaniec–Sarnak, Conrey–Sound. | mollifier | approx. FE | families, real zeros | (b)/(c) | yes | O8c untouched |
| Rosser, Watkins, Platt | — | — | finite | (d) | — | — |
| Kim–Shahidi, Newton–Thorne | yes | yes | no (empty for GL1) | (a) | yes | no |
| Weil positivity | yes | yes | small support: no; full: GRH | DH-blind / (e) | no / — | — |
| Zero density | mollifier | yes | counts only | (c) | yes | no |

## 4. VERDICT

**NEGATIVE. No candidate escapes.** Every known unconditional estimate that combines a unitary Euler product with the FE
of `L(s,χ)` or of its lifts lands in one of the following:
- (a) the classical region or Landau–Page: dlVP, Rankin–Selberg and GHL, Hadamard, functoriality;
- (b) near-1 or real/exceptional zeros only: Deuring–Heilbronn, Siegel–Goldfeld, GGZ, central-value families;
- (c) zero density;
- (d) finite windows: Rosser, Watkins, Platt;
- (e) GRH-equivalent: Weil positivity at full support.

The structural reason is a [PROVED-here] three-line argument, §1:
1. Euler positivity is coefficientwise, so it is usable only at `σ > 1`.
2. At fixed `σ > 1`, Euler plus Hadamard/FE yields Poisson-weighted zero counts `½ log Q + O(1)`, blind to the position
   of any single zero.
3. As `σ → 1`, the zero's signal beats the pole's by a factor at most `a₁/a₀ ≤ 2` (`cosPoly_abs_coeff_le`), giving the
   width numerator `≤ (√2 − 1)² a₀` (`cosPoly_width_num_le`). The discarded noise is at least the local zero density
   `≍ log Q`, and even under GRH it is `Ω(log log t)`.

So the width is `≍ 1/(log-derivative bound)`, which is never `O(1)`. For Dirichlet characters, Rankin–Selberg and
functorial positivity is exactly the dlVP cone (Fejér–Riesz, §2.2), so the higher-rank machinery adds nothing for χ₋₄.

**Nearest misses:**
1. **Goldfeld's lemma.** It is the only interior-point use of Euler positivity with the FE (convexity). It is intrinsically
   real-axis, because the smoothed positive sum has a sign only at real `s`. Its complexification through `D_γ`
   reintroduces the conductor `(|γ|+2)²`, which gives (a).
2. **Weil positivity at intermediate fixed support.** This is open, not proved. It is finite-information, so at best (d),
   and the proved small-support case is DH-blind.

All the controls are respected in the sense required. Each (E)-based statement fails for DH. O7, O8, O8′, O8c and
Beurling satisfy every conclusion obtained, because those conclusions never reach a fixed `β < 1`, which confirms that
the conclusions are too weak rather than refuting them. The scout stops here; this is not a hold.
