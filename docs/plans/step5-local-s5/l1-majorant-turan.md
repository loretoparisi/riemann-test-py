# L1: pointwise majorant / dominance methods against the per-prime axiom (S5) (scout, NEGATIVE)

Strand L1 of the local-(S5) scout, 2 Jan 2027. Theory plus one small float script (`l1_check.py`, < 1 s,
uncertified). No Lean change, no PR. Tags: [PROVED-lit] (with reference; "[from memory]" = not re-checked against the
source, exponents or hypotheses may be off), [PROVED-here] (with proof), [HEURISTIC], [CONJ].
Background: `step5-fe-euler/` (F1 §2: control O-FE; README verdict), `step5-shifted-corr/s4-additive-controls.md`
(O8, O8′, O8″, O8c), `step5-pretentious/p1-twist-nit.md` §5 (O7), Beurling systems DMV 2006 / BDV 2020.

## 0. Question
Hexley's scout question: is there a known unconditional estimate that
- uses the **quantitative unitary local axiom (S5) at every individual prime** (not on average over `p`, not "up to
  finitely many Euler factors"),
- together with the functional equation (FE),
- and gives a constraint on zeros of `L(s,χ)` with `Re s ≤ 1 − δ` that is stronger than zero density,

and which fails for O-FE, DH, O7, O8/O8′/O8″/O8c and the Beurling systems?

In strand L1 the per-prime content is the **pointwise majorant** `|Λ_χ(n)| ≤ Λ(n)` for every `n`. That is (S5) with
`θ = 0`. The question is whether a majorant or dominance method turns it into zero information in the strip.

Closed outcome classes: (a) classical region, (b) region near `Re s = 1`, (c) zero density, (d) finite window,
(e) GRH-equivalent up to ε; also the closed type A/B/E one-sided prime-sum bounds.

## 1. Survey

| # | Result (precise form) | Status | Uses `\|a(p^m)\| ≤ 1`-type bound at each prime? | Blind to one changed Euler factor? | Zero output | Class |
| --- | --- | --- | --- | --- | --- | --- |
| T1 | **Turán's first and second main theorems.** For `z_j ∈ ℂ` and `b_j`, with `m ≥ 0`: (1st) if `min\|z_j\| ≥ 1` then `max_{m<ν≤m+n} \|Σ b_j z_j^ν\| ≥ (n/(2e(m+n)))^n \|Σ b_j\|`; (2nd) if `1 = \|z_1\| ≥ … ≥ \|z_n\|` then `max_{m<ν≤m+n} \|Σ b_j z_j^ν\| ≥ 2(n/(8e(m+n)))^n min_j \|b_1+…+b_j\|` | PROVED-lit: Turán, *Eine neue Methode in der Analysis* (1953); *On a New Method of Analysis and its Applications* (1984); sharpened constants by Sós–Turán, Makai, Kolesnik–Straus [from memory] | no: pure inequalities for complex numbers | — | none by itself | tool |
| T2 | **Turán's proof of the classical region.** Apply the second main theorem (T1) to `(−1)^ν(L′/L)^{(ν)}(s)/ν! = Σ_ρ (s−ρ)^{−ν−1} + …` at `s = 1 + 1/log T + it`, with the dominance `\|(L′/L)^{(ν)}(s)\| ≤ Z_ν(σ) := Σ Λ(n)(log n)^ν n^{−σ}` | PROVED-lit: Turán (1953, 1984); Montgomery, *Topics in Multiplicative Number Theory*, LNM 227 (1971), the Turán-method chapters [from memory] | yes, but only as a series inequality on `σ > 1` | **yes** (§2.3, Lemma C) | `σ > 1 − c/log(q(\|t\|+2))`; with Vinogradov-type bounds `1 − c(log T)^{−2/3}(log log T)^{−1/3}` | (a) |
| T3 | **Turán-method density near `σ = 1`.** Halász–Turán (1969): `N(σ,T) ≪ T^{c(1−σ)^{3/2}} log^C T` for `σ` near 1 (with Vinogradov); Turán/Montgomery log-free and Linnik-type density for Dirichlet `L` | PROVED-lit [from memory: Halász–Turán, *J. Number Theory* 1 (1969); Montgomery LNM 227 ch. 12] | via the mollifier / dominance on `σ > 1` and `\|μ_χ\| ≤ 1` | no for the mollifier part (O-FE's `μ_G(p^m) ≍ p^{mβ₀}`), yes for the Turán part | quantitative count | (c) |
| T4 | **Knapowski–Turán comparative PNT; Pintz's effective Ω.** If `L(ρ₀,χ) = 0`, `ρ₀ = β₀ + iγ₀`, then `max_{x ≤ X} \|ψ(x,χ)\| ≥ X^{β₀} exp(−c log X/log log X)` for `X ≥ X₀(ρ₀)` (Pintz 1980); sign changes of `ψ(x;q,a) − ψ(x;q,b)` in explicit intervals | PROVED-lit [from memory: Knapowski–Turán, *Comparative prime number theory I–VIII*, Acta Math. Hung. 1962–64; Pintz, *Acta Arith.* 1980] | no (explicit formula + T1/T2) | O-FE is detected: its `ψ_G − ψ_χ ≍ x^{β₀}` from the single prime `p` | zero ⇒ large ψ-error (the wrong direction for us) | type A |
| T5 | **Turán (1948): partial sums `Σ_{n≤N} n^{−s}` zero-free in `σ > 1` for all large `N` ⇒ RH.** Montgomery (1983): the partial sums have zeros in `σ > 1 + (4/π − 1 − ε) log log N/log N` | PROVED-lit [from memory] | no | — | criterion refuted | (e), dead route |
| M1 | **Montgomery's majorant principle.** If `\|a_n\| ≤ A_n` then `∫_{−T}^{T} \|Σ a_n n^{−it}\|² dt ≤ 3 ∫_{−T}^{T} \|Σ A_n n^{−it}\|² dt` | PROVED-lit [from memory: Montgomery, *Ten Lectures* (1994) ch. 7 / LNM 227] | yes, pointwise `\|a_n\| ≤ A_n` (take `A_n = Λ(n)`) | the comparison is `ℓ²`-type: one bad prime contributes a bounded Dirichlet polynomial in `p^{−it}` | bounds of large values, used in density | (c) |
| M2 | **Hardy–Littlewood majorant problem.** `‖f‖_p ≤ ‖F‖_p` when `\|f̂\| ≤ F̂`: true for even integer `p` (Hardy–Littlewood 1935); false in general for other `p` (Bachelis 1973; Green–Ruzsa 2004; Mockenhaupt–Schlag 2009) [from memory] | PROVED-lit | yes, coefficientwise | — | none (no zero content) | — |
| M3 | **Series dominance on `σ > 1`.** `\|L′/L(σ+it,χ)\| ≤ −ζ′/ζ(σ)` and `−Re L′/L ≤ −ζ′/ζ(σ)`; with 3-4-1 or `ζ²L(s+iγ)L(s−iγ)` this is dlVP/Landau | PROVED-lit (classical) | yes, coefficientwise (this **is** `\|Λ_χ\| ≤ Λ`) | **yes** (Lemma C: the bad prime is dominated by the pole of ζ) | width `≍ 1/log` | (a)/(b) |
| M4 | **Continuation of dominance into the strip.** No inequality `\|L′/L(s)\| ≤ C(−ζ′/ζ)(σ′)` with `σ < 1` is known; `−ζ′/ζ(σ) < 0` on `(1/2+ε,1)` already breaks the form, and `L′/L` has poles at the zeros | — | — | — | a strip form would be (e) | (e) |
| H1 | **Montgomery–Vaughan mean value theorem.** `∫_0^T \|Σ a_n n^{−it}\|² dt = Σ \|a_n\|²(T + O(n))` | PROVED-lit (Montgomery–Vaughan, *J. LMS* 1974) | only through `Σ\|a_n\|²`: `ℓ²` size | yes up to a constant (`Σ_{n≤N}\|μ_G(n)\|²` grows like `N^{2β₀}` only through the powers of `p`) | mean squares, mollifiers | (c) |
| H2 | **Halász–Montgomery / Huxley large values; Guth–Maynard (2024).** Bounds for the number of `t_r` with `\|Σ_{n≤N} a_n n^{−it_r}\| ≥ V` given `\|a_n\| ≤ 1` | PROVED-lit | pointwise `\|a_n\| ≤ 1` (or divisor-bounded) | blind on the Dirichlet-polynomial side; the Euler product enters only via the mollifier | density `N(σ,T) ≪ T^{A(1−σ)+ε}` | (c) |
| H3 | **Halász's theorem** for multiplicative `\|f\| ≤ 1`; Granville–Harper–Soundararajan for divisor-bounded `f` | PROVED-lit | yes, `\|f(p)\| ≤ 1` at every prime (or divisor-bounded) | O-FE's coefficients are bounded (`\|g\| ≤ 3`), so the divisor-bounded versions hold for it | log-scale, at `σ = 1` | (b) |
| F1 | **Selberg (1946) density and `S(t,χ)`.** `N(σ,T;χ) ≪ T^{1−(σ−1/2)/4} log T`; Gaussian law of `S(t,χ)`; Fujii's results on zeros of `L(s,χ)` (gaps, ordinates compared with ζ, short-interval counts) | PROVED-lit [from memory: Selberg, *Arch. Math. Naturvid.* 1946; Fujii, *Trans. AMS* 196 (1974) and later papers] | yes: the mollifier `Σ μ_χ(n) n^{−s}` with `\|μ_χ\| ≤ 1` at every `n` | **no**: for O-FE, `μ_G(p^m) ≍ p^{mβ₀}`, so the mollified mean square diverges and the theorem fails (as it must: O-FE has `≍ T` zeros on `Re s = β₀`) | statistical, on or near the line | (c) |
| B1 | **Bohr–Landau (1914), Carlson (1920).** `N(σ,T) = O(T)`, `N(σ,T) ≪ T^{4σ(1−σ)+ε}` for `σ > 1/2` | PROVED-lit | yes (the Euler product via `1/ζ` or the mean square) | as F1 | quantitative | (c) |
| B2 | **Bohr–Jessen value distribution; Jensen / Littlewood mean of `log\|F\|`.** `lim (1/T)∫_0^T log\|F(σ+it)\| dt` exists for `σ > 1/2` and equals 0 for `L(s,χ)` (equivalent, via Littlewood's lemma, to `∫_σ^1 N(σ′,T)dσ′ = o(T)`) | PROVED-lit [from memory: Bohr–Jessen 1930–32; Jessen–Wintner 1935] | yes, at every prime (independence of `p^{−it}`) | **no**: for O-FE the mean is `log⁺(p^{β₀−σ}) + log⁺(p^{1−β₀−σ}) > 0` for `σ < β₀` (`l1_check.py` C2) | `o(T)` zeros | (c) |
| B3 | **Voronin/Bagchi universality and strong recurrence.** Targets must be zero-free; Bagchi: RH ⇔ ζ strongly recurrent | PROVED-lit | yes (statistically independent unitary local factors) | a statement about measure of `t`, so blind to isolated zeros | equivalent reformulations | (e) |
| B4 | **Bohr's theorem on abscissae.** For completely multiplicative coefficients (Bohr 1913, [from memory]) `σ_u = σ_a` in suitable settings; `σ_c(Σ Λ_χ n^{−s}) ≤ Θ` ⇔ `ψ(x,χ) ≪ x^{Θ+ε}` | PROVED-lit | yes | O-FE: `σ_c(Σ Λ_G n^{−s}) ≥ β₀` from the single prime `p` | abscissa of `L′/L` ⇔ zero-free half-plane | type A / (e) |

## 2. Analysis

### 2.1 What the majorant says locally [PROVED-here]
**Lemma A.** Let `F = Σ a(n)n^{−s}` have an Euler product with `log F = Σ_n b(n)n^{−s}`, `b` supported on prime powers,
and `Λ_F(n) = b(n) log n`. If `|Λ_F(n)| ≤ Λ(n)` for every `n`, then `|a(n)| ≤ 1` for every `n`, (S4) holds, and (S5)
holds with `θ = 0`.

*Proof.* `|b(p^m)| ≤ 1/m` is the coefficient of `log ζ`. The coefficients of `exp(Σ b(n)n^{−s})` are polynomials with
nonnegative coefficients in the `b(n)`, so they are majorised by those of `exp(Σ |b(n)|n^{−s})`, which are majorised by
those of `exp(log ζ) = ζ`, all equal to 1. ∎

For a polynomial local factor `∏_j(1 − α_j p^{−s})^{−1}` the majorant at `p` reads `|Σ_j α_j^m| ≤ 1` for all `m`. In
degree 1 that is `|α| ≤ 1`. For O-FE at `p`, `Λ_G(p^m)/log p = χ(p)^m − (α^m + β^m)` with `|α| = p^{β₀}`, so the majorant
fails by the factor `≍ p^{mβ₀}` at every power of the single prime `p` and holds at every other `n`.

### 2.2 Dominance without the FE is blind [PROVED-here, from the control constructions]
**Lemma B.** Each of O7, O8, O8′, O8c satisfies `|Λ_F(n)| ≤ Λ(n)` at **every** `n`:
- O7 is completely multiplicative and real with `f(p) ∈ [1 − 2c p^{β−1}, 1] ⊂ [−1, 1]` on `p ≡ 1 (4)` and `f(p) = χ₋₄(p)`
  otherwise. So `Λ_F(p^k) = f(p)^k log p`.
- O8 and O8c have `f(p) = ±χ₋₄(p)`, completely multiplicative, so `Λ_F = ±Λχ₋₄`.
- O8′: `Λ_F(n) = Λ(n)[χ₋₄(n) − (1 + χ₋₄(n))n^{β₀−1}]`. The bracket lies in `[−1, 1]` (s4 §3). `l1_check.py` C3 gives
  `max |Λ_F(n)|/Λ(n) = 1.000000` over the prime powers `n ≤ 2·10⁵` at `β₀ = 0.75`; the maximum 1 is attained at the
  inert primes.

So every consequence of "Euler product + pointwise majorant at every prime + `|f| ≤ 1` + `D(f,χ₋₄) < ∞`" holds for a
function with a zero at a real `β₀ < 1` (O8, O8′) or at a complex pair `β₀ ± iγ` with `F(σ) > 0` on the real axis (O8c).
Those consequences cannot exclude zeros in the strip. This covers M1, M2, M3, H1–H3 and the Turán part of T2–T3, to the
extent that they use no FE. It also covers the Beurling systems, which satisfy `0 ≤ Λ_B` trivially (the dominance is
an identity for `ζ_B` itself) and have zeros with `β_k → 1`.

So the per-prime majorant can only contribute **jointly with** the FE. O-FE shows what the FE alone allows (§2.4).

### 2.3 The Turán mechanism is blind to one bad prime [PROVED-here sketch; numerics C1]
Turán's zero-free-region argument (T2) uses the majorant only through the series inequality
`|(G′/G)^{(ν)}(σ+it)|/ν! ≤ Z_ν(σ)/ν!` at `σ > 1`, for `ν` up to about `log T`. It never uses the coefficientwise form.

**Lemma C.** For O-FE with prime `p` and `β₀ ∈ (1/2, 1)`, put `E_ν(σ) = Σ_m (|Λ_G(p^m)| − log p)⁺ (m log p)^ν p^{−mσ}`.
For `σ ∈ (1, 2]` and `ν ≥ 0`, `E_ν(σ)/Z_ν(σ) ≤ C_p ((σ−1)/(σ−β₀))^{ν+1}`, with `C_p` depending only on `p`. In particular
`Σ_n |Λ_G(n)|(log n)^ν n^{−σ} ≤ (1 + C_p((σ−1)/(σ−β₀))^{ν+1}) Z_ν(σ)`.

*Proof sketch.* `|Λ_G(p^m)| ≤ log p(1 + 2p^{mβ₀})`, so `E_ν ≤ 2 log p Σ_m h(m)` with `h(x) = (x log p)^ν p^{−x(σ−β₀)}`.
The summand is unimodal in `m`, so the sum is at most `∫_0^∞ h + max h`. Here `∫_0^∞ h = ν!(σ−β₀)^{−ν−1}/log p` and
`max h = (ν/(e(σ−β₀)))^ν ≤ ν!(σ−β₀)^{−ν}`, since `(ν/e)^ν ≤ ν!`. Hence, directly,

  `E_ν ≤ 2ν!(σ−β₀)^{−ν−1}(1 + (σ−β₀) log p) ≤ 2(1 + 2 log p)·ν!(σ−β₀)^{−ν−1}`   (using `σ − β₀ < 3/2 < 2`).

On the other side, `Z_ν(σ) = ν!(σ−1)^{−ν−1}(1 + ε_ν(σ))`, where `ε_ν` comes from the `ν`-th derivative of the regular part
of `−ζ′/ζ` at `σ`. The nearest singularity of that part is the trivial zero `−2`, at distance `> 3`, so by Cauchy
`|ε_ν(σ)| ≤ M(σ−1)((σ−1)/r)^ν` for any fixed `r < 3`, and `ε_ν → 0` as `σ → 1⁺`, uniformly in `ν ≥ 0`. Dividing gives the
claim with `C_p ≤ 2(1 + 2 log p)(1 + o(1))` as `σ → 1⁺` (and some `C_p` depending only on `p` on all of `(1, 2]`). ∎

`l1_check.py` C1 (p = 3, β₀ = 0.8, floats) gives:

| σ | ν = 0 | 2 | 5 | 10 | 20 |
| --- | --- | --- | --- | --- | --- |
| 1.10: `E_ν/Z_ν` | 2.68e-1 | 3.69e-2 | 1.37e-3 | 5.65e-6 | 9.56e-11 |
| 1.10: `((σ−1)/(σ−β₀))^{ν+1}` | 3.33e-1 | 3.70e-2 | 1.37e-3 | 5.65e-6 | 9.56e-11 |
| 1.02: `E_ν/Z_ν` | 7.50e-2 | 7.51e-4 | 5.65e-7 | 3.51e-12 | 1.35e-22 |
| 1.02: `((σ−1)/(σ−β₀))^{ν+1}` | 9.09e-2 | 7.51e-4 | 5.65e-7 | 3.51e-12 | 1.35e-22 |

The ratio equals `((σ−1)/(σ−β₀))^{ν+1}` to three or four digits for `ν ≥ 2`.

**Consequence.** The series dominance that Turán's method needs holds for O-FE with a loss factor `1 + E_ν/Z_ν ≤ 1.27` for `σ ≤ 1.1`
(C1). For `ν = 0` it is `≤ 1.54` on `(1, 2]` (float: `E_0/Z_0` = 0.268, 0.454, 0.513, 0.534, 0.532 at σ = 1.1, 1.3,
1.5, 1.8, 2.0, with maximum ≈ 0.5345 near σ ≈ 1.84 on a grid of step 0.005), which only changes the constant `c`. So Turán's method proves the classical region for O-FE, which is true: O-FE's planted zeros
are on `Re s = β₀`, far from `1`. The method cannot tell O-FE from `L(s,χ₋₄)`.

**The pole-dominance barrier** [HEURISTIC, with the PROVED-here core above]. The majorant `Z_ν(σ)` is controlled by the
pole of ζ at `1`, which is at distance `σ − 1` from `s`. Any zero or local singularity with real part `β < 1` is at
distance at least `σ − β`, so its contribution is smaller by `((σ−1)/(σ−β))^{ν+1}`. Power sums (T1) amplify only the
zeros closest to `s`. With `σ − 1 ≍ 1/log T`, they see zeros with `1 − β ≪ (log log T)^c/log T` at best. This is the
Turán analogue of the F3 "width `≍ 1/log`" statement. Using `ν` larger makes the window narrower, not wider.

### 2.4 Finite-Euler-factor insensitivity [PROVED-here]
Let `P(X) = ∏_{j≤k}(1 − r_j X)` with `P(0) = 1` and `G = L(s,χ)·P(p^{−s})`. Then:
1. `G` is entire, with multiplicative coefficients periodic mod `q p^k`.
2. The zeros added by `P` lie on the vertical lines `Re s = log|r_j|/log p`, in arithmetic progressions with step
   `2π/log p`, so each line carries `(log p/π)T + O(1)` zeros with `|γ| ≤ T`.
3. If `|r_j| ≤ 1` for all `j`, all added zeros lie on `Re s ≤ 0`. The "iff `|r| ≤ 1`" statement holds only for the
   unitary bound (S5) with `θ = 0` on a degree-1 *total* local factor, i.e. the bound `|Σ_j r_j^m| ≤ 1` on `P` alone.
   For the product `G = L·P`, the pointwise majorant `|χ(p)^m − Σ_j r_j^m| ≤ 1` generally **fails** even when every
   `|r_j| ≤ 1` (e.g. `χ(p) = −1`, `r = 1/2`, `m = 1`: `|−1 − 1/2| = 3/2`), so `|r_j| ≤ 1` is necessary but not sufficient
   for the majorant at `p`.
4. O-FE is the case `r = α, β` with `αβ = p`, which also keeps an exact FE (F1 §2).

So what the per-prime axiom excludes, at a single prime, is **a whole vertical line of zeros** of density `log p/π`, never
an isolated zero. A genuine exceptional zero of `L(s,χ₋₄)` has no such attachment to a prime. Any criterion whose
verdict is unchanged under `L ↦ L·P(p^{−s})` with `|r_j| ≤ 1` and detects `|r_j| > 1` only through the line structure
is, in effect, a test on the coefficients at the powers of `p`:
- density or Jensen statistics (F1, B1, B2, T3, H2): they count `≍ T` zeros on the line (class (c));
- ψ-errors below `x^{β₀}` (T4, B4): they see the `x^{β₀}`-sized contribution of the powers of `p` (type A).

**Is the detection of the one bad prime only type A?** On the Λ side, yes. `ψ_G − ψ_χ = −log p Σ_{p^m≤x}(α^m + β^m)`
oscillates at size `x^{β₀}`. Only a ψ-error `o(x^{β₀})` detects it, and that is a one-sided or two-sided power-saving
prime-sum bound of type A (F1 §2). On the zero side it is detected only by counting (class (c)): for example, the
Jensen mean `(1/T)∫ log|P(p^{−σ−it})| dt = log⁺(p^{β₀−σ}) + log⁺(p^{1−β₀−σ})` (`l1_check.py` C2: 0.0000000000,
0.1098612289 and 0.3295836866 at `σ = 0.9, 0.7, 0.5`, matching the formula to 10 digits). No method in §1 sees the bad
prime through its effect on one individual zero.

### 2.5 Joint use of the majorant and the FE
Where does the FE enter the methods in §1?
- **T2, T3, H2, F1, B1:** only through **upper bounds** in the strip: convexity `|L(σ+it)| ≪ (q|t|)^{(1−σ)/2+ε}`,
  `log|L| ≪ log T` for Jensen's formula, and approximate functional equations for moments.
- These upper bounds hold for DH and for O-FE (up to the factor `|P(p^{−s})| ≤ (1 + p^{β₀−σ})(1 + p^{1−β₀−σ})`).
- So the FE is never used **jointly** with the majorant, beyond "both hold". The majorant is used at `σ > 1`, or inside
  a mollifier's `ℓ²` norm.

**Lemma D** (from the literature; the class has no controls). Let `F ∈ S#_1` (degree 1, FE of Dirichlet type) have an
Euler product with `|Λ_F(n)| ≤ Λ(n)` for every `n`.
- By Lemma A, `F` satisfies (S1)–(S5).
- By Kaczorowski–Perelli (*Acta Math.* 182, 1999) [PROVED-lit, from memory], `F(s) = L(s+iθ, χ)` for a primitive `χ` and
  some real `θ`.

Consequences:
- No control with "FE + majorant at every prime" can exist in degree 1 unless GRH fails for some Dirichlet `L`.
- The requirement "must fail for O-FE, DH, O7, O8-family and Beurling" is therefore **automatically** satisfied by any
  true statement that genuinely needs both ingredients.
- The obstruction is not the controls. It is the **strength of the output**: such a statement is simply a theorem about
  Dirichlet L-functions, and all known ones are (a)–(e).
- In higher degree the same holds with "no known element of `S` violating GRH".

## 3. Control checks

"holds" = the statement is true for the control (so it cannot separate it); "fails" = the statement is false for the
control (it separates). n/a = the hypotheses do not apply.

| Method | DH | O-FE | O7 | O8 / O8′ / O8c | O8″ | Beurling (DMV/BDV) | Outcome |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Pointwise majorant `\|Λ_F\| ≤ Λ` itself | fails (Λ_DH unbounded, not on prime powers) | fails at `p` only | holds | holds (C3) | fails at `2` only | holds (`Λ_B ≥ 0`) | local axiom, no zero content |
| T2 Turán classical region (series dominance, Lemma C) | fails at `σ > 1` (zeros there) | **holds** (loss ≤ 1.27 at σ ≤ 1.1) | holds | holds | holds (same argument at `p = 2`) | holds, BDV width | (a) |
| T3 Turán/Halász density near 1 | fails | **holds (proof fails)**: for `σ > β₀` the planted line contributes nothing, so the near-`σ = 1` density statement is true for O-FE, but the proof does not apply (the mollifier needs `μ_G ≪ n^ε`, and `μ_G(p^m) ≍ p^{mβ₀}`) | n/a (no FE / growth) | holds (finitely many planted zeros) | fails (line) | holds (Révész [from memory]) | (c) |
| T4 Knapowski–Turán / Pintz Ω | zeros in `σ > 1`: trivially large | holds (and is sharp: `x^{β₀}` from `p`) | holds | holds (ψ-gap `≍ x^{β₀}`) | holds | holds | type A |
| M1 majorant principle, H1 MV mean value | holds for the coefficients | holds (bounded coefficients) | holds | holds | holds | n/a or holds | (c)-input only |
| M3 dlVP / Landau dominance | fails at `σ > 1` | holds | holds | holds | holds | holds | (a)/(b) |
| H2 large values + mollifier density | **fails** (`≍ T` zeros at fixed σ) | **fails** (`μ_G(p^m) ≍ p^{mβ₀}`; `≍ T` zeros) | n/a | holds | fails | holds | (c) |
| H3 Halász | n/a | holds (divisor-bounded version) | holds | holds | holds | holds (Zhang 1987 [from memory]) | (b) |
| F1 Selberg / Fujii | fails | fails | n/a | n/a (no FE) | fails | n/a | (c) |
| B2 Jensen mean of `log\|F\|` | fails | **fails** (C2) | n/a | holds (`o(T)` zeros) | fails | holds | (c) |
| B3 universality / strong recurrence | fails at `σ > 1` | — | — | — | — | — | (e) |
| B4 abscissa of `F′/F` | `> 1` | `≥ β₀` (from `p`) | `≥ β` | `≥ β₀` | `≥ β₀` | `≥ sup β_k = 1` | type A / (e) |

Every row in which a control with a single planted zero (O8′, O8c) fails either is not applicable to it or
is of class (c) or type A. No row fails for all of DH, O-FE, O7, the O8 family and Beurling while producing more
than (c).

## 4. VERDICT: NEGATIVE
No known majorant or dominance method (Turán's power sums, Knapowski–Turán, Montgomery's majorant principle,
Hardy–Littlewood, Montgomery–Vaughan / Halász–Montgomery, Halász, Selberg/Fujii, Bohr–Landau / Bohr–Jessen) turns the
per-prime axiom `|Λ_χ(n)| ≤ Λ(n)` plus the FE into a constraint on zeros with `Re s ≤ 1 − δ` stronger than zero density.

1. **Without the FE the majorant is blind** (Lemma B): O7, O8, O8′ and O8c satisfy it at every prime and have planted
   zeros.
2. **Turán's method uses the majorant only as series dominance on `σ > 1`**, and that is blind to one bad prime
   (Lemma C): the bad factor's excess is `((σ−1)/(σ−β₀))^{ν+1}` relative to the ζ-pole, numerically exact in C1. The
   pole-dominance barrier caps the method at (a) or (b).
3. **The one bad prime of O-FE is detected only through its vertical line of zeros** (§2.4): by counting, class (c)
   (mollified density, Jensen mean; C2), or on the Λ side by an `o(x^{β₀})` ψ-error, type A. No mechanism detects it
   through an individual zero.
4. **Majorant + FE in degree 1 is exactly the class of Dirichlet L-functions** (Lemma D). No control can exist there,
   and any such theorem is a theorem about `L(s,χ)`. The known ones are (a)–(e).

**Nearest misses.**
- The mollified density theorems (F1, H2, B1). They use `|μ_χ(n)| ≤ 1` at every `n`, fail for DH, O-FE and O8″, and
  hold for the single-zero controls. Class (c).
- Pintz's effective Ω-theorem (T4). It is quantitative and per-zero, but in the direction "zero ⇒ large ψ". Its
  converse is Landau's lemma, type A.

**What a POSITIVE input would have to look like** [CONJ / open]. A pointwise-in-`t` lower bound for
`|L(σ+it,χ)|`, or a dominance inequality for `L′/L` valid at some `σ < 1`, derived from the unitary local factors at all
primes simultaneously. Bohr–Jessen and Bagchi give such statements only for most `t` in measure (class (c)), and a
pointwise version is GRH-equivalent (e). No candidate.

## Script
`l1_check.py` (run with `/workspace/claude-loop/.venv/bin/python`, `OMP_NUM_THREADS=1`; about 0.6 s; mpmath 30 digits,
uncertified floats): C1 Lemma C ratios, C2 Jensen means for O-FE, C3 O8′ pointwise majorant up to `2·10⁵`.
