# S4: controls for the additive side (DH, O7, and a new honest planted-zero control O8)

Strand S4 of the shifted-correlation scout (Hexley, 1 Jan 2027). Theory only, plus two small float checks (below 10⁷,
uncertified). No Lean change. Tags: [PROVED-here], [PROVED-classical], [COND], [from memory].
Background: `step5-pretentious/` (O6 = DH, O7 = fake χ, O-Beurling) and `step5-arith-input-candidates.md` §1, §8.1
(types A/B/E; one-sided power-saving prime-sum bounds are, up to ε, the same as zero-freeness).

Beurling systems have no `n+1`, so they cannot test additive inputs. The right control for an additive input is a
function **on ℤ** that shares the relevant data with `χ₋₄` and has a zero at a fixed `β₀ < 1`. §1 treats DH, §2 shows
an absolutely convergent Euler perturbation cannot plant such a zero, §3 builds the controls O8, O8′, O8″ (plus the reviewer's O8c), §4 checks the
correlation theorems on them, and §5 gives the verdict.

## 1. DH (O6) on the additive side
`DH(s) = ½(1−iκ)L(s,χ₅) + ½(1+iκ)L(s,χ̄₅)`, with `κ = (√(10−2√5)−2)/(√5−1) ≈ 0.2841` and `χ₅(2) = i`. The coefficients
`a(n)` are periodic mod 5: `a(1..5) = 1, κ, −κ, −1, 0`. DH satisfies a functional equation (FE) of the same shape as
`L(s,χ₅)` and has zeros off the line, including `≫ T` zeros with `σ > 1` [PROVED-classical].

**What DH satisfies** [PROVED-here; each is immediate from periodicity and linearity]:
- **Complete and short sums.** `Σ_{n mod 5} a(n) = 0`, so `Σ_{M<n≤M+N} a(n) = O(1)` uniformly. Pólya–Vinogradov and
  Burgess hold trivially, as they do for χ.
- **Exponential sums.** `|Σ_{n≤N} a(n)e(nα)| ≪ min(N, ‖5α‖^{-1})`, with the same shape as for χ.
- **Shifted correlations.** `Σ_{n≤x} a(n) ā(n+h) = (x/5) c(h) + O(1)` exactly, with `c(h) = Σ_{n mod 5} a(n)ā(n+h)`.
  These are power savings of every order.
- **Growth.** Every bound on `|L(σ+it,χ₅)|` (convexity, subconvexity, moments, the approximate functional equation)
  holds for DH up to the constant 2, because DH is a fixed linear combination of two such L-functions.
- **Automorphic lift** [from memory]. `ζ·DH` is the combination `½(1−iκ)E_{1,χ₅} + ½(1+iκ)E_{1,χ̄₅}` of two weight-1
  Eisenstein series on Γ₁(5). These exist because `χ₅(−1) = χ₅(2)² = −1`. The lift has coefficients
  `r_DH = 1 * a`. Shifted convolutions `Σ_{n≤x} r_DH(n) r̄_DH(n+h)` therefore have main term + `O(x^{1−δ})` by the
  standard Kloosterman or spectral method on Γ₁(5). The method is sesquilinear, so the combination costs nothing.

**What separates DH from a genuine L** [PROVED-here]:
- **Multiplicativity fails.** `a(4) = −1 ≠ κ² = a(2)²`. So DH has no Euler product.
- **Its Λ- and μ-analogues are wild.** Write `−DH'/DH = Σ Λ_DH(n) n^{-s}` and `1/DH = Σ μ_DH(n) n^{-s}`. Both series have
  poles at the zeros with `σ > 1`. So their abscissae of convergence are `σ* > 1`, and `|Λ_DH(n)|` and `|μ_DH(n)|` are
  `≥ n^{σ*−1−ε}` infinitely often. Neither is supported on prime powers.

**Consequence.** Any statement about `Λ_DH` or `μ_DH` of the form "bounded", "`≪ log n`" or "correlations are `o(x)`"
fails for DH, but it fails at `σ > 1`. This is the same weakness as O6 on the pretentious side: DH can test inputs about
the coefficients `a(n)` and about their product lifts, but not inputs about `Λχ` and `μχ`.

## 2. A convergent Euler perturbation cannot plant a zero (the task's `E(s)`)
**Lemma 1** [PROVED-here]. Let `S` be a set of primes, `|g(p)| ≤ 1`, and suppose `Σ_{p∈S} |χ(p) − g(p)| p^{-θ} < ∞`
for some `θ > 0`. Then `E(s) = Π_{p∈S} (1 − χ(p)p^{-s})/(1 − g(p)p^{-s})` is holomorphic and **zero-free** on `Re s > θ`.

*Proof.* Each factor is nonzero for `Re s > 0`. The logarithm of a factor is `O(|χ(p) − g(p)| p^{-σ})` uniformly for
`σ ≥ θ`, because `|Σ_k (χ(p)^k − g(p)^k)/k · p^{-ks}| ≤ |χ(p) − g(p)| Σ_k p^{-kσ}`. So `log E` converges locally
uniformly, and `E = exp(holomorphic)`. ∎

So `F = L·E` has exactly the zeros of `L` on `Re s > θ`. A planted zero must sit where the perturbation stops
converging absolutely, at `σ_a(E) = β₀`, and it must be reached by analytic continuation. That continuation needs
`S` to have a *smooth density*. This is what O8 and O8′ supply.

## 3. The controls
**O8′ (explicit quotient, deterministic)** [PROVED-here, given classical facts]. Fix `β₀ ∈ (1/2, 1)`. Let
`ζ_K = ζ·L(·,χ₋₄)` be the Dedekind zeta function of `K = ℚ(i)`, and define

  `F(s) = L(s,χ₋₄) / ζ_K(s + 1 − β₀) = Σ f(n) n^{-s}`, with `f = χ₋₄ * (μ_K · n^{β₀−1})`.

Local values, with `u = p^{β₀−1}`:
| prime | `f` | `μ_F` (coefficients of `1/F`) |
| --- | --- | --- |
| `p = 2` | `f(2) = −u`, `f(2^k) = 0` for `k ≥ 2` | `μ_F(2^k) = u^k` |
| `p ≡ 1 (4)` | `f(p) = 1 − 2u`, `f(p^k) = (1 − u)²` for `k ≥ 2` | `μ_F(p^k) = (k+1)u^k − k u^{k−1}` |
| `p ≡ 3 (4)` | `f(p) = −1`, `f(p^k) = (−1)^k (1 − u²)` for `k ≥ 2` | `μ_F(p^{2j}) = μ_F(p^{2j+1}) = u^{2j}` |

Its properties:
- **Bounds.** `f` is real and multiplicative, and `|f| ≤ 1` and `|μ_F| ≤ 1`. The `p ≡ 1` entry for `μ_F` is squeezed
  between `−k u^{k−1}(1−u)`, which is `≥ −((k−1)/k)^{k−1} ≥ −1`, and `u^k ≤ 1`.
- **Log-derivative.** `Λ_F(n) = Λ(n)[χ₋₄(n) − (1 + χ₋₄(n)) n^{β₀−1}]`, with `|Λ_F| ≤ Λ` [PROVED-here: exactly, since
  `Λ_F(p^k)/log p` takes only the values `1 − 2p^{k(β₀−1)}` (split `p`, and inert `p` with `k` even), `−1` (inert `p`,
  `k` odd) and `−2^{k(β₀−1)}` (`p = 2`), all in `[−1, 1]`; also checked numerically to 10⁷].
- **Pretentious distance.** `D(f, χ₋₄; ∞) < ∞`.
- **Continuation and zeros.** `F` is meromorphic on ℂ and has a **simple zero at `β₀`**:
  `F(s) ~ (4/π) L(β₀,χ₋₄)(s − β₀)`. This uses `L(β₀,χ₋₄) > 0` and `Res_{w=1} ζ_K = π/4`.
- **Holomorphy.** `F` is holomorphic on `Re s ≥ β₀` and on a de la Vallée Poussin-type neighbourhood of the real ray
  `(β₀ − δ, ∞)`, since `ζ_K(w) ≠ 0` for `Re w ≥ 1` and for real `w ∈ (0,1)`.
- **Poles.** The only poles are at `ρ_K − 1 + β₀`, where `ρ_K` runs over the zeros of `ζ_K`: the nontrivial ones, which lie
  in `Re s < β₀` (at `Re s = β₀ − 1/2` if ζ and `L(·,χ₋₄)` satisfy GRH), and the trivial ones `w = −1, −2, …`, which give
  poles at `s = β₀ − 2, β₀ − 3, …`.
- **Growth.** `F` has polynomial growth on `Re s ≥ β₀`, because `1/ζ_K(1+it) ≪ log^c |t|`.
- **No FE.** The two reflections `s ↔ 1−s` and `s ↔ 2β₀−1−s` are incompatible for `β₀ < 1`. The coefficients are
  not periodic, and the Satake parameter `u` is not unitary. (A complex pair `β₀ ± iγ` can be planted by dividing
  by `ζ_K(s+1−β₀−iγ) ζ_K(s+1−β₀+iγ)`. Then `|f(p)| ≤ 1 + 4u ≤ 5`, so `f` is only divisor-bounded, and MR/MRT no longer
  apply verbatim. The 1-bounded complex-pair control is O8c below.)

**O8 (sign-flip, completely multiplicative, values in {0, ±1})** [PROVED-here, modulo [from memory] facts].
Let `S` be a subset of the split primes `p ≡ 1 (4)`, and define `f` completely multiplicative with:
- `f(p) = −χ₋₄(p)` for `p ∈ S`;
- `f(p) = χ₋₄(p)` otherwise.

Then `log F − log L = −2 Σ_{p∈S} p^{-s} + (holomorphic on Re s > β₀/3)`.
- **(a) Greedy `S`, split target.** Include `p` iff `#S(p−) < T₁(p) := Σ_{q≤p, q≡1(4)} q^{β₀−1}`.
  - Then `|#S(x) − T₁(x)| ≤ 1` (numerically `max|E₁| = 1.0`).
  - Hence `Σ_{p∈S} p^{-s} = ½(P + P_χ)(s+1−β₀) + H₁`, where `P` and `P_χ` are the prime zeta functions
    (`P(w) = Σ_p p^{-w}`, `P_χ(w) = Σ_p χ₋₄(p)p^{-w}`) and `H₁ = ∫ x^{-s} dE₁` is holomorphic on `Re s > 0`.
  - Expanding `P` and `P_χ` in `log ζ(kw)` and `log L(kw, χ^k)` gives
    `F = L(s,χ₋₄) · ζ_K(s+1−β₀)^{-1} · e^{G(s)}`, with `G` holomorphic on `Re s > 1/2`.
  - So O8 has the same zero at `β₀` and the same pole set as O8′.
  - Caveat: the generic bound is only `|H₁| ≪ |s|`, so the growth of `e^G` in the strip is unknown.
- **(a′) Random `S`.** Put `P(p ∈ S) = p^{β₀−1}`, independently.
  - Then `H₁` is a random Dirichlet series with variance `Σ p^{β₀−1−2σ}`, finite for `σ > β₀/2`.
  - Almost surely, `G ≪ √log|t|` on `σ ≥ 1/2 + δ` [from memory: Salem–Zygmund/Kahane]. So `e^G ≪ |t|^ε`.
- **(b) Greedy `S`, smooth target.** Use `T(x) = ½ ∫_2^x t^{β₀−1} dt/log t`.
  - This needs PNT for `p ≡ 1 (4)` in intervals `[y, y + y^θ]` [from memory: `θ = 7/12 + ε`, Huxley-type].
  - Then `E = O(x^{θ+β₀−1})` and `F = (s − β₀) · L(s,χ₋₄) · e^{G}`, with `G` holomorphic on `Re s > β₀ + θ − 1`.
  - For `β₀ < 11/12` this is holomorphy on `Re s > 1/2`, with **exactly the zeros of `L(s,χ₋₄)` plus `β₀`**. The growth
    of `e^G` is again unknown.

O8 is a "fake real character":
- `f ∈ {0, ±1}`, `μ_F = μf`, `Λ_F = ±Λχ₋₄`, and `|Λ_F| = |Λχ₋₄|`.
- `D(f, χ₋₄; ∞)² = 2 Σ_{p∈S} 1/p < ∞`. The partial sums at `x = 10⁷` are 0.62, 0.85 and 1.39 for `β₀ = 0.6, 0.75, 0.9`;
  with the tail estimate (S5, O8 checks) the limits are ≈ 0.620, 0.849 and **1.475** (the 1.39 at `β₀ = 0.9` is not
  `D(f,χ₋₄;∞)²`).
- `S` is sparse: `#S(x) ~ x^{β₀}/(2β₀ log x)`.

O8 supersedes O7: the zero is honest and simple rather than branch-type, the continuation is global on `Re s > 1/2`
(slit neighbourhoods are no longer needed), and the values are those of a character.

**Caveat: O8, O8′ and O8(b) plant only a real zero.** For `χ₋₄` a real zero in `(1/2, 1)` is already excluded
elementarily, since `L(σ,χ₋₄) > 0` for `σ > 0` (alternating series). So O8/O8′ are controls for the *class of inputs*
(they show that class-3/4 theorems alone cannot exclude a zero at `β₀`), not for `χ₋₄` itself: they do not refute
"class-3 theorem + `L(σ) > 0` ⇒ no complex zeros". O7's complex pair is branch-type, and the complex O8′ variant is not
1-bounded. O8c closes this gap.

**O8c (greedy sign-flip on split and inert primes, complex pair) — proposed by the independent reviewer**
[reviewer sketch, following the proof of O8(a); not independently re-derived in this note]. Fix `β₀ ∈ (1/2, 1)` and
`γ ≠ 0`. Take `f` completely multiplicative with `f(p) ∈ {±χ₋₄(p)}` (so `|f| ≤ 1`, `f` real). A greedy flips split primes
(`f − χ = −2`) or inert primes (`f − χ = +2`) so that `Σ_{p≤x}(f−χ)(p)` tracks the target
`−Σ_{p≤x}(1+χ(p))·2p^{β₀−1}cos(γ log p)` with bounded error `E`.
- The proof of O8(a) then gives `F = L(s,χ₋₄)·[ζ_K(s+1−β₀−iγ) ζ_K(s+1−β₀+iγ)]^{−1}·e^{G}`, with `G` holomorphic on
  `Re s > 1/2`.
- So `F` has **simple zeros at `β₀ ± iγ`**, `F(σ) > 0` on the real axis (no real zero), `|f| ≤ 1`, and `D(f,χ₋₄) < ∞`.
  MR, MRT and the other class-3 theorems apply verbatim, and the transfer lemma of §4 applies with the same
  `x^{β₀}` bound.
- Reviewer float check (uncertified, not committed; `x ≤ 10⁷`, `β₀ = 0.75`, `γ = 10`): `max|E| = 3.6`, `D² = 0.79`, and
  `(ψ_F − ψ_χ)/x^{β₀} = −0.179, −0.003, 0.170` at `10⁵, 10⁶, 10⁷`, against `−2Re(x^ρ/ρ)/x^{β₀} = −0.171, 0.000, 0.171`.

**O8″ (periodic, bad 2-factor, entire)** [PROVED-here]. Define `F_d(s) = L(s,χ₋₄) · P_d(2^{-s})`, with
`P_d(X) = 1 − X − X² − … − X^d`. Then:
- `f(2^k m) = −χ₋₄(m)` for `1 ≤ k ≤ d`, `f(m) = χ₋₄(m)` for odd `m`, and `f = 0` on multiples of `2^{d+1}`. So `f` is
  multiplicative, `|f| ≤ 1`, **periodic mod `2^{d+2}`**, and each complete period sums to 0. `F_d` is entire.
- `P_d` has a unique root `z_d ∈ (1/2, 1)`. The d-bonacci polynomial is Pisot, so the other inverse roots have
  modulus < 1, which puts their zeros at `Re s < 0`.
- Zeros: `β₀ + 2πik/log 2` with `β₀ = −log₂ z_d`. The values are `0.6942` (d=2, `β₀ = log₂ φ`), `0.8791` (d=3),
  `0.9468` (d=4), `0.9752` (d=5) and `0.9971` (d=8). mpmath gives `|F_2(log₂ φ)| ≈ 8·10⁻¹⁷`.
- `F_d` has an FE twisted by the non-Γ factor `P_d(2^{-s})/P_d(2^{s−1})`.
- It fails on the Λ/μ side: `Λ_F(2^k) = −log 2 · Σ_j α_j^k`, of size `≍ n^{β₀}`, and `Σ_{n≤x} |μ_F(n)|² ≍ x^{2β₀}`.
- The classical ancestor is `η(s) = (1 − 2^{1−s})ζ(s)`.

## 4. Do the unconditional correlation theorems hold for O8 and O8′? (task iii)
**Verbatim transfer** [PROVED-classical as theorems; applying them to O8 and O8′ needs only `|f| ≤ 1`, real `f`, and
`f` multiplicative]:
- Halász, Montgomery–Tenenbaum and Granville–Soundararajan–Harper.
- Matomäki–Radziwiłł short intervals. The 2016 version is stated for real `f` with `|f| ≤ 1` [from memory].
- MRT averaged Chowla/Elliott and Tao's logarithmic 2-point Elliott, e.g. `Σ_{n≤x} f(n) λ(n+h)/n = o(log x)`.
- Tao–Teräväinen.
- Klurman's asymptotics for correlations of *pretentious* functions, which apply because `f` pretends to `χ₋₄`.

The same holds for `μ_F`, which is bounded by 1.

**Minor arcs** [PROVED-here, from the transfer bound below and Vaughan's theorem]. (An earlier draft absorbed `f` into the
Vaughan Type I/II coefficients. That is wrong as argued: `Λ_g = μ_g * (g log)` holds for any `g` with `g(1) = 1`, but the
Type I inner sums `Σ_e f(e) log e · e(deα)` are then no longer geometric, and for bounded multiplicative `f` they get only
Montgomery–Vaughan log savings; only the Type II part transfers verbatim.) Instead use the difference bound directly:
`Σ_{n≤x} |Λ_F − Λχ| ≤ 2.08 x^{β₀}/β₀` for O8′ and `≍ x^{β₀}/β₀` for O8 (below), so

  `Σ_{n≤x} Λ_F(n) e(nα) = Σ_{n≤x} Λχ(n) e(nα) + O(x^{β₀}/β₀)`

uniformly in α. With Vaughan's `≪ x^{1−δ/2}(log x)^4` for `Λχ` on `x^δ ≤ q ≤ x^{1−δ}`, the controls satisfy the minor-arc
bound with saving `min(δ/2, 1 − β₀)`. This is still a power saving, which is all that class 4 needs.

**Transfer lemma for Λ-correlations** [PROVED-here]. For O8′, `|Λ_F − Λχ| ≤ 2Λ(n) n^{β₀−1}` and `|Λ_F| ≤ Λ`. So, for
`C_F(h;x) = Σ_{n≤x} Λ_F(n) Λ_F(n+h)`:

  `|C_F(h;x) − C_χ(h;x)| ≤ 8 log²(x+h) · x^{β₀}/β₀`.

For O8, `Σ_{n≤x} |Λ_F − Λχ| = 2 Σ_{p∈S, p≤x} log p + O(√x) ≍ x^{β₀}/β₀`, which gives the same bound. So **every
statement about Λχ-correlations, averaged or not, whose error term is `≥ x^{β₀} log² x` holds for the control**.

Numerics (`x = 10⁷`, float, uncertified):
- `(C_F − C_χ)/x^{β₀}` for O8′ at `β₀ = 0.75`, `x = 10⁶ → 10⁷`: `3.50 → 3.54` (h=2), `−3.28 → −3.41` (h=4) and
  `7.01 → 7.03` (h=6). It is stable for h = 2, 6 only; the h = 4 ratio drifts (S5, O8 checks: about +10% per decade at
  `β₀ = 0.9`). For O8 at h=2 it is `4.41`, `3.64` and `2.95` for `β₀ = 0.6, 0.75, 0.9`.
- So the gap of the *control* is of order `x^{β₀}`, and the control is visible only at power accuracy `x^{β}` with
  `β < β₀` (see the remark below: this is a property of the control, not of a genuine zero).
- `(ψ_F − ψ_χ)/x^{β₀} → −1/β₀`: `−1.3324` against `−1.3333` (O8′), and `−1.6679`, `−1.3324`, `−1.1102` (O8) against
  `−1.667`, `−1.333`, `−1.111`.

**Remark: the 1-bounded controls are louder than a genuine zero** [PROVED-here for the sign; numerics as above].
- For real `f`, `(f−χ)(p)χ(p) ≤ 0` pointwise. So `Λ_F − Λχ` has a coherent `χ`-twisted part of mass `≍ x^{β₀}`, which
  pairs *linearly* with the twin main term: `ΔC_F(h) ∝ −ε(h)𝔖(h)x^{β₀}`. The values `3.5 / −3.3 / 7.0` above show exactly
  this sign pattern.
- A genuine zero at `β₀` moves `C(h)` only *quadratically*, by `≍ 𝔖(h)x^{2β₀−1}` (S3 §2–3, S5 P2).
- So an error level between `x^{2β₀−1}` and `x^{β₀}` would kill every 1-bounded control without excluding the zero. The
  controls decide only for statements with error `≥ x^{β₀} log² x`; statements with error in `[x^{2β₀−1}, x^{β₀})` are
  not decided by them. This does not affect the verdict, because every known unconditional error is log-power.

**What would beat O8 and O8′.**
- One needs a Λχ- or μχ-statement with error `≤ x^{β}`, `β < β₀`, together with a deduction that is false for the
  control.
- Pointwise Hardy–Littlewood with a power saving: not known, even conditionally.
- Averaged Hardy–Littlewood (Mikawa, Perelli–Pintz, MRT): only log-power savings [from memory]. A power-saving version
  goes through the circle method, where the major arc at `a/4` contains `ψ(x,χ₋₄)` with a power saving, which is type A
  (§8.1). It is equivalent to the zero-free strip, not an escape.
- The μ side is the same: power-saving Chowla on average reduces to `Σ μχ e(na/q)` on major arcs, again type A.

## 5. VERDICT
The additive-shift inputs fall into five classes. Each is blocked, or reduces to a closed type:
1. **Additive statements about the coefficients of L** (periodicity, Pólya–Vinogradov, Burgess, Weil/Jacobi sums,
   `Σ χ(n)χ̄(n+h)`, the approximate-FE off-diagonals). **Blocked by DH**, which is periodic mod 5 with identical bounds.
   They are also blocked by **O8″**, which is periodic, multiplicative, `|f| ≤ 1` and entire, with zeros at
   `Re s = β₀ ∈ {0.694, 0.879, 0.947, …} → 1`.
2. **Power-saving shifted convolutions of automorphic lifts** (`r = 1 * χ`, Eisenstein or cusp coefficients). These are
   unconditional power savings, but they concern product L-functions with no log-derivative (§8.1: `D ≡ 0`).
   **Blocked by DH**, whose lift on Γ₁(5) satisfies them [from memory for the Γ₁(5) shifted-convolution statement].
3. **Correlation, short-interval and mean-value theorems for bounded multiplicative functions** (Halász, MT,
   Matomäki–Radziwiłł, MRT, Tao log-Elliott, Tao–Teräväinen, Klurman). **Blocked verbatim by O8** (real,
   completely multiplicative, values in {0, ±1}) and by **O8′** (`|f|, |μ_F| ≤ 1`). Both have a simple zero at any
   chosen `β₀ ∈ (1/2, 1)`; O8 also has the same zeros as `L(s,χ₋₄)` in its smooth-target version (b), for `β₀ < 11/12`.
   These plant a real zero, which `L(σ,χ₋₄) > 0` already excludes; the complex-pair case (a class-3 theorem combined with
   real-axis positivity) is blocked by the reviewer's **O8c** (simple zeros at `β₀ ± iγ`, `|f| ≤ 1`, no real zero).
4. **Λχ/μχ correlations or exponential sums with error `≥ x^{β₀} log² x`**, including every log-power-saving
   Hardy–Littlewood or Chowla average and the power-saving minor arcs. **Blocked by O8, O8′ and O8c** through the
   transfer lemma and the difference bound `O(x^{β₀}/β₀)` (minor-arc saving `min(δ/2, 1−β₀)`). Note that the controls are
   louder than a genuine zero (linear `x^{β₀}` versus quadratic `x^{2β₀−1}`, §4 remark): errors in `[x^{2β₀−1}, x^{β₀})`
   are not decided by them, but no such unconditional error is known.
5. **Power savings below `x^{β₀}` for Λχ/μχ** (pointwise or major-arc). Not known unconditionally. The major-arc part
   is literally type A. The pointwise Hardy–Littlewood part is open at GRH strength or beyond.

Every control shares the additive structure of ℤ, so none of them can be passed by "using `n+1`". What the controls
lack is:
- for O8 and O8′, the FE together with periodicity;
- for O8″, the unitary local factor at 2 (bounded `μ_F` and `Λ_F ≪ log`);
- for DH, the Euler product.

An escaping input must therefore use, at once, the Euler product with unitary local factors at every prime, and the
FE or periodicity of `L(s,χ)` itself, in a power-saving estimate on the Λ/μ side. No such unconditional shifted-
correlation theorem is known. **NEGATIVE** for S4: the controls are decisive for classes 1–4 (for inputs that also use
real-axis positivity, via O8c), and class 5 is type A or open. O8′ is fully explicit and deterministic with polynomial growth on `Re s ≥ β₀`. It is the recommended numerical
control.
