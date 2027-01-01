# S2: power-saving additive inputs (Burgess, subconvexity, Vaughan/Vinogradov, Kloosterman/dispersion)

Strand S2 of the Step 5 shifted-correlation scout, 1 Jan 2027. Theory only: no Lean, no numerics.
The background is `step5-pretentious/README.md`, `p3-beurling-control.md` and `step5-arith-input-candidates.md` §1 and §8.1.
Controls: O6 Davenport–Heilbronn (DH), O7 fake χ, O-Beurling (DMV/BDV). Tags: [PROVED-classical] literature theorem;
[PROVED-here] short argument given here; [COND]; [CONJ]; [from memory] exponents/attributions not library-checked.

**Question.** Do the *genuine* unconditional power-saving inputs that use both the Euler product (or
multiplicativity) and the additive structure of ℤ constrain zeros of `L(s,χ)` with `Re s ≤ β < 1`?
**Answer: no.** The common reason (§0) is that every one of them is a power saving in an aspect where a fixed-`β` zero has no
large Fourier coefficient. The aspect where the zero lives (bounded `t`, `α` near 0, small modulus, long sums) has only
log-power savings, and a power saving there is type A, i.e. (e).

## 0. The signal/noise principle [PROVED-here, elementary]

Let `ρ = β + iγ` be a zero of `L(s,χ)`, with `χ` mod `q₀` fixed. By the explicit formula its signal in the basic sums is as follows.

| sum | contribution of ρ | power saving proved where | ratio signal/bound |
| --- | --- | --- | --- |
| `Σ_{n≤x} Λχ(n) n^{-it}` | `x^{ρ−it}/(ρ−it)`, size `x^β/(1+\|t−γ\|)` | none at any `t` (needs (e)) | n/a |
| `Σ_{n≤x} χ(n) n^{-it}` (Dirichlet poly of `L`) | none directly: `L` is analytic at ρ; ρ acts on `L` only through its zero set | `\|t\| → ∞` (subconvexity) | see §1 |
| `S(α) = Σ_{n≤x} Λχ(n) e(nα)`, `α = a/q + η` | `≈ μ(q)·x^β/(φ(q)\|ρ\|)` (principal ψ mod q, `(q,q₀)=1`, `\|η\| ≤ 1/x`) | `x^δ ≤ q ≤ x^{1−δ}`: `≪ x^{1−δ/2}(log x)^4` | `x^{β−1} q^{−1/2} → 0` |
| `Σ_{q≤Q} max_a \|ψ(x;q,a,χ) − main\|` | `≈ x^β Σ_q 1/φ(q)` (ψ = 1) | BV/BFI: only `x(log x)^{−A}` for primes | n/a |

In the minor-arc row the Vaughan bound is `x q^{−1/2} + x^{4/5} + (xq)^{1/2}`, up to `(log x)^4`, while the zero term is `x^β/q`.
The first term is always larger, since `x^β/q ≤ x q^{−1/2}` holds for all `q ≥ 1`. So the power-saving regime sees the zero
with relative size `x^{β−1} q^{−1/2}`, and the zero is *never* visible there. The zero is visible only for `q ≤ x^{o(1)}`, i.e.
on the major arcs, where the input is Siegel–Walfisz (`(log x)^{−A}`). [PROVED-here from the classical explicit formula
for `ψ(x,χψ)` and the Gauss-sum expansion of `e(na/q)`.]
(The restriction `(q,q₀) = 1` here and in §3 is for simplicity. S3 §2 puts the zero on every squarefree `q`, including
`2‖q` for `q₀ = 4`, with the same weight `μ(q)/φ(q)` at leading order; the conclusions are unchanged.)

## 1. Growth bounds never exclude a fixed-β zero (the Lindelöf barrier)

Inputs (ii), and (i) in its L-function form, output bounds `|L(σ+it,χ)| ≪ (q(|t|+2))^{μ(σ)+ε}`.
- Weyl/Hardy–Littlewood `μ(1/2) ≤ 1/6` [PROVED-classical]; Huxley `32/205`; Bourgain (decoupling, 2017) `13/84 ≈ 0.1548` [from memory].
- For fixed `χ` the same `t`-exponents hold, because `L(s,χ) = q₀^{−s} Σ_b χ(b) ζ(s, b/q₀)` and the Hurwitz exponential
  sums obey the same van der Corput / decoupling bounds. [PROVED-classical]
- Hybrid bounds: Heath-Brown (1978), `(q|t|)^{3/16+ε}`-type; Petrow–Young (2020), Weyl in `q` for cube-free `q`; all `q` in Petrow–Young (2023). [from memory]

**1a. The DH transfer.** Let `χ` be a complex character mod 5 and `f = ((1−iκ)/2)L(s,χ) + ((1+iκ)/2)L(s,χ̄)`, with κ the
Davenport–Heilbronn constant. [PROVED-here] By the triangle inequality:
- any upper bound `B(σ,t)` valid for `|L(σ+it,χ)|` and `|L(σ+it,χ̄)|` gives `|f(σ+it)| ≤ c_κ B(σ,t)`;
- in particular `μ_f(σ) ≤ μ_{L(·,χ)}(σ)` for every `σ`;
- the same holds conditionally: [COND] if the Lindelöf hypothesis holds for `L(s,χ mod 5)`, it holds for `f`.

DH's zeros: infinitely many in `σ > 1` (Davenport–Heilbronn 1936) [PROVED-classical]; `≫ T` in every strip
`1/2 < σ₁ < σ < σ₂ < 1`, `0 < t < T` (Voronin; Karatsuba–Voronin, *The Riemann zeta-function*) [PROVED-classical, from memory].

Hence [PROVED-here] **no implication of the form "growth bound G + functional equation + bounded (even periodic) Dirichlet
coefficients ⇒ no zeros in `Re s > β`" is valid for any `β < 1`**, however strong G is, up to and including Lindelöf.
Any valid deduction must use the Euler product in a step *other than* G.

**1b. Growth + Euler product: the only channels, both closed.**
1. *Jensen/Littlewood (counting).*
   - Jensen on a disc of radius `R` about `σ₀ + iT` (`σ₀` large, where the Euler product gives `|L| ≫ 1`) gives
     `#{ρ : |ρ − σ₀ − iT| ≤ r} ≤ log(max_{|s−σ₀−iT|=R}|L| / |L(σ₀+iT)|)/log(R/r) ≪ μ log T + O(1)`.
   - Littlewood's lemma integrates this to `∫_{σ}^{1} N(u,T) du`.
   - Backlund's equivalence (Titchmarsh §13.5) [PROVED-classical, from memory]: Lindelöf for ζ holds iff for every δ > 0,
     `N(1/2+δ, T+1) − N(1/2+δ, T) = o(log T)`. The proof for `L(s,χ)` is identical.
   - So the *strongest possible* growth bound is *equivalent* to a counting statement. A counting statement of this
     strength allows `≍ o(log T)` zeros per unit height at fixed β, and in particular it allows one zero. Outcome (c).
2. *Landau's zero-free-region theorem (3-4-1 + Borel–Carathéodory).* [PROVED-classical]
   - Statement: if `|L(s,χ)| ≤ e^{φ(t)}` on `1 − θ(t) ≤ σ ≤ 2`, the region is `σ > 1 − c θ(t)/φ(t)`.
   - The width tends to 0 [PROVED-here]:
     - `θ ≤ 1/2` necessarily;
     - `φ(t) ≥ log|L(1+it,χ)| − O(1)`, and `log|L(1+it,χ)| = Ω(log log t)` (Bohr–Landau/Littlewood Ω-results, [from memory]);
     - so `θ/φ ≪ 1/log log t → 0` along a sequence of `t` (the Ω-result controls `φ` only along a sequence).
   - This gives (a) for classical φ and (b) for Vinogradov–Korobov φ. The latter is already closed as an input.

**Burgess-specific point.** For a *fixed* modulus `q₀` the Burgess theorem is empty, since `H` is compared with `q₀^{1/4}`.
In the `q`-aspect it is a growth bound (`L(1/2+it,χ) ≪_t q^{3/16+ε}`), so 1a and 1b apply. DH-type combinations
`aL(s,χ) + bL(s,χ̄)` with a functional equation exist for many `q`, and they inherit it.
- Burgess does not even see Siegel zeros. Burgess-based results such as the least nonresidue `n_χ ≪ q^{1/(4√e)+ε}`
  [PROVED-classical] hold whether or not `L(s,χ_q)` has a real zero near 1. Its strength is in `q`, at height `t = O(1)`,
  and it says nothing about `β`.

## 2. Burgess and the shift trick: what is power-saving

[PROVED-classical] Statement: for `χ` primitive mod a prime `p`, every `r ≥ 1` and `H ≤ p`,
`Σ_{M<n≤M+H} χ(n) ≪_{r,ε} H^{1−1/r} p^{(r+1)/(4r²)+ε}`; the same for cube-free `q` if `r ≤ 3`. This is a power saving
`p^{−δ(r)}` for `H ≥ p^{1/4+ε}`.

Ingredients: the shift `n ↦ n + ab`, `χ(n + ab) = χ(a)χ(ān + b)` (*complete multiplicativity* + additive structure);
Hölder; and the Weil bound `Σ_{x mod p} |Σ_{b≤B} χ(x+b)|^{2r} ≪ B^r p + (2r)^{2r} B^{2r} p^{1/2}`, i.e. RH for the curves
  `y^d = ∏_i (x + b_i)` over `F_p`.

So Burgess uses both of the structures asked for. Note, however:
- **Aspect.** The saving is in the length-vs-modulus ratio `H/p^{1/4}`. A zero at fixed β is a feature of *one* `L(s,χ)`,
  i.e. of the long sums `Σ_{n≤x} Λχ(n)` with `x → ∞` at fixed `q`. There, short sums of `χ` are exactly periodic and
  bounded by Pólya–Vinogradov, and they carry no information on `Λχ`. To get to `Λ`, one either uses
  `L'/L` of the family (via growth, §1), or Vaughan's identity with Burgess as Type I input. That gives primes in short APs / least prime
  (Linnik-type `x ≥ q^{L}`). The power saving is again in `q`, and the zero-dependent term (exceptional zero,
  Deuring–Heilbronn) survives untouched. This is outcome (a).
- **Weil/RH over `F_p` does not transfer** [PROVED-here as a reduction]:
  - Weil controls zeros of `Z(C/F_p, T)` for auxiliary curves at *one* prime `p` (`|T| = p^{−1/2}`); zeros of `L(s,χ)/ℚ` are global.
  - Using Weil at each `p ≤ x` to certify a global statement means gluing local Frobenius certificates. That is exactly
    obstruction O1/O3: the global Frobenius of the arithmetic base has degree 1, and a degree-`p` Frobenius is local to `p`.
    A degree-scaling Frobenius exists only off the product formula (O4).
  - Source: `step5-determinant-positivity/docs/plans/step5-determinant/round2/function-field.md` §2–3, closed.

## 3. Vaughan/Heath-Brown bilinear sums and Vinogradov's minor arcs

[PROVED-classical] Vaughan (1977): if `|α − a/q| ≤ 1/q²` and `(a,q) = 1`, then
`Σ_{n≤x} Λ(n)e(nα) ≪ (x q^{−1/2} + x^{4/5} + x^{1/2}q^{1/2})(log x)^4`.

This is a **genuine power saving** `x^{−δ/2}` when `x^δ ≤ q ≤ x^{1−δ}`.
- The twist by `χ` mod `q₀` is harmless. Expand `χ(n) = τ(χ̄)^{−1} Σ_b χ̄(b) e(nb/q₀)`. This shifts α by `b/q₀`, which keeps
  the denominator `≍ q` up to factors of `q₀`. So the same bound holds for `Σ Λχ(n)e(nα)`. [PROVED-here]
- On the standard Hardy–Littlewood minor arcs (`(log x)^B < q ≤ x/(log x)^B`) one gets only `x(log x)^{−A}`. The power
  saving is confined to `q ≥ x^δ`. [PROVED-classical]

The bilinear mechanism: Type II sums `Σ_{m~M} Σ_{n~N} a_m b_n e(mnα)` (arbitrary bounded `a, b`) by Cauchy–Schwarz plus
geometric sums; Type I sums need `Σ_n e(mnα)` over an interval.
- The Euler product enters only through the *combinatorial* identity `Λ = μ * log`, or Heath-Brown's identity. That identity
  does not see zeros. It holds for every `g` with `g(1) = 1`, with `Λ_g = μ_g * (g·log)`. (For non-character `g` the Type I
  inner sums are no longer geometric, so only the Type II part transfers verbatim; see S4 §4.)

**Do the major arcs escape? Yes, by §0.**
- For `|η| ≤ 1/x` and `(q,q₀) = 1`, a zero ρ of `L(s,χ)` contributes `μ(q)x^ρ/(φ(q)ρ)` to `S(a/q + η)`.
  [PROVED-here from `e(na/q) = φ(q)^{−1} Σ_ψ τ(ψ̄)ψ(na)` for `(n,q) = 1`; the terms with `ψ ≠ 1` involve zeros of the *other*
  functions `L(s,χψ)`.] Its ratio to the Vaughan bound is at most `x^{β−1}q^{−1/2} < 1` for every `q`.
- The L² route, Parseval `∫_0^1 |S|² = Σ Λ²`, subtracted against the minor arcs, gives at best exceptional-set / mean-square
  statements: zero density (c), the circle-method analogue of BV.
- Conversely, a power saving `≪ x^{1−δ}` for `S(α)` on the major arc at `q = 1` is `ψ(x,χ) ≪ x^{1−δ}`. That is a two-sided
  PNT error and quasi-GRH: (e), type A by §8.1.

## 4. Kloosterman sums, Deligne, dispersion (Linnik, BFI, Zhang)

[PROVED-classical] Weil `|S(m,n;c)| ≤ τ(c)(m,n,c)^{1/2}c^{1/2}`; Deligne's hyper-Kloosterman / incomplete-sum bounds
(Friedlander–Iwaniec, Heath-Brown `d₃`); Deshouillers–Iwaniec sums of Kloosterman sums via Kuznetsov.

The **power savings** they deliver:
1. Divisor problems in APs beyond level 1/2 with power savings:
   `d₃` to level `x^{1/2+1/82}` (Friedlander–Iwaniec, Heath-Brown); `d(n)d(n+h)` (Estermann, Deshouillers–Iwaniec);
   `Σ λ_f(n)λ_f(n+h)` (Good, Blomer) [from memory].

   These are **product series**: `d_k` is the coefficient of `ζ^k` and `λ_f` of an automorphic L. So the log-derivative
   defect vanishes, `D ≡ 0`, which is the loophole already closed in §8.1. They are consistent with, and say nothing about,
   zeros of `L(s,χ)`.
2. Kloosterman savings *inside* the dispersion method for primes. BFI (1986–89) give level `x^{4/7}` (well-factorable
   weights, fixed `a`). Zhang / Polymath give level `x^{1/2+7/300}` for smooth moduli [from memory]. In both, the saving for
   **primes is `(log x)^{−A}` only**:
   - the Kloosterman/Weil step bounds the off-diagonal, which is power-saving;
   - the diagonal and the small-modulus Type II input are Siegel–Walfisz. A fixed-β zero of `L(s,χ)` for one small-conductor
     `χ` is precisely a Siegel–Walfisz violation at rate `x^{β−1}`, and it sits in that diagonal term. It is the "signal" of §0.
   - Averaged over `q ≤ Q`, its contribution is `x^β log Q`. This is invisible against `x(log x)^{−A}`, and it would be
     visible only against a power saving, which would be (e).
3. Kloosterman / spectral inputs for L-functions (Iwaniec, Conrey–Iwaniec Weyl-type subconvexity for quadratic χ, moments)
   are growth or moment bounds. So §1 applies: (c).

## 5. Closing checks against the controls

| input | uses Euler prod.? | uses additive ℤ? | holds for DH (O6)? | zero-sensitive aspect? | outcome |
| --- | --- | --- | --- | --- | --- |
| Burgess (Weil over `F_p`) | complete mult. | yes (shift) | output (growth in q) transfers to DH-type combos | no: `q`-aspect, fixed `t` | (c) via §1; with Vaughan: (a) |
| Weyl/vdC/Bourgain subconvexity | no (Hurwitz sums) | yes | yes, `μ_f ≤ μ_L` exactly (§1a) | no: `t`-aspect | (c) (Backlund) |
| Growth + 3-4-1 (Landau) | yes | via φ | DH fails 3-4-1 | `σ` near 1 only | (a)/(b) |
| Vaughan/Vinogradov minor arcs | identity only | yes | n/a (no Λ) | no: signal/bound `x^{β−1}q^{−1/2}` | (c) at best; major arcs need (e) |
| Kloosterman/Deligne for `d_k`, `λ_f` | product series | yes | n/a | `D ≡ 0` | no information (§8.1 loophole) |
| BFI / Zhang dispersion for primes | yes | yes | n/a | diagonal = Siegel–Walfisz | (c)/(a): log savings; power = (e) |
| Weil/Deligne as "RH over `F_p`" | function field | — | — | local to one `p` | closed: O1/O3/O4 |

## VERDICT

[NEGATIVE] Every genuine unconditional power-saving additive input maps to a closed outcome:
- **Burgess**: a power saving in `q` at fixed height. It enters zeros only as a growth bound, giving (c) zero density via
  Jensen/Backlund. Combined with Vaughan it gives least-prime / Linnik results, (a). Its Weil input is RH over `F_p` for
  auxiliary curves and does not transfer (O1/O3/O4, closed).
- **Weyl / van der Corput / Bourgain subconvexity**: a growth bound. DH satisfies the identical bound (§1a), so it cannot
  exclude a fixed-β zero. With the Euler product, even Lindelöf is *equivalent* to an `o(log T)` zero count (Backlund),
  giving (c). Via Landau's 3-4-1 theorem it gives only width `≪ 1/log log t` (→ 0 along a sequence of `t`), i.e. (a)/(b).
- **Vaughan / Heath-Brown Type I/II and Vinogradov minor arcs**: a real power saving, but only for `x^δ ≤ q ≤ x^{1−δ}`.
  There a fixed-β zero has relative size `x^{β−1}q^{−1/2}` (§0), so the bound is blind to it. The major arcs carry the
  zero, and a power saving there is `ψ(x,χ) ≪ x^{1−δ}`, which is (e), type A. The L² combination gives at most (c).
- **Kloosterman / Deligne / dispersion (Linnik, BFI, Zhang)**: power savings exist only for product series (`d_k`, `λ_f`,
  shifted divisor sums), where `D ≡ 0` and there is no information (§8.1). For primes the savings are log-power because the
  diagonal is Siegel–Walfisz, giving (c)/(a). A power-saving version is (e).

No POSITIVE candidate. The structural reason, common to all four: each power saving lives in an aspect (large `t`, large
`q`, short `H` relative to `q`, minor `α`, or off-diagonal) where a fixed-β zero has a vanishing Fourier coefficient. The aspect
where the zero lives (bounded `t`, `q = O(1)`, long sums) has only `(log x)^{−A}` unconditionally, and a power saving there
is the type A/GRH-strength input already excluded.
