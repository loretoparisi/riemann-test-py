# M6: adversarial mechanisms and the structural lemma for x-bounds on M(x, χ₋₄)

Strand M6 of the Step 5 Möbius / Liouville scout (brief: `BRIEF.md`). Throughout, χ = χ₋₄,
M(x) = M(x, χ) = Σ_{n≤x} μ(n)χ(n), L(s) = L(s, χ), s = σ + it. No step assumes GRH, `PickHypF` or a conjecture.
Numerics: `m6_control.py` (same directory), log `/workspace/claude-loop/logs/mobliou-m6-control.log`; floats, not certified.

**Summary.** An x-bound on M is either a reformulation of a zero-free region (power bounds: a half-plane) or of
class (b) (sub-power bounds: a region shrinking to σ = 1). The proved sub-power bounds are *blind*: they also hold for
O-FE's inverse coefficients, for an explicit **integer-supported ±1 multiplicative control f_S** (new here, Lemma B3),
whose Dirichlet series has a singularity at any chosen β₀ ∈ (0, 1), and, by citation, for DMV-type Beurling systems.
So "ℕ-structure + multiplicativity + bounded values + the classical error term" cannot give any zero-free half-plane.
What separates χ₋₄ from f_S is the *periodicity of χ* (additive structure of the twist). The only known method that
exploits it at the level of zeros (Vinogradov–Korobov exponential sums) gives class (b). Verdict: NEGATIVE, stop.

---

## A. The Mellin–Perron dictionary

### Lemma A1 (partial summation) [PROVED-here]

Let a_n be complex, A(x) = Σ_{n≤x} a_n. If A(x) = O(x^θ) for some θ ≥ 0, then D(s) = Σ a_n n^{-s} converges for σ > θ and
D(s) = s ∫_1^∞ A(u) u^{-s-1} du, which is holomorphic on σ > θ.

*Proof.* For 1 ≤ N < N′, Abel summation gives
Σ_{N<n≤N′} a_n n^{-s} = A(N′)N′^{-s} − A(N)N^{-s} + s ∫_N^{N′} A(u) u^{-s-1} du.
The boundary terms are O(N^{θ−σ}) → 0. The integral is O(|s| ∫_N^∞ u^{θ−σ−1} du) = O(|s| N^{θ−σ}/(σ−θ)), so the series is
Cauchy and converges, with the stated integral formula (N = 0, N′ → ∞). The integral converges locally uniformly on
σ ≥ θ + η for every η > 0, so it is holomorphic. ∎

The same proof works verbatim for a Stieltjes measure dA on [1, ∞) (Beurling systems).

### Corollary A2 (power bounds are half-planes) [PROVED-here]

If M(x, χ) = O(x^θ) with θ < 1, then L(s, χ) ≠ 0 on σ > θ.

*Proof.* By A1, Σ μχ(n) n^{-s} is holomorphic on σ > θ. It equals 1/L(s) on σ > 1, so 1/L continues holomorphically to σ > θ.
L is entire. At a zero ρ with Re ρ > θ, 1/L would have a pole, a contradiction. ∎

**Converse** [CITED: Titchmarsh, *Theory of the Riemann zeta-function*, §14.2 and §14.25 (from memory), proved there for ζ and
θ = 1/2; the argument (Borel–Carathéodory on log L in the zero-free half-plane, then Hadamard three circles) works for any
θ ∈ [1/2, 1) and for L(s, χ)]. If L(s, χ) ≠ 0 on σ > θ, then 1/L(s) ≪_ε |t|^ε on σ ≥ θ + ε, and by truncated Perron
M(x, χ) = O(x^{θ+ε}). So, up to ε:

> **M(x, χ) = O(x^{θ+ε}) for every ε > 0 ⇔ L(s, χ) ≠ 0 on σ > θ.** [REFORMULATION]; θ = 1/2 is [REFORMULATION ≡ GRH].

### Lemma A3 (sub-power bounds from regions near σ = 1) [PROVED-here, standard truncated-Perron sketch; CITED: Montgomery–Vaughan, *Multiplicative Number Theory I*, ch. 6 (from memory)]

Suppose η(t) is positive, nonincreasing and ≤ 1/2, L(s) ≠ 0 in the region R = {σ ≥ 1 − η(|t|+3)}, and 1/L(s) ≪ log(|t|+3) in R.
Then M(x) ≪ x (log x)² exp(−ω(x)/2) with ω(x) = min_{T≥3} (η(T) log x + log T).

*Sketch.* Truncated Perron with c = 1 + 1/log x: M(x) = (2πi)^{-1} ∫_{c−iT}^{c+iT} x^s/(s L(s)) ds + O(x log x / T).
Shift to σ = 1 − η(T). The left segment is ≪ x^{1−η(T)} log² T, and the horizontal segments are ≪ x log T / T. Choose T to
minimise. ∎

Duality table (the exponents in ω are the standard ones):

| zero-free region (shape of η) | dual bound on M(x, χ) | status |
| --- | --- | --- |
| η = c / log t (de la Vallée Poussin) | x exp(−c′ √log x) | [CITED: classical, fixed modulus (from memory)] |
| η = c (log t)^{−2/3}(log log t)^{−1/3} (Korobov–Vinogradov) | x exp(−c′ (log x)^{3/5}(log log x)^{−1/5}) | [CITED: Walfisz 1963 for μ; same for μχ with fixed modulus (from memory)]. **Best known unconditional bound.** |
| η ≡ δ (half-plane σ > 1 − δ) | x^{1−δ+ε} | **not known for any δ > 0** (open even for ζ) |
| η ≡ 1/2 | x^{1/2+ε} | [REFORMULATION ≡ GRH] |

**Consequence.** The best proved bound is f_KV(x) = x exp(−c(log x)^{3/5}(log log x)^{−1/5}). It has the form x·ε(x) with
ε(x) → 0 more slowly than every power. The dual region shrinks to σ = 1: class (b). By A2, any improvement to f(x) = x^{1−δ},
δ > 0, would prove a zero-free half-plane σ > 1 − δ. That is a new theorem, not a known unconditional input.

**Remark A4 (what partial summation alone extracts from a sub-power bound)** [PROVED-here]. If |M(x)| ≤ x E(x) with
∫_1^∞ E(u) du/u < ∞, then the A1 integral converges absolutely on σ ≥ 1. So 1/L extends continuously to σ ≥ 1, and
L(1 + it) ≠ 0. That is exactly PNT-strength information: nothing on σ < 1 follows from the bound by partial summation.
A Tauberian converse "bound ⇒ region of the dual shape" is known for ψ(x) [CITED: Pintz 1980 (from memory)]. For M I have
not checked it [CONJ]. Either way it would be class (b).

---

## B. Blindness of the proved bounds

### Lemma B1 (transfer lemma) [PROVED-here]

Let g be arithmetic, with Σ_m |g(m)| m^{-σ₁} < ∞ for some σ₁ < 1. Let a = μχ ∗ g and A(x) = Σ_{n≤x} a(n).
Suppose |M(y)| ≤ y E(y) for y ≥ 1, with E nonincreasing and 0 < E ≤ 1. Then

|A(x)| ≤ x E(√x) Σ_m |g(m)|/m + x^{(1+σ₁)/2} Σ_m |g(m)| m^{−σ₁}.

*Proof.* A(x) = Σ_{m≤x} g(m) M(x/m). For m ≤ √x, |M(x/m)| ≤ (x/m) E(x/m) ≤ (x/m) E(√x). For m > √x, use |M(x/m)| ≤ x/m
and 1/m = m^{−σ₁} m^{σ₁−1} ≤ m^{−σ₁} x^{(σ₁−1)/2}. Add the two ranges. ∎

For E = E_dVP or E_KV, E(√x) has the same shape as E(x), with c replaced by c·2^{−1/2} or c·2^{−3/5}. The power term
x^{(1+σ₁)/2} is smaller than either. **So every such a inherits the best proved bound on M, shape included.**

### Lemma B2 (O-FE) [PROVED-here]

Let G = L(s)(1 + p^{β₀−s})(1 + p^{1−β₀−s}), with p a fixed prime and β₀ ∈ (1/2, 1), and let b be the coefficients of 1/G.
Then:

(i) b = μχ ∗ c, with c supported on the powers of p and
c(p^k) = (−1)^k (p^{(k+1)β₀} − p^{(k+1)(1−β₀)}) / (p^{β₀} − p^{1−β₀}), so |c(p^k)| ≍_p p^{kβ₀}.

(ii) M_G(x) := Σ_{n≤x} b(n) = O(x exp(−c′ (log x)^{3/5}(log log x)^{−1/5})), the KV shape.

(iii) M_G(x) ≠ O(x^θ) for every θ < β₀, so M_G = Ω(x^{β₀−ε}).

*Proof.* (i) Expand 1/((1 + p^{β₀}z)(1 + p^{1−β₀}z)) with z = p^{−s}. (ii) Σ_k |c(p^k)| p^{−kσ₁} < ∞ for σ₁ ∈ (β₀, 1); apply B1.
(iii) 1 + p^{β₀−s} = 0 at s = β₀ + iπ(2k+1)/log p. These are zeros of G, because L is entire and 1 + p^{1−β₀−s} vanishes only on
σ = 1 − β₀ ≠ β₀. So 1/G has poles on σ = β₀. Apply A1 as in A2. ∎

So the statement "M = O(x^{θ}) with θ < β₀" separates χ₋₄ from O-FE. Proving it for χ₋₄ is the half-plane σ > θ
[REFORMULATION]. The proved bound (KV or dVP) holds for O-FE too: **it is blind to O-FE.**

Remark: b is multiplicative but unbounded (|b(p^k)| ≍ p^{kβ₀}), so Halász, Matomäki–Radziwiłł (MR) and Tao do not apply to b
verbatim. A single term b(p^k) with p^k ≈ x has size ≈ x^{β₀}, so the short-interval statement "Σ_{x<n≤x+h} b(n) = o(h)
for almost all x" fails for h ≤ x^{β₀}. That failure is a failure of the per-prime bound (S5), the closed local family, not a
zero constraint. The next control removes it.

### Lemma B3 (integer-supported ±1 control f_S; new adversarial mechanism) [PROVED-here]

Fix β₀ ∈ (0, 1). Define S ⊂ {p ≡ 1 mod 4} greedily: go through the primes p ≡ 1 mod 4 in increasing order, keep a running
sum A(p) = Σ_{q≤p, q≡1(4)} q^{β₀−1}, and put p in S iff #S(<p) < A(p). Then |#S(x) − A(x)| ≤ 1 for all x (induction).
Let ψ be completely multiplicative, with ψ(2) = 0, ψ(p) = χ(p) for p ∉ S and ψ(p) = −χ(p) = −1 for p ∈ S (so f_S(p) = μ(p)ψ(p) = +1 there) (review fix: the original text said −χ(p) = +1; the script and the local factors in (ii) use ψ(p) = −1).
Let f_S = μψ. Then:

(i) f_S is multiplicative, supported on the odd squarefree integers (the same support as μχ), and ±1-valued there.
It differs from μχ only at the n divisible by a prime of S, and #S(x) ≍ x^{β₀}/log x.

(ii) f_S = μχ ∗ g, where g ≥ 0 is multiplicative with g(p^k) = 2 for p ∈ S and k ≥ 1, and g = 0 at all other prime powers.
Σ g(m) m^{−σ} = Π_{p∈S} (1 + p^{−σ})/(1 − p^{−σ}), which converges for σ > β₀ and diverges at σ = β₀.

(iii) M_{f_S}(x) = O(x exp(−c′ (log x)^{3/5}(log log x)^{−1/5})), the same KV shape as M(x, χ).

(iv) M_{f_S}(x) ≠ O(x^θ) for every θ < β₀. F(s) = Σ f_S(n) n^{−s} = 1/L_ψ(s) has no holomorphic continuation to any
half-plane containing β₀.

*Proof.* (i) is immediate from the definitions.

(ii) Compare local factors. For p ∈ S, the factor of F·L is (1 + p^{−s})(1 − p^{−s})^{−1} = 1 + 2Σ_{k≥1} p^{−ks}. For the
other odd p, the factors of F and of 1/L agree. Partial summation against #S(u) = A(u) + O(1) gives
Σ_{p∈S, p≤X} p^{−σ} = Σ_{q≤X, q≡1(4)} q^{β₀−1−σ} + O(1). This is bounded for σ > β₀. At σ = β₀ it is Σ_{q≡1(4)} 1/q,
which diverges [CITED: Dirichlet / Mertens in APs].

(iii) Apply B1 with σ₁ ∈ (β₀, 1).

(iv) Suppose M_{f_S} = O(x^θ) with θ < β₀. By A1, F is holomorphic on σ > θ, so it is continuous at σ = β₀. On σ > 1,
F = G_g/L, where G_g(s) = Σ g(m) m^{−s}. G_g is holomorphic on σ > β₀ and L is entire, so F = G_g/L on σ > β₀ away from
the zeros of L (identity theorem). On real σ ∈ (0, 1), L(σ, χ₋₄) = 1 − 3^{−σ} + 5^{−σ} − … is an alternating series with
decreasing terms, so L(σ) ≥ 1 − 3^{−σ} > 0 [PROVED-here]. It is continuous and positive at β₀. But
G_g(σ) ≥ 1 + 2Σ_{p∈S} p^{−σ} → +∞ as σ → β₀⁺ (monotone convergence and (ii)). So F(σ) → +∞, which is a contradiction. ∎

**Corollary B4 (Liouville version)** [PROVED-here, for β₀ ∈ (1/2, 1)]. Σ λψ(n) n^{−s} = ζ_{odd}(2s)·F(s).
The factor ζ_{odd}(2s) is holomorphic and nonzero near real σ > 1/2. So Σ_{n≤x} λ(n)ψ(n) = Ω(x^{β₀−ε}), while the
L(x)-analogue of (iii) holds by B1 (with g replaced by g ∗ (coefficients of ζ_{odd}(2s)), still absolutely convergent for σ > β₀).

**Numerics** (`m6_control.py`, β₀ = 0.9, floats): #S(10⁷) = 74292. M_{f_S}(x)/x^{0.9} is 0.5427, 0.5365, 0.5374, 0.5382 and 0.5380
at x = 10³, 10⁴, 10⁵, 10⁶ and 10⁷. Meanwhile max_{y≤x} |M(y, χ₋₄)|/√x stays in 0.34–0.52. This matches (ii): G_g behaves like
C/(s − β₀) near β₀, because 2Σ_{p∈S} p^{−s} ≈ log ζ(s + 1 − β₀). So the planted singularity is a simple pole, and
M_{f_S}(x) ∼ C′ x^{β₀}.

(review fix) Precise status. [PROVED-here, review] Partial summation against #S(u) − A(u) = O(1) gives
Σ_{p∈S} p^{−s} = Σ_{q≡1(4)} q^{β₀−1−s} + (holomorphic on σ > 0), and Σ_{q≡1(4)} q^{−w} = ½ log ζ(w) + ½ log L(w, χ) + (holomorphic on Re w > 1/2)
on Re w > 1. Hence G_g(s) = ζ(s + 1 − β₀) L(s + 1 − β₀, χ) H(s), H holomorphic and non-vanishing on σ > σ* := max(0, β₀ − 1/2, β₀/3),
so F = G_g/L continues **meromorphically** to σ > σ* with a **simple pole at s = β₀** (residue (π/4)H(β₀)/L(β₀, χ) ≠ 0).
The asymptotic M_{f_S}(x) ∼ C′x^{β₀} is numerical only [not proved]; (iv) proves Ω(x^{β₀−ε}).
The singularity is **real**. That suffices to show that the hypotheses cannot force holomorphy of Σ f(n)n^{−s} on any half-plane
(for μχ this is exactly a zero-free half-plane). It does not by itself rule out hypotheses that also use real-axis positivity
(L(σ) > 0 is elementary for χ₋₄, and f_S violates its analogue L_ψ(σ) > 0 near β₀⁺). For that, use the non-real ±1 version in
M3 §3 (oscillating target; F = L·(s − ρ₀)(s − ρ̄₀)·H, F(σ) > 0 on the real axis), which the review checked numerically
(`mobliou_review.py` item [7]). f_S and O-BM are the same mechanism (flip p ≡ 1 mod 4 with local density p^{β₀−1}): M6's L_ψ = 1/F
has a simple zero at β₀ exactly like M3's F.

**What B3 kills.** f_S is a bounded (±1) real multiplicative function on ℕ itself. It lies in the same pretentious class as μχ,
because Σ_p |f_S(p) − μχ(p)|/p = 2Σ_{p∈S} 1/p < ∞. So every theorem of the form "for all multiplicative f: ℕ → [−1, 1] that
are non-pretentious [and satisfy the classical error bound], conclusion C(f)" applies to f_S whenever it applies to μχ. This
covers Halász, MR (short intervals, almost all x), Tao's logarithmic two-point Chowla, the Tao–Teräväinen odd-order results and
sign-pattern results [CITED: the respective papers, as stated for bounded / non-pretentious multiplicative functions
(from memory)]. Since β₀ ∈ (0, 1) is arbitrary, **no such C(f) can imply that Σ f(n) n^{−s} is holomorphic on any fixed
half-plane σ > 1 − δ, δ > 0**. For μχ that holomorphy is exactly "L ≠ 0 on σ > 1 − δ". These results are therefore (N), and
in terms of zeros they are at most (b). (MR and Tao give o(h) and logarithmic-mean statements. Their only zero-side content
is inherited from L(1 + it) ≠ 0.)

### B5. Beurling systems [CITED: Diamond, Montgomery, Vorhauer, "Beurling primes with large oscillation", Math. Ann. 334 (2006) 1–36 (from memory); discrete refinements by W.-B. Zhang and by Broucke–Debruyne–Vindas, Adv. Math. 2020 (from memory)]

Statement as I recall it (from memory, not checked against the paper). Landau showed that a Beurling system with
N(x) = Ax + O(x^θ), θ < 1, satisfies ψ(x) = x + O(x exp(−c√log x)), via a de la Vallée Poussin region for ζ_B. DMV construct
a system with N(x) = Ax + O(x^θ) for which this is sharp: ψ(x) − x = Ω(x exp(−c′√log x)), and ζ_B has infinitely many zeros
ρ_k = β_k + iγ_k with 1 − β_k ≍ 1/log γ_k, so β_k → 1. Broucke–Debruyne–Vindas have a discrete system with
N(x) = Ax + O(x^{1/2+ε}) and oscillation Ω(x exp(−c√(log x log log x))).

**Deduction** [PROVED-here, given the citation]. By the Stieltjes form of A1, the Beurling Möbius sum of such a system is not
O(x^{1−δ}) for any δ > 0, yet it is o(x) (Beurling PNT ⇒ M_B = o(x) under Landau's hypotheses [CITED (from memory)]). Let H_B
be the hypotheses "Beurling multiplicative structure, μ_B(p) = −1 exactly, |μ_B| ≤ 1, N(x) = Ax + O(x^θ), PNT with the classical
error". A DMV system satisfies H_B and has zeros with β arbitrarily close to 1. So H_B implies no zero-free half-plane, and no
region beyond the dVP shape. Any argument that uses only H_B is therefore class (b) at best.

### Summary of the blindness mechanisms

| control | structure kept | M-bound that holds | singularity in σ < 1 |
| --- | --- | --- | --- |
| O-FE (B2) | exact FE, multiplicative, ℕ | KV shape | poles on σ = β₀ |
| f_S (B3) | ℕ, multiplicative, ±1, same support as μχ, same pretentious class | KV shape | simple pole at real β₀, any β₀ ∈ (0, 1); meromorphic on σ > max(0, β₀−1/2, β₀/3) (review fix) |
| DMV Beurling (B5) | μ_B(p) = −1 exactly, N(x) = Ax + O(x^θ), PNT | o(x), and dVP shape (from memory) | zeros β_k → 1 |
| DH | exact FE, no Euler product | fails even o(x) (zeros in σ > 1) | zeros in σ > 1 |
| O8 literal | none (rational factor (s−ρ₀)/(s−ρ₁) is not a Dirichlet series) | M undefined | planted. O-FE and f_S are its Dirichlet-series-preserving versions |

---

## C. The key extra axiom

What does χ₋₄ have that the controls lack?

- DMV lacks **ℕ** (N(x) = Ax + O(x^θ) instead of ⌊x⌋).
- O-FE lacks **(S5)** at p.
- f_S has ℕ, exact multiplicativity, |f| ≤ 1, the same support, the same pretentious class and the same classical M-bound. It lacks
  **periodicity of the twist**: ψ agrees with χ₋₄ except on the sparse set S, so ψ is not periodic, and L_ψ has no
  meromorphic continuation or FE (it has a singularity at β₀).

So "integer structure + bounded multiplicative μχ-type function" is **not** the key axiom: B3 satisfies it with a singularity at any
β₀ [PROVED-here]. The extra input needed is global and additive: that the twist is a **periodic** Dirichlet character, i.e. that
1/F is a degree-1 automorphic L-function with its analytic continuation. That is the whole object, not a detachable axiom.

**Has ℕ + periodicity ever produced a zero-free half-plane?** No. No zero-free half-plane σ > 1 − δ is known for ζ or for any
L(s, χ) [CITED: standard; open]. The methods that use the additive structure of ℕ and of χ are these:

- **Vinogradov's method** (exponential sums Σ n^{−it} = Σ e(−(t/2π) log n), Taylor expansion plus the mean-value theorem)
  gives |ζ(σ + it)| ≪ t^{B(1−σ)^{3/2}} log^{2/3} t near σ = 1, and likewise for L(s, χ). Via the Landau / Hadamard–de la Vallée
  Poussin argument this gives the Korobov–Vinogradov region η(t) ≍ (log t)^{−2/3}(log log t)^{−1/3}
  [CITED: Korobov 1958, Vinogradov 1958; Richert 1967 for the explicit ζ bound (from memory)]. **Class (b).**
- **Mean values, large values and zero density** (Ingham, Huxley, Guth–Maynard 2024 (from memory)) use ℕ through the mean-value
  theorem for Dirichlet polynomials. **Class (c).**
- **Sieve / Halász / MR / Tao.** These use only multiplicativity and boundedness, so B3 makes them blind. **(N).**

No method is known that converts ℕ-periodic structure into a power saving in M. By A2, that would be equivalent to a new
half-plane.

---

## D. Stop criterion

Under the brief, a candidate counts only if it is (Z), i.e. has zero content for β ∈ (1/2, 1 − δ] beyond density, fails for
the controls, and is not a reformulation. Sections A–C show:

1. Power bounds on M or L(x) are [REFORMULATION] of half-planes, and of GRH at θ = 1/2 (A2).
2. All proved bounds have sub-power shape, are (b) (A3, A4), and are satisfied by O-FE, f_S and (in the Beurling analogue) DMV (B1–B5).
3. Cancellation theorems from multiplicative / sieve methods apply to f_S, so they cannot exclude a singularity at any β₀ (B3).
4. The only ℕ-additive method with zero output is Vinogradov–Korobov, which is (b).

Each sub-problem converged to a closed class, and none diverged. **M6 verdict: NEGATIVE. Stop this strand.** Recommend closing
the "x-bounds on M / L(x)" family with Lemma B3 as the certificate.

## Verdict table

| candidate | class | controls that satisfy it | reason |
| --- | --- | --- | --- |
| M(x,χ) = O(x^θ), θ < 1 | REFORMULATION (half-plane σ > θ); θ = 1/2 is ≡ GRH | O-FE, f_S for β₀ < θ; fails for β₀ > θ | A2 and converse: equivalent to zero-free σ > θ. Its failure on controls is a zero / singularity statement |
| M = O(x exp(−c√log x)) (dVP) or KV shape | (b), N | O-FE (B2), f_S for every β₀ (B3), DMV (dVP shape, from memory) | B1 transfer; dual region shrinks to σ = 1 |
| M = o(x) (PNT in APs) | (b), N | O-FE, f_S, DMV | Only L(1+it) ≠ 0 (A4) |
| L(x, χ) = Σ λχ: same three bounds | same as above | f_S via B4 (β₀ > 1/2) | ζ(2s)·F; same proofs |
| Halász / MR short intervals / Tao log-Chowla / sign patterns for μχ | N; at most (b) | f_S (bounded, multiplicative, same pretentious class) | Uses only multiplicativity and boundedness; B3 has a singularity at any β₀. O-FE violates MR only through (S5), the closed local family |
| "ℕ + multiplicative + \|f\| ≤ 1 + classical error ⇒ half-plane" | false [PROVED-here] | f_S is a counterexample | B3 (iv) |
| "Beurling structure + μ_B(p) = −1 + PNT ⇒ half-plane" | false [CITED DMV 2006 (from memory)] | DMV systems | Zeros with β_k → 1 |
| Vinogradov–Korobov (uses ℕ and periodicity) | (b) | not satisfied by f_S (no continuation), but only near σ = 1 | Region η ≍ (log t)^{−2/3}(log log t)^{−1/3} |
| Ω-results M = Ω(x^{1/2}) | N | every control with zeros on σ ≥ 1/2 | Lower bounds are produced by any zero; no exclusion content |
