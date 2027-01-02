# V1: Voronin universality and its variants for L(s, χ₋₄)

Strand V1 of the Step 5 value-distribution scout ([BRIEF](BRIEF.md)). Research evidence only. It is not progress on
`PickHypF` or on GRH. No Lean. Literature is cited from memory and flagged that way. Numbers are uncertified floats
(log: `/workspace/claude-loop/logs/valdist-v1-ofe-recurrence.log`).

Notation: S = {1/2 < σ < 1}. K ⊂ S is compact with connected complement. H(K) is the set of functions continuous on K
and analytic in K°. d₋(A) is the lower density (1/T)·meas(A ∩ [0,T]) as T → ∞. Write L = L(s, χ₋₄).
Bohr–Landau (BL) means N(σ, T) = o(T) for every fixed σ > 1/2 [CITED: Bohr–Landau 1914 (from memory); class (c)].

## 1. The theorems

**T1 Voronin universality** [CITED: Voronin 1975 for ζ and Dirichlet L on disks |s−3/4| < r < 1/4; Bagchi 1981 and
Reich 1977 for general K with positive lower density (from memory)]. Let f ∈ H(K) with **f ≠ 0 on K**. Then for every
ε > 0, d₋{τ : max_K |L(s+iτ) − f(s)| < ε} > 0. This holds for χ₋₄.
- Joint version [CITED: Voronin 1975, Gonek 1979, Bagchi 1981 (from memory)]: the same holds simultaneously for the
  L(s, χ_j) of pairwise non-equivalent characters, with independent non-vanishing targets f_j.
- Zero content: **(N)**. The targets do not vanish. The proof (Bagchi) identifies the limit law of τ ↦ L(·+iτ) on
  H(K) with the law of the random Euler product L(s, ω) = ∏_p (1 − χ(p)ω_p p^{−s})^{−1}. That identification is
  unconditional and uses only the mean square on σ > 1/2. The support of the law is {f ∈ H(K): f ≠ 0} ∪ {0}.
  Every off-line zero is consistent with it.

**T2 Non-strong universality: the Rouché argument** [PROVED-here; classical, e.g. Steuding LNM 1877 (from memory)].
L is not strongly universal. Take f(s) = s − s₀ on K = {|s − s₀| ≤ r} ⊂ S and ε < r. Suppose the set of τ with
max_K |L(s+iτ) − f| < ε had positive lower density d. On each such τ, Rouché gives a zero of L in K + iτ. Each zero is
counted by a τ-set of measure ≤ 2r. So N(σ₀ − r, T) ≥ dT/(2r) − O(1), which contradicts BL.
- Checked carefully. This needs only positive *lower* density and BL, so it is exactly **⟸ zero density (c)**. It says
  nothing about a single zero.
- The "existence" version ("for all f with zeros, all ε, some τ exists") would need infinitely many off-line zeros in
  arbitrary configurations. GRH makes it false, but its failure is not known unconditionally. That is open [CONJ-level],
  not an input.

**T3 Strong universality of other functions** [CITED (from memory)]:
- ζ(s, a) with a transcendental or rational a ∉ {1/2, 1} is strongly universal, i.e. T1 holds for every f ∈ H(K),
  zeros allowed [Bagchi 1981, Gonek 1979]. The consequence is ≫ T zeros in every substrip [Gonek].
- Linear combinations Σ c_j L(s, χ_j) with at least 2 nonzero terms and non-equivalent χ_j are strongly universal
  [Kaczorowski–Kulas 2007, "zeros of linear combinations"; also Laurinčikas–Šiaučiūnas-type results].
  - Proof [PROVED-here from the joint T1]: write f = c₁f₁ + c₂f₂ with f₂ ≡ M constant and M so large that
    f₁ = (f − c₂M)/c₁ ≠ 0 on K.
  - **So DH is strongly universal**, with ≫ T zeros in every substrip, consistent with its failure of BL.
- Zero content: (Z) for those functions (positive density of zeros). For L it gives only T2, i.e. (c).

**T4 Bagchi's strong recurrence** [CITED: Bagchi 1981 thesis and Acta Math. Hungar. 50 (1987), "Recurrence in topological dynamics and the Riemann hypothesis" (from memory; Math. Z. 1982 is Bagchi's joint-universality paper); stated for L(s, χ) in
Steuding LNM 1877, Ch. 8 (from memory)]. GRH for χ₋₄ holds ⟺ for every K ⊂ S and every ε > 0,
d₋{τ : max_K |L(s+iτ) − L(s)| < ε} > 0.
- ⇒: T1 with f = L|_K, which is non-vanishing under GRH.
- ⇐: T2 applied to f = L|_K around a zero ρ ∈ K°.
- **Local form** [PROVED-here from T1 + BL]. For a fixed K, strong recurrence on K ⟺ L has no zero in K°, up to
  boundary zeros. So the criterion is a pointwise, disk-by-disk zero-freeness statement. Radius plays no role:
  self-approximation on all disks of radius r < r₀(δ) in {σ ≥ 1/2+δ, |t| ≤ H} ⟺ no zeros there.
- The unconditional "almost" versions are therefore exactly the disks inside known zero-free regions:
  - the classical region (a)/(b);
  - |t| ≤ H₀ with H₀ the verified GRH height (Platt-type) (d).
- Verdict: **[REFORMULATION ≡ GRH]**. The nontrivial direction ⇐ is BL (c). The GRH content sits in the assertion
  itself.

**T5 Generalised strong recurrence / self-approximation** [CITED (from memory): Nakamura 2009, Acta Arith. 138, for
Dirichlet L with α algebraic irrational (and later transcendental); Pańkowski 2010 for rational α ≠ 0, ±1;
Nakamura–Pańkowski 2012–13 for the remaining real α ≠ 0 and related complex shifts; Garunkštis 2011, JNT, for
self-approximation of Dirichlet L. The exact division of α-cases between these papers is uncertain]. For real
α ≠ 0 (α = 1 trivial), every K and ε: d₋{τ : max_K |L(s+iατ) − L(s+iτ)| < ε} > 0, **unconditionally**.
- When {log p}_p ∪ {α log p}_p is linearly independent over ℚ (true for algebraic irrational α by Baker's theorem; it can
  fail for transcendental α, e.g. α = log 2/log 3, so "1, α independent" is not enough) this is immediate from joint
  universality of (L(s+iατ), L(s+iτ)) with
  both targets ≡ 1, and the difference is < 2ε. The rational cases need an extra arithmetic argument (Pańkowski).
- Zero content: **(N)**. Both shifts go to height ≍ τ, and the approximation is to a non-vanishing common target.
  α = 0 is exactly T4 (≡ GRH).
- **Where the zero content lives: uniformity as α → 0** [PROVED-here, sketch]. Suppose the density were ≥ c > 0
  uniformly for α = H/T, so that ατ ranges over [0, H]. If L had a zero ρ ∈ K° + iu₀ with u₀ ∈ (0, H), then the τ with
  ατ ∈ (u₀ − r/2, u₀ + r/2) have proportion ≍ r/H. The argument of T2 applied there forces ≫ T zeros, contradicting BL.
  So a uniform-in-α bound is again ≡ GRH on the box. The known proofs give densities that degenerate as α → 0 or as
  the height of α grows (from memory). This is **not a candidate**.

**T6 Discrete universality and recurrence** [CITED: Reich 1980; Bagchi 1981 (from memory)]. For h > 0 with
exp(2πk/h) ∉ ℚ for every k ≠ 0, T1 holds along τ = nh with positive lower density in n. The discrete strong recurrence
is ≡ GRH by the same proof (the ⇐ direction uses BL along the progression). Verdict: (N) for T1, ≡ GRH for T4.

**T7 Effective universality** [CITED (from memory): Good 1981; Laurinčikas 2000 (Lith. Math. J.); Garunkštis 2003
(explicit T(ε) and explicit positive density for f non-vanishing on |s| ≤ 0.06 with |log f| ≤ 1, approximating ζ on
|s − 3/4 − iτ| ≤ 0.0001, density/height of doubly-exponential type in ε^{−c}); Garunkštis–Laurinčikas–Matsumoto–J.&R.
Steuding 2010, Publ. Mat., explicit uniform approximation for targets via Taylor data; Sourmelidis–Steuding and short-
interval universality (Laurinčikas, τ ∈ [T, T + T^{1/3+ε}])].
- Every effective version controls **log f** on a neighbourhood D ⊃ K. It therefore requires f ≠ 0 on D, so it is (N).
- **Quantitative shadow lemma** [PROVED-here, sketch]. Let ρ ∈ D \ K be a zero of L, and let ω ∈ (0,1) be the harmonic
  measure of ∂K at ρ in D \ K. By the two-constants theorem, if max_K |L(s+iτ) − L(s)| < ε and max_D |L(s+iτ)| ≤ M,
  then |L(s+iτ) − L(s)| ≤ ε^ω (2M)^{1−ω} near ρ. Once this is < min_C |L| on a small circle C around ρ, Rouché puts a
  zero near ρ + iτ. By BL, those τ have density 0.
  - Hence d(ε) := density of self-approximation on K satisfies d(ε) ≤ P(max_D |L(·, ω)| > M(ε)), with
    M(ε) ≍ ε^{−ω/(1−ω)}, by Bagchi's limit theorem.
  - So a lower bound on the self-approximation density on a zero-free K that is **uniform up to the zero set** (decaying
    slower than this random-model tail) would exclude zeros in the harmonic shadow of K.
  - No such bound is known. Known effective bounds depend on max_D |log f| with D zero-free, so they are circular here.
  - This is again ≡ zero-freeness of D (a quantitative form of T4). **Not a candidate.**

**T8 Denseness** [CITED (from memory): Bohr–Courant 1914, {L(σ+it)} dense in ℂ for 1/2 < σ ≤ 1; Voronin 1972, joint
density of (L, L′, …, L^{(n−1)}) in ℂⁿ; Ramachandra's denseness results for log ζ / on short segments; denseness on
σ = 1/2 is open]. Values only: **(N)**. a-points (a ≠ 0): ≫ T roots of L = a in every substrip [from T1], also (N).

## 2. Controls

In every case the Bagchi criterion T4 behaves as "**no non-recurrent zero in S**": strong recurrence fails iff some
zero has a neighbourhood whose configuration does not recur with positive density. For a function satisfying BL this is
⟺ no zeros in S. For functions whose zeros are themselves almost periodic, or strongly universal, it is blind.

- **DH**: strongly universal (T3) ⇒ universal and **strongly recurrent** (take f = DH|_K), despite ≫ T off-line zeros.
  The ⇐ direction of T4 is false for DH because BL fails. T1, T5, T6 and T8 hold.
- **O-FE**, G = L·E with E(s) = (1 + p^{β₀−s})(1 + p^{1−β₀−s}):
  - E depends on τ only through the phase p^{−iτ}, and that phase is independent of the {q^{−iτ}}_{q≠p} (ℚ-independence
    of log q).
  - So G is universal for non-vanishing targets: choose the phase θ and let L^{(p)} approximate f/(E_θ·p-factor).
  - G approximates exactly those targets with zeros that factor as E_θ·(non-vanishing): simple zeros on Re s = β₀ or
    1 − β₀, spaced 2π/log p. So G is not strongly universal, by BL for L.
  - Self-approximation of G: take τ with p^{−iτ} ≈ 1 (exactly τ ∈ (2π/log p)ℤ), so E recurs exactly. On
    K ∋ β₀ + iπ/log p, the G-recurrence reduces to the L^{(p)}-recurrence on K.
  - Hence **G strongly recurrent ⟺ L strongly recurrent ⟺ GRH(χ₋₄)**, up to one caveat (reviewer, 02 Jan): a zero of L
    lying exactly on Re s ∈ {β₀, 1−β₀} can be masked, since L(·+iτ) may approximate the non-vanishing target
    L·E/E(·+iτ) while an E-zero supplies the shifted zero. So precisely: GRH ⇒ G s.r. ⇒ L has no zero in S off those two
    lines. T4 does not see the planted zeros of G.
  - T5 (α ≠ 0) and T6 hold for G [PROVED-here from the joint argument above, sketch].
  - Numerics (p = 3, β₀ = 0.8, ρ* = 0.8 + iπ/log 3; script `/workspace/claude-loop/scratch-v1/v1_ofe_recurrence.py`,
    floats):
    - |G(ρ* + 2πik/log 3)| = 4·10⁻¹⁶, 8·10⁻¹⁵, 4·10⁻¹⁴ for k = 0, 10, 100. The planted zeros recur exactly.
    - On the disk |s − ρ*| ≤ 0.05, the density of τ ∈ [0, 500] with max |E(s+iτ) − E(s)| < 0.1 is 0.060 (a phase arc).
    - On the lattice τ_k = 2πk/log 3 (k ≤ 400), E recurs exactly, so the relative error max_K |G(·+iτ_k) − G|/max_K |G|
      is L's self-approximation error. It has median 0.61 and best values 0.064 (k = 208) and 0.068 (k = 262). The
      recurrence near the planted zero is rare but present, and it is limited only by L, as predicted.
- **O8″** (L·P_d(2^{−s}), zeros on the line β₀ + 2πik/log 2): identical to O-FE. Strongly recurrent ⟺ GRH(χ₋₄).
- **O8 / O8′ / O8c** (finitely many planted zeros, F = L·h):
  - The planted zero does not recur. By the argument of T2 applied to F (BL holds for F), F is **not strongly recurrent,
    unconditionally**. So T4 "separates" them, but only through BL, i.e. (c).
  - Universality T1 for F needs the random model of L·h. Its mean square is unknown for O8′, because of poles of
    1/ζ_K(s + 1 − β₀) that may lie in S if GRH fails for ζ_K, and the growth of e^G is unknown for O8. It is plausible
    but unproved. (N) anyway.
- **O7**: F is only defined along slits near its branch-type zeros, so universality and recurrence on disks are not
  defined there. It is blind/undefined (N).
- **Beurling**: with ℚ-independent log-primes and a mean-square bound, Bagchi's proof gives T1 [CONJ/(from memory),
  depending on the system]. DMV-type zeros have β → 1, so each compact K ⊂ S meets finitely many of them. T4 then holds
  on K iff K is zero-free, the same as for L. No separation beyond (b)/(c).

## 3. Answer to the key question

Is there an effective or quantitative universality statement whose **unconditional** proof would be contradicted by a
single off-line zero? **No.**
- Every unconditional statement (T1, T5, T6, T7, T8) approximates non-vanishing targets, or non-vanishing common
  targets at height ≍ τ. It is (N).
- The only zero-sensitive statements are the following, and all are ≡ GRH or pointwise zero-freeness:
  - self-approximation at a fixed base point (T4 and its local, discrete, α → 0-uniform and quantitative-shadow forms);
  - non-strong universality (T2).
- Their nontrivial direction is BL, i.e. (c).
- The disk-radius subtlety does not help. The local form of T4 is exact for every K, so "small disks" just means
  "zero-free small disks", which is known only in (a)/(b)/(d).
- The O-FE test shows that even the full GRH-equivalent criterion is structurally a statement about *non-recurrent*
  zeros. It is ≡ GRH for L only because BL forbids almost-periodic off-line zero families for L.

## 4. Control table

| Statement | Zero content | vs density | DH | O-FE / O8″ | O8, O8′, O8c | O7 | Beurling | Outcome |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T1 Voronin (+joint) | N | — | holds | holds | plausible (unproved) | undefined | holds (cond.) | N |
| T2 L not strongly universal | Z | ⟸ BL | fails (DH strongly univ.) | holds (not strongly univ.) | holds | — | holds | (c) |
| T3 strong universality (Hurwitz, Σc_jL_j) | Z for those fns | — | holds | fails | fails | — | — | not about L |
| T4 Bagchi strong recurrence | Z | ⇐ uses BL | **holds** | ⟺ GRH(χ₋₄) | fails (via BL) | undefined | ⟺ K zero-free | ≡ GRH |
| T4 local / small disks | Z | pointwise | holds | ⟺ GRH on K | fails on K ∋ ρ₀ | — | same | (a)/(b)/(d) known |
| T5 self-approx α ≠ 0 | N | — | holds | holds | plausible | — | cond. | N |
| T5 uniform as α → 0 | Z | forces BL contradiction | holds | ⟺ GRH | fails | — | — | ≡ GRH |
| T6 discrete | N / ≡GRH | as T1/T4 | as T1/T4 | as T1/T4 | as T1/T4 | — | — | N / ≡ GRH |
| T7 effective (Good, Garunkštis, GLMSS) | N (needs f ≠ 0 on D ⊃ K) | — | holds | holds | — | — | — | N |
| T7 shadow lemma (uniform density) | Z | ≡ zero-free D | — | — | — | — | — | ≡ GRH (quantitative) |
| T8 Bohr–Courant, Voronin denseness, a-points | N | — | holds | holds | holds | — | — | N |

No row is (Z), unconditional, stronger than density and not ≡ GRH.

**Verdict: REFORMULATION ≡ GRH** (Bagchi strong recurrence and all its local/effective/uniform variants). Everything
else is NO ZERO CONTENT (N), or DENSITY (c) (non-strong universality via Rouché + Bohr–Landau).
No CANDIDATE.
