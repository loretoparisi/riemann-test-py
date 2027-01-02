# P4 (LC): midpoint log-convexity of 𝓒ᴱ through a theta / Poisson representation

**Strand:** P4 of the Step 5 theta / Poisson scout ([BRIEF](BRIEF.md)). **Date:** 2027-01-02.
**Script:** [`p4_check.py`](p4_check.py) (4 pytest checks, about 3 s; `python p4_check.py` prints the full
table in about 2 min). **Logs:** `/workspace/claude-loop/logs/theta-p4-main.log`,
`/workspace/claude-loop/logs/theta-p4-pytest.log`. All numbers are **uncertified floats**
(python-flint `acb` midpoints at 53 bits, scipy `quad`). Nothing was certified with Arb.

## 0. The object, written out

Repo definitions: `phi χ s = 1/L(1−2s, χ)`, `H χ s = Γ(s+1)·dslope (phi χ) 0 s` (`GRHToNorm.lean`),
`countertermE χ α = (1/2π) ∫⁻ |H(1−α+iy)|² dy` (`CountertermConverse.lean`). Put s = 1−α+iy,
so w = 1−2s = (2α−1) − 2iy. Then

  𝓒ᴱ(α) = (1/2π) ∫_ℝ |Γ(2−α+iy)|² · |1/L(2α−1−2iy, χ) − 1/L(1, χ)|² / |1−α+iy|² dy ∈ [0, ∞],

with L(1, χ₋₄) = π/4. For α ∈ (3/4, 1), Re w = 2α−1 runs over (1/2, 1). A zero ρ = β+iγ with
β ∈ (1/2, 1) is a pole of H at s_ρ = (1−ρ)/2, on the line α_ρ = (1+β)/2, at height y_ρ = −γ/2.

By `mellin_fM` (Lean, unconditional), H is the Mellin transform on −1 < Re s < 0 of
f = M̃_χ − C_χ g, where

  f(x) = Σ_{n≥1} μ(n)χ(n)/n · (e^{−x/n²} − 1) − (e^{−x} − 1)/L(1, χ).

**Theta normalisation (checked).** With θ_χ(t) = Σ_{n≥1} nχ₋₄(n) e^{−πn²t/4} one has
θ_χ(1/t) = t^{3/2} θ_χ(t) and Λ(s) = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄) = ∫₀^∞ θ_χ(t) t^{(s+1)/2} dt/t,
**without** the factor 1/2 of the brief. The 1/2 belongs to the sum over n ∈ ℤ: nχ(n) is even in n
for odd χ, so the sum over ℤ is twice the sum over n ≥ 1. [PROVED-here, term-by-term Γ-integral;
checked numerically at s = 0.3 (`test_mellin_normalisation`) and for t ∈ {0.3, 0.7, 1, 1.9}.]
Jacobi: θ_χ(t) = q ∏_{n≥1}(1−q^{8n})³ with q = e^{−πt/4}, so θ_χ > 0 on (0, ∞)
[CITED (from memory): Jacobi's η³ identity; checked numerically to 1e−12].

## (i) The Plancherel argument and its kernel

For measurable F on (0, ∞) put N_F(σ) = ∫₀^∞ |F(x)|² x^{2σ−1} dx ∈ [0, ∞].

**Lemma 1 [PROVED-here].** For all σ_a, σ_b, N_F((σ_a+σ_b)/2)² ≤ N_F(σ_a) N_F(σ_b) in [0, ∞].
So {σ : N_F(σ) < ∞} is an interval, and log N_F is midpoint-convex on it.
*Proof.* x^{σ_a+σ_b−1} = x^{σ_a−1/2} · x^{σ_b−1/2}, then Cauchy–Schwarz for |F|x^{σ_a−1/2} and
|F|x^{σ_b−1/2}. No positivity of F is needed. ∎

**Lemma 2 (Mellin–Plancherel) [CITED (from memory): Titchmarsh, *Fourier Integrals*, Mellin
version of Plancherel].** If x^{σ−1/2}F ∈ L²(dx) and its L²-Mellin transform on Re s = σ is H(σ+i·),
then (1/2π)∫|H(σ+iy)|² dy = N_F(σ).

**Proposition 3 (log-convexity where one kernel works) [PROVED-here from Lemmas 1 and 2].** Let J be
an α-interval such that, for every α ∈ J, H(1−α+i·) is the L²-Mellin transform of **one fixed** F
on Re s = 1−α. Then 𝓒ᴱ(α) = N_F(1−α) on J, and the two-node Pick inequality
𝓒ᴱ(m)² ≤ 𝓒ᴱ(a)𝓒ᴱ(b) holds for all a, b ∈ J with no finiteness guard.

**Identification of F when 1/L is holomorphic.** Take F = f. If N_f(1−α) < ∞, then the Mellin
integral of f converges absolutely on −1 < Re s < 1−α. This follows from Cauchy–Schwarz on (0, 1)
and on (1, ∞), using N_f(−1/2) < ∞ and N_f(1−α) < ∞. So the integral is holomorphic there, and it
equals H on −1 < Re s < 0 (`mellin_fM`). Hence H is holomorphic on Re s < 1−α, that is,
L(w, χ) ≠ 0 for Re w > 2α−1 [PROVED-here; this is the content of `GRHFromNorm`]. Conversely, the
repo route `GRHToNorm` runs under GRH: Γ-decay, the polynomial bound for 1/L, and a contour shift
give 𝓒ᴱ(α) = N_f(1−α) < ∞ on all of (3/4, 1). So with σ_χ := sup{Re ρ} the kernel f works exactly on
J_f = {α : N_f(1−α) < ∞}, an interval ending at 1 whose left end is (1+σ_χ)/2. This part assumes the
polynomial bound for 1/L on Re w ≥ σ_χ+ε [CITED (from memory): the standard consequence of a
zero-free half-plane, Titchmarsh ch. 14 for ζ]. On J_f, (LC) is free.

**Generalisation (no kernel needed).** On any α-interval J whose s-strip contains no pole of H and on
which ∫|H(σ+iy)|² dy is locally uniformly bounded, σ ↦ log ∫|H(σ+iy)|² dy is convex. This is the
L² three-lines theorem [CITED (from memory): Hardy–Ingham–Pólya 1928, mean values of analytic
functions in a strip]. Equivalently, by Paley–Wiener, H is there the Mellin transform of one kernel
F_J. Between consecutive critical lines α_ρ, F_J = f + (the residue terms Res_{s_ρ}(H(s)x^{−s}) of
the crossed poles). So **F depends on α exactly through the set of poles crossed.**

**Proposition 4 (no α-independent kernel across a zero) [PROVED-here modulo Lemma 2 / Paley–Wiener].**
Let α_a < α_ρ < α_b, and suppose H(1−α+i·) is the L²-Mellin transform of a single F at α = α_a and
α = α_b (and, near α_a, on a small pole-free strip). Then F = F_left a.e. (Plancherel injectivity on
the line σ_a = 1−α_a). By the Cauchy–Schwarz step above, the Mellin integral of F converges
absolutely on the whole open strip between the two lines, so it is holomorphic there. This
continuation agrees with H on the left, so H has no pole at s_ρ, a contradiction. ∎
So "one α-independent kernel on both sides of α_ρ" is **equivalent to the absence of zeros** on the
lines in between: [REFORMULATION ≡ zero-freeness], and over (3/4, 1) it is ≡ GRH.

## (ii) Can theta / Poisson / η³ supply such a kernel across a zero?

No. Proposition 4 rules out every representation that is L²-convergent as a Mellin pair on both
sides, however it is built. The specific candidates:

1. **Λ = Mellin(θ_χ) on every line.** This holds because χ is nonprincipal and θ_χ decays rapidly
   at 0 and at ∞. It gives log-convexity of σ ↦ ∫|Λ(σ+it)|² dt for all σ, unconditionally. But that
   statement is about L, not 1/L, and zeros of L are harmless for it. For O-FE the kernel is
   θ_G(t) = θ_χ(t) + (p^{1+β₀} + p^{2−β₀}) θ_χ(p²t) + p³ θ_χ(p⁴t)
   [PROVED-here: p^{−ks} ↔ dilation t ↦ p^{2k}t; checked numerically at s = 0.3]. θ_G is a
   **positive** combination of dilates, so θ_G > 0 as well. DH has its own theta kernel. Class N.
2. **Positivity of θ_χ (the η³ product).** It gives Λ(σ) > 0 for real σ, so there are no real zeros.
   That is a statement about the real axis only, and O-FE satisfies it too (θ_G > 0, and
   1+p^{β₀−σ} > 0). Class N.
3. **1/η³ has positive coefficients** (∏(1−qⁿ)^{−3}). But the Mellin transform is not multiplicative:
   M[1/θ] ≠ 1/M[θ]. Also 1/θ_χ grows like e^{πt/4} at ∞ and like t^{3/2}e^{π/(4t)} at 0, so it has
   no Mellin strip at all. Class N.
4. **A Poisson-summed series 1/Λ = Σ_j M[K_j] with K_j ≥ 0 and a common strip.** Suppose the series
   converges in the L²-Mellin sense on two lines straddling α_ρ. Then ΣK_j is a single kernel, and
   Proposition 4 applies. If it does not converge there, Plancherel does not apply, and the
   positivity of the K_j does not control the cross terms of |Σ|². The natural series for 1/L is the
   "Möbius theta" Σ μ(n)χ(n) n e^{−πn²t/4}. μ is not periodic, so it admits no Poisson summation,
   and its Mellin representation lives exactly where f's does. The periodicity that Poisson uses
   belongs to χ, and it yields the FE of L (hence of 1/L), nothing more.
5. **FE reflection of H** (w ↔ 1−w maps the α-range to Re w ∈ (0, 1/2) with Γ-ratio weights). This
   is FE-only, so O-FE and DH satisfy it. Class N, already covered by the FE/Euler scout.

## (iii) What one off-line zero does to 𝓒ᴱ

Local model [PROVED-here, elementary]. Near ρ (simple), put δ = α−α_ρ and u = y−y_ρ. Then
w−ρ = 2(δ−iu) and H = R_ρ/(δ−iu) + K(u, δ), with K regular and R_ρ = Γ(s_ρ+1)/(2 s_ρ L′(ρ)).
Using ∫ du/(δ²+u²) = π/|δ| and ∫ δ du/(δ²+u²) = π sgn δ:

  𝓒ᴱ(α_ρ+δ) = S/|δ| + sgn(δ)·J + P + o(1),  S = Σ_{Re ρ′ = β} |R_{ρ′}|²/2,  J = Σ Re(R_{ρ′} K̄_{ρ′}(0)).

So 𝓒ᴱ(α_ρ) = ∞ (`countertermE_eq_top_of_zero`), and log 𝓒ᴱ = −log|δ| + log S + O(δ) is **convex on
each side**. The pole costs nothing for same-side pairs. For a straddling pair a = α_ρ−h₁,
b = α_ρ+h₂ the model gives 𝓒ᴱ(m)² ≈ 4S²/(h₂−h₁)² against 𝓒ᴱ(a)𝓒ᴱ(b) ≈ S²/(h₁h₂). So Pick **fails**
exactly when (h₂−h₁)² < 4h₁h₂, i.e. h₂/h₁ ∈ (3−2√2, 3+2√2) ≈ (0.172, 5.83). The failure ratio is
unbounded as m → α_ρ. So a weakened inequality 𝓒ᴱ(m)² ≤ K·𝓒ᴱ(a)𝓒ᴱ(b) still fails for every K, and
with FinAE it is still ≡ GRH (same Steinhaus argument as `exists_pick_violation`) [sketch, not formalised; review R4].

**Numerics on O-FE** (p = 5, β₀ = 0.8; zeros 0.8 + i(2k+1)π/log 5; only the Re = 0.8 line falls in
(3/4, 1), at α* = 0.9). Truncation |y| ≤ 20: the tail is about y^{2σ+1}e^{−πy} ≈ 1e−25 relative.
quad breakpoints were placed at every y_ρ, including the on-line zeros of L(χ₋₄) up to height 41
(found by sign changes of Λ(1/2+it); the first is 6.0209). Grid α = 0.78, 0.79, …, 0.99.

| α | 0.80 | 0.85 | 0.88 | 0.89 | 0.90 | 0.91 | 0.92 | 0.95 | 0.99 |
|---|---|---|---|---|---|---|---|---|---|
| 𝓒ᴱ for χ₋₄ | 0.1105 | 0.0986 | 0.0926 | 0.0908 | 0.0890 | 0.0874 | 0.0857 | 0.0812 | 0.0760 |
| 𝓒ᴱ for O-FE | 0.916 | 1.556 | 3.465 | 6.639 | ∞ | 6.277 | 3.118 | 1.242 | 0.702 |

- **χ₋₄:** 110 grid Pick pairs, **0 failures**. This is consistent with GRH verified to this height;
  it is not evidence beyond that.
- **O-FE:** 91 pairs with finite nodes and finite midpoint, **39 failures, all straddling 0.9**. The
  46 same-side pairs all pass. Of the 45 straddling pairs, 39 fail and 6 pass, and the local rule
  h₂/h₁ ∈ (3−2√2, 3+2√2) predicts all 45 outcomes (45/45). Example: (0.79, 0.99), m = 0.89, ratio
  𝓒ᴱ(m)²/(𝓒ᴱ(a)𝓒ᴱ(b)) = 73.
- **Residue check:** S = Σ_k |R_k|²/2 = 0.06341. The values δ·𝓒ᴱ(0.9+δ) for δ = ±0.02, ±0.01,
  ±0.005, ±0.0025 give 0.0624 / 0.0693, 0.0628 / 0.0664, 0.0631 / 0.0649 and 0.0632 / 0.0642
  (right / left), converging to S from both sides. 𝓒ᴱ − S/|δ| tends to about +0.300 on the left and
  about −0.07 on the right (slowly, with O(δ log δ) corrections). So there is a jump
  2J ≈ −0.37, of no fixed sign a priori. It is the signed residue cross-term recorded in the brief.

So PickHypF-type inequalities fail for O-FE **only** through the pole, i.e. only because of the zero.
Any (LC) statement that O-FE violates already contains the zero constraint, and any (LC) statement
true for O-FE must exclude the straddling cone around every α_ρ.

## Verdict table

| candidate | class | controls that satisfy it | reason |
|---|---|---|---|
| Lemma 1 / Prop. 3: Pick on an α-interval with one Mellin kernel | N (tautological LC) | all (DH, O7, O8*, O-FE, Beurling) on their pole-free intervals | kernel exists ⇔ no pole in the strip (Prop. 4) |
| Pick on ((1+σ_χ)/2, 1) with kernel f | N | all | domain defined by the zeros themselves; σ_χ unknown |
| L² three-lines convexity between consecutive α_ρ | N | all | no zero content; holds for any meromorphic H with L² lines |
| single α-independent kernel across α_ρ | REFORMULATION ≡ zero-free (≡ GRH on (3/4, 1)) | none unless zero-free | Prop. 4 |
| full PickHypF (+ FinAE); also the K-weakened version [K-weakened: sketch, not formalised] | REFORMULATION ≡ GRH | fails for O-FE (39/91 grid pairs), O8c, DH | repo `grh_iff_pickHypF_finAE`; the ratio is unbounded |
| Λ = Mellin θ_χ ⇒ log-convex ∫\|Λ\|² | N | O-FE (θ_G > 0), DH, all FE controls | about L, not 1/L |
| θ_χ > 0 (η³ product) | N (real axis) | O-FE (θ_G > 0), O8c with real-free planting | only excludes real zeros |
| 1/η³ positive coefficients | N | — | no Mellin strip; Mellin is not multiplicative |
| Poisson-summed positive series for 1/Λ | N / REFORMULATION | — | μ is not periodic; a convergent series is a single kernel ⇒ Prop. 4 |
| FE reflection of H | N | O-FE, DH | FE-only (FE/Euler scout, closed) |

**Verdict:** no theta-derived (LC) statement is both unconditional and non-equivalent to GRH. The
unconditional ones are log-convexity on pole-free α-intervals (class N, true for every control). The
ones that cross a pole are reformulations of zero-freeness. The theta structure (Poisson, η³
positivity) acts on L, whose kernel is positive for O-FE too. It does not act on 1/L, where the
signed residues live. Strand (LC) via theta/Poisson: **closed, negative**.
