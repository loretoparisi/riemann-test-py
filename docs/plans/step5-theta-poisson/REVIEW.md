# Independent review: Step 5 theta / Poisson scout

Reviewer: Claude (independent pass, 2027-01-02). No subagents, no Lean, no git. Numbers are uncertified mpmath floats (dps 30). Reviewer script: `/tmp/threview/rv.py` (not committed).

## Verdict: PASS with required fixes

The negative conclusion stands. Every required fix below is a labelling or wording fix. None of them changes a strand verdict or the README answer.

## 1. Honesty and labels

No step assumes GRH, `PickHypF`, Lindelöf or the density hypothesis without a label. Citations from memory are flagged almost everywhere. I found these overstatements:

**R1. `p1-de-bruijn-newman.md:90-91, 101` and `README.md:38`.** "Λ_G ≈ 0.043" is only a **lower** estimate: the maximum collision time over the tracked pairs k = 0..5, uncertified.
- Unconditionally, all we have is 0 < Λ_G ≤ 1/8. This is de Bruijn's bound with Δ = 1/2, since the zeros of L(s, χ₋₄) are only known to lie in |Im z| < 1/2.
- An upper bound Λ_G ≲ 0.043 needs two things: GRH for χ₋₄ itself (otherwise the L-zeros of G could collapse later), and control of all planted pairs as k → ∞ (this part is heuristic).
- So line 91 ("an unconditional bound Λ_χ ≤ t₀ with t₀ ≥ 0.043 would be satisfied by this O-FE") must be labelled [COND GRH for χ₋₄ + heuristic tail]. The same applies to the "O-FE (Λ_G ≈ 0.043)" entry in line 101 and to README:38.
- Effect on the conclusion: none for the (d) classification. The non-separation claim is rigorous only for t₀ ≥ 1/8 and heuristic for 0 < t₀ < 1/8. Please say so.

**R2. `README.md:26` and `p3-eta-product.md:38`.** "Φ is log-concave (PF₂)" appears unlabelled in the README. P3 supports it only numerically, on |u| ≤ 4. Either label it numerical, or use the following short proof [checked by the reviewer]:
- Φ is even, so it is enough to treat u ≥ 0, that is t = e^{2u} ≥ 1.
- There, (log Φ)'' = 4[t(log θ)'(t) + t²(log θ)''(t)].
- (log θ)'' ≤ 0, because log θ = −πt/4 − 3g with g completely monotone (P3 §2.4).
- (log θ)'(t) = −π/4 + 6π Σ σ(m) e^{−2πmt} ≤ −π/4 + 0.0354 < 0 for t ≥ 1. Reviewer value: 6π Σ σ(m)e^{−2πm} = 0.035398.
- So (log Φ)'' < 0 for u > 0, and by evenness for u < 0.

**R3. `README.md:32`.** "The DH kernel is positive and log-concave" needs a label.
- **Positivity** is provable: at t = 1 the tail is ≤ 0.049 against a first term of 0.533, and the ratio decreases in t. P2:27 calls it [PROVED-here] while P5:33 calls it [numerical]. Make the labels consistent (PROVED-here is justified).
- **Log-concavity** of Φ_DH is numerical only: max (log Φ)'' is −0.64 (P3) and −0.638 (P5) on grids. Label it [numerical].

**R4. `p4-plancherel-logconvex.md:117-118, 154` and `README.md:41`.** "The K-weakened Pick inequality, with FinAE, is ≡ GRH" is a sketch by analogy with `exists_pick_violation`. It has not been checked in Lean. Label it [sketch, not formalised].

## 2. Mathematical checks (independent)

**(a) Theta kernel and Mellin normalisation.**
- θ = η(it)³: relative error ≤ 2e−31 at t = 0.3, 1, 2.5.
- Mellin without the factor 1/2: the relative error of ∫θ t^{(s+1)/2} dt/t against (4/π)^{(s+1)/2}Γ((s+1)/2)L(s) is 1.0e−31 at s = 0.3 and 9.5e−32 at s = 0.7+2i.
- So the correction to the brief is right.

**(b) O-FE kernels.** Write c = p^{β₀}+p^{1−β₀}. Then G = L·[1 + c p^{−s} + p·p^{−2s}], and p^{−ks}Λ ↔ p^k θ(p^{2k}t). This gives θ_G = θ + c p θ(p²t) + p³θ(p⁴t).
- **P4's p^{1+β₀}+p^{2−β₀} equals P6's c·p.** They are identical; there is no discrepancy.
- Mellin check of this kernel against Λ_G at s = 0.3, p = 5, β₀ = 0.8: relative error 1.3e−31.
- P3's p^{−1}θ(t/p²) + cθ + p²θ(p²t) is the kernel of p^{s}Λ_G.
- P5's p^{−3/2}θ(t/p²) + Cθ + p^{3/2}θ(p²t), with C = c p^{−1/2} = 2cosh(δ log p), is the kernel of p^{s−1/2}Λ_G. This is the same as P1/P2's Φ(u∓a) + 2cosh(δa)Φ(u) after t = e^{2u}.
- P6's law Θ_G(1/(p⁴t)) = p³t^{3/2}Θ_G(t) follows from Θ_G(t) = p^{3/2}K_G(p²t).
- All are consistent. The README:31 wording "differ by the factor p^{s−1/2}" should read "differ by the factors 1, p^{s−1/2}, p^{s}" (nit).

**(c) P4 local rule.** Near the pole, 𝓒ᴱ ≈ S/|δ|. With a = α_ρ−h₁, b = α_ρ+h₂ and |δ_m| = |h₂−h₁|/2:
- 𝓒ᴱ(m)² ≈ 4S²/(h₂−h₁)² and 𝓒ᴱ(a)𝓒ᴱ(b) ≈ S²/(h₁h₂).
- So Pick fails iff (h₂−h₁)² < 4h₁h₂, i.e. r² − 6r + 1 < 0, i.e. r ∈ (3−2√2, 3+2√2). Confirmed.
- The residue R_ρ = Γ(s_ρ+1)/(2 s_ρ L′(ρ)) and S = Σ|R|²/2 also check out, since (1/2π)·π/|δ| = 1/(2|δ|).
- The failure ratio 4h₁h₂/(h₂−h₁)² → ∞, so it is unbounded. Confirmed.

**(d) P2 Turán for O-FE(5, 0.8).** My independent moments reproduce b₀..b₂ = 0.9807136141, 0.1530204018, 0.0606959787.

| m | ratio, χ₋₄ | ratio, O-FE |
|---|---|---|
| 1 | 1.1801 | 1.3037 |
| 2 | 1.1298 | 1.3774 |
| 3 | 1.1025 | 1.2516 |
| 5 | 1.0731 | 1.1433 |
| 10 | 1.0438 | 1.0705 |
| 20 | 1.0250 | 1.0357 |

All are > 1 and match P2's quoted values.

**(e) P1, "Λ_χ ≤ t₀ cannot separate".** The argument is correct in the two regimes that matter:
- t₀ ≤ 0 is a reformulation of GRH.
- t₀ ≥ 1/8 is satisfied unconditionally by O-FE and gives no information.
- For 0 < t₀ < 1/8 the claim is heuristic, as stated in R1. The finite-window bound "δ ≳ t₀ log T" is correctly labelled CONJ-heuristic.

## 3. Missed candidates

I found no missed unconditional candidate that could plausibly give (Z) or (LC). These are omissions for completeness only, and all of them are negative:
- **de Branges / Hermite–Biehler structure of Ξ_χ.** de Branges' positivity condition is known to fail for ζ and for Dirichlet L-functions (Conrey–Li 2000, from memory). Lagarias studied de Branges spaces built from ξ and Dirichlet L-functions (about 2005–06, from memory). The Hermite–Biehler statements there are FE / strip-level, so class (N), and the full positivity is [REFORMULATION ≡ GRH]. One line in P2 or P6 would close this.
- **Li / Keiper coefficients and Weil positivity.** These are FE-level reformulations, already covered by the FE/Euler scout. A cross-reference would help.

## 4. Tests

- The command as given gave **19 passed in 47.85 s**, exit code 0. Log: `/workspace/claude-loop/logs/theta-review-pytest.log`.
- Every float comparison is tolerance-based (abs/rel 1e−6 … 1e−25).
- Exact `==` appears only on integers: sign-change counts in p5 and Arb root multiplicities in p2.
- No randomness and no timing dependence; the tests are deterministic.

## 5. Nits

- `README.md:39`: Turán also fails at m = 1 for p = 29, β₀ ≥ 0.95 (P2:36), not only for p ≥ 101.
- `p2-polya-kernel-turan.md:39, 45`: "provable by the same method" (GORZ for χ₋₄ and the controls, Pólya approximant) should carry [CONJ] or [sketch].
- `p2-polya-kernel-turan.md:32, 39`: the scope of "(from memory)" inside the CNV and GORZ brackets is ambiguous. Flag each citation.
- `README.md:58`: the pytest log path refers to an earlier run. This review's run gave the same 19 passed.
- `docs/plans/step5-theta-poisson/__pycache__/` should not be committed.
