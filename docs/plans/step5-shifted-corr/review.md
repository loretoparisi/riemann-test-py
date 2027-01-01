# Review of the Step 5 shifted-correlation scout (S1–S5, scripts, tests, O8 checks)

Independent adversarial review, 1 Jan 2027. No Lean, no edits to the notes. `pytest tests/test_step5_shifted_corr.py`:
17 passed (0.2 s). I re-derived every [PROVED-here] item listed below by hand. I also ran one reviewer float check
(`/tmp`, not committed) for the new control proposed in F3.

**Overall: PASS-with-nits.** The NEGATIVE verdict holds. No step assumes GRH, PickHypF or a conjectural correlation
estimate without a label. The O8′ construction is correct in every claimed property, and the planting lemma, O8 (a)/(b),
O8″ and the transfer lemma are correct. There is no blocker. There are 6 fixes: one wrong argument (the Vaughan transfer),
one inexact "i.e." in (MS_β), one gap in what the controls decide (the planted zeros are real), and three inconsistencies
between the notes. The nits are attribution and constant slips.

## Checks that passed (no action)
- S1 1.1: the Jacobi sum J = −1 (bijection a ↦ a/(a+h) onto F_q∖{0,1}), the χ₋₄ values and the Hurwitz residue J/q are correct.
- S1 3.1(ii): the Fejér identity is correct. The pair (n, n′) shares (H−|n−n′|)₊ windows.
- S1 3.3 (rigorous, proportional windows) and S3 §4 (Plancherel): the Mellin transform of ψ(cy) − ψ(y) is
  −(c^s − 1)(L′/L)(s)/s, and c^s = 1 only on Re s = 0. Correct. Paley–Wiener is more than is needed: Cauchy–Schwarz against
  the dyadic L² bound already gives absolute convergence on Re s > β.
- S3 §1 G1 proof: the Mellin transform of Cy^β − ψ is C/(s−β) + (L′/L)/s, and Landau applies. Correct.
- S3 §2: e(an/q) = φ(q)⁻¹ Σ_ψ ψ̄(an)τ(ψ) with τ(ψ₀) = μ(q). L(χ₋₄)-zeros enter only through ψ = ψ₀ (weight μ(q)/φ(q)). The
  main term needs 4 | q, where μ(q) = 0. Correct at leading order. Consistency check: Σ_q μ²(q)c_q(h)/φ(q)² = 𝔖(h), which
  matches the P2 prediction ΔC(h) ≈ 𝔖(h)Z₁, and S5 confirms it (ratio 1.00 ± 0.04).
- S3 Z₁ closed form, the visibility threshold H* and the zero-density exponent bookkeeping: correct.
- S4 Lemma 1 (no planting by an absolutely convergent perturbation): correct, since |χ^k − g^k| ≤ k|χ − g|.
- **O8′ (all properties asked about):** the local tables are correct (I re-derived the p = 2, 1 mod 4 and 3 mod 4 factors).
  - |f| ≤ 1 is true, because |1 − 2u| ≤ 1 and (1−u)² ≤ 1.
  - |μ_F| ≤ 1 is true: u^{k−1}((k+1)u − k) lies in [−((k−1)/k)^{k−1}, u^k].
  - |Λ_F| ≤ Λ is true **exactly**, not only numerically. The values are 1 − 2p^{k(β₀−1)}, −1, or −2^{k(β₀−1)}.
  - The zero at β₀ is simple: (4/π)L(β₀,χ₋₄)(s−β₀), with L(σ,χ₋₄) > 0.
  - F is holomorphic on Re s ≥ β₀, because ζ_K ≠ 0 on Re w ≥ 1.
- O8 (a), greedy: |E₁| ≤ 1, and log F = log L − log ζ_K(s+1−β₀) + G with G holomorphic on Re s > 1/2. Correct.
- O8 (b): the greedy needs only prime *existence* in short intervals, not a PNT error. Then E ≪ y^{max(0, θ+β₀−1)} and
  F = (s−β₀)L e^G. Correct.
- O8″: P_d(1/2) = 2^{−d} > 0 > P_d(1). The other roots 1/α_j have |2^{−s}| > 1, so Re s < 0. Λ_F(2^k) = −log 2 Σ α_j^k.
  The values β₀(d) are correct, and the O8 checks confirm them.
- Transfer lemma: the bound 8 log²(x+h)x^{β₀}/β₀ is valid uniformly in h. Using ψ(y) ≤ 1.04y, the first term is
  ≤ 2.08 log(x+h)x^{β₀}/β₀ and the second is ≤ 2 log x log(x+h)x^{β₀}/β₀. For h ≤ x, one log suffices.
- MR, MRT-Elliott, Tao log-Elliott, Klurman, Halász and Tao–Teräväinen are all stated for *multiplicative* (not
  completely multiplicative) 1-bounded f. So they apply to O8′ verbatim, which answers the question in item 3.

## Findings

1. **[fix] S4 §4: the Vaughan-identity transfer for O8 minor arcs is wrong as argued.**
   - Λ_g = μ_g * (g log) holds for *any* g with g(1) = 1, so no complete multiplicativity is needed. But in the Type I sums
     Σ_d a_d f(d) Σ_e f(e) log e · e(deα), the inner sum is no longer geometric. Bounded multiplicative f only gets
     Montgomery–Vaughan log savings there. The phrase "absorbed into type I/II coefficients" is true for Type II only.
   - The phrase "with the same power saving" is also wrong when β₀ > 1 − δ/2.
   - Exact fix: replace the paragraph with the difference bound
     Σ_{n≤x} Λ_F(n)e(nα) = Σ Λχ(n)e(nα) + O(x^{β₀}/β₀). This follows from Σ|Λ_F − Λχ| ≤ 2.08x^{β₀}/β₀ (O8′) or
     ≍ x^{β₀}/β₀ (O8). The minor-arc saving is then min(δ/2, 1−β₀), which is still a power saving and enough for class 4.
     Also fix S2 §3 "holds for every multiplicative g" to read "for every g".
2. **[fix] S3 §6 (MS_β): the "i.e." is not an identity.**
   - The Fejér sum with H = δx equals Σ_m |ψ(m+δx) − ψ(m)|² for the truncated sequence. It has constant windows,
     includes the diagonal H Σ Λ², and is truncated at x.
   - The Plancherel proof of §4 needs the multiplicative mean square ∫_x^{2x}|ψ((1+δ)y) − ψ(y)|² dy.
   - Fix: state (MS_β) in the multiplicative form. This is a correlation sum with n-dependent shift range 0 < h ≤ δn.
     Add "equivalent up to ε via the Saffari–Vaughan averaging over δ [COND: not written out]".
   - In S1 3.3, write (1+δ′)^s − 1 instead of e^{δ′s} − 1. The condition "δ′ chosen so that e^{δ′ρ} ≠ 1" is automatic,
     since Re ρ > 0.
3. **[fix] The controls are decisive for classes 3–4 only for inputs that do not also use real-axis positivity.**
   - O8, O8′ and O8(b) plant a **real** zero. For χ₋₄, real zeros are already excluded elementarily (L(σ,χ₋₄) > 0,
     S3 Setup).
   - O7's complex pair is branch-type, and the complex O8′ variant has |f(p)| ≤ 5, so MR and MRT no longer apply verbatim.
   - So there is no honest 1-bounded control that refutes a deduction of the form "class-3 theorem + L(σ) > 0 ⇒ no
     complex zeros".
   - Fix: add **O8c**. Take f completely multiplicative with f(p) ∈ {χ(p), −χ(p)}. Run a greedy that flips split primes
     (f − χ = −2) or inert primes (+2) so that Σ_{p≤x}(f−χ)(p) tracks M(x) = −Σ_{p≤x}(1+χ(p))·2p^{β₀−1}cos(γ log p)
     with |E| bounded.
   - The proof of O8(a) then gives F = L·[ζ_K(s+1−β₀−iγ)ζ_K(s+1−β₀+iγ)]⁻¹e^G, with G holomorphic on Re s > 1/2.
     F has simple zeros at β₀ ± iγ, and F(σ) = L|ζ_K|⁻²e^G > 0 on the reals. D(f,χ) < ∞.
   - Reviewer float check (x = 10⁷, β₀ = 0.75, γ = 10): max|E| = 3.6, D² = 0.79, and (ψ_F − ψ_χ)/x^{β₀} = −0.179, −0.003,
     0.170 at 10⁵, 10⁶, 10⁷, against −2Re(x^ρ/ρ)/x^{β₀} = −0.171, 0.000, 0.171.
4. **[fix] S1 3.2 contradicts S3 and S5 on the per-shift size of the zero term.**
   - The "Fourier side" bullet says the zero contributes x^β/|ρ| per shift, "so Σ_h|C − 𝔐x|² ≳ Hx^{2β}".
   - S3's disjointness lemma (zero arcs μ(q) ≠ 0, main arcs 4 | q) and S5 P2 (ΔC ≈ 𝔖Z₁ ≍ x^{2β₀−1}) show that the
     per-shift term is quadratic, x^{2β−1}.
   - Fix: replace that bullet with "per shift ≈ 𝔖(h)·2x^{2β−1}/(2β−1); so Σ_{h≤H}|C − 𝔐x|² ≳ Hx^{4β−2}". The argument in
     3.3 already uses the correct H²x^{2β−1} in V.
5. **[fix] S4 vs S3: the 1-bounded controls are louder than a genuine zero.**
   - For real f and χ(p) = ±1, (f−χ)(p)χ(p) ≤ 0 pointwise. So Λ_F − Λχ always has a coherent χ-twisted part of mass
     ≍ x^{β₀}. It pairs *linearly* with the twin main term: ΔC_F(h) ≈ −ε(h)·const·𝔖(h)x^{β₀}. This is confirmed by the
     S4 numbers 3.5 / −3.3 / 7.0 ∝ −ε(h)𝔖(h).
   - A genuine L(s,χ₋₄) zero shifts C(h) only by x^{2β₀−1} (S3).
   - So S4's "visible only at power accuracy x^β, β < β₀" is a statement about the control, not about the zero. An
     estimate with error between x^{2β₀−1} and x^{β₀} would fail for every 1-bounded control, yet (per S3) would not exclude
     the zero.
   - Fix: add this remark to S4 §4 and the S4 verdict. It does not change the verdict, because all known errors are
     log-power.
6. **[fix] S3 §7 still states the P1 and P2 constants that the S3 checks refuted.** These are: ±10% down to small H,
   cross term ≤ 10% at all β₀, linear cross term ≲ 10³, and H* ≈ 1.5·10⁵ at β₀ = 0.6.
   - Fix: add an erratum line in S3 §7 pointing to S5 "S3 prediction checks". It should cover the h = 0 diagonal
     ~ (log x − 1)HZ₁, the failure of the window condition at large H, and the missing log x in the cross term.
   - Also add: **γ₀ = 6.0209 is the first true ordinate of L(s,χ₋₄)** (γ₁ = 6.020949), so the β₀ = 0.6 planted test
     interferes with the true zero. Rerun P1 at β₀ = 0.6 with γ₀ away from true ordinates, e.g. 8.0.
7. **[nit] S5 §5 reading 3, "circular".** Bounding A = Σ_n a(n)(ψ(n+H,χ) − ψ(n,χ)) is not circular. A power-saving bound
   on A *would be* a short-interval zero-free or zero-density statement, i.e. a reformulation equivalent up to ε to
   outcome (e), and no unconditional method gives it. Reword accordingly. Reading 2, "a power saving in a binary correlation
   cannot reach 1/2 < b ≤ 3/4", holds only for *individual* h at the square-root floor. The Fejér average reaches β₀ > 1/2
   (S3 §4), so add "individual-h".
8. **[nit] S5 §3's V is Σ_h|C − pred·x|², a different object from the Fejér V of S1 and S3.** Rename it (e.g. W(x,H)).
9. **[nit] S4 numbers to update from the O8 checks:**
   - D² = 1.39 at β₀ = 0.9 is the partial sum at 10⁷, and the limit is ≈ 1.475.
   - The O8′ h = 4 ratio drifts (−1.82 → −2.27 at β₀ = 0.9), so "stable in x" holds only for h = 2, 6.
   - Change the |Λ_F| ≤ Λ tag to [PROVED-here] (see above).
   - "O8 also has the same zeros as L" holds only for β₀ < 11/12 (version b), not for any β₀.
   - The pole list should say "zeros of ζ_K, including the trivial ones at w = −1, −2, …".
10. **[nit] S1 §4 O7 constants.** The density of p ≡ 1 (4) is ½. So ψ_f − ψ_χ = −(c/(2β))y^β(1 + O(β/|γ|)), and the drift
    is −(c/2)Hy^{β−1}(1 + cos). This matches p1-twist-nit §5's (c/2)P(·).
11. **[nit] S1 1.3.** For χ₋₄, c_ψ(h) ≠ 0 only for principal ψ mod 4, so the mixed correlation is a PNT for ζ (odd n) and
    does not involve L(s,χ₋₄) at all. Also, the "general rule" (zeros are seen only through denominator functions) is a
    heuristic, so tag it [COND].
12. **[nit] S2 §0 and §3 restrict to (q, q₀) = 1.** S3 shows that the zero sits on every squarefree q, including 2‖q.
    Harmonise the two notes. In S2 §1b, state the Ω(log log t) width argument "along a sequence of t".
13. **[nit] S3 §5 "General weights".** The diagonalisation into |τ(ψ)|²/φ(q)² needs K(a/q + η) to be independent of a with
    (a, q) = 1, which holds e.g. for w(h) = 1_{q|h}. State this.
14. **[nit] S3 §6.** "Neither (A_β) nor (MS_β) implies the other without an ε loss" is asserted, not proved. Tag it [COND].
15. **[nit] Citations [from memory]:**
    - Harman–Pintz–Wolke (1985) gave only a saving of about x/(log x)^{7+ε} for Σμ(n)μ(n+1), not (1−δ)x. The (1−δ)x bound
      is Matomäki–Radziwiłł 2016. Fix S1 §2.
    - Petrow–Young 2020 (Annals) is for cube-free conductors. All conductors is Petrow–Young 2023. Fix S2 §1.
    - "Tao–Teräväinen, Duke 2019" is the structure paper. The odd-order log-Chowla paper is JTNB 2018.
    - The other tagged items look right: MRT 8/33, Mikawa x^{1/3+ε}, DI 2/3, Bourgain 13/84, Huxley 32/205, Polymath 7/300,
      Heath-Brown d₃ at 1/2 + 1/82, BFI 4/7, the Vaughan bound, Backlund, and DH on Γ₁(5) via χ₅(−1) = −1.
16. **[nit] Missing for completeness (not a missed candidate):** Heath-Brown 1983 "Prime twins and Siegel zeros" (and
    later Siegel-zero ⇒ Chowla results) is the only known zero ⇒ correlation implication. It is effective only for β → 1,
    i.e. outcome (b). Add one row to the S1 table.

## On the verdict (item 4)
- The classification (a)/(b)/(c)/(d)/(e) is justified for every input treated: periodic/Burgess/Weil → DH/O8″; growth →
  Backlund (c) or Landau (a)/(b); minor arcs → blind (x^{β−1}q^{−1/2}); dispersion → Siegel–Walfisz diagonal; Fejér/major-arc
  power savings → (MS_β) ≡ ZeroFreeRe up to ε, i.e. (e).
- I looked for an escape in the following places and found none:
  - BDH/Montgomery–Hooley (secondary term limited by Siegel–Walfisz);
  - Linnik-type Σ_p r₂(p+h) (S2 §4 class);
  - sign-changing kernels K (the zero still enters only as |T_ρ|²);
  - exceptional-set counts (MV, correctly (c)).
- The only gap is F3: the controls with |f| ≤ 1 currently plant only a real zero. O8c closes it.
- O8 checks section of S5: reviewed (present at the end of this review). Its findings are folded into F9.
