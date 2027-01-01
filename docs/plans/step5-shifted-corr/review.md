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
- S1 1.1: the Jacobi sum J = −1 (via a ↦ a/(a+h)), and the Hurwitz residue J/q, are correct. S1 3.1(ii): the Fejér
  identity is correct, since the pair (n, n′) shares (H−|n−n′|)₊ windows.
- S1 3.3 (proportional windows) and S3 §4: the Mellin transform of ψ(cy) − ψ(y) is −(c^s−1)(L′/L)/s, and c^s = 1 only on
  Re s = 0, so the Plancherel converse is correct. Paley–Wiener is not needed: Cauchy–Schwarz against the dyadic L² bound
  already gives absolute convergence. The S3 §1 G1 transform C/(s−β) + (L′/L)/s with Landau is also correct.
- S3 §2: τ(ψ₀) = μ(q). L(χ₋₄)-zeros enter only through ψ = ψ₀, with weight μ(q)/φ(q). The main term needs 4 | q, where
  μ = 0. Correct at leading order. Cross-check: Σ_q μ²(q)c_q(h)/φ(q)² = 𝔖(h), which matches P2 (S5 ratio 1.00 ± 0.04). Z₁,
  H* and the zero-density bookkeeping are correct.
- S4 Lemma 1 is correct (|χ^k − g^k| ≤ k|χ−g|). **O8′ is correct in every property asked about**; I re-derived the three
  local factors.
  - |f| ≤ 1 holds because |1−2u| ≤ 1 and (1−u)² ≤ 1.
  - |μ_F| ≤ 1 holds because u^{k−1}((k+1)u−k) lies in [−((k−1)/k)^{k−1}, u^k].
  - |Λ_F| ≤ Λ holds **exactly**, not only numerically. The values are 1−2p^{k(β₀−1)}, −1 and −2^{k(β₀−1)}.
  - The zero at β₀ is simple, with leading term (4/π)L(β₀,χ₋₄)(s−β₀). F is holomorphic on Re s ≥ β₀ because ζ_K ≠ 0 on
    Re w ≥ 1.
- O8 (a): |E₁| ≤ 1 and G is holomorphic on Re s > 1/2. O8 (b) needs only prime *existence* in short intervals, so
  E ≪ y^{max(0,θ+β₀−1)}. Both are correct.
- O8″: P_d(1/2) = 2^{−d} > 0 > P_d(1). The other roots have |2^{−s}| > 1, so Re s < 0. Λ_F(2^k) = −log 2·Σα_j^k. Correct.
- Transfer lemma: the bound 8 log²(x+h)x^{β₀}/β₀ is valid uniformly in h. With ψ ≤ 1.04y, the two terms are
  ≤ 2.08 log(x+h)·x^{β₀}/β₀ and ≤ 2 log x·log(x+h)·x^{β₀}/β₀.
- Item 3: MR, MRT-Elliott, Tao log-Elliott, Klurman, Halász and Tao–Teräväinen are all stated for *multiplicative*
  1-bounded f, not only completely multiplicative f. So they apply to O8′ verbatim.

## Findings

1. **[fix] S4 §4: the Vaughan-identity transfer for O8 minor arcs is wrong as argued.**
   - Λ_g = μ_g * (g log) holds for *any* g with g(1) = 1. But the Type I inner sums Σ_e f(e) log e·e(deα) are no longer
     geometric, and bounded multiplicative f gets only Montgomery–Vaughan log savings there. So "absorbed into type I/II
     coefficients" is true for Type II only. "The same power saving" is also wrong when β₀ > 1 − δ/2.
   - Fix: use Σ_{n≤x} Λ_F e(nα) = Σ Λχ e(nα) + O(x^{β₀}/β₀), which holds because Σ|Λ_F − Λχ| ≤ 2.08x^{β₀}/β₀ (O8′) or
     ≍ x^{β₀}/β₀ (O8). The saving min(δ/2, 1−β₀) is still a power saving, which is enough for class 4. In S2 §3, change
     "every multiplicative g" to "every g".
2. **[fix] S3 §6 (MS_β): the "i.e." is not an identity.**
   - The Fejér sum with H = δx is Σ_m|ψ(m+δx) − ψ(m)|² for the sequence truncated at x: constant windows, plus the
     diagonal HΣΛ². The Plancherel proof of §4 needs instead ∫_x^{2x}|ψ((1+δ)y) − ψ(y)|² dy.
   - Fix: state (MS_β) in that multiplicative form, i.e. a correlation sum with shifts 0 < h ≤ δn. Add "≈ the Fejér form
     up to ε via Saffari–Vaughan averaging over δ [COND]".
   - S1 3.3: write (1+δ′)^s − 1, not e^{δ′s} − 1. "δ′ chosen so that …" is automatic, since Re ρ > 0.
3. **[fix] The controls are decisive for classes 3–4 only for inputs that do not also use real-axis positivity.**
   - O8, O8′ and O8(b) plant a **real** zero, which for χ₋₄ is already excluded elementarily (L(σ,χ₋₄) > 0). O7's complex
     pair is branch-type. The complex O8′ variant has |f(p)| ≤ 5, so MR and MRT no longer apply verbatim.
   - So nothing refutes "class-3 theorem + L(σ) > 0 ⇒ no complex zeros".
   - Fix: add **O8c**. Take f completely multiplicative with f(p) ∈ {±χ(p)}. Run a greedy that flips split primes
     (f−χ = −2) or inert primes (+2) so that Σ_{p≤x}(f−χ)(p) tracks −Σ_{p≤x}(1+χ(p))·2p^{β₀−1}cos(γ log p) with |E|
     bounded.
   - The proof of O8(a) then gives F = L·[ζ_K(s+1−β₀−iγ)ζ_K(s+1−β₀+iγ)]⁻¹e^G with G holomorphic on Re s > 1/2. F has
     simple zeros at β₀ ± iγ, F(σ) > 0 on the reals, and D(f,χ) < ∞.
   - Reviewer float check (10⁷, β₀ = 0.75, γ = 10): max|E| = 3.6 and D² = 0.79. (ψ_F − ψ_χ)/x^{β₀} = −0.179, −0.003, 0.170
     at 10⁵, 10⁶, 10⁷, against −2Re(x^ρ/ρ)/x^{β₀} = −0.171, 0.000, 0.171.
4. **[fix] S1 3.2 contradicts S3 and S5.**
   - Its "Fourier side" bullet gives a per-shift zero term x^β/|ρ|, "so Σ_h|C − 𝔐x|² ≳ Hx^{2β}".
   - S3's disjointness lemma and S5 P2 (ΔC ≈ 𝔖Z₁) show the term is quadratic.
   - Fix: "per shift ≈ 𝔖(h)·2x^{2β−1}/(2β−1); so Σ_{h≤H}|C − 𝔐x|² ≳ Hx^{4β−2}". The argument in 3.3 already uses the
     correct H²x^{2β−1}.
5. **[fix] S4 vs S3: the 1-bounded controls are louder than a genuine zero.**
   - For real f, (f−χ)(p)χ(p) ≤ 0 pointwise. So Λ_F − Λχ has a coherent χ-twisted part of mass ≍ x^{β₀}, and it pairs
     *linearly* with the twin main term: ΔC_F(h) ∝ −ε(h)𝔖(h)x^{β₀}. The S4 values 3.5 / −3.3 / 7.0 show exactly this.
   - A genuine zero moves C(h) only by x^{2β₀−1}. So "visible only at power accuracy x^β, β < β₀" describes the control,
     not the zero. An error level between x^{2β₀−1} and x^{β₀} kills every 1-bounded control without excluding the zero.
   - Fix: add this remark to S4 §4 and the S4 verdict. The verdict is unaffected, because every known error is log-power.
6. **[fix] S3 §7 still states P1/P2 constants that the S3 checks refuted.** These are: ±10% at small H, cross term ≤ 10% at
   β₀ = 0.6, linear cross term ≲ 10³, and H* ≈ 1.5·10⁵.
   - Fix: add an erratum pointing to S5. It should name the h = 0 diagonal (log x − 1)HZ₁, the large-H window failure and
     the missing log x.
   - Also note: **γ₀ = 6.0209 is the first true ordinate of L(s,χ₋₄)**, so the β₀ = 0.6 planted test interferes with a
     true zero. Rerun it with γ₀ = 8, for example.
7. **[nit] S5 §5, reading 3: "circular" is the wrong word.** A power-saving bound on A = Σ_n a(n)(ψ(n+H,χ) − ψ(n,χ)) *would
   be* a short-interval zero-free or zero-density statement, i.e. an (e)-reformulation that no unconditional method gives.
   Reading 2 ("cannot reach 1/2 < b ≤ 3/4") holds only for individual h; the Fejér average reaches β₀ > 1/2 (S3 §4).
8. **[nit]** S5 §3's V = Σ_h|C − pred·x|² is not the Fejér V of S1/S3. Rename it, e.g. W(x,H).
9. **[nit] S4 numbers to update from the O8 checks:**
   - D² = 1.39 at β₀ = 0.9 is the partial sum at 10⁷; the limit is ≈ 1.475.
   - The O8′ h = 4 ratio drifts, so "stable" holds only for h = 2, 6.
   - Tag |Λ_F| ≤ Λ [PROVED-here].
   - "Same zeros as L" holds only for β₀ < 11/12.
   - The poles also include those from the trivial zeros of ζ_K (w = −1, −2, …).
10. **[nit] S1 §4, O7:** the split-prime density is ½. So ψ_f − ψ_χ = −(c/(2β))y^β(1 + O(β/|γ|)), and the drift is
    −(c/2)Hy^{β−1}(1 + cos), as in p1-twist-nit §5.
11. **[nit] S1 1.3:** for χ₋₄, c_ψ(h) ≠ 0 only for principal ψ, so the mixed correlation is a PNT for ζ and does not
    involve L(s,χ₋₄). Tag the "general rule" (zeros are seen only through denominator functions) as [COND].
12. **[nit] S2 §0/§3 restrict to (q,q₀) = 1.** S3 puts the zero on every squarefree q, including 2‖q; harmonise. In S2 §1b,
    the Ω(log log t) bound gives width → 0 only "along a sequence of t".
13. **[nit] S3 §5, "General weights":** the |τ(ψ)|²/φ(q)² diagonalisation needs K(a/q+η) to be independent of a, which
    holds e.g. for w = 1_{q|h}. S3 §6 "neither implies the other without ε loss" is unproved: tag it [COND].
14. **[nit] Citations:**
    - Harman–Pintz–Wolke 1985 saved only about x/(log x)^{7+ε}, not (1−δ)x. The (1−δ)x bound is Matomäki–Radziwiłł
      (fix S1 §2).
    - Petrow–Young 2020 covers cube-free conductors; all conductors is 2023 (fix S2 §1).
    - Odd-order log-Chowla is in JTNB 2018; Duke 2019 is the structure paper.
    - The rest look right: MRT 8/33, Mikawa 1/3, DI 2/3, 13/84, 32/205, 7/300, d₃ at 1/2+1/82, BFI 4/7, Vaughan, Backlund,
      DH on Γ₁(5).
15. **[nit]** Add Heath-Brown 1983 "Prime twins and Siegel zeros" to the S1 table. It is the classic zero ⇒ correlation
    implication, and it works only as β → 1, i.e. outcome (b).

## On the verdict (item 4)
- The verdict is justified for every input treated:
  - periodic/Burgess/Weil inputs → DH/O8″;
  - growth → Backlund (c) or Landau (a)/(b);
  - minor arcs → blind (the zero has relative size x^{β−1}q^{−1/2});
  - dispersion → Siegel–Walfisz diagonal;
  - Fejér/major-arc power savings → (MS_β) ≡ ZeroFreeRe up to ε, i.e. (e).
- I found no escape in BDH/Montgomery–Hooley, Σ_p r₂(p+h), sign-changing kernels K (the zero still enters as |T_ρ|²) or
  exceptional-set counts (MV).
- The only gap in the controls is F3 (the 1-bounded controls plant only a real zero), and O8c closes it.
- The "## O8 control checks" section of S5 and `o8_controls_check.py` were present and were reviewed. They are
  consistent with S4 except for the items in finding 9.

## Fixes applied
1. S4 §4 "Minor arcs": Vaughan absorption replaced by the difference bound O(x^{β₀}/β₀), saving min(δ/2, 1−β₀); S4 §5 class 4 updated; S2 §3 "every multiplicative g" → "every g with g(1) = 1".
2. S3 §6 (MS_β): stated in the multiplicative form, Plancherel proof attributed to it, Fejér form separated with "≈ up to ε via Saffari–Vaughan [COND]"; S1 3.3: (1+δ′)^s − 1 and "(1+δ′)^ρ ≠ 1 is automatic".
3. S4 §3: caveat that O8/O8′/O8(b) plant only a real zero (excluded for χ₋₄ by L(σ,χ₋₄) > 0, so they control the class of inputs); O8c added, labelled as reviewer-proposed, with its float check labelled uncertified; complex O8′ variant noted as not MR/MRT-applicable; S4 §5 classes 3–4 and closing line updated.
4. S1 3.2 "Fourier side" bullet: per-shift 𝔖(h)·2x^{2β−1}/(2β−1), Σ_h ≳ Hx^{4β−2}.
5. S4 §4: remark on linear x^{β₀} (control) vs quadratic x^{2β₀−1} (genuine zero); numerics "visibility" wording fixed; S4 §5 class 4 note.
6. S3 §7: erratum after P2 (h = 0 diagonal (log x − 1)HZ₁, large-H window failure, missing log x; γ₀ = 6.0209 is the first true ordinate, rerun with γ₀ = 8).
7. S5 §5 reading 3: "circular" → reformulation of type (e); reading 2 restricted to individual h, Fejér average reaches b > 1/2.
8. S5 §3 and §5: V renamed W(x,H), with a note that it is not the Fejér V.
9. S4: D² partial sums vs limits (≈ 1.475 at β₀ = 0.9); h = 4 drift, "stable" only for h = 2, 6; |Λ_F| ≤ Λ tagged [PROVED-here] with exact values; "same zeros as L" restricted to β₀ < 11/12 in §5; poles from trivial zeros of ζ_K added.
10. S1 §4 O7: factor ½ (−(c/(2β))y^β(1 + O(β/|γ|)), drift −(c/2)Hy^{β−1}(1 + cos)).
11. S1 1.3: χ₋₄ case uses only principal ψ (PNT for ζ); "general rule" tagged [COND].
12. S2 §0: note harmonising (q,q₀) = 1 with S3's squarefree q incl. 2‖q; S2 §1b and verdict: width → 0 "along a sequence of t".
13. S3 §5 "General weights": a-independence of K(a/q+η) condition added; S3 §6 "neither implies the other" tagged [COND].
14. S1 §2: Harman–Pintz–Wolke saving x/(log x)^{7+ε}, (1−δ)x attributed to Matomäki–Radziwiłł; S1 table: Tao–Teräväinen JTNB 2018 / Duke 2019; S2 §1: Petrow–Young 2020 cube-free, 2023 all conductors.
15. S1 §2 table: Heath-Brown 1983 "Prime twins and Siegel zeros" row added (works only as β → 1, outcome (b)).
