# Step 5 mechanism census: independent review (strands c1–c8)

Reviewer: independent Claude reviewer, 2 Jan 2027. Read `BRIEF.md`, `c1`–`c8`, `c4_check.py` and `c5_check.py`.
Docs only. No subagents, no Lean, no git. Literature checks are from memory, the same standard the strands use.

## Verdict: PASS with fixes

- No strand reaches its negative conclusion by assuming GRH, RH, `PickHypF` or a conjecture.
- No candidate is NEW. I found no misclassified NEW item (R3 below).
- There are some real mathematical slips. Four of them are wrong control claims about O-FE or DH (fixes 1, 3, 7, 9). Each slip
  *strengthens* a control's failure, and every such failure lands in a closed family (per-prime S5, density). None of them
  changes a verdict.
- The pytest step passes, but only because `c5_check.py` exposes no tests to pytest (fix 5).

## R4: pytest

The command, run exactly as specified, logs to `/workspace/claude-loop/logs/census-review-pytest.log`:
`3 passed in 0.58s`, exit 0. The slowest test took 0.33 s (`c4_check.py::test_growth_transfer`).

- All 3 passing tests are from `c4_check.py`.
- **`c5_check.py` collects 0 tests.** Its functions are named `check_*`, and pytest only collects `test_*`.
- Run directly (`python -I c5_check.py`, 4.4 s), all three c5 checks pass. They reproduce the numbers in the c5 text:
  chi4 9, DH 10, OFE_p3 20 zeros with box count = line count; |Q| ≈ 1.7e−31; sections of cos√x have non-real zeros in
  every degree 3…14.

## Required fixes

1. **c5 §2, line 91–93, and verdict table line 239 (multivariate Euler lift).** The text is self-contradictory. It says the
   roots lie inside the polydisk and also that the lift is zero-free there.
   - The O-FE factor (1 + p^{β₀}z_p)(1 + p^{1−β₀}z_p) vanishes at z_p = −p^{−β₀} and z_p = −p^{β₀−1}. Both have modulus < 1,
     so the O-FE lift is **not** zero-free on the open unit polydisk.
   - Replace "O-FE is also zero-free on the polydisk: … which lie inside the unit polydisk. So the lift would see O-FE only
     by sending that single factor to the polydisk boundary, which is the (S5) per-prime axiom (CLOSED:per-prime S5)." with:
     "O-FE is **not** zero-free on the polydisk: its modified factor at p vanishes at z_p = −p^{−β₀} and z_p = −p^{β₀−1},
     both inside the unit disk. So polydisk zero-freeness does separate O-FE, but only through the per-prime bound
     |α_p| ≤ 1. That is exactly the (S5) axiom, CLOSED:per-prime S5. On the diagonal z_p = p^{−s} it still gives only
     σ > 1, class (a)."
   - Table line 239, "controls" column: replace "O-FE (roots inside the polydisk), Beurling" with "Beurling (O-FE fails,
     via per-prime S5 only)".

2. **c3 B4, lines 72 and 74 (labelled [PROVED-here, classical]).** "Zeros on the lines" needs RH. Replace "and zeros on the
   lines `Re s = 1/2 ± (k−1)/2`" with "and all its nontrivial zeros in the shifted strips
   `|Re s − (1/2 ± (k−1)/2)| < 1/2` (on the lines `Re s = 1/2 ± (k−1)/2` under RH). For k ≥ 4 these strips miss Re s = 1/2,
   so every zero is off-line unconditionally." In line 74, replace "Its zeros lie on Re s = 0 and Re s = 1." with "The zeros
   of its ζ-factors lie in the open strips −1/2 < Re s < 1/2 and 1/2 < Re s < 3/2, never on Re s = 1/2 (on Re s = 0 and
   Re s = 1 under RH)."

3. **c2 §6, lines 181–183 (Lax–Phillips controls).** DH has infinitely many zeros in σ > 1 (Davenport–Heilbronn 1936). So a
   contractive scattering realisation of a DH-type function would violate the contraction bound, not satisfy it. Replace
   "The Lax–Phillips contraction bound holds for any scattering system, including de Branges or model-space realisations of
   DH-type functions. It is satisfied by every control that is zero-free on Re s ≥ 1." with "The Lax–Phillips contraction
   bound holds for any scattering system. Its content (β ≤ 1, regularity on the unitary line) is satisfied by every control
   that is zero-free on Re s ≥ 1 (O-FE, O8 with β₀ < 1, Beurling). DH, which has zeros in σ > 1, fails it only at class (a)."

4. **c5 line 41 and line 214 (sign of R-function residues).** With Im f > 0 on the upper half-plane, residues are
   **negative**: f = −1/z, and −Ξ′/Ξ = −Σ 1/(z−γ). In line 41, replace "carries a **positive** residue at every pole by
   definition" with "carries a residue of **fixed sign** (negative for the convention Im f > 0 on the upper half-plane) at
   every pole". In line 214, replace "and all their residues are positive" with "and all their residues have the same fixed
   (negative) sign". The argument depends only on the sign being fixed, so the conclusion stands.

5. **c5_check.py (R4).** Pytest collects 0 tests from it. Append these lines:
   ```python
   def test_polya_first_term():
       assert check_polya_first_term() == {"chi4": 9, "DH": 10, "OFE_p3": 20}

   def test_ofe_three_point():
       assert check_ofe_three_point() < 1e-20

   def test_sections():
       assert check_sections() == list(range(3, 15))
   ```
   Pinning `list(range(3, 15))` also backs the c5 text claim on line 167 ("non-real zeros in every degree 3…14"). The current
   assertion checks only that the list is non-empty. On line 4 of the c5 header, change "about 4 s" to "about 4.5 s". Then
   re-run the pytest command and expect 6 passed.

6. **c6 §5 line 115 and verdict table line 212 (Burnol's bound).** Burnol's lower bound sums only over zeros **on** the
   line. c1 and c2 state it correctly, and c6 line 119 says so too. Replace "Σ_ρ m_ρ²/|ρ|²" with "Σ_{Re ρ = 1/2} m_ρ²/|ρ|²"
   in both places.

7. **c7 §1.1 line 54–55 and verdict table line 178 (O-FE in short intervals).** The claim that O-FE changes short-window
   counts by O(log p) is wrong.
   - −G′/G = −L′/L − E′/E, and −E′/E = log p · Σ_m (−1)^{m+1}(p^{mβ₀} + p^{m(1−β₀)}) p^{−ms}. So
     |Λ_G(p^m) − Λχ₋₄(p^m)| ≍ p^{mβ₀} log p.
   - Replace "so short-interval counts over x^{θ}-windows change by O(log p) = o(h): O-FE passes" with:
     "Λ_G(p^m) differs from Λχ₋₄(p^m) by ≍ p^{mβ₀} log p. Only the O(1) windows around some p^m ≍ x are affected. So O-FE
     passes the almost-all statements. It fails the all-intervals statement for windows around p^m once β₀ > 7/12. That
     failure is the density/per-prime content already recorded (c4 §4: N_G(β₀,T) ≍ T), class (c), not a new separation."
   - Table line 178, "controls" column: replace "O-FE, O-BM(Λ)" with "O-FE (almost-all form only), O-BM(Λ)".

8. **c6 §5 line 126–127 and table line 212 (mis-cited closed family, R2).**
   - Nyman–Beurling / Báez-Duarte is written up in Möbius/Liouville M4
     (`wt/step5-mobius-liouville/.../m4-liouville-partial-sums.md` and its README; c8 cites it that way). It is not in
     LP/Bochner/Weil (s5new): `lessons/s5new-2026-12-31/` never mentions Nyman.
   - Replace "it is a Hilbert-space approximation criterion in the LP/Bochner/Weil line, so CLOSED:LP/Bochner/Weil (s5new)"
     with "CLOSED:Möbius/Liouville (M4, Nyman–Beurling–Báez-Duarte ≡ GRH)".
   - Table line 212, last column: replace "CLOSED:LP/Bochner/Weil" with "CLOSED:Möbius/Liouville (M4)".

9. **c8 v.3 line 171 and 175, and verdict table line 233 (Bohr lift and O-FE).** This is the same error as fix 1.
   - For the lift of G(s + s₀) with ½ < s₀ < β₀, the modified factor vanishes at |z_p| = p^{s₀−β₀} < 1, inside the
     polydisk. Replace "O-FE has a lift of the same form with one modified local factor, so it passes." with "O-FE's lift has
     one modified local factor, which vanishes inside the polydisk when s₀ < β₀. The separation is the per-prime bound
     |α_p| ≤ 1, CLOSED:per-prime S5, with no strip content for L."
   - Table line 233, "controls" column: replace "O-FE, Beurling" with "Beurling (O-FE fails, via per-prime S5 only)".
   - Line 171: replace "for σ < 1 that restriction is not even in ℋ² / ℋ^∞" with "for σ < 1 that restriction is not in ℋ^∞,
     and for σ ≤ ½ not even in ℋ²".

10. **Citation venues and years (R1, minor but wrong).**
    - c3 line 115: "Duke 111 (2001)" → "Duke Math. J. 111 (2002)".
    - c3 line 118: "Conrey–Iwaniec, Duke (2002)" → "Conrey–Iwaniec, Acta Arith. 103 (2002)".
    - c5 line 79: the venues are swapped. Use "Borcea–Brändén, Invent. Math. 177 (2009), 'The Lee–Yang and Pólya–Schur
      programs I'; CPAM 62 (2009), '… II'; Ann. Math. 170 (2009), 'Pólya–Schur master theorems for circular domains and
      their boundaries' (from memory)".

11. **c5 §3 line 112 (multiplier constant).** The generating function of k!4^k/(2k)! is cosh(2√x), not cosh√x. Replace
    "k ↦ k!4^k/(2k)!, i.e. Σ x^k/(2k)! = cosh√x" with "k ↦ k!4^k/(2k)!, i.e. Σ 4^k x^k/(2k)! = cosh(2√x)". Adjust to
    k!/(2k)! ↔ cosh√x if b_k is normalised without the factor 4. Either function is in LP⁺.

12. **c8 i.2 line 39–40 (Lapid's hypotheses).** As I recall, Lapid (IMRN 2003) proves L(½, π×π′) ≥ 0 when π is symplectic
    and π′ is orthogonal, so that π×π′ is of symplectic type. Replace "that are self-dual of *symplectic type* (π′ may also
    be orthogonal, in the mixed-type version)" with "self-dual, with π symplectic and π′ orthogonal, so that π×π′ is of
    symplectic type (from memory)". The (N) class is unaffected.

## R1–R3 findings (no fix needed beyond the list above)

**R1: checked and correct.**
- c2 horocycle: unfolding, poles at ρ/2 and the rate y^{1−β/2} (Zagier's y^{3/4−ε} ≡ RH). The χ₋₄ parity remark (−I ∈ Γ0(4)
  and χ₋₄(−1) = −1 rule out weight-0 nebentypus forms) and ζ_{Q(i)} = ζ·L(χ₋₄) are right.
- c2 Lax–Phillips: φ = ξ(2s−1)/ξ(2s), and decay e^{−(1/4−ε)t} ≡ RH in the y^s normalisation. This is consistent, and
  flagged as unchecked.
- c2 Nyman–Beurling reproducing-kernel bound √(2β−1)/|ρ|, the BSY Jensen step (|s|^{−2}|ds|/2π is a probability measure on
  Re s = ½), and the Riesz series identity.
- c3: DMV, Zhang and BDV are right, as is Saias–Weingartner (Acta Arith. 2009: periodic coefficients and zero-free on
  σ > 1 ⇒ P·L(s,χ)). O-FE is indeed periodic mod 4p² and zero-free on σ > 1. KP Acta Math. 182 (1999), the
  S♯_1 / S_1 descriptions, and the D = −20 genus decomposition are all right.
- c4 Lemma G is correct, and μ_G = μ_L follows by convexity of μ even at the two zero lines.
  - The apparent clash with "Lindelöf ⇒ density" (which would exclude O-FE) is resolved correctly by c4: that implication
    uses the Möbius mollifier, and 1/E has coefficients p^{mβ₀}.
  - Also correct in c4: the zero count T log p/π, and the Halász–Montgomery, Huxley 12/5 and Guth–Maynard 30/13 exponents.
- c5 Lee–Yang O-FE claim: Ξ_G = Ξ·Q with Q = 2cos(az) + 2cosh(δa), and Φ_G = Φ(·−a) + Φ(·+a) + 2cosh(δa)Φ.
  - Q vanishes at z = π/a + iδ, which is s = 1 − β₀ + iπ/log p.
  - "Not Lee–Yang" needs only the trivial one-spin direction of Newman's theorem, so [PROVED-here] is fine.
- c5 HB shifts: I checked that the Hadamard-pair inequality holds for all σ > ½ iff h ≥ |β − ½| for every zero. So "O-FE for
  h ≥ β₀ − ½" is right. (Small remark: h ≥ ½ needs only zeros in the closed strip, not Re s = 1 zero-freeness.)
- c7 zero-sum Lemma 0: |(x+h)^ρ − x^ρ|/|ρ| ≤ h x^{β−1} is correct. So are the Vinogradov–Vaughan bound, the weight μ(q)/φ(q)
  on the principal character, the Gowers bound ‖g‖_{U^k} ≤ ‖g‖_{L^{2^k/(k+1)}}, and the correlation of Λχ₋₄ with e(n/4).

**R2.** No verdict renames a closed family as new. The only mis-citation I found is fix 8. For consistency, c1 §6 (Burnol) and
c2 §2 (Nyman–Beurling) should also point to Möbius/Liouville M4; they currently say (N) or cite the track3 review only.

**R3.** No candidate is misclassified as negative. The items that fail an O-FE control are of three kinds:
- the polydisk/Bohr lift (fixes 1, 9);
- Huxley all-intervals (fix 7);
- density bounds (c4 §4).

Each fails only through the per-prime non-unitary factor (CLOSED: per-prime S5) or through density (c). None constrains
individual zeros of L(s,χ₋₄) below Re s = 1.

Significant unconditional families missing from the census (one line each, with the class I would assign):
- Landau–Gonek formula Σ_{0<γ≤T} x^ρ = −TΛ(x)/2π + O(…): CLOSED: LP/Bochner/Weil (explicit-formula dual); (c)/(N), because
  an off-line zero's x^β term is swamped by ≍ T log T on-line terms.
- Turán's partial-sum criterion (zero-freeness of Σ_{n≤N} n^{−s} in σ > 1 ⇒ RH) and Montgomery's refutation (zeros in
  σ > 1 for large N): (N) barrier, because the hypothesis is false.
- Salem's integral-equation criterion and related Wiener-Tauberian criteria: [REFORMULATION ≡ GRH], CLOSED: Möbius/Liouville
  (M4, Nyman–Beurling type).
- Biane–Pitman–Yor probabilistic representation of ξ (Bessel-process / Brownian-excursion laws): (N); RH ⇔ a
  distributional property is a [REFORMULATION].
- p-adic L-functions / Iwasawa main conjecture (Kubota–Leopoldt, Mazur–Wiles) for χ₋₄: (N), because they carry only
  special values and p-adic interpolation, with no complex-zero content.
- Mayer transfer operator / Lewis–Zagier period functions for the modular group: CLOSED: spectral / determinant; (N) for
  χ₋₄ zeros.
- Volchkov and Sekatskii integral criteria: named in the c2 §3 header but never classified. [REFORMULATION ≡ RH], same
  family as BSY.

## Optional remarks

- The Connes–Moscovici prolate UV/IR description is inconsistent between c1 §2 ("negative UV spectrum ≈ squares of zeros;
  positive tied to Sonine") and c6 §2 ("positive part ≈ trivial zeros"). Harmonise the two, with the flag (from memory). The
  class is unaffected.
- c1 verdict table: "below `log 3/2`" is ambiguous. Write "(log 3)/2 for supp g, i.e. log 3 for g∗g̃", to match §1.
- c6 §8 table, Γ₀(4) row: add "odd weight (K-type)", to match the c2 parity remark.
- c7 §1.1: Guth–Maynard (2024) improves the ranges to x^{2/15+ε} (almost all) and x^{17/30+ε} (all). The class is unchanged.
- c4 verdict table: "Backlund local counts … [PROVED classical]" should read "[CITED: Backlund; classical]".
- c3 B3: infinitely many Epstein zeros in ½ < σ < 1 is usually credited to Voronin (and Davenport–Heilbronn for σ > 1), not
  to Potter–Titchmarsh (who proved zeros on the line).

## Fixes applied (driver)

All edits use the review's replacement wording. No verdict changed. Line numbers are approximate after edits.

1. c5 §2 (multivariate Euler lift, about lines 91–94): O-FE is now **not** zero-free on the polydisk, separated only
   via per-prime S5. Verdict table row "Multivariate Euler lift", controls → "Beurling (O-FE fails, via per-prime S5
   only)".
2. c3 B4 (about lines 71–76): Eisenstein zeros placed in the shifted strips (lines only under RH). Saito–Kurokawa
   sentence replaced with the open-strip wording.
3. c2 §6 Controls (about lines 181–183): Lax–Phillips controls replaced. DH now fails only at class (a).
4. c5 line 41 and the (LC) bullet (about line 217): residue sign is now "fixed sign (negative for Im f > 0)".
5. Skipped as instructed. The pytest wrappers live in `tests/test_step5_mechanism_census.py`, and `c5_check.py` is
   unchanged. Only the c5 header runtime was changed, "about 4 s" → "about 4.5 s".
6. c6 §5 item 3 and the Burnol verdict-table row: Σ_ρ → Σ_{Re ρ = 1/2}.
7. c7 §1.1 Controls (about lines 54–58): the O(log p) claim is replaced with the p^{mβ₀} log p wording. Verdict
   table row "Selberg/Huxley short intervals", controls → "O-FE (almost-all form only), O-BM(Λ)".
8. c6 §5 (about line 127): Nyman–Beurling bound reclassified as CLOSED:Möbius/Liouville (M4, Nyman–Beurling–Báez-Duarte
   ≡ GRH). Burnol table row, last column → "CLOSED:Möbius/Liouville (M4)".
9. c8 v.3: the O-FE lift bullet is replaced (vanishes inside the polydisk when s₀ < β₀, per-prime S5). The ℋ^∞ / ℋ²
   sentence is split at σ < 1 / σ ≤ ½. Table row "Bohr lift", controls → "Beurling (O-FE fails, via per-prime S5
   only)".
10. c3 B8: Sarnak–Zaharescu → "Duke Math. J. 111 (2002)", Conrey–Iwaniec → "Acta Arith. 103 (2002)". c5 §2:
    Borcea–Brändén venues corrected (Invent. 177 = Lee–Yang/Pólya–Schur I, CPAM 62 = II, Ann. Math. 170 = master
    theorems).
11. c5 §3: multiplier generating function → Σ 4^k x^k/(2k)! = cosh(2√x).
12. c8 i.2: Lapid hypotheses → "self-dual, with π symplectic and π′ orthogonal, so that π×π′ is of symplectic type
    (from memory)".

Missing families: classified in the new file `c9-review-additions.md` (Landau–Gonek, Turán/Montgomery, Salem,
Biane–Pitman–Yor, p-adic L/Iwasawa, Mayer/Lewis–Zagier, Volchkov/Sekatskii). No NEW candidate. R2 consistency
pointers (c1 §6, c2 §2 → M4) and the optional remarks were not applied, because they are not in the required list.
