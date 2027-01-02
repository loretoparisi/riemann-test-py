# Independent review: Step 5 Möbius / Liouville scout (strands M1–M6)

Reviewer: independent Claude session (read-only, no subagents, no Lean). Script: `mobliou_review.py` (own sieves, written
independently of the strand scripts). Logs: `/workspace/claude-loop/logs/mobliou-review-run.log` (N = 10⁷, 5 s),
`/workspace/claude-loop/logs/mobliou-review-pytest.log` (`tests/test_step5_mobius_liouville.py`: 16 passed). All numbers are uncertified floats.

## Verdict: PASS with required fixes (fixes applied, marked "(review fix)")

No step assumes GRH, `PickHypF`, Lindelöf, density hypotheses or an unlabelled conjecture. Conditional statements (Ingham/LI,
Rubinstein–Sarnak, the Pólya sign-change expectation) are labelled COND/CONJ. The joint negative conclusion stands: **x-bounds on
the M(x, χ₋₄) / L(x, χ₋₄) family are closed.** Power bounds reformulate zero-free half-planes. Proved sub-power bounds are
class (b), and they transfer to controls that have a singularity at any chosen β₀.

## Math checked (correct as written unless listed under fixes)

- M1 Lemma 2.1 (both directions, via partial summation), §3.1 bound |S(x)| ≤ (4/π)(3/2 + 1/(2x)) (uses (μχ)∗χ = δ and the alternating tail), q = 2 bound 1/2 + 5/(2x), §4.1 O-FE transfer.
- M2 Landau corollary; the ζ(2s) pole as the only real singularity of Σλχ n^{−s}; real zeros excluded by L(σ, χ₋₄) > 0.
- M4: Σλχ n^{−s} = (1 − 4^{−s})ζ(2s)/L(s, χ); residue main term x^{1/2}/(2L(1/2, χ)) with **positive** sign; F(1) = (3/4)ζ(2)/(π/4) = π/2.
  Reproducing kernel of H²(Re s > 1/2) is K(s, w) = 1/(s + w̄ − 1), so d_N² ≥ (2β − 1)/|ρ|² for every N. Correct.
- M5: h(5^k) = (−1)^k(A^{k+1} − B^{k+1})/(A − B), A/(A − B) = 1.6148. The transfer x·exp(−c√log x) from M to M_G is correct:
  for 5^k ≤ √x use E(√x); for 5^k > √x the terms are ≤ x·5^{−0.2k} ≤ x^{0.9}. Also M = O(x^θ) ⇒ M_G = O(x^{max(θ, β₀)} log x).
  DH convention, κ = 0.284079, b(6) = −1.1614 vs b(2)b(3) = −0.0807, and infinitely many DH zeros in σ > 1 are all correct.
- M6: A1, A2, B1 (the split at m = √x is correct), B2, B3 (ii) and (iv) are correct. A3 with the exp(−ω/2) form is a weak but
  valid sketch: ω/2 ≤ max_T min(η(T) log x, log T).

## The two new controls (question 2)

- **They are the same mechanism.** Both flip f(p) = χ(p) = +1 to −1 on primes p ≡ 1 mod 4, with local density p^{β₀−1}:
  - M3 tracks Σ(f − χ)(p) log p against −x^b/b;
  - M6 tracks #S against Σ_{q≡1(4)} q^{β₀−1}.
  M3's F has a simple zero at b. M6's L_ψ = 1/F has a simple zero at β₀. The two are consistent.
- **M3 (O-BM) is correct** as stated: F = L(s, χ)(s − b)H(s), with H = exp(holomorphic) on σ > max(σ_E, b/3) and σ_E < b. It relies on a cited power bound for gaps between primes in the classes mod 4.
  - The first integral is −E₁((s − b) log 3) = log(s − b) + entire.
  - The terms with odd k ≥ 3 are supported on flips.
  - The terms with even k cancel.
- **M6 (f_S) was understated, and the review upgrades it [PROVED-here, review].** Write σ* = max(0, β₀ − 1/2, β₀/3). Then:
  - Σ_{p∈S} p^{−s} = Σ_{q≡1(4)} q^{β₀−1−s} + (holomorphic on σ > 0);
  - G_g = ζ(s + 1 − β₀) L(s + 1 − β₀, χ) H(s), with H holomorphic and non-vanishing on σ > σ*;
  - so F = G_g/L is meromorphic on σ > σ* with a **simple pole at β₀**.
  The asymptotic M_{f_S} ∼ C′x^{β₀} remains numerical only.
- **Real vs non-real singularity.** A real singularity is enough to show that the hypotheses cannot force holomorphy of Σ f n^{−s}
  on a half-plane, which for μχ is exactly a zero-free half-plane. It does not defeat hypotheses that also use real-axis
  positivity: L(σ, χ₋₄) > 0 is elementary, and f_S breaks its analogue near β₀⁺. The ±1 non-real version already exists.
  - Construction: M3's oscillating target T = −2Re(x^{ρ₀}/ρ₀).
  - Result: F = L·(s − ρ₀)(s − ρ̄₀)·H, still with F(σ) > 0 on the real axis (same proof).
  - Check: confirmed numerically in review item [7].
  - The unit-modulus variant f(p) = χ(p)e^{iθ_p} is also possible but unnecessary. It is non-real, so it loses the real-valued form of the Matomäki–Radziwiłł (MR) theorem.
- **Honest certified statement.** For every β₀ ∈ (0, 1) there is a completely multiplicative ψ: ℕ → {0, ±1} with these properties:
  - ψ = χ₋₄ except on a set S of primes ≡ 1 mod 4 with #S(x) ≍ x^{β₀}/log x;
  - D(ψ, χ₋₄) < ∞;
  - μψ satisfies the Korobov–Vinogradov bound and every bounded-multiplicative cancellation theorem that μχ₋₄ satisfies;
  - yet Σ μψ(n) n^{−s} has a simple pole at β₀, with M_{μψ} = Ω(x^{β₀−ε}).
  The same holds with a conjugate pair ρ₀, ρ̄₀ in place of β₀, where the partial sums are Ω(x^{β₀−ε}) and L_ψ(σ) > 0 on the real axis. This version rests on M3's sketch plus numerics.

## Fixes applied

1. **M6 B3:** the text said "ψ(p) = −χ(p) = +1"; corrected to **−1**, so that f_S(p) = +1. The script and the local factors in (ii) were already right.
2. **M6 B3:** added the precise meromorphic statement (simple pole at β₀, region σ > σ*), relabelled the asymptotic as numerical, and added the real-vs-complex caveat and the cross-reference to M3. The table row was updated.
3. **M3 §1.2:** "MR does not imply density, because it holds for O-BM" is a non sequitur, since one planted zero is compatible with density estimates. The claim is withdrawn; this does not affect the verdict (N).
4. **M3 §2:** removed a duplicated clause, and corrected "at every prime" (O-FE modifies one prime).
5. **M3 §3:** gave a precise statement and label for the oscillating-target (non-real) version, with the review numerics. The tracking bound also needs gaps between primes ≡ 3 mod 4.
6. **M3 §1.7:** the Davenport transfer needs the split at m = √x, as in M6 B1.
7. **M1 Prop 2.3:** the "only if" direction is not a theorem. It is certified by controls that inherit every sub-power bound; non-monotone B is excluded.

## Factual checks (question 3)

- S(3) = 4/3 is true. max|S| = 1.36710 at x = 11.
- L(1/2, χ₋₄) = 0.667691457189609 > 0. Main term 1/(2L(1/2)) = 0.74885, positive.
- Σλχ/n = π/2: the identity holds to 2·10⁻³¹; T(10⁷) − π/2 = −1.9·10⁻⁴.
- DH: |f(0.808517 + 85.699348i)| = 6.5·10⁻⁷.

## Recomputed numbers (N = 10⁷)

| quantity | strands | review |
|---|---|---|
| max\|M(x,χ₋₄)\|/√x on [100, 10⁷] | 0.6556 at 629021 | 0.6556 at x = 629021 (M = −520) |
| M(10⁷); running-max slope | 349; 0.504 | 349; 0.502 |
| L(x, χ₋₄) > 0 on [1, 10⁷]; L(637054) | yes; 13 | yes (min 1); 13; L(10⁷) = 2694, 0.852√x |
| min / max of L/√x on [10³, 10⁷] | 0.0163 / 1.490 | 0.0163 / 1.4900 |
| O-FE p = 5, β₀ = 0.8: slope of max\|M_G\| | 0.8154 | 0.8179 |
| O-FE max\|M_G\|/x on [10⁶, 10⁷] | 0.0996 | 0.0996 |
| S(10⁷) − 4/π | 4.55e−5 | 4.55e−5 |
| complex ±1 O-BM, ρ₀ = 0.8 + 10i, N = 2·10⁶ | — | 6805 flips, max\|S − T\| = 38 (p > 10³); M_f/x^{0.8} ≈ 0.047·cos(10 log x + φ), relative residual 0.16 (μχ₋₄: 0.0028) |
