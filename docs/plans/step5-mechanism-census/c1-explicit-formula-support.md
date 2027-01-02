# C1: explicit-formula test-function mechanisms with restricted support (census strand c1)

Date: 2 Jan 2027. Docs only. No Lean, no numerics (no new numerical claim, so no `c1_check.py`).
Brief: `BRIEF.md` in this directory. Labels: [PROVED-here], [CITED: … (from memory)], [COND GRH/RH], [CONJ],
[REFORMULATION ≡ GRH]. Classes (a)–(e), (N), CLOSED:<family> as in the brief.

**Verdict: no NEW candidate.** Every item in this strand is either already closed by an existing write-up
or falls into (c)/(d)/(N)/[COND]. Each item below was checked against the closed write-ups first.

## 0. Prior write-ups checked (the closing sources)
- **S5NEW-C3** `lessons/s5new-2026-12-31/c3_weil.py`: the zero side of the Weil form with restricted support
  `L ∈ {log2/2, …, 16}` and a planted off-line pair. It shows that the planted pair becomes visible only once
  `L ≳ log(log γ₀)/δ`. This is family **LP/Bochner/Weil (s5new)**.
- **S5DET-EF** `lessons/s5det-2027-01-01/round2/explicit-formula.md`: Yoshida, Connes–Consani (archimedean and
  semilocal), Zhu 2026, the χ₋₄ small-support numerics, and the proof that no restriction of `PickHypF` is a
  small-support Weil condition (§4: Pick is Laplace/Hankel positivity on the real σ-axis, Weil is Fourier/Toeplitz
  positivity on vertical lines).
- **FE-F4** `wt/step5-fe-euler/docs/plans/step5-fe-euler/f4-explicit-formula-window.md`:
  - Lemma F4.1: prime-free positivity, `a₀ = 0.2241` for χ₋₄.
  - Lemma F4.2: DH has the same `W` below support `log 2`.
  - §2.3: fixed support `a` excludes only `τ > log(C log T)/(2a)`, which is (d).
  - §2.4: pair correlation and one-level density [COND].
  - §2.5: Odlyzko–Poitou–Serre, Beurling–Selberg, `S(t)`.
  - Prop. F4.3: the mean square is (e).
- **LP** `lessons/s5mech-2026-12-31/lp/REPORT.md`: the compact-support Guinand–Weil LP with strip-positive tests.
  It finds that exclusion is height-local, `γ* ~ exp(c e^{Δ/2})`, and names Beurling–Selberg and
  Carneiro–Chandee–Milinovich as classical.
- **RMT** `lessons/s5mech2-2026-12-31/rmt/REPORT.md` (table, line 26–27): Goldston–Montgomery, GGÖS,
  Carneiro–Chandee–Littmann–Milinovich, Chirre et al. are all RH/GRH-assumed.
- **SPEC / ARITHGEO** `lessons/s5mech3-2027-01-01/spectral/REPORT.md`, `lessons/s5mech4-2027-01-01/arithgeo/REPORT.md`:
  Connes' absorption spectrum, the semilocal trace formula, and Connes–Consani positivity.
- **TURAN-C2 / S5NEW-C6** `lessons/s5turan-2026-12-31/REPORT.md` (C2) and `lessons/s5new-2026-12-31/c46.py` (C6):
  Li and generalized-Li coefficients with a planted pair. The track3 literature review (§2, §5.1) covers Li and
  Nyman–Beurling.

## 1. Yoshida's theorem (Weil positivity for test functions with small support)
- [CITED: Yoshida 1992, "On Hermitian forms attached to zeta functions" (from memory)]:
  - The Weil quadratic form `W(g*g̃) ≥ 0` holds for `g` supported in a sufficiently small neighbourhood of
    `0` in `u = log x`.
  - The same is true for a χ₋₄ analogue once the support is below `log 3`, the first prime power that χ₋₄ sees.
  - Bombieri 2000 ("Remarks on Weil's quadratic functional…", from memory) reduces it to the archimedean local
    functional, and extends it a little past the first prime.
- Zero content:
  - The zero side is `Σ_ρ ĝ(γ_ρ) conj ĝ(γ̄_ρ)` with `ĝ ∈ PW_a`.
  - For fixed `a` an off-line pair at height `γ₀` is swamped by the `≍ a⁻¹ log γ₀` nearby on-line zeros.
  - So positivity constrains no zero beyond a finite height (S5DET-EF §2; FE-F4 §2.3).
- Controls: DH satisfies it verbatim for prime-free support (FE-F4 Lemma F4.2, [PROVED] there), because only the
  Γ-factor and the conductor enter.
- **CLOSED: LP/Bochner/Weil (s5new)**, with the class (d)/(N) analysis in S5DET-EF and FE-F4.

## 2. Connes–Consani–Moscovici prolate / semilocal positivity (2021–2024)
- [CITED: Connes–Consani, Selecta Math. 27 (2021), arXiv:2006.13771 (from memory)]: Weil positivity at the
  archimedean place for test functions supported in `[2^{−1/2}, 2^{1/2}]`, i.e. the prime-free range for ζ.
  This is Yoshida's setting with a trace-formula proof.
- [CITED: Connes–Consani, "Spectral triples and ζ-cycles" (2021/2023) (from memory)]:
  - Semilocal positivity with finitely many primes (`S = {2, ∞}`, λ up to about `√2`, partly numerical).
  - The archimedean term alone loses positivity near `log λ² ≈ log 2`, and the prime 2 restores it.
  - This is "fixed support with finitely many primes", which FE-F4 §2.3 shows is (d), a finite height window.
- [CITED: Connes–Moscovici, PNAS 2022, "The UV prolate spectrum matches the zeros of zeta";
  Connes–Consani–Moscovici, "Zeta zeros and prolate wave operators", 2023/24 (from memory)]:
  - The prolate wave operator `W_λ` has a self-adjoint extension.
  - Its negative ("UV") spectrum numerically approximates the squares of the low zeta zeros; the positive
    spectrum is tied to the Sonine spaces.
  - As far as I recall, this is an observed numerical coincidence plus a semilocal trace formula. There is no
    inequality on zeros off the line.
  - The claim that the UV eigenvalues converge to the zeros is not proved. An identification with the zeros
    would make reality of the spectrum a spectral realisation, which is [CONJ], and its positivity is
    [REFORMULATION ≡ RH] (SPEC: "global positivity ≡ Weil's criterion").
- Status for χ₋₄: no χ₋₄ version is published (S5DET-EF §2). A χ₋₄ semilocal version (`S = {3, ∞}`) would also be (d).
- **CLOSED: arithmetic-geometry positivity / spectral** (ARITHGEO, SPEC), with finite support being (d) by FE-F4 §2.3.
  The prolate spectral match is (N)/[CONJ].

## 3. Beurling–Selberg extremal majorants and minorants
- **Unconditional uses:**
  - [CITED: Selberg; Montgomery's Ten Lectures (from memory)]: majorants and minorants of `1_{[T,T+h]}` of
    exponential type `2πΔ`, inserted in Guinand–Weil, give `N(T+h) − N(T) = (h/2π) log(qT/2π) + O(log qT)`
    and explicit `|S(T)| ≤ c log T + …`.
  - Trudgian, Platt–Trudgian, and Hasanalizade–Shen–Wong for Dirichlet L (from memory) give explicit `N(T, χ)`.
  - Zero content: this counts zeros in boxes of the critical strip, regardless of real part. Class (c)/(d).
  - Controls: the Riemann–von Mangoldt formula with `S(T) = O(log T)` needs only the FE, finite order and the
    Dirichlet series for σ > 1. So DH and O-FE satisfy it, and Beurling systems with an FE-like continuation do too.
    Controls satisfy it → (c).
- **Conditional uses:**
  - [CITED: Carneiro–Chandee–Milinovich 2013, `|S(t)| ≤ (1/4 + o(1)) log t/log log t` (from memory)] [COND RH].
  - [CITED: Carneiro–Chirre–Milinovich 2015, the same for `S_n(t)` (from memory)] [COND RH].
  - [CITED: Chirre–Gonçalves / Chirre–Hagen–Simonič, Selberg-class bounds (from memory)] [COND GRH].
  - [CITED: Goldston–Gonek 2007, `1/2` (from memory)] [COND RH].
  - All of these use `|x^{iγ}| = 1`, which is exactly RH. Without RH, `ĝ(γ)` with `Im γ = −τ` grows like
    `e^{τΔ}` and the majorant bound fails.
- **Other Fourier optimisation:** Carneiro–Milinovich–Soundararajan (prime gaps), and Carneiro–Chandee–Chirre–
  Milinovich (pair correlation, "tale of three integrals") (both from memory) [COND RH].
- **CLOSED:** LP (Beurling–Selberg named there), RMT (the conditional CCM/Chirre line), and FE-F4 §2.5. Class (c) / [COND].

## 4. Guinand–Weil with band-limited tests
- [CITED: Guinand 1948; Weil 1952 (from memory)]: the exact identity, unconditional.
- Two unconditional ways to use it:
  - (i) Odlyzko–Poitou–Serre strip-positive tests (`Re ĝ ≥ 0` on `|Im γ| ≤ 1/2`). These bound the conductor, not
    the zeros (FE-F4 §2.5, class (N)).
  - (ii) Booker/Büthe/Platt-type local zero certification. This is height-local, (d) (LP).
- The related unconditional "a zero exists below height `T₀(q)`" statements [CITED: Miller; Omar, lowest zero of
  Dirichlet L (from memory)] use positive band-limited tests. They assert existence of a zero in a box with any
  real part. DH satisfies the analogous statement (FE-only), so they are (N).
- Quasicrystal / Fourier-interpolation reading: CLOSED in `s5mech3/quasicrystal`.
- **CLOSED: LP/Bochner/Weil (s5new) + LP + FE-F4.**

## 5. Montgomery–Vaughan and Goldston-type window inequalities
- [CITED: Montgomery–Vaughan 1974, generalised Hilbert inequality and mean value theorem (from memory)]:
  - The mean value theorem is `∫_0^T|Σ a_n n^{−it}|² dt = Σ (T + O(n))|a_n|²`.
  - It holds for arbitrary coefficients, so every control satisfies it. On its own it has no zero content, (N).
  - Its uses for zeros (Gallagher/Montgomery large-sieve zero density, Huxley) are (c).
  - Its use in Brun–Titchmarsh is sieve: CLOSED: sieve.
- [CITED: Montgomery 1973, pair correlation `F(α)` for `|α| < 1` (from memory)] [COND RH]. The unconditional
  variant with `x^{ρ−1/2}` is a mean square of `Σ x^ρ w`, which is (e) by FE-F4 Prop. F4.3.
- [CITED: Goldston–Montgomery 1987, pair correlation ⟺ primes in short intervals (from memory)] [COND RH].
- [CITED: Goldston–Gonek–Özlük–Snyder 2000 (from memory)] [COND GRH].
- Goldston–Pintz–Yıldırım window sieve: CLOSED: sieve.
- Unconditional short-window mean values (Selberg 1943 for `ψ(x+h)−ψ(x)` in mean square) save only through
  zero density, (c) (FE-F4 §3.1 row `V(x,H)`).
- **CLOSED: random-matrix pair correlation + zero density + sieve.**

## 6. Burnol and Bombieri–Lagarias ("positivity on compact support", Li coefficients)
- [CITED: Bombieri–Lagarias 1999, "Complements to Li's criterion" (from memory)]:
  - For any multiset of `ρ` with `Σ(1+|Re ρ|)/(1+|ρ|)² < ∞`: `λ_n = Σ_ρ[1 − (1−1/ρ)^n] ≥ 0` for all `n` ⟺
    `Re ρ ≤ 1/2` for all ρ. For ζ and for χ₋₄ this is [REFORMULATION ≡ (G)RH].
  - Unconditionally `λ_n > 0` is known only for finitely many `n` (numerics), which is (d).
  - An off-line zero becomes visible only at `n ≳ γ₀²/(2β₀−1)` (TURAN-C2, S5NEW-C6).
  - The arithmetic formula for `λ_n` is Guinand–Weil with a non-compact test function, so it gives nothing new.
  - **CLOSED: Turán power sums / LP/Bochner/Weil (s5new)** (TURAN-C2 labels it (b) ≡ half-plane).
- [CITED: Bombieri 2000, Rend. Lincei, Weil functional on `[1/x, x]` (from memory)]:
  - Positivity for small `x`; the minimising eigenfunction is localised at the archimedean place.
  - This is Yoshida again (§1). **CLOSED** as in §1.
- [CITED: Burnol 2002, C. R. Acad. Sci., Nyman–Beurling lower bound `d_N² ≥ (C + o(1))/log N` (from memory)]:
  - It uses only zeros ON the line: the bound contains `Σ m_ρ²/|ρ|²` over `Re ρ = 1/2`.
  - It is a lower bound, in the converse direction, and consistent with any off-line set. Class (N).
  - The Báez-Duarte criterion (`d_N → 0`) is [REFORMULATION ≡ RH].
  - Nyman–Beurling appears in the track3 literature review §5.1.
- [CITED: Burnol, de Branges / Sonine spaces and the "co-Poisson" intertwining (from memory)]:
  - These are structural identities of the archimedean local factor, with no inequality on zeros. Class (N).
  - The de Branges route is CLOSED in `s5mech2/jensen` and SPEC (Conrey–Li counterexample).
- **CLOSED: LP/Bochner/Weil (s5new); Turán; (N) for Burnol.**

## 7. Structural reason nothing here can be NEW [PROVED-here, a short argument from the closed write-ups]
1. **Fixed support `a`, prime-free.** The prime side is empty, so `W` depends only on (Γ, q). The DH control has
   the same `W` (FE-F4 Lemma F4.2), which blocks it.
2. **Fixed support `a` with primes.** The prime side is a finite sum over `n ≤ e^{2a}`. An off-line pair enters
   with weight `≤ e^{2aτ}`, while the on-line background is `≍ log T`. So the statement is a finite-height window
   `T ≲ exp(e^{2aτ}/C)`, (d) (FE-F4 §2.3, LP).
3. **Support growing to ℝ.** This is Weil's criterion, [REFORMULATION ≡ GRH].
4. **Majorant / extremal bounds.** Their zero-side inequalities `ĝ(γ) ≥ 1_I(γ)` need `γ ∈ ℝ`. So they are either
   box counts blind to the real part, (c), or [COND RH].
5. **(LC) side.** Restricted-support tests live on vertical lines (Fourier in `t`), while 𝓒ᴱ midpoint
   log-convexity is Laplace/Hankel in σ (S5DET-EF §4). Also, the signed residue of `1/L′` at an off-line ρ is not
   touched by any `L′/L` positivity, because the Weil side sees multiplicities, not residues of `1/L`. So nothing in
   this strand gives (LC) positivity beyond the free region where `1/L` is holomorphic.

## Verdict table
| mechanism | unconditional statement (label) | class | controls that satisfy it | reason |
|---|---|---|---|---|
| Yoshida small-support Weil positivity | `W(g*g̃) ≥ 0`, `supp g` small (below `log 3/2` for χ₋₄) [CITED Yoshida 1992; PROVED F4.1 for `a ≤ 0.224`] | CLOSED: LP/Bochner/Weil (s5new); (d)/(N) | DH (same `W`, F4.2) | prime-free, FE-only; zero-blind for fixed support |
| Bombieri 2000 small support `[1/x, x]` | same, slightly past the first prime [CITED, from memory] | CLOSED: as above; (d) | DH below the first prime | finitely many primes give a finite height window |
| Connes–Consani archimedean / semilocal | positivity for support `[2^{−1/2}, 2^{1/2}]`, `S = {2, ∞}` at λ ≈ √2 [CITED 2021/23] | CLOSED: arithgeo/spectral; (d) | DH (archimedean part) | finite support, finite S |
| CCM prolate UV spectrum | semilocal trace formula; spectral match numerical [CITED; match CONJ] | (N)/[CONJ]; global ≡ RH | n/a | no inequality on off-line zeros |
| Beurling–Selberg counts | `N(T+h,χ) − N(T,χ)` and `|S(T)| ≪ log qT` explicit [CITED Selberg, Trudgian] | (c) | DH, O-FE (FE + order only) | counts boxes, blind to Re ρ |
| Carneiro–Chandee–Milinovich, Chirre et al., Goldston–Gonek `S(t)` | `|S(t)| ≤ (1/4+o(1)) log t/log log t` [COND RH] | [COND] | — | needs `|x^{iγ}| = 1` |
| Guinand–Weil, band-limited / OPS | strip-positive tests give conductor bounds; local certification [CITED] | (N) / (d); CLOSED: LP | DH (conductor form) | constrains q or finite windows |
| Lowest-zero existence (Miller, Omar) | a zero exists with `|γ| ≤ T₀(q)` [CITED, from memory] | (N) | DH | existence in a box, any real part |
| Montgomery–Vaughan MVT / Hilbert | `∫|Σ a_n n^{−it}|² = Σ(T+O(n))|a_n|²` [CITED 1974] | (N); uses are (c) / sieve | all (arbitrary a_n) | coefficient-blind |
| Montgomery `F(α)`, Goldston–Montgomery, GGÖS | pair-correlation asymptotics [COND RH/GRH]; unconditional form ≡ mean square | [COND]; (e) | — | CLOSED: RMT pair correlation; FE-F4 Prop. F4.3 |
| Bombieri–Lagarias / Li | `λ_n ≥ 0 ∀n` ⟺ GRH [REFORMULATION]; finitely many `n` numerically | (d); ≡ GRH | — | CLOSED: Turán C2 / s5new C6 |
| Burnol Nyman–Beurling lower bound | `d_N² ≥ (C+o(1))/log N` [CITED 2002, from memory] | (N) | consistent with any off-line set | uses on-line zeros only; converse direction |
| Burnol Sonine / co-Poisson | archimedean structural identities [CITED] | (N); CLOSED: de Branges (jensen/spectral) | — | no zero inequality |

**NEW candidates: none.** Step 5 stays on hold (rule 5).
