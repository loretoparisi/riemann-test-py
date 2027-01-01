# Round 2 adversarial review (2027-01-01)

Reviewer: independent, read-only. No Lean was run. The scripts were rerun with the claude-loop venv
(OMP_NUM_THREADS=1, under 2 GB, all under 30 s). Lean names were checked by grep in
`wt/step5-determinant-positivity/lean`. These exist: `zeroFree_chi4_of_psi_le` (LandauMellinPrimes.lean:168),
`counterterm_pick_psd_chi4_of_psi_le`, `zeroFreeRegion_holds` (ZFRProof.lean:402, `∃ c, ZeroFreeRegion χ c 1`),
`UncondExpansion`, `ne_zero_of_partialSum_ge`, `LFunction_chi4_real_ne_zero`, `counterterm_pick_psd_of_zeroFree`,
`Chi4PickTruncAllHeights`, `grh_of_pickHypF_finAE`, `CountertermPickTrunc`, `ContourShift`, `OmegaPsiOrder`,
`LFunction_chi4_conj`, `ZeroCount`, `EdgeBoxCount`. `OneSidedCriterion` (function-field.md §1) is **not** in
our lean/. It is a `grh-compact` name, so cite it as such. As explicit-formula.md says, lean/RiemannLab has no
Weil (`L'/L`) explicit formula: the explicit formulas in UncondExpansion/ContourShift are for `M̃_χ`.

## sieve.md: CONFIRMED (minor notes)
- **(B) is correct, signs included.** Put T(x) = psi_chi(x) + C x^beta ≥ 0 (or C x^beta − psi_chi ≥ 0 for the other sign). Its Mellin transform ∫_1^∞ T x^{−s−1} dx = (1/s)(−L'/L)(s,chi) ± C/(s−beta) on Re s > 1. Landau's requirement is that the *function T* is non-negative; the coefficients Λχ need not be. So the one-sided bound suffices, by this chain:
  - chi_{-4} is non-principal, so there is no pole at 1;
  - L(σ,chi_{-4}) > 0 for σ > 0, so −L'/L is holomorphic near every real σ ∈ (beta, 1];
  - 1/s is harmless for σ > 0;
  - hence the abscissa is ≤ beta. This is the classical fact that, for a real character with no real zeros, one-sided ⇔ two-sided up to ε.
- **The [NEW] label is right.** Every existing Landau lemma (`ne_zero_of_partialSum_le/_ge`, `analyticOrderAt_eq_of_partialSum_le`, `zeroFree_of_psi_twist_le`) assumes coefficients `0 ≤ a`. (B) needs an integral or partial-sum-function form of Landau. The 200–300 line estimate is optimistic; expect 400 or more (real x vs n, Abel summation with signed coefficients, continuation of the Mellin integral).
- **Nit in (A).** "psi_K ≤ n + C n^beta ⇔ theta_1 ≤ x/2 + C x^beta" uses r(x) = O(√x), so it holds only for beta ≥ 1/2. That is harmless, because beta < 1/2 is refuted anyway (OmegaPsi*).
- **(C), §2 table, parity discussion.** Correct: Montgomery–Vaughan BT, Selberg factor log x/(2 log z), linear-sieve f(s) = 0 for s ≤ 2, and Type II factorising for the fixed modulus 4.
- **§3.** All three arguments and both counterexamples check out. 1 + δ cos(t log n) ≥ 0 has poles at 1 ± it, and the n^{−ε} version has poles at 1 − ε ± it.
- **Numerics reproduced exactly:** min psi_chi/√x = −1.3269 at x = 1583; max (psi_K − x)/√x = 1.7335 at x = 617537; all 11 table rows. The text says |r| ≤ 2.3√x and the script gives max rest/√x = 2.293: consistent.
- **Circularity is acknowledged correctly:** (B) is ZeroFreeRe chi beta up to ε, a reformulation and not progress.

## growing-m.md: CONFIRMED
- **Optimisation.** max_L (L^a − K)/L is attained at L*^a = K/(1−a), where δ* = (a/(1−a))K·L*^{−1} ≍ K^{−(1−a)/a}, with K ≍ log T. So:
  - a = 1/2 gives exponent 1 (dlVP c/log T);
  - a = 3/5 gives exponent 2/3, VK without the loglog factor. With φ = L^{3/5}(log L)^{−1/5} the extra factor is (log K)^{−1/3}, which is exactly VK.
  - The polylog case φ = B log L gives δ* = (B/e)e^{−K/B} ≍ T^{−(2+C)/B}. The table rows (log x)^8 → T^{−1} (B = 2) and (log x)^20 → T^{−1/7} (B = 14) agree.
- **Independent support.** The saving ↔ region dictionary agrees with Pintz (1980): ψ(x) − x ≪ x·exp(−c(log x)^a) corresponds to a zero-free region of width ≍ (log T)^{−(1−a)/a}. Cite it. It turns the "model" into a known theorem for the two-sided version.
- **Script rerun.** The C = 0 table matches the note in every cell shown (columns T = 1e3, 1e12, 1e100, 1e300). The asymptotic exponents are 1.499 / 1.000 / 0.666 / 0.428, matching (1−a)/a. Warning: the script's *second* fit, over T ∈ [1e30, 1e300], prints 1.230 / 0.846 / 0.576 / 0.375, which is pre-asymptotic. The note quotes only the [1e5, 1e6] fit, correctly.
- **Caveat.** The single-zero exclusion rule needs an effective one-sided Turán/Landau lemma, and that is not formalised (§6 says so). The conclusion "no cheap intermediate" stands.

## function-field.md: CONFIRMED (one citation fix)
- **Bombieri bound.** N ≤ q + (2g+1)√q + O(g²) for q = q0² is correct. The Sém. Bourbaki 430 form is N ≤ q + (2g+1)√q + 1 for q > (g+1)^4. Other checks:
  - The identity f = (Σ u_i v_i^{q0})^{q0} holds because q = q0².
  - The dimension count is correct.
  - For p ≡ 3 (4), E: y² = x³ − x is supersingular, so over F_{p²} we get α² = β² = −p and N = (p+1)², maximal.
  - Rerun: bound − (q+1) = 14, 20, 32, 56, 68, 92, 128; /√q → 2.977 → 3 = 2g+1; gain ≤ cost every time.
- **Frobenius.** Frob_p = conj at inert p and id at split p is correct (the script confirms z^p ≡ conj z mod p for p = 3, 7, 11).
- **Λ-structure.** Z[i] has none: i − i² = 1+i and −i − i² = 1−i are not in 2Z[i]. The failure is only at the ramified prime 2. State this precisely: conj lifts Frobenius at inert p, and id lifts it at split p.
- **Bhargava.** The identity log n!_K = Σ_k psi_K(n/k) was reproduced to 3 decimals for n = 50, 200, 1000, 3000. It holds exactly, since psi_K = psi + psi_chi.
- **One-sided RH step.** The Landau step from N_r ≤ q^r + C q^{r/2} (one-sided) to |α_j| ≤ √q is right. `OneSidedCriterion` is a grh-compact name, not ours; fix the reference.
- **(FF-Q(i)).** Correct: (PF) for Z[i] gives theta_K ≤ x + O(x^θ). As the note says, it is a GRH-strength reformulation and not a candidate.

## explicit-formula.md: CORRECTED
- **Γ term.** Correct: χ_{-4} is odd (a = 1, q = 4), Ω(r) = log(4/π) + Re ψ(3/4 + ir/2), and Ω(0) = −0.8443 (rerun: −0.844296). For supp F ⊂ [−L, L] with L < log 3, no prime power n with χ(n) ≠ 0 lies in (1, e^L). There is no pole term (χ non-principal), so W = W_∞. Correct.
- **Rerun matches.** Formula vs zeros: 0.005815/0.005815, 0.032327/0.032327, 0.076008/0.076007. The λ_min table agrees to every digit, as do K-convergence 0.1217…0.0773, the crossings 1.2412 (K = 12) and 1.2258 (K = 24), and crude c = 0.22692.
- **Correction 1 (logic of the numerics).** Rayleigh–Ritz values are *upper* bounds on λ_min, and they decrease with K. So:
  - the true crossing L_A is **≤ 1.226**, not "probably ≈ 1.21 > log 3";
  - positivity of W_∞ at L = log 3 is neither certified nor strictly supported. The values are still falling at K = 32, and "converges to ≈ 0.07" is an extrapolation. Rewrite as: "not refuted up to L ≈ 1.22; certified only up to L = 0.454 (crude_bound)". Also note that GRH implies W_∞ ≥ 0 for L < log 3, so a violation there would disprove GRH. The check is a consistency test, not a new fact.
- **Pick vs Weil (§4).** Correct. The Mellin–Plancherel computation gives ∫|m|²|Σξ_j x^{−a_j}|² x dx, and every restriction of PickHypF is a zero-free-region statement (via `counterterm_pick_psd_of_zeroFree` and `grh_of_pickHypF_finAE`), while small-support Weil positivity is an unconditional Γ-fact. Nit: in §5(b) the second argument should be conj f̂(conj γ), with γ = (ρ−½)/i.
- **Citations.**
  - Yoshida 1992 (Adv. Stud. Pure Math. 21) and Bombieri (Rend. Lincei 2000) are real.
  - Connes–Consani arXiv:2006.13771 ("Weil positivity and trace formula, the archimedean place") is real.
  - "Their later spectral-triple paper" is **unnamed**: give the arXiv id or drop the λ = √2 details.
  - Zhu arXiv:2608.24827 (2026) is **unverifiable** by me (past my knowledge horizon). It is already flagged "not checked"; keep that flag and do not lean on its "super-exponential" law beyond "consistent with".
- **Lemma candidate.** (a) is honest: Γ-only and Lean-provable at c = 0.227, with a certificate needed up to log 3. It does not advance PickHypF. I agree with "no Step 5 PR".

## level-prime.md: CORRECTED
- **Hurwitz data reproduced exactly** (H_16 = 43659/170, H_20 = 392931/10, H_24 = 1724574159/130). DEN − vS = log 2 in every row.
- **Correction 1 (ranges).** Several stated ranges do not match the rerun:
  - "INERT/Leg3 ≈ 0.86–0.93": the actual range over k ≥ 4 is **0.79–0.96**.
  - "FREE ≈ 18–24% for k ≥ 8": the actual range is **0–24%** (n = 36: 0.110; n = 44: 0.000; n = 52: 0.163).
  - The fit 0.059 n log n is fine.
- **Correction 2 (definition).** FREE is "everything except the 2- and 5-parts and the inert primes < 4n". So it contains:
  - large **inert** primes (223 | H_32, 8887 | H_52, 814903 | H_64);
  - small split primes (13 | H_52 comes from the factor n = 52 = 4·13; 61 | H_36, H_56; 109 | H_64). The column "largest p | free" shows only cofactor primes > 4n. So FREE is not purely "irregular split-type".
- **Correction 3 (O-direction claim, substantive).** Congruences are symmetric: Kummer congruences for H_n/n at a split ℓ also propagate *non*-divisibility within a class n mod (ℓ−1), which is an upper bound (v_ℓ = 0). The real obstruction is that every free prime found has ℓ > n+1, so its class contains only n and the congruences carry no information.
  - Example: 13 | H_52 disappears in H_52/52.
  - Example: the split 61 | H_36, H_56 and 109 | H_64 are all in singleton classes. Restate O5 as: "congruence methods give no control of ℓ-valuations for ℓ > n+1 (singleton classes); an upper bound there is Bloch–Kato/Euler-system strength". Ribet/Eisenstein giving only lower bounds is correct.
- **Unverified bookkeeping.** "5 cannot split completely in E (f ~ m²²)", `allowedLoss = 4mfb`, and `log N ≤ 30 m log b` are grh-compact bookkeeping that I could not check independently. The arithmetic m² ≤ x log²b/120 ⇒ m ≲ √x·log b is right. The verdict (the level prime is not the bottleneck for a fixed β < 1) is unaffected.

## Obstruction numbering (proposal)
Round 1 defines only O1 (losses add) and O2 (exact main term ⇒ identity). Both notes call their new obstruction
"O3". Use:
- **O3:** the global Frobenius has degree 1. Global endomorphisms of Z[i] are id and conj and do not scale heights. (function-field.md)
- **O4:** the degree-scaling Frobenius exists only off the product formula (W(Z), Z_p, mod p; Borger/F_1). (function-field.md)
- **O5:** congruence-direction / singleton-class mismatch. Congruences cannot bound numerator ℓ-valuations for ℓ > n+1 (corrected wording above). (level-prime.md; rename its "O3" to O5 in §2, the table rows D and E, and §4)

## Circularity and hidden reformulations
None is hidden; each note flags its own:
- sieve (B) ⇔ ZeroFreeRe up to ε;
- FF-Q(i) ⇔ a strip;
- growing-m needs an m-independent loss, which is the GRH-strength input;
- level-prime's Selmer replacement is Bloch–Kato strength;
- explicit-formula's lemma is zero-blind.

## Overall
Verdicts: sieve CONFIRMED; growing-m CONFIRMED; function-field CONFIRMED (citation fix); explicit-formula
CORRECTED (the Rayleigh–Ritz direction, one unnamed citation, Zhu unverifiable); level-prime CORRECTED (ranges,
FREE definition, O5 wording).

No note yields an unconditional Lean-provable result that advances PickHypF. Two Lean-provable items exist:
- sieve's signed-Landau bridge (B ⇒ ZeroFreeRe). It is conditional, and its hypothesis is open.
- `weil_pos_small_support_chi4`(a). It is unconditional but Γ-only and zero-blind.

Both are side results. Step 5 stays on hold under rule 5.
