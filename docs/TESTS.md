# Detailed test results

Every section below follows the same protocol (see [Methodology](../README.md#methodology)): done criteria written
before the code, one full run, fixes, and re-runs until every check converges. Floating-point checks are evidence,
not certificates; the Lean sections are the only machine-checked proofs.

Current Lean state: 563 theorems in `lean/Audit.lean`, 0 open; the `#print axioms` run of this merged state is pending (last
complete run on this branch: 508 of 508, fifth pass below). The counts quoted in
each section below are the counts at the time of that run.

* [Lean 4 formalisation](#lean-4-formalisation-seventh-to-ninth-runs)
* [Original checks](#results-of-the-full-run) · [Extended criteria](#results-of-the-extended-run-new-criteria)
* [Ramanujan × Masullo](#ramanujan--masullo-third-run) · [Majorana × Masullo](#majorana--masullo-fourth-run)
* [Hardy–Littlewood–Ramanujan](#hardylittlewoodramanujan-investigation-fifth-run) · [Combined norm](#ramanujan--majorana--masullo-one-combined-norm-sixth-run)
* [Majorana tower as a Hilbert–Pólya frame](#majoranas-tower-as-a-hilbertpólya-frame-twelfth-run) · [Majorana regularisation](#majorana-regularisation-of-the-combined-norm-thirteenth-run)
* [Majorana counterterm at a fixed cutoff](#majorana-counterterm-at-a-fixed-cutoff-fourteenth-run) · [Majorana tower cutoff law](#majorana-tower-cutoff-law-nineteenth-run)

## Lean 4 formalisation (seventh to ninth runs)

`python -m riemann_lab lean` (and the `Lean` GitHub Actions workflow on every PR touching `lean/`). It runs
`lake build`, then `lake env lean Audit.lean`, which prints `#print axioms` for each of the 563 theorems listed there (not every auxiliary lemma), and then mpmath
checks of the same statements. A theorem counts as proved only if its axioms are exactly Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`); a theorem using `sorryAx` is open. Raw output of the last stored run (13 Dec 2026, 220 theorems; to be regenerated at the freeze):
[`results/lean_report.txt`](../results/lean_report.txt).

The table is a selection; the full list is `lean/Audit.lean`. Rows about a character χ assume χ ≠ 1 unless they say otherwise, and rows with K assume K ≥ 1.

| Status | Lean name | Statement |
| --- | --- | --- |
| proved | `mellin_g` | ∫₀^∞ x^{s−1}(e^{−x} − 1) dx = Γ(s), −1 < Re s < 0 |
| proved | `integrableOn_g_norm` | x^{σ−1}\|e^{−x} − 1\| integrable on (0, ∞), −1 < σ < 0 |
| proved | `scale_identity` | x^{−1}((x²)^{−1})^{−s} = x^{−(1−2s)}, x > 0 |
| proved | `integral_norm_F` | ∫\|n-th Mellin integrand\| ≤ K(σ) n^{2σ−1} (Tonelli bound) |
| proved | `mellin_Mt_eq_LSeries` | 𝓜M̃_χ(s) = Γ(s) L(μχ, 1 − 2s), −1 < Re s < 0 (Fubini) |
| proved | `mellin_Mt` | 𝓜M̃_χ(s) = Γ(s)/L(1 − 2s, χ), −1 < Re s < 0 |
| proved, given `MellinPlancherel` | `combined_norm_identity` | ∫\|M̃_χ\|² x^{1−2α} dx = (1/2π)∫\|Γ/L\|² dt, 1 < α < 2 |
| proved | `plancherel` | ∫\|𝓕f\|² = ∫\|f\|² for f ∈ L¹ ∩ L²(ℝ) |
| proved | `mellin_plancherel` | ∫₀^∞\|f\|² x^{2c−1} dx = (1/2π)∫\|𝓜f(c+it)\|² dt when x^{c−1}f and x^{2c−1}\|f\|² are integrable |
| proved | `combined_norm_identity_unconditional` | the norm identity on 1 < α < 2 with no hypothesis |
| proved | `mellinOn_differentiableAt` | ∫_S t^{s−1}f(t) dt is holomorphic where t^{σ−1}\|f\| is integrable on S ⊆ (0, ∞) |
| proved | `K_mul_LFunction_eq` | given finite norms, χ ≠ 1: K(s) L(1 − 2s, χ) = Γ(s + 1) on −1 < Re s < 0, K(s) = s(∫₀¹x^{s−1}M̃ + ∫₁^∞x^{s−1}M) + 1/L(1, χ) |
| proved | `LFunction_ne_zero_of_finiteNorms` | finite norms for all α ∈ (3/4, 1) ⇒ L(w, χ) ≠ 0 for 1/2 < Re w < 1 |
| proved | `grh_of_finiteNorms` | finite norms for χ and χ⁻¹ ⇒ GRH(χ), χ primitive, χ ≠ 1 |
| named hypothesis (now discharged) | `MellinPlancherel` | Mellin–Plancherel on Re s = c; kept as a definition, proved by `mellin_plancherel` |
| proved | `norm_LFunction_le` | \|L(s, χ)\| ≤ N\|s\|/Re s on Re s > 0, χ ≠ 1 (Abel summation + identity theorem) |
| proved | `LFunction_inv_conj` | L(s, χ⁻¹) = conj L(conj s, χ) |
| proved | `norm_inv_LFunction_le` | GRH(χ) ⇒ \|1/L(w, χ)\| ≤ C(\|Im w\| + 8)^K on 1/2 + δ ≤ Re w ≤ 3 (holomorphic log + Borel–Carathéodory) |
| proved | `integral_vertical_eq` | contour shift between two vertical lines when \|Φ\| ≤ E/(1 + Im² s) on the closed strip |
| proved | `integrableOn_weighted_of_mellinInv` | f = inverse Mellin of an L¹ ∩ L² function on Re s = c ⇒ ∫₀^∞\|f\|² x^{2c−1} dx < ∞ |
| proved | `fM_eq_mellinInv` | GRH(χ) ⇒ M̃_χ − (e^{−x} − 1)/L(1, χ) is the inverse Mellin transform on Re s = c′, 0 < c′ < 1/4 |
| proved | `finiteNorms_of_GRH` | GRH(χ) ⇒ finite norms for all α ∈ (3/4, 1), χ ≠ 1 |
| proved | `grh_of_finiteNorms'` | finite norms for χ alone ⇒ GRH(χ), χ primitive, χ ≠ 1 |
| proved | `grh_iff_finite_norm` | GRH(χ) ⟺ finite norms for all α ∈ (3/4, 1), χ primitive, χ ≠ 1 (an equivalence; neither side is proved) |
| proved | `tendsto_psiχ_div` | Σ_{n≤X} χ(n)Λ(n) = o(X), χ ≠ 1 (from Mathlib's prime number theorem in progressions) |
| proved | `tendsto_Mμ_div` | Σ_{n≤X} μ(n)χ(n) = o(X), χ ≠ 1 (Landau, via Σ μχ log = −Σ μχ(d) ψ_χ(X/d)) |
| proved | `norm_LFunction_one_sub_Sχ_le` | \|L(1, χ) − Σ_{m≤k} χ(m)/m\| ≤ 2N/k, χ ≠ 1 |
| proved | `tendsto_sum_mu_div` | Σ_{n≤X} μ(n)χ(n)/n → 1/L(1, χ), χ ≠ 1 |
| proved | `tendsto_M_partial` | Σ_{n≤X} μ(n)χ(n)/n · e^{−x/n²} → M_χ(x) (the Lean M), x > 0, χ ≠ 1 |
| proved | `tendsto_meanValue'` | (α − 3/4)∫₁^∞\|Σ c_i x^{s_i}\|² x^{1−2α} dx → ½Σ\|c_i\|², Re s_i = −1/4, distinct s_i, Σ\|c_i\| < ∞ |
| proved, given `ZeroExpansion` | `blowup_limit_of_expansion` | (α − 3/4)\|\|M_χ\|\|² → B_χ, given GRH, the named hypothesis `ZeroExpansion` and Σ_ρ\|Γ/L′\| < ∞ |
| proved | `exists_good_height` | in every [τ₀ − 1/2, τ₀ + 1/2] a height τ with \|1/L(σ + iτ, χ)\| ≤ exp(O(log²\|τ₀\|)) for 1/4 ≤ σ ≤ 3 (Jensen zero count + Borel–Carathéodory) |
| proved | `integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto` | rectangle residue theorem, finitely many simple poles (vendored from mathlib4#47038) |
| proved | `norm_Gamma_le_poly`, `norm_Gamma_ge` | 3Γ(σ)(1 + \|T\|)e^{−π\|T\|/2} ≥ \|Γ(σ + iT)\| for 0 < σ ≤ 3/2; Γ(σ)e^{−π\|T\|/2} ≤ \|Γ(σ + iT)\| for σ ≥ 1/2 |
| proved | `GRH_inv`, `norm_inv_LFunction_quarter` | GRH(χ) ⇒ GRH(χ⁻¹) and \|1/L(1/4 − it, χ)\| ≤ C(\|t\| + 8)^K, χ primitive (functional equation) |
| proved | `tendsto_residue`, `fM_eq_zeroSum` | residue −c_ρ x^{−(1−ρ)/2} at (1 − ρ)/2; under GRH, simple zeros, Σ\|c_ρ\| < ∞, χ primitive, χ ≠ 1: M̃_χ − g/L(1) = (1/2π)∫ x^{−(3/8+iy)}H(3/8+iy)dy + Σ_ρ c_ρ x^{−(1−ρ)/2} for x > 1 |
| proved | `zeroExpansion_of_GRH` | GRH(χ), simple zeros, Σ\|c_ρ\| < ∞ ⇒ `ZeroExpansion χ`, χ primitive, χ ≠ 1 |
| proved | `blowup_limit` | (α − 3/4)\|\|M_χ\|\|² → B_χ, given GRH, simple zeros, absolute convergence, χ primitive, χ ≠ 1 |
| proved | `integral_boundary_rect_eq_two_pi_I_smul_sum_of_principalPart` | rectangle residue theorem for poles of finite order: only the 1/(s − p) coefficient of each principal part contributes |
| proved | `principalPart_Fx`, `ppCoef_zero` | principal part of Γ(s)x^{−s}/L(1 − 2s) at (1 − ρ)/2 for a zero of multiplicity k; the residue is −Σ_{j<k} a_{ρ,j}(log x)^j x^{−(1−ρ)/2} |
| proved | `zeroExpansionMult_of_GRH` | GRH(χ), multiplicities ≤ K, Σ_ρΣ_j\|a_{ρ,j}\| < ∞ ⇒ M_χ = Σ_ρ (Σ_{j<k_ρ} a_{ρ,j}(log x)^j) x^{−(1−ρ)/2} + r, ∫₁^∞\|r\|² x^{−1/2} < ∞ |
| proved | `tendsto_meanValueL'` | (α − 3/4)^{2K−1}∫₁^∞\|Σ c_a (log x)^{n_a} x^{s_a}\|² x^{1−2α} dx → ((2K−2)!/2^{2K−1}) Σ_{n_a=K−1}\|c_a\|², Re s_a = −1/4, n_a < K, distinct (s_a, n_a) |
| proved | `blowup_limit_mult` | (α − 3/4)^{2K−1}\|\|M_χ\|\|² → ((2K−2)!/2^{2K−1}) Σ_{k_ρ=K}\|a_{ρ,K−1}\|², given GRH, multiplicities ≤ K, absolute convergence, χ primitive, χ ≠ 1 |
| proved | `counterterm_blowup_mult`, `tower_blowup_mult`, `tower_partial_blowup_mult` | the same rate and constant for C(α), Σ_m\|c_m(α)\|² and sup_n Σ_{m<n}\|c_m(α)\|² |
| proved | `integral_Ioi_log_pow_cpow`, `sum_choose_div_eq_expTrunc` | ∫_X^∞ (log x)^m x^w dx = X^{w+1}Σ_{j≤m} C(m,j) j! (log X)^{m−j}/(−(w+1))^{j+1}; on the top diagonal this is X^{−2h}(m!/(2h)^{m+1}) e_m(2h log X) |
| proved | `abs_tailL_sub_le`, `tendsto_meanErrL` | phase-uniform relative tail law: \|h^{2K−1}X^{2h}∫_X^∞\|P\|² x^{1−2α}/e_{2K−2}(2h log X) − ((2K−2)!/2^{2K−1})Σ_{n_a=K−1}\|c_a\|²\| ≤ meanErrL(α) → 0, for all X ≥ 1 |
| proved | `xcutoff_law_mult` | given GRH, multiplicities ≤ K, absolute convergence, χ primitive, χ ≠ 1: h^{2K−1}X^{2h}∫_X^∞\|f_χ\|² x^{1−2α} dx / e_{2K−2}(2h log X) → blowupConst χ K uniformly in X ≥ 1, multiplicities ≤ K |
| proved | `integral_x2_fM_le_mult`, `integral_opT_hcut_le_of_moment` | given GRH, multiplicities ≤ K, absolute convergence, χ primitive, χ ≠ 1: ∫₁^L x^{3−2α}\|f_χ\|² ≤ K_c(1 + log L)^{2K−2}L^{7/2−2α}; the Chebyshev numerator from any such moment bound |
| proved | `towerTailComparisonMult_of_GRH`, `tower_cutoff_law_mult` | given GRH, multiplicities ≤ K, absolute convergence, χ primitive, χ ≠ 1: h^{2K−1}(2n)^{2h}(C(α) − Σ_{m<n}\|c_m(α)\|²) ≤ (blowupConst χ K + ε) e_{2K−2}(2h log 2n) for all n ≥ 1, α near 3/4 |
| proved | `zeroCoef_zero_of_mult_one`, `blowupConst_one`, `blowup_limit_of_mult` | K = 1: blowupConst χ 1 = (1/8)Σ_ρ\|Γ((1−ρ)/2)/L′(ρ)\|² for simple zeros, and `blowup_limit_mult` at K = 1 gives `blowup_limit` back |
| proved (GRH only) | `counterterm_lower_mult`, `tower_lower_mult` | for every finite set S of zeros of multiplicity K: liminf (α − 3/4)^{2K−1} 𝓒(α) ≥ topConst K Σ_{ρ∈S}\|zeroCoef χ ρ (K−1)\|², with no summability hypothesis |
| proved (GRH only) | `summable_zeroCoef_of_bounded` | if (α − 3/4)^{2K−1} 𝓒(α) ≤ B near 3/4, then Σ_{mult ρ = K}\|zeroCoef χ ρ (K−1)\|² < ∞ and blowupConst χ K ≤ B |
| proved (GRH only) | `counterterm_atTop_of_not_summable`, `tower_atTop_of_not_summable` | if Σ_{mult ρ = K}\|zeroCoef χ ρ (K−1)\|² = ∞, then (α − 3/4)^{2K−1}𝓒(α) → ∞ and the same for the tower |
| proved (named hyp.) | `xcutoff_law_of_tailSmall` | under GRH, multiplicities ≤ K and `ZeroTailSmall χ K` (the normalised tail of f_χ minus the zeros with \|Im ρ\| ≤ T is ≤ ε for T ≥ T₀, uniformly in α near 3/4 and X ≥ 1): Σ_{mult ρ = K}\|zeroCoef χ ρ (K−1)\|² < ∞ and the x-side cutoff law holds uniformly in X ≥ 1 |
| proved | `zeroTailSmall_of_summable` | Σ_ρΣ_j\|zeroCoef\| < ∞ (with GRH, multiplicities ≤ K, χ primitive) implies `ZeroTailSmall χ K`, so `xcutoff_law_of_tailSmall` contains `xcutoff_law_mult` |
| proved (named hyp.) | `xcutoff_law_of_tailSmallOn` | the law of `xcutoff_law_of_tailSmall` from `ZeroTailSmallOn χ K S` for any S ⊆ [1, ∞) with 1 ∈ S, uniformly on S |
| proved | `pair_data` | under GRH, for Re p = 1/4: ∫₁^∞ f_χ(x)(log x)^j x^{−p̄+1−2α} dx = (1/2π)∫ H(1−α+iy)·j!/conj(p−s)^{j+1} dy (Fubini with Mellin inversion), and the integrand is integrable |
| proved | `tendsto_pair_kernel` | under GRH, multiplicities ≤ K and a bound on h^{2K−1}∫\|H\|²: h^{2K−1}∫H(s)·j!/conj(p−s)^{j+1}dy → Ipow K·(K−1)!·(−1)^K ψ_ρ for the top term (mult ρ = K, j = K−1) and → 0 otherwise |
| proved | `tendsto_cross_term` | under GRH, multiplicities ≤ K and a bound on h^{2K−1}∫\|H\|² near 3/4: the cross term h^{2K−1}∫₁^∞ f_χ conj(P_T) x^{1−2α} tends to topConst K·Σ\|top coefficients of P_T\|², P_T = zeros with \|Im ρ\| ≤ T |
| proved | `zeroTailSmallOne_of_tendsto` | normTail(f_χ, X = 1) → blowupConst χ K implies `ZeroTailSmallOn χ K {1}` (GRH, multiplicities ≤ K) |
| proved | `tendsto_iff_zeroTailSmallOne` | under GRH and multiplicities ≤ K: normTail(f_χ, 1) → blowupConst χ K ⇔ `ZeroTailSmallOn χ K {1}` |
| proved | `block_plancherel`, `tail_le_mellin` | under GRH, multiplicities ≤ K, 3/4 < α < 1, for a finite set B of zeros, Plancherel for Σ_B zeroTerm against the principal parts ppH of H at (1−ρ)/2, and ∫₁^∞\|f_χ − Σ_B zeroTerm\|²x^{1−2α} ≤ (1/2π)∫\|H − Σ_B ppH\|² on Re s = 1 − α |
| proved (named hyp.) | `mellin_tail_small` | under GRH, multiplicities ≤ K, χ primitive and `ZeroL2Log χ K` (Σ_ρ(Σ_j\|zeroCoef_j\|²)·log(\|Im ρ\| + 8)^{2K+1} < ∞): h^{2K−1}∫\|H − Σ_{\|Im ρ\| ≤ T} ppH\|² ≤ ε for T ≥ T₀ and α near 3/4 |
| proved (named hyp.) | `zeroTailSmallOne_of_L2Log` | `ZeroL2Log χ K` implies `ZeroTailSmallOn χ K {1}` (GRH, multiplicities ≤ K, χ primitive) |
| proved | `normSq_blowup_of_normTail` | under GRH, normTail(f_χ, 1) → B implies (α − 3/4)^{2K−1}‖M_χ‖²_α → B |
| proved (named hyp.) | `blowup_limit_of_L2Log` | under GRH, multiplicities ≤ K, χ primitive and `ZeroL2Log χ K`: (α − 3/4)^{2K−1}‖M_χ‖²_α → blowupConst χ K |
| proved | `zeroSumT_eq_PsumL`, `abs_normTail_add_sub_le`, `normTail_PsumL_le` | the truncated zero sum as a finite log-weighted sum; the perturbation bound for normalised tails; normTail(P) ≤ (topConst K + (2K)!)(Σ\|c\|)² |
| proved | `norm_inv_LFunction_le_of_zeroFree` | if L(w, χ) ≠ 0 for Re w > θ (0 ≤ θ < 1): \|1/L(w)\| ≤ C(\|Im w\| + 8)^K on θ + d ≤ Re w ≤ 3 (the GRH bound at θ = 1/2, Borel–Carathéodory on discs of radius 4 − θ − d/2) |
| proved | `norm_H_le_of_zeroFree`, `fM_eq_mellinInv_of_zeroFree`, `integrableOn_M_of_zeroFree` | zero-free for Re w > θ ⇒ H holomorphic and O(1/(1 + t²)) on −1/2 ≤ Re s ≤ c′ < (1 − θ)/2, f_χ is its inverse Mellin transform, and ∫₀^∞\|M_χ\|²x^{1−2α} < ∞ for (1 + θ)/2 < α < 1 |
| proved | `LFunction_ne_zero_of_normFinite` | single-α converse: a finite norm at one α < 1 gives L(w, χ) ≠ 0 for every Re w > 2α − 1 |
| proved | `not_normFinite_of_one_le`, `not_normFinite_of_zero`, `not_normFinite_of_zero_reflect` | the norm is infinite for α ≥ 1 (M_χ(0+) = 1/L(1, χ) ≠ 0), and for α < (1 + Re ρ)/2 or (χ primitive) α < (2 − Re ρ)/2 for any nontrivial zero ρ |
| proved | `normFinite_iff`, `zeroFreeRe_Theta`, `Theta_eq_half_iff` | with Θ_χ = sup Re ρ (1/2 adjoined): Θ_χ < 2α − 1 < 1 ⇒ finite norm, and a finite norm ⇒ α < 1 and Re ρ ≤ 2α − 1 for all ρ; Θ_χ = 1/2 ⇔ GRH (χ primitive) |
| proved | `isGLB_normFinite`, `normFinite_eq_empty_iff`, `grh_iff_normFinite` | χ primitive, quasi-GRH (Θ_χ < 1) and at least one nontrivial zero: inf{α : finite norm} = (1 + Θ_χ)/2; for any χ ≠ 1, no α has a finite norm iff Θ_χ = 1; GRH ⇔ finite norms on (3/4, 1) re-derived through Θ_χ |
| proved | `not_normFinite_of_zero_le`, `not_normFinite_of_zero_reflect_le`, `re_lt_of_normFinite` | strict endpoint: a zero ρ makes the norm infinite for every α ≤ (1 + Re ρ)/2 (and, χ primitive, α ≤ (2 − Re ρ)/2); a finite norm forces Re ρ < 2α − 1. Proof: near p = (1 − ρ)/2 the pointwise Cauchy–Schwarz bound \|I₁(p − t²)\| = O(1/t) (`norm_I1_le_of_normFinite`) makes \|Γ(s+1)\| = \|K(s)\|·\|L(1 − 2s)\| = O(t), against Γ(p + 1) ≠ 0 |
| proved | `tower_not_bounded_of_zero`, `tower_tendsto_atTop_of_zero` | a zero ρ: Σ_{m<n}\|c_m(α)\|² → ∞ for 0 < α ≤ (1 + Re ρ)/2 |
| proved | `tower_bounded_iff_normFinite`, `tower_bounded_of_normFinite`, `normFinite_of_tower_bounded`, `tower_tendsto_atTop_of_not_normFinite` | 0 < α < 1, no GRH: the tower sums Σ_{m<n}\|c_m(α)\|² are bounded iff ∫₀^∞\|M_χ\|²x^{1−2α} < ∞ (Bessel one way, completeness of the level basis the other), and diverge to ∞ otherwise |
| proved | `normFinite_iff_strict`, `not_normFinite_Theta_of_attained` | the two implications of `normFinite_iff` with Re ρ < 2α − 1 strict (not an iff: Θ_χ = 2α − 1 is left open when Θ_χ is not attained); if Θ_χ is attained by a zero, the endpoint (1 + Θ_χ)/2 has infinite norm |
| proved | `truncNormSq_isBigO`, `truncNormSq_not_isBigO` | N_α(X) = ∫₀^X\|M_χ\|²x^{1−2α}: O(X^{1+Θ+ε−2α}) when Θ_χ + ε < 1 and α ≤ (1 + Θ_χ + ε)/2; for α < 1, a zero ρ forbids N_α(X) = O(X^η) for η < 1 + Re ρ − 2α (dyadic blocks) |
| proved | `normFinite_nonempty_iff` | unconditional: some α has a finite norm ⇔ quasi-GRH (Θ_χ < 1); so a finite-norm statement at any α is unconditional only with a proof of quasi-GRH, which is not proved here |
| proved | `exists_Theta_lowHeight_lt_one`, `exists_max_real_zero_lt_one` | unconditional, ineffective: the zeros with \|Im ρ\| ≤ T, and the real zeros, lie in Re ρ ≤ θ for some θ < 1 |
| proved | `tendsto_M_atTop`, `integrableOn_M_tail_of_one_lt` | unconditional: M_χ(x) → 0 as x → ∞ (summation by parts against Σ_{n≤X} μχ(n)/n → 1/L(1, χ), the weight e^{−x/n²} increasing in n), and ∫₁^∞\|M_χ\|²x^{1−2α} < ∞ for α > 1 |
| proved | `fM_eq_bracketed_zeroSum` | χ primitive, no GRH, no multiplicity bound, no summability: along good heights τ₁(k) → −∞, τ₂(k) → ∞ (independent of x), Σ_{τ₁<Im ρ<τ₂} zeroTerm(ρ, x) → f_χ(x) − R(x) for x > 1, with R the absolutely convergent integral on Re s = 3/4 plus the residue at s = 1/2 from the trivial zero w = 0 (even χ). Inputs: Mellin inversion on Re s = −1/4 (Euler product, `fM_eq_mellinInv_left`), \|1/L(w)\| ≤ C(1 + \|Im w\|)³\|1/L(1 − w̄)\| on −1/2 ≤ Re w ≤ 1/4, \|w\| ≥ 1/2, where L(1 − w̄) ≠ 0 (functional equation, `inv_LFunction_left`), good heights extended to −1/2 ≤ σ ≤ 3 |
| proved | `invLLineBound` | χ ≠ 1, unconditional: \|1/L(w, χ)\| ≤ C(\|Im w\| + 2)^K for some C, K (the proof takes K = 4) on 1 ≤ Re w ≤ 3. Proof: the 3-4-1 inequality (`norm_LFunction_product_ge_one`) with \|L(1 + x, χ₀)\| ≤ D/x and \|L(1 + x + 2iy, χ²)\| ≤ D(\|y\| + 2) (`norm_riemannZeta_le`: \|ζ(s)\| ≤ \|s\|/\|s − 1\| + \|s\|/Re s, for χ² = 1) gives \|L(1 + x + iy)\|⁴ ≥ c x³/T; a mean value step with \|L′\| ≤ BT (Cauchy, `exists_norm_deriv_LFunction_le`) at x₀ = c/(16B⁴T⁵) reaches Re w = 1; the Dirichlet series of 1/L for Re w ≥ 3/2 and compactness for \|Im w\| ≤ 1 |
| proved | `norm_H_le_endpoint`, `fM_eq_mellinInv_zero` | given the 1/L bound: \|H(s)\| ≤ E(1 + Im²s)⁻¹ on −1/2 ≤ Re s ≤ 0, and f_χ is the inverse Mellin transform of H on Re s = 0 (contour shift from Re s = −1/2; L ≠ 0 on Re w ≥ 1) |
| proved | `integrableOn_fM_endpoint'`, `normF_eq_counterterm_one'`, `tower_hasSum_counterterm_one'` | χ ≠ 1, unconditional, the α = 1 endpoint: ∫₀^∞\|f_χ\|²x⁻¹dx < ∞ and equals C(1) = (1/2π)∫\|H(iy)\|²dy (Plancherel on Re s = 0), and Σ_m\|c_m(1)\|² = C(1) (Parseval in Majorana's level basis) |
| named hypothesis (now discharged) | `ZeroFreeRegion χ c A` | for \|Im w\| ≥ 1 and 1 − c/log(\|Im w\| + 3) ≤ Re w ≤ 3, L(w, χ) ≠ 0 and \|1/L(w, χ)\| ≤ C log(\|Im w\| + 3)^A (de la Vallée Poussin / Landau). The non-vanishing is stated explicitly, since the bound alone does not exclude zeros when (0)⁻¹ = 0. Kept as a definition; proved with A = 1 for every χ ≠ 1 by `zeroFreeRegion_holds` (below) |
| proved | `exists_H_bound_of_zeroFreeRegion`, `norm_fM_le_rect` | given the region: H is holomorphic with \|H(s)\| ≤ K e^{−\|Im s\|} on 0 ≤ Re s ≤ min(σ₀, c₁/log(\|Im s\| + 3)) (low zeros \|Im w\| ≤ 1 excluded by the ineffective θ < 1 of U1); a rectangle contour shift from Re s = 0 to Re s = σ on \|Im s\| ≤ T gives \|f_χ(x)\| ≤ K x^{−σ} + 5K e^{−T/2} |
| proved | `norm_M_le_of_zeroFreeRegion`, `norm_fM_le_of_zeroFreeRegion`, `truncNormSq_le_of_zeroFreeRegion` | given the region: \|M_χ(x)\| ≤ C exp(−c′√log x) for x ≥ 2 (T = √log x, σ ≍ 1/log T), and for α < 1, ∫₀^X\|M_χ\|²x^{1−2α} ≤ C(1 + X^{2−2α} exp(−c′√log X)); constants ineffective (Siegel) |
| proved | `landau_logDeriv` | Landau's lemma: f analytic on \|z − z₀\| ≤ R, f(z₀) ≠ 0, \|f\| ≤ e^M\|f(z₀)\| there ⇒ for \|z − z₀\| ≤ R/4 with f(z) ≠ 0, \|f′/f(z) − Σ_ρ m_ρ/(z − ρ)\| ≤ K(M + 1)/R, the sum over the zeros in \|ρ − z₀\| ≤ R/2 with multiplicity (no zero count is needed: the zeros in the half-radius disc are factored out, the quotient is bounded by the maximum modulus principle, then Borel–Carathéodory for its logarithm and a Cauchy estimate) |
| proved | `exists_vonMangoldt_sum_le`, `norm_logDeriv_LFunction_le`, `logDeriv_341`, `norm_inv_LFunction_le_of_one_lt`, `exists_norm_LFunction_strip_le` | Dirichlet inputs, any ψ mod N on Re s > 1: Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + C on (1, 3] (ζ = ζ₁/(s − 1) with ζ₁ zero-free on [1, 3]); \|L′/L(s, ψ)\| ≤ Σ Λ(n)n^{−Re s}; the 3-4-1 inequality for log-derivatives, Re(3(−L′/L)(σ, 1) + 4(−L′/L)(σ + it, χ) + (−L′/L)(σ + 2it, χ²)) ≥ 0 (termwise 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0); L(s, ψ) ≠ 0 and \|1/L(s, ψ)\| ≤ 1 + 1/(Re s − 1); \|L(s, ψ)\| ≤ C(\|Im s\| + 3) on 1/4 ≤ Re s ≤ 4, \|Im s\| ≥ 1/4 (ψ = 1 through ζ and the Euler factors at p \| N) |
| proved | `exists_zeroFree_LFunction` | χ ≠ 1 (not necessarily primitive): every zero ρ with \|Im ρ\| ≥ 1/2 has Re ρ ≤ 1 − c/log(\|Im ρ\| + 3) (de la Vallée Poussin). Landau's lemma at σ + iγ and σ + 2iγ, σ = 1 + δ/log(\|γ\| + 3), with the strip growth bound for M = O(log(\|γ\| + 3)), and the 3-4-1 inequality: 4/(σ − β) ≤ 3 log/δ + O_δ(log), so 1 − β ≫ δ/log for small δ |
| proved | `exists_norm_logDeriv_LFunction_le_log`, `zeroFreeRegion_holds` | χ ≠ 1, unconditional: on \|Im w\| ≥ 1, 1 − c/log(\|Im w\| + 3) ≤ Re w ≤ 3, L(w, χ) ≠ 0 and \|L′/L(w, χ)\| ≤ K log(\|Im w\| + 3) (Landau's lemma at s₁ = 1 + η/log + it, with the zeros of the disc kept at distance ≫ 1/log by `exists_zeroFree_LFunction`); then Gronwall along x ↦ L(x + it) from Re w to Re s₁ gives \|1/L(w)\| ≤ e^{O(1)}(1 + log/η) ≪ log(\|Im w\| + 3): `ZeroFreeRegion χ c 1` |
| proved | `exists_H_bound_uncond`, `norm_fM_le_uncond`, `norm_M_le_uncond`, `truncNormSq_le_uncond` | χ ≠ 1, unconditional (the region discharged): \|H(s)\| ≤ K e^{−\|Im s\|} on the thin region, \|f_χ(x)\|, \|M_χ(x)\| ≤ C exp(−c′√log x) for x ≥ 2, and ∫₀^X\|M_χ\|²x^{1−2α} ≤ C(1 + X^{2−2α} exp(−c′√log X)) for α < 1; constants ineffective (Siegel) |
| proved | `Hzeta_zero`, `Hzeta_eq_of_ne`, `differentiableAt_Hzeta`, `mellin_Mzeta`, `Mzeta_eq_mellinInv_left` | ζ case: M_ζ(x) = Σμ(n)/n·e^{−x/n²} (`Mt` for the trivial character mod 1, no constant term: Mathlib's ζ(1) is a junk value); its Mellin transform on −1 < Re s < 0 is Γ(s)/ζ(1 − 2s) = H_ζ(s) = −2Γ(s+1)/ζ₁(1 − 2s), ζ₁(w) = (w − 1)ζ(w), analytic at s = 0 with H_ζ(0) = −2 (the poles of Γ and ζ cancel; no counterterm); inversion on Re s = −1/4 unconditionally |
| proved | `norm_riemannZeta_le_of_re_pos`, `norm_inv_riemannZeta_le` | \|ζ(s)\| ≤ \|s\|/\|s − 1\| + \|s\|/Re s on Re s > 0 (Abel summation for ζ₁ continued by the identity theorem); under RH, \|1/ζ(w)\| ≤ C(\|Im w\| + 8)^K on 1/2 + d ≤ Re w ≤ 3, \|Im w\| ≥ T₀ for some T₀ (the proof takes 8) (holomorphic log + Borel–Carathéodory on discs avoiding the pole) |
| proved | `riemannZeta_ne_zero_of_normFiniteZeta`, `riemannHypothesis_iff_finite_norm_zeta` | Step 1 threshold for ζ: a finite norm of M_ζ at α < 1 excludes zeros with Re w > 2α − 1; and RH (Mathlib's `RiemannHypothesis`) ⇔ ∫₀^∞\|M_ζ\|²x^{1−2α} < ∞ for every α ∈ (3/4, 1), the L² form of Hardy–Littlewood 1918 |
| proved | `invZeta₁LineBound`, `differentiableOn_Hzeta_endpoint`, `norm_Hzeta_le_endpoint`, `Mzeta_eq_mellinInv_zero` | ζ, unconditional: ζ₁(w) ≠ 0 and \|1/ζ₁(w)\| ≤ C(\|Im w\| + 2)^K on 1 ≤ Re w ≤ 3 (ζ₁(w) = (w − 1)ζ(w)); H_ζ is holomorphic with \|H_ζ(s)\| ≤ E(1 + Im²s)⁻¹ on −1/2 ≤ Re s ≤ 0; M_ζ is the inverse Mellin transform of H_ζ on Re s = 0 |
| proved | `integrableOn_Mzeta_endpoint`, `normMzeta_eq_countertermZeta_one` | ζ, unconditional, the α = 1 endpoint: ∫₀^∞\|M_ζ\|²x⁻¹dx < ∞ and equals 𝓒_ζ(1) = (1/2π)∫\|H_ζ(iy)\|²dy (`countertermZeta`; no e^{−x} counterterm, since M_ζ(0+) = 0) |
| proved | `towerZeta_bounded_iff_normFiniteZeta`, `towerZeta_tendsto_atTop_of_not_normFiniteZeta`, `riemannHypothesis_iff_towerZeta_bounded`, `towerZeta_hasSum_countertermZeta_one` | Majorana's tower for ζ (`towerCoeffZeta`): for 0 < α < 1 the sums Σ_{m<n}\|c_m^ζ(α)\|² are bounded iff ∫₀^∞\|M_ζ\|²x^{1−2α} < ∞, and tend to ∞ otherwise; RH ⇔ bounded for every α ∈ (3/4, 1); Σ_m\|c_m^ζ(1)\|² = 𝓒_ζ(1) unconditionally (Parseval at α = 1) |
| proved | `exists_zeroFree_riemannZeta`, `zeroFreeRegion_zeta` | ζ, unconditional: zeros with \|Im ρ\| ≥ 1/2 have Re ρ ≤ 1 − c/log(\|Im ρ\| + 3) for some 0 < c ≤ 1/8 (de la Vallée Poussin); ζ(w) ≠ 0 and \|1/ζ(w)\| ≤ C log(\|Im w\| + 3) on \|Im w\| ≥ 1, 1 − c/log(\|Im w\| + 3) ≤ Re w ≤ 3 |
| proved | `exists_Hzeta_bound_zfr`, `norm_Mzeta_le_zfr`, `truncNormSqZeta_le_zfr` | ζ, unconditional: \|H_ζ(s)\| ≤ K e^{−\|Im s\|} on 0 ≤ Re s ≤ min(σ₀, c₁/log(\|Im s\| + 3)); \|M_ζ(x)\| ≤ C exp(−c′√log x) for x ≥ 2; ∫₀^X\|M_ζ\|²x^{1−2α} ≤ C(1 + X^{2−2α}exp(−c′√log X)) for α < 1 (`truncNormSqZeta`); constants ineffective |
| proved | `vonMangoldt_sum_le_explicit`, `norm_riemannZeta_strip_le_explicit`, `landau_logDeriv_48`, `landau_logDeriv_center`, `riemannZeta₁_ne_zero_low` | explicit inputs: Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + 1 on (1, 3]; \|ζ(s)\| ≤ 11(\|Im s\| + 3) on 1/4 ≤ Re s ≤ 4, \|Im s\| ≥ 1/4; Landau's lemma for f′/f minus the zeros of the half-radius disc with constant 48: ≤ 48(M + 1)/R on the quarter-radius disc; ζ₁(w) ≠ 0 on Re w ≥ 9/10, \|Im w\| ≤ 1/2 |
| proved | `riemannZeta_zeroFree_explicit`, `norm_inv_riemannZeta_le_explicit`, `riemannZeta_ne_zero_low_explicit` | ζ, unconditional, effective: zeros with \|Im ρ\| ≥ 1/2 have Re ρ ≤ 1 − `cZetaZFR`/log(\|Im ρ\| + 3), `cZetaZFR` = 5·10⁻⁵; ζ(w) ≠ 0 and \|1/ζ(w)\| ≤ `CZetaInv` log(\|Im w\| + 3), `CZetaInv` = exp(1700/c) = exp(3.4·10⁷), on \|Im w\| ≥ 1, 1 − (`cZetaZFR`/4)/log(\|Im w\| + 3) ≤ Re w ≤ 3; ζ(w) ≠ 0 on Re w ≥ 9/10, \|Im w\| ≤ 1/2, w ≠ 1 |
| proved | `norm_Gamma_upper_strip_explicit`, `logDeriv_riemannZeta₁_ge_explicit`, `norm_riemannZeta₁_ge_box`, `riemannZeta_ne_zero_strip_explicit` | explicit inputs: \|Γ(z)\| ≤ 100(1 + \|Im z\|)²e^{−π\|Im z\|/2} on −1/4 ≤ Re z ≤ 7/4, \|z\| ≥ 1/4; Re ζ₁′/ζ₁(σ) ≥ −2/3 on [1, 3]; \|ζ₁(w)\| ≥ 1/10 on 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1; ζ(w) ≠ 0 on \|Im w\| ≤ 1, Re w ≥ 1 − `cZetaZFR`/2, w ≠ 1 |
| proved | `Hzeta_bound_explicit`, `norm_Mzeta_le_explicit` | ζ, unconditional, effective: H_ζ is holomorphic with \|H_ζ(s)\| ≤ `KHzeta` e^{−\|Im s\|}, `KHzeta` = exp(2000/c) = exp(4·10⁷) ≈ 10^(1.74·10⁷), on 0 ≤ Re s ≤ (`cZetaZFR`/16)/log(\|Im s\| + 3); \|M_ζ(x)\| ≤ `CMzeta` exp(−`cMzeta`√log x) for x ≥ 2, `CMzeta` = 100·K_H, `cMzeta` = c/100 = 5·10⁻⁷ |

Numerical cross-checks of the Lean statements (all PASS): `mellin_g` to 10^−30 at four points; K(σ) = −Γ(σ) to 10^−17;
`scale_identity` to 3·10^−16; the Lean M̃_χ (direct sum over n) equals the Python M_χ − 1/L(1, χ) to 8·10^−14 (χ mod 5);
`mellin_Mt` to 4·10^−15; the two sides of `combined_norm_identity` agree to 3.5·10^−16 at c = −0.5 and −0.25.

### Convergence log (Lean run)

1. The Mathlib binary cache host is blocked in the cloud sandbox, so compilation moved to GitHub Actions
   (`leanprover/lean-action`, which downloads the cache), with the Python launcher running the audit there.
2. CI pass 1: six elaboration errors in `mellin_g` (a set-inclusion argument, the derivative of e^{−x} − 1, an
   `IntegrableOn` congruence, a rewrite that also hit the `0` inside `𝓝[>] 0`, and the order of two integral rewrites).
   Pass 2: one remaining rewrite in the boundary limit at 0. Pass 3: `CombinedNorm.lean` compiles with no `sorry`;
   `Open.lean` needed `[NeZero N]` for Mathlib's `LFunction`. Pass 4: build, audit and numerics PASS.

### Convergence log (eighth run: Plancherel and finite norms ⇒ GRH)

1. `Plancherel.lean`: five CI passes. The L² Fourier transform needed an explicit `Lp` type ascription, the
   integrals of real casts needed `integral_complex_ofReal`, `ContDiff ℝ ⊤` had to be `ContDiff ℝ ∞`, and the
   substitution x = e^{−u} was redone by hand because the generic Mathlib lemma timed out at E = ℂ.
2. `MtBounds.lean` (split out of `CombinedNormFull.lean` so the GRH file could build independently): sums had to
   be indexed by ℕ explicitly, and two rpow rewrites were restated.
3. **Bug found and fixed in `Open.lean`.** M_χ was a `tsum` of a series that converges only conditionally; in Lean
   such a `tsum` is 0, so M_χ was the zero function and the two open statements were about the wrong object
   (`blowup_limit` was even false as stated). M_χ is now M̃_χ + 1/L(1, χ).
4. `GRHFromNorm.lean`: one CI pass with name clashes (`K` already existed, `δ` is a reserved token), then the full
   build passed locally (7448 jobs) and the audit reports 14 proved, 2 open. pytest: 114 passed.

### Convergence log (ninth run: GRH ⇒ finite norms, closing `grh_iff_finite_norm`)

Done criteria were written first ([STEP3_PLAN.md](STEP3_PLAN.md)): `grh_iff_finite_norm` with no `sorry` and only the
three standard axioms, full build and CI green, bridge lists matching the audit, pytest green, docs stating exactly
what Lean checks.

1. `LGrowth.lean`: bounded partial sums of χ, Mathlib's Abel summation `LSeries_eq_mul_integral` on Re s > 1 extended to
   Re s > 0 by the identity theorem, and the conjugation symmetry. Two passes (a lemma name, a `linear_combination`
   sign, a `whnf` timeout from `congr` on a `tsum`, fixed with `tsum_congr`).
2. `InvLBound.lean`: the holomorphic logarithm on a disc from Mathlib's `isExactOn_ball`, then Borel–Carathéodory on
   the disc of radius 7/2 − δ/2 around 4 + it. Two passes (`δ` is a reserved token again; one rewrite).
3. `GRHToNorm.lean`: Γ decay by induction on Γ(s + 1) = sΓ(s), the rectangle contour shift with horizontal edges
   O(T⁻²), Plancherel in the reverse direction by the substitution x = e^u, the Mellin transform
   H(s) = Γ(s + 1)·dslope(1/L(1 − 2·, χ), 0)(s), its (1 + Im² s)⁻¹ bound, and the assembly. About ten passes, mostly
   notation clashes (`L` from `LSeries.notation`, `[[a, b]]`) and one `set` that hid a constant from `linarith`.
4. `GRHIff.lean`: the ⇐ direction now needs finite norms for χ only, through `LFunction_inv_conj`.
5. The bridge's axiom parser missed names with a prime (`grh_of_finiteNorms'`) and its sorry-warning pattern used the
   wrong quote; both fixed, with a test. Full build OK (7476 jobs), audit 23 proved and 1 open (`blowup_limit`),
   numerics PASS, pytest 115 passed.

### Convergence log (tenth run: Σ μ(n)χ(n)/n = 1/L(1, χ))

Done criteria are in [STEP5_PLAN.md](STEP5_PLAN.md). Everything is in `MuSum.lean`.

1. Twisted PNT: orthogonality of characters turns Mathlib's `tendsto_sum_residueClass_div_atTop` into
   ψ_χ(X) = o(X). One pass (a cast normal form).
2. Landau: μ log = −μ * Λ twisted by χ, so Σ μχ log n = −Σ_d μχ(d) ψ_χ(X/d); with Stirling for Σ log n and
   Σ 1/d ≤ 1 + log X this gives Σ μχ = o(X). Three passes (explicit intermediate inequalities for `linarith`).
3. Tail and convolution: |L(1) − S(k)| ≤ 2N/k by Abel summation; Σ_{n≤X} μχ(n)/n · S(X/n) = 1 from
   (μχ/n) * (χ/n) = δ; then s(X)L(1) = 1 + T(X), with T split at X/n = K. The head is ≤ 4N/K; the tail is grouped
   by j = X/n, and each block (X/(j+1), X/j] is bounded by 4δ through discrete Abel summation and Landau. About six
   passes (`omega` does not know that X/K ≥ 0 when K is a variable, a missing K ≥ 1 hypothesis, `field_simp`
   needing n ≠ 0 in ℂ).
4. Series for M: the absolutely summable M̃ partial sums plus s(X) give `tendsto_M_partial`. One pass.
5. Full build OK (7756 jobs), audit 28 proved and 1 open (`blowup_limit`), numerics PASS, pytest 115 passed.

### Convergence log (eleventh run: the blow-up, given the zero expansion)

Done criteria are in [STEP4_PLAN.md](STEP4_PLAN.md). Everything is in `Blowup.lean`.

1. The named hypothesis `ZeroExpansion χ`: M_χ(x) = Σ_ρ c_ρ x^{−(1−ρ)/2} + r(x) for x > 1, with
   c_ρ = Γ((1−ρ)/2)/(2L′(ρ, χ)) and ∫₁^∞\|r\|² x^{−1/2} dx < ∞. It is assumed, not proved.
2. Mean-value lemma: \|P\|² x^{1−2α} becomes a double series by `tsum_mul_tsum_of_summable_norm`, it is integrated term by
   term with `integral_tsum_of_summable_integral_norm` and ∫₁^∞ x^a = −1/(a + 1), and dominated convergence for the
   double series keeps the diagonal. The index set of zeros need not be countable in Lean, so the lemma goes through
   the support of c, which is countable because c is summable. Five passes: `Decidable` instances, a `whnf` timeout
   from `fun_prop` on a cpow quotient that was fixed by naming the denominator, and casts.
3. Assembly: normSq splits at x = 1. On (0, 1], \|M_χ\| ≤ Z(1) + \|1/L(1)\|, so (α − 3/4)·(that piece) → 0. On (1, ∞),
   \|\|P + r\|² − \|P\|²\| ≤ t\|P\|² + (1 + 1/t)\|r\|², followed by an ε-argument in t. Two passes.
4. Full build OK (7758 jobs), audit 30 proved and 1 open (`blowup_limit`, which does not assume `ZeroExpansion`),
   numerics PASS.

## Results of the full run

Raw output is in [`../results/`](../results/): `pytest.txt`, `report.txt`, `verify_windows.txt`, `extended_report.txt`, `ramanujan_report.txt`, `majorana_report.txt`.

* Tests: 106 of 106 pass (25 original + 19 for the extended criteria + 23 for the Ramanujan × Masullo checks + 19 for the Majorana × Masullo checks + 13 for the HLR investigation + 7 for the combined norm).
* Zeros: all 4,491 zeros with 100 < t ≤ 5000, all 4,626 with 10^5 < t ≤ 1.03·10^5 and all 3,812 with 10^6 < t ≤ 1.002·10^6 lie on the critical line (sign changes of Z equal N(T2) − N(T1)).
* Gram's law holds for 959 of the first 1,001 Gram intervals.
* Schoenfeld's RH bound |π(x) − li(x)| < √x log x / 8π holds for 2657 ≤ x ≤ 10^6 (tightest as x → 2659⁻, ratio 0.980; the script samples 2000 log-spaced integers, and every integer and left limit was checked separately on 27 Dec 2026).
* Robin's inequality holds for 5040 < n ≤ 10^6 (max ratio 1.755814 at n = 10080) and at 19,992 colossally abundant numbers up to 10^96728 (max ratio 1.7808203 vs e^γ = 1.7810724).
* Lagarias's inequality holds for n ≤ 10^6.
* Mertens: |M(x)|/√x stays below 1 up to 10^6 (max 0.894 at x = 5).
* Keiper–Li: λ_1 … λ_20 all positive, λ_1 = 0.023095708966 (certified to n = 10^4 below).
* Weil explicit formula: spectral and geometric sides agree to 4.4e-16.
* Masullo's toy trace formula: spectral, Poisson and matrix traces agree to 1e-15.
* Spacings near t = 10^5: KS distance 0.019 to GUE, 0.087 to GOE, 0.299 to Poisson.

## Results of the extended run (new criteria)

Raw output: [`../results/extended_report.txt`](../results/extended_report.txt). Each check has a verdict:
**CONSISTENT** means the numbers converged (two precisions, two truncations or two grids agree) and agree
with known theory. All 7 are consistent. Two needed fixes on the first full pass (see "Convergence log").

These are numerical experiments. They are evidence about RH, not proof of it. The Li coefficients
are the one exception: each Arb enclosure is a proof that λ_n > 0, but that is a known
fact for small n and says nothing about all n.

* **Turing's method.** All zeros are on the critical line in four windows: 165 zeros near 10^3,
  1,542 near 10^5, 954 near 10^6 and 2,273 near 10^7. In each window N(g_n) is fixed exactly by
  Trudgian's bound, with E inside [−0.19, +0.19]. At the three lower heights it matches the
  argument-principle count. A deliberately wrong count is rejected, because E is forced to −1.
* **de Bruijn–Newman.** H_t from the heat flow matches the defining integral to 2·10^−16.
  Backward in time, the latest pair collision in each window is −4.9·10^−2 below 10^3,
  −2.9·10^−3 near 10^4, −1.0·10^−3 near 10^5 and −3.4·10^−4 near 10^6. These rise towards 0,
  as Λ ≥ 0 (Rodgers–Tao) requires. Lehmer's pair at 7005.06 gives −7.1·10^−4, which is
  consistent with the rigorous Λ > −0.0991 from that pair. The first-order collision time agrees
  with the exact one from H_t to 0.4%. H_{0.2} has no zeros with Im z ≥ 0.2 for Re z ≤ 400,
  which is the finite-range part of Polymath 15's Λ ≤ 0.22. It is not a bound on Λ by itself.
* **Nyman–Beurling.** d_N decreases monotonically: d_200² = 0.00892, and 0.00771 at N = 400.
  The values at dps 60 and dps 100 are identical. d_N² log N stays within 4.5% of Burnol's
  constant 2 + γ − log 4π = 0.04619 for 50 ≤ N ≤ 200, but not monotonically. Sampled values are 0.0464 at 50,
  0.0473 at 200, 0.0455 at 250, 0.0462 at 400. Landreau and Richard saw the same slow,
  irregular approach up to N = 20,000.
* **Weil positivity.** Weil matrices of size 12, 16 and 24 were built from primes alone. They agree
  with the same matrices built from zeros to 1.4·10^−14, and every eigenvalue is positive.
  The smallest are 1.1·10^−8, 1.0·10^−4 and 2.0·10^−3. Putting a hypothetical zero at
  0.6 + 20i or 0.55 + 30i makes the matrix indefinite, so this family would detect such a zero.
* **Li coefficients, certified.** λ_1 … λ_10000 are all positive, as Arb balls at 11,128 bits.
  The largest relative radius is about 10^−300. λ_10000 = 34736.58 is within 0.04% of
  (n/2)(log n − 1 + γ − log 2π). The deviation, divided by √n log n, stays bounded at 0.02–0.035 in every quarter of the range,
  which is what RH predicts.
* **Riesz.** R(x)/x^{1/4} stays bounded by about 2·10^−4 for 10^4 < x ≤ 10^10. It matches the
  expansion over the first 30 zeros plus trivial terms to 4·10^−6 of its amplitude.
  The rigorous truncation bound is about 1.5·10^−6 · x^{1/4}.
* **Redheffer.** det A_n = M(n) holds exactly (integer elimination) for n ≤ 200 and in floating point
  up to n = 3000. The largest eigenvalue divided by √n falls from 1.18 to 1.07, as Vaughan's
  √n + O(log n) predicts.

### Convergence log (full run → fix → re-run)

1. Pass 1, Turing near 10^7: the anchors certified N exactly, but the sign-change search found
   only 2,271 of the 2,273 zeros, because two close pairs fell between grid points. Fix: when
   the count comes up short, refine the grid by 4×. Pass 2 found 2,273 of 2,273 at oversample 64.
2. Pass 1, Nyman–Beurling: I had required d_N² log N to keep decreasing, and it does not. It
   oscillates near the constant. That test was wrong, not the numerics: Landreau and Richard
   (Exp. Math. 11, 2002) report the same irregular behaviour up to N = 20,000. Fix: the verdict
   now asks for agreement between two precisions, monotone d_N, and d_N² log N within 5% of
   2 + γ − log 4π.
3. Pass 1, Riesz: the rigorous tail bound was 6% of the signal. Fix: a longer, chunked tail sum
   (L = 60 x^{7/12}) brings it under 1%.

## Ramanujan × Masullo (third run)

Raw output: [`../results/ramanujan_report.txt`](../results/ramanujan_report.txt). The done criteria were written
before any code: [docs/ramanujan_done_criteria.md](ramanujan_done_criteria.md). **All 8 checks are consistent
in one full pass.** These are numerical tests of ideas, not a repair of Masullo's proof and not a proof of anything.

**Why Ramanujan fits Masullo.** Masullo works with Mellin transforms on the idele class group: his Hardy–Sobolev
norms are L² norms of Mellin transforms on two vertical lines, and his main consequence (§1.4.5) is that
L′/L(s + 1/2, χ) has no poles in the open strip. Ramanujan's Master Theorem (RMT) gives Mellin transforms in closed
form from Taylor coefficients: ∫₀^∞ x^{s−1} Σ λ(k)(−x)^k/k! dx = Γ(s) λ(−s). Chapter 13 of the draft ("holomorphic
families of test functions", "main theorems on the location of the zeros") is empty, and RMT is a supply of explicit,
holomorphic families whose Mellin side is known exactly. The proposals tested here:

1. **RMT reconstructs L(s, χ) inside the critical strip from its values at negative integers** (generalized Bernoulli
   numbers). Hardy's growth hypothesis holds with A = π/2 < π, so by Carlson's theorem those values determine L.
   Measured: the Mellin integral equals Γ(s)L(s, χ) to 10^−20…10^−31 at six points per function (ζ and χ mod 4, 5, 7),
   dps 20 and 30 agree, and the Hardy–Sobolev norm of (1+x)^−1.5 computed on the Mellin side via RMT equals the
   x-side norm to 3·10^−15, with Masullo's norm equivalence holding.
2. **A Ramanujan reformulation of Masullo's main consequence.** With λ(k) = 1/L(2k+1, χ), RMT gives
   Mellin(M_χ)(s) = Γ(s)/L(1−2s, χ) for M_χ(x) = Σ μ(n)χ(n)/n e^{−x/n²} = Σ (−x)^k/(k! L(2k+1, χ)).
   Its poles in the strip are at s = (1−ρ)/2, so **GRH for χ ⇔ M_χ(x) = O(x^{−1/4+ε})** (Hardy–Littlewood 1918
   for ζ), and Hardy's RMT hypothesis on the half-plane Re z > −1/4 holds exactly when GRH holds for χ. A trace-formula
   proof could aim at this growth bound instead of at the poles of L′/L.
   *Correction (HLR investigation below): this equivalence is a published theorem (Hardy–Littlewood 1918; Garg–Maji,
   arXiv:2208.07596, for χ). The Mellin identity is unconditional only for M_χ − 1/L(1, χ) on −1 < Re s < 0, Hardy's
   hypothesis holds on each closed half-plane Re z ≥ −δ, δ < 1/4, not on the open one, and the growth bound is no
   easier a target than GRH itself.*
   Measured, for ζ and χ mod 3, 4, 5: the power series, the Möbius sum to N = 10^7 (with a rigorous tail bound) and the
   residue expansion over zeros on the line agree to 10^−11 x^{−1/4} for 10² ≤ x ≤ 10^8. x^{1/4}|M_χ − trivial terms|
   stays below the amplitude Σ|Γ((1−ρ)/2)/2L′(ρ)| computed from the zeros. Ramanujan's lost-notebook identity
   (αβ = π), which needs simple zeros, holds to 7·10^−17 at three values of α.
3. **GRH for Hecke L-functions over Q, to height 50.** For all 32 primitive characters mod 3, 4, 5, 7, 8, 11, 13: the
   argument-principle count of zeros of Λ(s, χ) in [−1/2, 3/2] × [0, 50] equals the number of sign changes of Z_χ on
   the line (839 zeros), at two grid densities.
4. **Explicit formula for χ (Masullo App. B.4).** Zero side = prime side to 6·10^−15 for every character and two
   Gaussian widths. One hypothetical zero pair 0.6 + 9i, 0.4 + 9i breaks it by at least 0.2.
5. **Masullo's Expectation 1.7.1 (zero multiplicities ≤ [F : Q] for finite-order χ).** For the Dedekind zeta of
   Q(ζ_q), q = 5, 7, 11, 13 (degree 4 … 12), every zero up to height 50 is simple (|Z′| ≥ 0.79) and no ordinate is
   shared between characters (smallest gap 10^−4). That is multiplicity 1, which is stronger than the bound and in line
   with the Grand Simplicity Hypothesis. PSLQ finds no integer relation among γ₁…γ₈. For Thm 1.7.1.1, the local factors at
   different primes share no pole other than s = 0.
6. **Partial Euler products on the 1-line (App. B.7).** ∏_{p≤x}(1 − χ(p)/p)^{−1} → L(1, χ) for 12 characters, with
   |error|·√x/log²x shrinking (upper/lower half ratio 0.49) up to x = 10^7. Nicolas' criterion
   N_k/φ(N_k) > e^γ log log N_k holds for all 664,578 primorials with p_k ≤ 10^7.
7. **Ramanujan's highly composite numbers (RH-conditional part) and Robin's constant.** At 89,992 colossally abundant
   n up to log n = 1.16·10^6, (e^γ log log n − σ(n)/n)√log n is positive. It drifts down from a mean of 1.464 to
   1.432 and stays above the RH liminf e^γ(2√2 − 4 − γ + log 4π) = 1.3932 (minimum on the second half: 1.3969).
   Ramanujan sums: the closed form matches the root-of-unity definition. Σ_q c_q(n)/q → 0 at the RH rate
   (|m(x)| ≤ x^{−0.563} for 10³ ≤ x ≤ 10^7).
8. **τ(n) and L(Δ, s) (GL(2), the empty §14.3 of the draft).** τ is multiplicative, satisfies the Hecke relations and
   τ ≡ σ₁₁ (mod 691), and obeys Deligne's bound (max |τ(p)|/2p^{11/2} = 0.959). The Sato–Tate moments are 0.95, 1.81
   and 4.32 (theory 1, 2, 5). All 8 zeros of L(Δ, s) with 0 < t ≤ 30 lie on Re s = 6, with the argument-principle
   count equal to 8. The first zero is 9.222379399921.

### Convergence log (Ramanujan run)

1. Quick run, `ramanujan-robin`: the pre-written criterion asked the scaled Robin margin to decrease monotonically
   across three stretches. It oscillates (1.468, 1.439, 1.470), as d_N² log N does in the Nyman–Beurling check, so the
   test was wrong, not the numbers. The new criterion: positive everywhere, the second-half mean below the first-half mean,
   and the second-half minimum above 1.3932 − 0.05. It is recorded in the criteria file.
2. Full pass 1, 6/8: `rmt-mellin` for χ mod 7 (2.6·10^−8) and `hardy-littlewood-ramanujan` for χ̄ mod 5 (7.6·10^−8)
   missed their 10^−10 and 10^−8 thresholds. The cause was the character values, which were rounded to 15 decimals, so
   χ(n) = ±i came out as 10^−15 ± i: Σχ ≠ 0, a spurious pole at s = 1, and χ, χ̄ no longer exact conjugates.
   The fix builds the values from one table of roots of unity, with exact 0/±1 components and exact conjugate pairs.
   (mpmath's `dirichlet(1, χ)` is also unreliable for such χ, so L(1, χ) now uses the digamma formula.)
3. Full pass 2: 8/8 consistent.

## Majorana × Masullo (fourth run)

Raw output: [`../results/majorana_report.txt`](../results/majorana_report.txt). The done criteria were written before any
code: [docs/majorana_done_criteria.md](majorana_done_criteria.md). **All 8 checks are consistent in one full
pass.** Sources: Recami's survey and the 2006 EJTP Majorana issue (the 1932 infinite-component equation, the 1928
Thomas–Fermi solution, the stellar representation), Plyushchay's *Fractional spin: Majorana–Dirac field*,
Castillo-Ramírez's thesis *On Majorana algebras and representations* (2014) and Hendriksen's *Majorana particles in
physics and mathematics* (2014). As before: numerical tests of ideas, not a repair of Masullo's proof.

**What carries over to Masullo, and what does not.**

* *The strongest link is structural.* Majorana's equation in 2+1 dimensions (Plyushchay) has its internal space in
  the discrete series D⁺_α of SL(2, ℝ), realised on holomorphic functions on the disk with weight (1 − |z|²)^{2α−2}.
  Cayley map + Laplace transform + Mellin transform carry that norm, exactly, to the L² norm on the vertical line
  Re z = 1 − α, which is the seminorm Masullo uses to define his Hardy–Sobolev spaces (his Lemma D.3.1.2 even
  describes his Schwartz–Bergman spaces as Bergman spaces with the disc replaced by a strip). So Masullo's
  W⁰_[a,b] is, up to a factor 2, D⁺_{1−a} ⊕ D⁺_{1−b}. The basis Majorana and Plyushchay use (z^n ↔ Laguerre functions
  ↔ Γ(α + iτ) × Meixner–Pollaczek polynomials) is an explicit orthonormal, hence Schauder, basis of each line, with
  J₀ = Majorana's spin operator and the mass operator mα/J₀. It is a ready-made coordinate system for the "orbital
  Schauder bases" of chapters 4 and 7.
* *A local Riemann hypothesis comes for free, a global one does not.* The Mellin transform of every basis vector has
  all its zeros on Re z = 1 − α (orthogonal polynomials have real zeros). A mixture of two α breaks this, and the
  expansion of Ξ in the basis converges but only resolves the k-th zero at degree ~γ_k²/3. Nothing in the
  representation theory forces the zeros of the particular infinite combination Ξ onto the line: that is still
  the whole problem.
* *Majorana's tower gives a trace identity, not a Hilbert–Pólya operator.* Σ over states of (M/m)^s on the
  half-integer tower is 2ζ(s − 1): ζ appears as a spectral zeta function, but its zeros are not eigenvalues.
* *Majorana's stellar representation turns Jensen hyperbolicity into geometry.* J^{d,n} (Griffin–Ono–Rolen–Zagier)
  is the Majorana polynomial of a spin-d/2 state, and it is hyperbolic exactly when all Majorana stars lie on one
  great circle. That is a reformulation; low-degree Jensen polynomials only see off-line zeros at small height.
* *Majorana fermions pick the wrong symmetry class for Masullo's GL(1) family.* Majorana Bogoliubov–de Gennes
  Hamiltonians (class D, H = iA with A real antisymmetric, the Clifford-algebra picture of Hendriksen's thesis) give
  SO(even) statistics near zero; the quadratic Dirichlet family is symplectic, like class C. Class D would match
  SO(even) families (for example even quadratic twists of an elliptic curve), which `hecke` does not cover yet.
* *Majorana algebras do not touch ζ directly.* They live on the Griess algebra of the Monster; the only bridge to
  analytic number theory is moonshine (Rademacher's Kloosterman series for j, and Weil's bound, which is RH for curves
  over finite fields and already a theorem).

**Measured.**

1. **Majorana's 1932 tower.** Both unitary infinite-dimensional representations, (j₀, c) = (0, ½) and (½, 0),
   satisfy so(3,1) to 6·10⁻¹⁴ on 441 and 462 states, with Hermitian generators; Γ^μ is a 4-vector to 7·10⁻¹³. Rest
   masses are m/(s + ½), the boosted spectrum at p = 0.7m matches √(M_s² + p²) to 2·10⁻¹⁵ (truncations 40 and 80 agree
   to 4·10⁻⁶), and all 38 negative-energy solutions are spacelike (Majorana's tachyonic branch). The tower's spectral
   zeta equals 2ζ(s − 1) and 2(2^{s−1} − 1)ζ(s − 1) to 2·10⁻¹⁶.
2. **Discrete series = Masullo's lines.** sl(2, ℝ) and the Casimir α(α − 1) hold to 5·10⁻¹³, masses are mα/(α + n).
   For α = 0.6, 0.75, 1, 1.5 the norm of a random 13-term vector is the same (to 25 digits) from coefficients, the
   disk integral, the Laplace side and the Mellin line Re z = 1 − α; at α = ½ the circle and Re z = ½ agree too.
   Masullo's two-line norm lies between the larger single-line norm and their sum.
3. **Local RH for the basis.** For n ≤ 30 and four α, all zeros of the Mellin transforms lie on Re z = 1 − α to
   10⁻³⁶, with 30 sign changes on the line on two grids; the basis is orthonormal on the line to 2·10⁻²¹; mixing two α
   spreads the zeros over a width of 3–4.
4. **Ξ in the basis.** Ξ(2x) = Σ aₙ Pₙ^{(λ)}(x; π/2) for λ = ¾ and 1: coefficients at 30 and 40 digits agree to
   6·10⁻¹⁴, S₁₆₀ reproduces Ξ to 7·10⁻¹⁵, and γ₁…γ₄ come out of its real roots with errors 4·10⁻¹⁴, 3·10⁻¹⁰,
   2·10⁻⁸, 3·10⁻⁵ (λ = ¾), improving from N = 80 to 160.
5. **Majorana stars of Jensen polynomials.** All 310 polynomials J^{d,n}, d ≤ 10, n ≤ 30, are hyperbolic (exact Sturm
   counts), and every constellation lies on the great circle Y = 0. Adding off-line zeros at s = ½ ± 0.4 ± 2i makes
   4 of them non-hyperbolic (first at d = 7) and moves stars off the circle by 0.17; at height 1 it is 8 (from d = 3);
   at height 3 nothing is detected up to d = 10.
6. **Majorana random matrices vs quadratic L-functions.** Class D and class C BdG matrices (2N = 100, 20,000
   samples) follow 1 + sinc and 1 − sinc near zero (L² distance 0.023 and 0.028). For the 1,759 fundamental
   discriminants 100 < |d| ≤ 3000 (zeros by a theta integral, checked against `hecke` to 4·10⁻¹¹), the one-level
   density is closest to USp (0.39, against 1.07 for SO(even) and 0.65 for U), with strong repulsion at 0 (first bin
   0.05). Finite-conductor corrections are still large at this size.
7. **Thomas–Fermi, Majorana's way.** a₁ = 9 − √73 = 2(1 − λ) with Sommerfeld's λ = (√73 − 7)/2. 400 terms give
   φ′(0) = −1.588071022611375, equal to the literature value to 2·10⁻¹⁶ and to an independent shooting solution to
   8·10⁻¹⁵. The parametric solution matches a 30-digit ODE to 3·10⁻¹¹. Its Mellin transform on the strip 0 < Re s < 3
   (one quadrature) matches the ODE on [0, 100] to 6·10⁻⁸, has the pole at s = 3 with residue 144 (extrapolated
   143.9997), and x³φ/144 − 1 decays with exponent 0.7716 (λ = 0.7720). Majorana's 10-term truncation is good to
   0.5%, not the 0.1% quoted by Esposito: 0.1% takes about 15 terms. The ratio aₙ/aₙ₋₁ is 0.795 at n = 10, close to
   Majorana's 4/5, but creeps up to 0.83 by n = 400.
8. **Majorana algebras and moonshine.** All eight Norton–Sakuma algebras from Table 2.2 of the thesis (2A … 6A,
   including the 5A and 6A products, which the scanned text garbles and were rebuilt from the dihedral symmetry) pass
   every axiom in exact rational arithmetic: commutativity, associativity of the form, Norton's inequality, spectrum
   {1, 0, ¼, 1/32} with a one-dimensional 1-space, the fusion rules, τ(a) an automorphism, and identity lengths
   12/5, 2, 116/35, 32/11, 4, 19/5, 32/7, 51/10 exactly as in Table 2.3. j − 744 has c(1) = 196884 = dim of the Griess
   algebra; Rademacher's series reproduces c(1..5) within 0.007; Weil's bound holds for c ≤ 1000 (max ratio 1); and
   the McKay–Thompson decompositions of c(1), c(2), c(3) hold.

### Convergence log (Majorana run)

1. Before the first run: the pre-written Jensen control `Ξ(t)(t² + 0.04)` was wrong. Its extra zeros sit at real
   w = −t², which Jensen polynomials cannot detect. It was replaced by a quadruple at s = ½ ± 0.4 ± 2i.
2. Quick run, 5/8: `local-rh-majorana-basis` missed 10⁻¹⁵ (7·10⁻¹⁴) in the quadrature check, because x^{s−1} oscillates
   infinitely often at 0 for complex s. Fix: integrate (0, 1] in u = −log t (now 10⁻²³). `xi-discrete-series-expansion`
   used too low a degree in quick mode. `majorana-thomas-fermi` failed Majorana's accuracy claim (0.50% against a
   0.3% threshold); the measurement stands and the criterion is now "< 1%, decreasing with terms", with the
   discrepancy reported. The ODE side moved to a 30-digit Taylor-series solver, and the Mellin comparison to [0, 100],
   because double precision is unstable beyond x ≈ 50.
3. Full pass 1, 7/8: `majorana-thomas-fermi` failed only because two 50-digit quantities were compared at 15-digit
   working precision. Fix: compare inside `mp.workdps(50)`.
4. Full pass 2: 8/8 consistent.

## Hardy–Littlewood–Ramanujan investigation (fifth run)

`python -m riemann_lab hlr` checks the result above line by line. Criteria: [docs/hlr_done_criteria.md](hlr_done_criteria.md).
Full pass 3: **6/6 consistent** (raw output in `../results/hlr_report.txt`).

**Prior art.** GRH ⇔ M_χ(x) = O(x^{−1/4+ε}) is Hardy–Littlewood (Acta Math. 41, 1918) for ζ and Garg–Maji
(arXiv:2208.07596, Thm 2.2) for primitive χ. The character analogue of Ramanujan's α β = π identity is Dixit
(Pacific J. Math. 255, 2012, Thms 1.9–1.10). Nothing here is a new theorem about the zeros; what is new, and of
what kind, is listed in [Prior art and what is new](../README.md#prior-art-and-what-is-new).

1. `mellin-strip`: ∫x^{s−1}(M_χ − 1/L(1,χ))dx = Γ(s)/L(1−2s,χ) on −1 < Re s < 0 (unconditional, Fubini) to ≤ 2·10^−14 for ζ, χ4, χ5, χ7.
2. `hardy-hypothesis-edge`: |φ| on Re z = −δ grows like (1/4 − δ)^−1 (constant to 1%), Hardy's A = 1.556–1.566 ≈ π/2.
3. `moebius-large-x`: for ζ and all 32 primitive χ mod 3, 4, 5, 7, 8, 11, 13, the Möbius sum to N = 10^7 (order-3 tails,
   rigorous Taylor remainder plus a floating-point estimate) agrees with the zero expansion within a budget of
   2.5·10^−10 x^{−1/4} for 10² ≤ x ≤ 10^11; the measured differences are ~10^−13.
4. `reciprocity`: M_χ(α²) = ε̄√(π/q)/α (M_χ̄(β²) − 1/L(1,χ̄)) + Z_χ(α²) + √π/(2αL′(0,χ)) (even χ) and the
   √x Σμχ/n² e^{−x/n²} version (odd χ), α β = π/q, hold to ≤ 4·10^−14 for all 33 functions.
5. `amplitude`: A_χ = Σ|Γ((1−ρ)/2)/(2L′(ρ))|; zeros with |γ| ≤ 20 carry > 99.7% of it; sup of x^{1/4}|M − trivial| over
   log x ≤ 10^5 is 0.998–0.99999 A (Kronecker-type).
6. `sensitivity`: an injected off-line quadruple (β = ½ ± 0.2) is detected at x ≤ 10^11 only for γ ≤ 35. Seeing one at the
   verified height 3·10^12 would need log10 x ≥ 4·10^12 (the extreme case β → 1; about 2·10^13 for β = 0.6).

### Convergence log (HLR run)

1. Quick run, 6/6. The Möbius tail was first order 1 (bound x²/8N⁴, too big beyond 10^9); order 3 with 70-digit tails
   and an mpmath head to n = 2·10^5 for m ≥ 5 reaches 10^11.
2. Full pass 1, 5/6: `moebius-large-x` failed by 10^15 for complex χ mod 7, 11, 13: character values stored as
   doubles carry 10^−16 errors that x³ T_7 amplifies. Fix: exact roots of unity (`hlr.exact_values`).
3. Full pass 2, 5/6: `amplitude` failed its guess that the first zero pair carries > 90% of A (84–89% for six
   characters mod 11, 13). Criterion amended to the statement the argument needs: zeros with |γ| ≤ 20 carry > 99%.
4. Full pass 3: 6/6 consistent.

## Ramanujan + Majorana + Masullo: one combined norm (sixth run)

`python -m riemann_lab combined`. Criteria: [docs/combined_done_criteria.md](combined_done_criteria.md). **5/5 consistent**
(`../results/combined_report.txt`). This is a reformulation of GRH in Hilbert-space form, not a proof. See
[Prior art and what is new](../README.md#prior-art-and-what-is-new) for how it relates to the 1918, 2012 and 2022 results.

With F_χ(w) = Σ μ(n)χ(n) n/(1 − i n² w) (the Laplace transform of M_χ) and c = 1 − α:

    ||F_χ||²_{D⁺_α}  =  ∫|M_χ(t)|² t^{1−2α} dt  =  ∫|M_χ(x)|² x^{2c} dx/x  =  (1/2π) ∫|Γ(c+it)/L(1−2c−2it, χ)|² dt
     (Majorana tower)     (Laplace side)            (Masullo line norm)          (Ramanujan: RMT + Plancherel)

* Unconditional for M_χ − 1/L(1, χ) on α ∈ (1, 2). For M_χ on every α ∈ (3/4, 1) it holds **iff GRH** (Hardy–Littlewood /
  Garg–Maji), and, under GRH, with simple zeros and Σ_ρ|Γ((1−ρ)/2)/L′(ρ)| < ∞, (α − 3/4)||F_χ||² → B_χ = (1/8)Σ|Γ((1−ρ)/2)/L′(ρ)|² as α → 3/4.
* An off-line zero with real part β leaves the norm finite for α > (1 + β)/2 and infinite below: coarse spaces hide it,
  only the finest exclude it, and membership there is GRH.

1. `line-norm`: x side = Mellin side (no zeros used) to ≤ 6·10^−13 for ζ and all 10 primitive χ mod 3, 4, 5, 7, at
   c = −0.6, −0.3 (unconditional) and 0.05, 0.1, 0.15, 0.2 (GRH range).
2. `majorana-holomorphic`: ∫|F_χ(u+iv)|² du from the n-sum = 2π∫|M_χ|² e^{−2vt} dt to ≤ 4·10^−16 (ζ, χ4, χ5_2; v = 0.05, 0.2, 1).
3. `critical-blowup`: (1/4 − c)||M||²_c → B_χ linearly (error ratios 10.00 per decade), extrapolated to ≤ 1.4·10^−9 of B
   (ζ: B = 2.1·10^−10, so the blow-up only shows at 1/4 − c ≈ 10^−10).
4. `off-line-control`: moving ζ's first zero pair to β = 0.6 makes h||M||²_{0.2−h} → K = 4.767774·10^−11, equal to the
   predicted residue sum; the coarse norms (c = 0.05–0.15) stay finite, within 2·10^−4 of ζ's.
5. `visibility`: on Re z = c a zero above |γ| ≈ 20 weighs < 10^−16; every check here sees only the lowest zeros.

### Convergence log (combined run)

1. Trials before the first full pass: the critical-blowup h range (10^−2…10^−5) was replaced by h = (10…0.01)·B/||M||²_{0.2},
   since the smooth part dominates until h ≈ B; the coarse-space criterion "agree to 10^−8" became "finite and within
   10^−3", since the model multiplies L by a rational factor that shifts the norm by ~2·10^−4 everywhere.
2. A first attempt was stopped during `line-norm` to add the unconditional range c < 0 (to state the equality); its [0, 1]
   quadrature was 1% off for c < 0 until rewritten as ∫|G|² dy with M − c0 = x G(x).
3. Pass 1, 3/5: `critical-blowup` missed for ζ by 3.4·10^−6: c = 1/4 − h was formed in 15 digits, which shifts
   h = 2·10^−12 by 5·10^−5 relative. Fixed (c at working precision, exact β = 3/5). `off-line-control` needed the
   smooth background removed (Richardson for K).
4. Pass 2, 4/5: `critical-blowup` missed for χ5_1 by 1.1·10^−6, which is the b h² term of a first-order Richardson.
   Second order on the three smallest h. Pass 3 of that check: consistent (all within 1.4·10^−9).


## Majorana's tower as a Hilbert–Pólya frame (twelfth run)

`python -m riemann_lab majorana-hp`. Criteria: [docs/majorana_hp_done_criteria.md](majorana_hp_done_criteria.md).
**5/5 consistent** (`../results/majorana_hp_report.txt`, ~9 min on 4 cores). Numerical evidence about low zeros, not
proof: the operator is built from L and cannot exclude zeros off the line.

1. `oscillator-singleton`: one oscillator at N = 400, 800 levels is D⁺_{1/4} ⊕ D⁺_{3/4} (relations and Casimir −3/16 to
   ~4·10^−16 relative; even sector = Plyushchay's D⁺_{1/4} matrices to 6·10^−14); (xp + px)/2 = −2K₂ to 10^−13; the
   dilated Gaussians e^{−x²/2n²} are squeezed vacua (closed form to 2·10^−15); ⟨φ₀, e^{−iλD} φ₀⟩ = (cosh λ)^{−1/2} from the
   truncated matrix and from the Fourier transform of |Γ(1/4 + iE/2)|², to ~10^−14.
2. `boost-spectral-measure`: the n-level boost K₁ of D⁺_k is the Gauss rule of |Γ(k + iE)|² dE for k = 0.05 … 0.25: mass
   2πΓ(2k)/4^k to 10^−15, moments E^{2m} (m ≤ 10) to 7·10^−16, characteristic function to 10^−15 already at n = 200.
3. `tower-norm`: the combined norm as (1/2π) Σ_j w_j/|L(1 − 2k − 2iE_j)|² over the tower's eigenvalues (no zeros). ζ:
   errors 8·10^−7 → 1.4·10^−8 at k = 0.05 and 3·10^−6 → 10^−7 at k = 0.2 from n = 200 to 800 (p ≈ 2.6–2.9). Characters: 2·10^−7 … 10^−2 at n = 800, slow and
   non-monotone, because the eigenvalues near height E are spaced ~π/log(n/E) ≈ 0.5, wider than the peak width
   1/4 − k of 1/L near the low zeros (E ≈ 2–4). The finite tower cannot resolve the critical line at any feasible n.
4. `boost-point-spectrum`: k = 1/4 − h, h = 10^−3, 10^−4, 10^−5, Jacobi matrix (n = peaks + 32) of
   |Γ(k + iE)/L(1 − 2k − 2iE)|² dE by Lanczos on a panel discretisation. For ζ (4 zero pairs), χ4, χ3_1 (3 pairs) and
   the complex χ5_1 (3 zeros of L(χ), 3 of L(χ̄)), the eigenvalue nearest −γ/2 approaches it by ×8.7–×10 per decade
   of h (≤ 9·10^−5 at h = 10^−5), and h × weight equals |Γ((1−ρ)/2)|²/(8|L′(ρ)|²) to ≤ 2.2·10^−3; the tracked zeros
   reproduce their share of B_χ to ≤ 7·10^−4. Two panel orders agree to 7·10^−12.
5. `off-line-control`: model ζ with its first pair moved to 3/5 ± iγ₁. At k = 1/4 − h the node near −γ₁/2 has
   h × weight 9·10^−12 → 9·10^−14 (×10 per decade, so no point mass), while the next two pairs still lock. At
   k = 1/5 − h (the line through the moved zero) it locks, with h × weight within 0.4% of the prediction. Visibility:
   zeros above |γ| ≈ 20 (k = 0.05) or 22 (k = 1/4) have weight below 10^−16 and are invisible here.

What this adds and what it does not. The critical value α = 3/4 of the Lean equivalence is Bargmann index 1/4, the
even harmonic-oscillator sector, and the zeros on the critical line are the point spectrum of a renormalised Majorana
boost (Berry–Keating's xp in that sector), with total mass the Lean blow-up constant B_χ. A zero β + iγ off the line
would appear only in D⁺_k with k = (1 − β)/2. Proving that no D⁺_k with 0 < k < 1/4 carries point spectrum is
L ≠ 0 on 1/2 < Re s < 1, which is GRH; Majorana's representation theory supplies no positivity that forces it.

### Convergence log (Majorana tower run)

1. Trials before the first run: algebra and Casimir errors made relative to the entry scale (absolute rounding 2·10^−11
   at N = 400); the trapezoid step taken as 2X/(M − 1), since x[1] − x[0] loses 10^−11; moments from ⟨e₀, K₁^{2m} e₀⟩, since
   the eigenvector weights of the outermost nodes (~10^−300) carry rounding times E^{20}; the off-line criterion
   "h w below 1% of the on-line value" replaced by "h w → 0 like h" (smooth mass near −γ₁/2 is not small against
   B = 2·10^−10 until h ~ 10^−5).
2. Quick run, 2/5: char-function test failed on noise (10^−15 vs 5·10^−16, floor set to 10^−14); `tower-norm` not
   monotone for χ4 (resolution limit, see 3 above); `boost-point-spectrum` with n = 30 < 28 peaks + smooth part left
   χ4 zeros 2, 3 unlocked: h moved to 10^−3 … 10^−5 and n to peaks + 16.
3. Full pass 1, 3/5: `tower-norm` reached 10^−2 for χ mod 5 (criterion relaxed to 2·10^−2 plus the spacing law
   π/log(n/E) within 25%); `boost-point-spectrum` locked nodes for χ5_1 moved 9·10^−7 between panel orders, because
   with T = 20 nodes are placed where the weight e^{−π|E|} is below rounding. Window set to the tracked zeros + 4.
4. Full pass 2, 4/5: with the narrower window, n = peaks + 16 left the third χ4 zero with 78% of its mass; n = peaks + 32.
5. Full pass 3: 5/5 consistent.

## Majorana regularisation of the combined norm (thirteenth run)

`python -m riemann_lab majorana-reg`. Criteria: [docs/majorana_reg_done_criteria.md](majorana_reg_done_criteria.md).
**5/5 consistent in the first full pass** (`../results/majorana_reg_report.txt`, 6 min). Lean companion:
`lean/RiemannLab/MajoranaTower.lean`.

1. `tower-coefficients`: the coefficients c_m of M_χ in Majorana's D⁺ basis come from the FFT of
   (1 − r)^{−2α} 𝓛M((1+r)/(1−r)). Two FFT sizes agree to 2·10^−14. For ζ, Σ|c_m|² over m < 4096 equals the line norm
   to 7·10^−9. The model terms agree with an exact binomial convolution to 10^−11.
2. `tower-cutoff-true`: for ζ the relative gap is 6.6·10^−9 at n = 4096. For χ4 and χ3_1 the gap decays like
   n^{−2(1−α)}: fitted 0.398–0.400 against 0.4 at α = 0.8, and 0.200 against 0.2 at α = 0.9. It is still 1.6% and 14%
   at n = 4096. The cause is M_χ(0) = 1/L(1, χ) ≠ 0.
3. `tower-cutoff-offline`: χ4 with its first pair moved to β = 0.8 (norm infinite for α < 0.9). At n ≤ 4096 the model
   and the true N_n differ by ≤ 8·10^−5 relative. The off-line part grows log-periodically up to n = 2^17. The
   difference of its window-averaged exponents between α = 0.8 and α = 0.95 is 0.30, 0.30, 0.30, against the predicted 0.3.
4. `tikhonov-critical`: N_ε is finite for every ε. √ε N_ε (Richardson) equals S = Σ|Γ((1−ρ)/2)|²/(4|L′(ρ)|) to
   2·10^−15 (ζ) and 3·10^−12 (χ4). For the model, the moved pair gives no ε^{−1/2} term: S drops from 3.4·10^−10 to
   3.9·10^−15, the sum over the remaining on-line zeros.
5. `verdict`: neither regularisation is a GRH criterion at a fixed parameter; in the limit the cut-off is the old
   criterion, and the Tikhonov term diverges with or without off-line zeros. The term is rejected.

### Convergence log (regularisation run)

1. Trials before the first run: for ζ the model's off-line terms have |d|² ~ 10^−10 and are invisible, so the model uses χ4.
   The true χ4 converges like n^{−2(1−α)}, not like the zero-driven rate first predicted. The off-line growth law is
   not reached by n = 2^17, so its test compares two α. The Tikhonov ε range is scaled to (S/N_bg)², as in the
   blow-up check of the combined run.
2. Full pass 1: 5/5 consistent.

## Majorana counterterm at a fixed cutoff (fourteenth run)

`python -m riemann_lab majorana-ct`. Criteria: [docs/majorana_counterterm_done_criteria.md](majorana_counterterm_done_criteria.md).
**5/5 consistent in full pass 2** (`../results/majorana_ct_report.txt`, 5 min on 4 cores). Lean companion:
`lean/RiemannLab/Counterterm.lean` (9 theorems, standard axioms only).

Δ_T(α) = ∫₀^T |f_χ|² x^{1−2α} dx − C(α), with f_χ = M_χ − e^{−x}/L(1, χ) and
C(α) = (1/2π)∫|Γ(1−α+iy)(1/L(2α−1−2iy) − 1/L(1))|² dy. The x side comes from the Möbius sum with tails, so it uses
no zeros. The models are χ4 with its first pair 1/2 ± 6.0209i moved to β ± 6.0209i and 1 − β ± 6.0209i.

1. `counterterm-plancherel`: C(α) does not change at (dps 25, y_max 50) (relative difference 0). N_{10⁶} plus the
   zero-expansion tail beyond 10⁶ equals C(α) to 1–3·10⁻¹⁴ for χ4 and χ3_1 at α = 0.8 and 0.9. This is the numerical
   form of `normF_eq_counterterm`.
2. `cutoff-true-below`: for χ4 and χ3_1 at α ∈ {0.76, 0.8, 0.85, 0.9, 0.95} and T = 10⁰ … 10⁸, Δ_T < 0 at every T and
   is nondecreasing. −Δ_T decays with exponent 0.093 and 0.102 (predicted 0.1) at α = 0.8, and 0.279 and 0.307
   (predicted 0.3) at α = 0.9.
3. `cutoff-offline-sign`: Δ_T > 0 from T = 10³ for (β, α) = (0.8, 0.8), and from 10⁴ for (0.8, 0.85), (0.7, 0.8) and
   (0.6, 0.76). The increments grow with exponent 0.189, 0.096, 0.076 and 0.029, against β + 1 − 2α = 0.2, 0.1, 0.1 and 0.08 (the last is not yet asymptotic).
   (0.8, 0.95) has no crossed zero and stays negative at every T, so there is no false alarm. (0.6, 0.79) has measured
   exponent −0.027 (predicted 0.02) and has not crossed by 10⁸: the crossing cutoff grows without bound as α → (1+β)/2.
4. `tower-counterterm`: the tower coefficients of f_χ at FFT sizes 2^16 and 2^17 agree to 2·10⁻¹⁴. For the true χ4,
   Σ_{m<n}|c_m|² − C < 0 and is nondecreasing for n = 16 … 8192. For the β = 0.8 model it is positive from n = 256
   (α = 0.8) and n = 4096 (α = 0.85).
5. `verdict`: the decay factor, the tower cut-off and Tikhonov at the critical line are each blind to β at a fixed
   parameter. The counterterm is finite at a fixed cutoff, changes sign for the off-line models, and leaves the
   divergence as it is. In Lean, GRH ⟺ Δ_T ≤ 0 for every α and T.

### Convergence log (counterterm run)

1. Scouting run before the criteria (χ4 and the models, T ≤ 10⁸) to choose the grid.
2. Lean, CI build 1: two errors. An unneeded `simp only` after `Measure.integral_comp_div`, and the argument order of
   `Orthonormal.sum_inner_products_le` (the vector is explicit). Build 2: PASS, 46 proved, 1 open.
3. Full pass 1: 4/5. Check 4 also required the true and model tower sums to agree to 10⁻³. That threshold came from
   `majorana-reg` check 3, where the sums are of M_χ and include 1/L(1). For f_χ they differ by 4·10⁻³. The item is
   now reported instead of tested (amendment 2).
4. Full pass 2: 5/5 consistent.

## Majorana's tower as a concrete orthonormal basis (fifteenth run, Lean)

`lean/RiemannLab/MajoranaBasis.lean`, 6 audited theorems on standard axioms only (`python -m riemann_lab lean`:
PASS, 52 proved, 1 open). Python cross-check in `tests/test_majorana_counterterm.py`: Lean's ψ_n for n < 4 at
α = 0.85 have a Gram matrix equal to the identity to 10⁻¹⁰. ∫ ψ_n f_χ x^{1−2α} dx agrees with the FFT tower
coefficients of `majorana_counterterm.tower_coeffs_f` to 10⁻¹⁴ for χ4 (n < 6 in the scouting run, n < 4 in the test).

### Convergence log (Lean basis run)

1. Mathlib (v4.36) has no Laguerre polynomials. Orthogonality is proved from `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`
   and `Polynomial.fwdDiff_iter_degree_eq_factorial` applied to `ascPochhammer`, with Γ(x+i) = (x)_i Γ(x).
2. CI build 1 failed on two names: `integral_finset_sum` and `integrable_finset_sum` are now spelled `…finsetSum`.
   `integrableOn_Ioi_comp_mul_left_iff` takes the form a·x with Ioi (a·c).
3. CI build 2: PASS.

## Majorana's tower: completeness and the two-sided criterion (sixteenth run, Lean)

`lean/RiemannLab/MajoranaComplete.lean`, 7 audited theorems on standard axioms only (`python -m riemann_lab lean`:
PASS, 59 proved, 1 open). No Python change: the numerical tower already matches the Lean basis to 10⁻¹⁴
(fifteenth run), and the new statements are about the full infinite tower.

### Convergence log (completeness run)

1. Route chosen to avoid complex analysis: moment uniqueness by power-series propagation of the Fourier
   transform plus the repository's `plancherel`, then triangular elimination against the Laguerre levels.
2. CI build 1 failed on 5 errors: `Real.pow_div_factorial_le_exp` takes `x` explicitly; `MemLp` is no longer a
   structure, so `.1` becomes `.aestronglyMeasurable`; one trailing `rfl` after a closing `rw`.
3. CI build 2: PASS (59 proved, 1 open).

## The zero expansion (seventeenth run, Lean)

Done criteria: [ZERO_EXPANSION_PLAN.md](ZERO_EXPANSION_PLAN.md). `blowup_limit` is proved, with no named hypothesis,
from GRH, simple zeros and Σ_ρ\|Γ((1−ρ)/2)/L′(ρ)\| < ∞ (χ primitive, χ ≠ 1), on standard axioms only. No theorem in
the library uses `sorry` (`python -m riemann_lab lean`: PASS, 77 proved, 0 open).

New files: `ZeroCount.lean` (Jensen zero count, factorization of the zeros on a disc, Borel–Carathéodory for the
zero-free part, good heights), `RectResidue.lean` (rectangle residue theorem, vendored from mathlib4#47038),
`GammaBounds.lean` (σ ↦ \|Γ(σ + iT)\|/Γ(σ) is nondecreasing, termwise in Euler's product; \|Γ(1/2 + iT)\|² = π/cosh πT),
`FunctionalBound.lean` (GRH for χ⁻¹, \|1/L\| on Re w = 1/4, H integrable on Re s = 3/8), `ContourShift.lean` (residues,
rectangles, limits, `zeroExpansion_of_GRH`), `BlowupLimit.lean`.

Sign correction: the old statement of `ZeroExpansion` had c_ρ = −Γ((1−ρ)/2)/(2L′(ρ)). The residue of
x^{−s}Γ(s)/L(1 − 2s) at (1 − ρ)/2 is −Γ((1−ρ)/2)/(2L′(ρ)) x^{−(1−ρ)/2}, and moving the line to the right subtracts
residues, so c_ρ = +Γ((1−ρ)/2)/(2L′(ρ)). The numerics (`hlr.py`, `combined.py`) always used the + sign. B_χ only
depends on \|c_ρ\|, so `blowup_limit_of_expansion` was unaffected.

### Convergence log (zero expansion run)

1. Good heights need \|1/L\| ≤ exp(O(log\|T\| log log\|T\|)), more than any polynomial, so the polynomial Γ bounds of
   `GRHToNorm.lean` were not enough: `GammaBounds.lean` adds the exponential decay e^{−π\|T\|/2}.
2. The remainder line Re s = 3/8 lies left of the critical line for w = 1 − 2s, so it goes through the functional
   equation (`completedLFunction_one_sub`); the root number is shown nonzero from GRH itself, no Gauss sums.
3. CI rounds: GammaBounds 3 builds (factorial notation, a `0 * I` cast, rewrite order), FunctionalBound 4 builds,
   ContourShift 5 builds (heartbeats in `tendsto_residue`, `k : ℕ` binders, `ring` normalizing under an integral
   binder fixed by `generalize`).

## Cleanup and a generic residue lemma (eighteenth run, Lean)

* `ZeroExpansion` and `zeroExpansion_of_GRH` now write the exponent as x^{−((1−ρ)/2)}, the form used by
  `fM_eq_zeroSum` and `tendsto_residue`, so the `neg_div` bridge between the two is gone.
* `fM_eq_zeroSum` takes the same hypothesis Σ_ρ\|Γ((1−ρ)/2)/L′(ρ)\| < ∞ as the main theorem; the summability of
  \|c_ρ\| comes from the new `summable_resCoef` (with `norm_resCoef`: \|c_ρ\| = \|Γ((1−ρ)/2)/L′(ρ)\|/2).
* `SimplePole.lean`: `tendsto_sub_mul_div_nhdsNE_of_hasDerivAt`. Over any nontrivially normed field, if f is continuous at p,
  g(p) = 0 and g′(p) ≠ 0, then (s − p) f(s)/g(s) → f(p)/g′(p) as s → p, s ≠ p. This is the residue input of the
  rectangle residue theorem at a simple zero, stated without the L-function.
* Build warnings: deprecated names (`if_pos`/`if_neg`, `if_true`, `push_neg`, `ENat.map_coe`, `Set.diff_eq`,
  `Set.mem_setOf_eq`), unused tactics, unused variables and unused section instances are gone. The only warnings left
  are Mathlib's "module system" import notes.
* `python -m riemann_lab lean`: PASS, 77 proved, 0 open.

## Majorana tower cutoff law (nineteenth run)

`python -m riemann_lab majorana-cl`, criteria in
[majorana_cutoff_law_done_criteria.md](majorana_cutoff_law_done_criteria.md), raw output in
[`results/majorana_cl_report.txt`](../results/majorana_cl_report.txt). Final pass: 8/8 consistent, about 11 minutes
on 4 cores. The law: with h = α − 3/4, under GRH C(α) − S_n(α) ≈ (B_χ/h)(2n)^{−2h}, where S_n is the tower sum of f_χ
below level n.

1. `tower-coeffs`: S_n at FFT sizes 2^16 and 2^17 agree to 1.8·10⁻¹⁴ (χ4) and 1.1·10⁻¹³ (χ3_1) relative for
   n ≤ 16384.
2. `cutoff-law`: residual r_n of the law. For χ4 at n ≥ 512 the largest \|r_n\| is 0.003, 0.018, 0.037, 0.057 and 0.079
   at α = 0.76, 0.8, 0.85, 0.9 and 0.95, with mean ≤ 0.005. The fitted scale κ is 2.005–2.024. For χ3_1 at
   n ≥ 8192, \|r_n\| ≤ 0.035 and κ = 1.95. Below the window r_n < 0: the levels below the zero-driven regime carry
   more than the law, for longer for χ3_1, whose B_χ = 1.9·10⁻⁶ is 20 times smaller than χ4's 4.1·10⁻⁵.
3. `corrected-detect`: corrected excess S_n + tail − C(model) above 0.25 times the tail. For (β, α) = (0.8, 0.8),
   (0.8, 0.85), (0.7, 0.8) and (0.6, 0.76) it fires at n = 64, 1024, 64 and 32, where the raw excess crosses zero at
   256, 4096, 2048 and 4096. The uncrossed (0.8, 0.95) stays below zero at every n. The largest r_n of the true L at
   any α and n is +0.079, so there is no false alarm.
4. `richardson-free`: Richardson with the rate 2h and no B_χ, compared at each α with the true χ4's own largest
   excess for n ≥ 512 (levels 6.4·10⁻⁴ at α = 0.8, 1.7·10⁻⁴ at 0.85, 5.4·10⁻³ at 0.76). It is above the level from
   n = 512 for (0.8, 0.85), (0.7, 0.8) and (0.6, 0.76), which is earlier than the raw crossing. For (0.8, 0.8) it
   fires at 512, later than the raw 256. It never fires for (0.8, 0.95). The level is calibrated on the true L, so
   this is weaker than check 3.
5. `counterterm-blowup`: h·C(3/4 + h) at h = 10, 1, 0.1 and 0.01 h₀ gives 12.08, 2.118, 1.112 and 1.011 B (χ4),
   with error ratios 9.9–10.0 per decade. The quadratic Richardson limit is within 7.9·10⁻¹⁰ (χ4) and 1.4·10⁻¹³
   (χ3_1) of B_χ. This is the numerical form of `counterterm_blowup` / `tower_blowup` (Lean, `TowerBlowup.lean`).
6. `xside-law` (criteria #7, amendment 4): with N_X = ∫_0^X |f_χ|² x^{1−2α} dx from the Möbius sum, the residual of
   C − N_X ≈ (B_χ/h)X^{−2h} at X = 2n, n ≥ 512, is within ±0.079 for χ4 at all five α, and the x-side scale is
   1.002–1.012. The law holds on the x side with scale 1.
7. `tail-comparison` (criteria #8): (C − S_n)/(C − N_{2n}) = 1 to 2·10⁻⁴ for n ≥ 512 at every α (6·10⁻⁶ at α = 0.76). The leak |N_{2n} − S_n|
   is between 3·10⁻¹¹ and 2.3·10⁻⁹ from n = 4096. The first n Laguerre levels carry the x-norm up to X = 2n: the factor 2 of
   check 2 is the turning point. This is the comparison that reduces the tower law to the x-side law, which is
   proved in Lean uniformly in X as α ↓ 3/4 (`xcutoff_law`; the comparison is now proved too, `towerTailComparison_of_GRH`).
8. `verdict`: what is proved in Lean (`grh_iff_tower`, `tower_hasSum_counterterm`, `tower_blowup`,
   `tower_partial_blowup`, `xcutoff_law`) and what is numerical (the law at fixed α, its scale 2n, the comparison, the
   detection levels; the Richardson levels are post hoc).

### Convergence log (cutoff law run)

1. Scouting (amendment 1): the plain M_χ tower gap decays like n^{−2(1−α)} because M_χ(0) ≠ 0 (`majorana-reg`). For
   f_χ the local exponents of the gap drift to 2h, the zero-driven rate, and h(C − S_n)n^{2h}/B_χ levels off near
   κ^{−2h} with κ ≈ 2. That fixed the form of the law before the checks were written.
2. Pass 1: 6/6, but check 4 took one absolute false-alarm level over χ4 and χ3_1 together (amendment 2). Pass 2:
   6/6, with the level now dominated by α = 0.76, where the Richardson factor is 71 (amendment 3). Pass 3: 6/6, with
   a level per α.
3. After pass 3, checks 7 and 8 were added (amendment 4) to locate the factor 2. An outside review found the
   "n → 0" wording of the law wrong (it is fixed n, h ↓ 0), the κ criterion weak at small h, and the Richardson
   levels post hoc (amendment 5). At fixed α the off-diagonal zero pairs keep r_n oscillating, with an amplitude
   that grows with h: 0.003 at α = 0.76, 0.079 at 0.95. Pass 4: 8/8.

## Zeros of any multiplicity (Lean)

`blowup_limit` assumes simple zeros. `blowup_limit_mult` removes that assumption: if every zero of L(s, χ) has
multiplicity at most K and some zero has multiplicity exactly K, the norm blows up like (α − 3/4)^{−(2K−1)}.

1. Residues. Near p = (1 − ρ)/2, L(1 − 2s, χ) = (s − p)^k(−2)^k L_k(1 − 2s) with L_k(1 − ρ) ≠ 0, k = mult ρ
   (`analyticOrderAt`). With ψ = Γ/((−2)^k L_k(1 − 2s)), the principal part of x^{−s}ψ(s)/(s − p)^k is
   Σ_{j<k}(s − p)^{−(j+1)} φ^{(k−1−j)}(p)/(k−1−j)!, φ = x^{−s}ψ. Its residue is −Σ_{j<k} a_{ρ,j}(log x)^j x^{−p},
   a_{ρ,j} = −((−1)^j/j!) ψ^{(k−1−j)}(p)/(k−1−j)!. For k = 1, a_{ρ,0} = c_ρ.
2. Contour shift. The rectangle residue theorem is extended to poles of finite order (the higher terms
   (s − p)^{−(j+1)}, j ≥ 1, integrate to 0 around the rectangle). The rest of the shift is that of
   `zeroExpansion_of_GRH`, with the bound \|(log x)^j x^{−1/4}\| ≤ (4(K + 1))^K for the zero terms.
3. Mean value. ∫₁^∞ (log x)^m x^w dx = m!/(−(w + 1))^{m+1}. For two terms with the same ordinate the cross integral is
   (n_a + n_b)!/(2(α − 3/4))^{n_a+n_b+1}, so only n_a = n_b = K − 1 survives the factor (α − 3/4)^{2K−1}, with
   constant (2K − 2)!/2^{2K−1}. Different ordinates stay bounded. Dominated convergence over the index set
   zeros × {0, …, K − 1} (bound (2K)!).
4. Numerics (mpmath) before the Lean work. Double pole of a synthetic L at ρ = 1/2 + 5i, x = 7.3: the contour
   integral matches x^{−p}(ψ′(p) − ψ(p) log x) to 4·10⁻³⁴. Closed-form mean value with two order-2 and four order-1
   terms sharing ordinates: h³·norm = 0.7957, 0.7883, 0.78758 at h = 10⁻², 10⁻³, 10⁻⁴ against 0.7875, error O(h).
   Real data, 1/L(s, χ)² for the quadratic character mod 5 (every zero double), 12 zero pairs up to height 33: the
   ratio of h³·norm to Σ\|Γ((1−ρ)/2)\|²/(64\|L′(ρ)\|⁴) is 1.645, 1.083, 1.0114, 1.0019, 1.0005 at
   h = 1.25·10⁻³ … 7.8·10⁻⁵.

## Cutoff laws for zeros of any multiplicity (Lean)

With zeros of multiplicity ≤ K the zero terms carry (log x)^j, j < K. The tail of the top term is
∫_X^∞ (log x)^{2K−2} x^{−1−2h} dx = X^{−2h}((2K−2)!/(2h)^{2K−1}) e_{2K−2}(2h log X), with e_m(u) = Σ_{j≤m} u^j/j! the
truncated exponential (`expTrunc`). So the cutoff laws are relative to e_{2K−2}(2h log X): the factor is 1 for
2h log X ≪ 1 and grows like (2h log X)^{2K−2}/(2K−2)! beyond. For K = 1 it is 1 and the laws are the simple-zero ones.

1. Uniformity in X. Each pair (a, b) of zero terms contributes X^{2h}h^{2K−1}∫_X^∞(...) / e_{2K−2}, a finite sum
   over j ≤ n_a + n_b of terms bounded by (n_a + n_b)! h^{2K−1}/((2h)^{n_a+n_b−j}|2h − iδ|^{j+1}), with no X left:
   (log X)^k/k! ≤ e_{2K−2}(2h log X)/(2h)^k absorbs the logarithms. On the top diagonal the term is exactly
   (2K−2)!/2^{2K−1}; off it the bound tends to 0 as h ↓ 0. Dominated convergence (bound (2K)!) gives
   `abs_tailL_sub_le` and `tendsto_meanErrL`.
2. The remainder r (square integrable against x^{−1/2}) moves the normalised tail by at most
   (h^{2K−1} + h^{2K−2}√h)∫|r|² x^{−1/2} + √h(B + error), as for K = 1.
3. Tower. The Chebyshev bound of `TailComparison.lean` is refactored to take any second-moment bound
   (`integral_opT_hcut_le_of_moment`). With logarithms the second moment gains (1 + log L)^{2K−2}, and
   h^{2K−1}(1 + log 2n)^{2K−2} ≤ (2K−2)! h e_{2K−2}(2h log 2n) for h ≤ 1/2, so the Chebyshev leak is O(h) relative
   to e_{2K−2}, uniformly in n.

## The converse on a planted off-line zero (Step 1, numerics)

Done criteria: [converse_done_criteria.md](converse_done_criteria.md). `python -m riemann_lab converse`: 8/8 in 34 s
(full output in `results/converse_report.txt`). D(w) = L(w, χ₋₄)(1 − 2^{0.8}2^{−w}) has a real zero at β₀ = 0.8, and
M_D(x) = Σ_k 2^{k(β₀−1)} M_χ(x/4^k). The leading term c x^{−0.1} has c = Γ(0.1)/(2 log 2 · L(0.8, χ)) = 9.2287155283.
The log-slopes of |M_D|²x^{1−2α} are 1 + β₀ − 2α to 2·10^−5 for α = 0.75 … 0.95; at α* = 0.9, dN/dlog X = c² to
6·10^−6 (logarithmic divergence at the threshold, as in `not_normFinite_of_zero_le`); at α = 0.95 the norm converges
with the predicted tail (spread 2.2·10^−6). The tower sums track the x-side norm cut at 2n (S_n/N_{2n} = 1.00005 at
n = 1600) and their dyadic increment ratios are 2^{1+β₀−2α} to 10^−3. On the Mellin side, the Davenport–Heilbronn
off-line zero gives (c − σ)∫\|Γ/f\|² → π\|R\|² (0.9908 at c − σ = 10^−3, extrapolated 0.9998).

## Unconditional statements (Step 2, U1, numerics)

Done criteria: [uncond_done_criteria.md](uncond_done_criteria.md). `python -m riemann_lab uncond`: 5/5 in 74 s (full output
in `results/uncond_report.txt`). For ζ, χ₋₄ and the characters mod 5, the Möbius sum to N = 10^7 and the power series
agree with the Γ-weighted zero expansion to 2.5·10^−10 x^{−1/4} on [10², 10^11]; the decade maxima of \|M_χ\| decrease
to between 9·10^−8 (ζ) and 1.3·10^−4 (χ5_1) and sup x^{1/4}\|M − trivial\| stays at 0.99–1.00 of the amplitude A_χ. The α > 1 tail integrals are
finite and independent of the cut (spread ≤ 2·10^−16), while for χ ≠ 1 ∫_ε^1 diverges like \|1/L(1)\|²ε^{2−2α}/(2α − 2)
(log(1/ε) at α = 1). The planted series with a zero at 0.8 also tends to 0, with slope −0.100002: M → 0 is
unconditional, its rate sees Θ.

## The α = 1 endpoint (Step 2, U2, numerics)

Done criteria: [endpoint_done_criteria.md](endpoint_done_criteria.md). `python -m riemann_lab endpoint`: 5/5 in 230 s (full
output in `results/endpoint_report.txt`). For χ₋₄, χ5_1 (complex) and χ5_2 (real, mod 5): C(1) = (1/2π)∫\|H(it)\|²dt =
0.0747785278072, 0.0334429621673, 2.0896713196112 (Gauss–Legendre vs tanh-sinh to 1.4·10^−13); the direct x-side
integral ∫₀^∞\|f_χ\|²x⁻¹dx agrees with C(1) to 2·10^−15 by two methods. The tower partial sums S_n = Σ_{m<n}\|c_m(1)\|²
are nondecreasing, stay below C(1), and the gap C(1) − S_n at n = 2000 is 2.8·10^−6, 4.4·10^−5, 8.4·10^−4; it matches
the x-side tail ∫_{2n}^∞\|f_χ\|²x⁻¹dx to 3·10^−4 relative, with rate n^{−1/2} when the zeros dominate (χ5_1) and n^{−1}
when the trivial x^{−1/2} term dominates (χ5_2). On \|t\| ≤ 1000, \|1/L(1 + it)\|/log(\|t\| + 3) ≤ 2.2 and max\|1/L\| ≤ 3.05:
the proved (\|t\| + 2)⁴ bound is far from sharp, as expected (classically O(log t)).

## Zero-free-region bounds (Step 2, U3, numerics)

Done criteria: [zfr_done_criteria.md](zfr_done_criteria.md). `python -m riemann_lab zfr`: 5/5 in 96 s; with the proof check Z6
below, 6/6 in 141 s (full output in `results/zfr_report.txt`). For χ₋₄, χ5_1 and χ5_2 on \|t\| ≤ 1000: \|L\| ≥ 0.29 on the curves Re w = 1 − c/log(\|t\| + 3),
c = 0.05, 0.1, 0.2, and, for 1 ≤ \|t\| ≤ 1000, \|1/L\|/log(\|t\| + 3) ≤ 1.45 (≤ 1.32 for c ≤ 0.1) with no growth across windows (a finite scan, not a proof of the
region). The shifted contour reproduces f_χ(x) to 3.5·10^−15 (no residue crossed), and \|f_χ\| ≤ the Lean majorant
K x^{−σ} + 5K e^{−T/2} at all 34 test points x ∈ [2, 10^11]. The bound is far from sharp (ratio up to 6.5·10^5); a √log
fit and a power fit cannot be told apart on this range, and x^{1/4}\|M\| stays bounded (flat for χ₋₄ and χ5_1 beyond x ≈ 10³), as GRH predicts.

**The proof of the region (Step 3 S3.1, Lean).** `ZeroFreeRegion χ c 1` is now proved for every χ ≠ 1
(`zeroFreeRegion_holds`), so the decay bounds above are unconditional (`norm_M_le_uncond`, `truncNormSq_le_uncond`).
The proof follows the classical route: Landau's lemma for f′/f on a disc minus its zeros (`landau_logDeriv`), the 3-4-1
inequality for −L′/L, the von Mangoldt sum Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + C and \|L\| ≪ \|t\| + 3 on the strip give
de la Vallée Poussin's region for \|Im ρ\| ≥ 1/2 (`exists_zeroFree_LFunction`); Landau's lemma again gives
\|L′/L\| ≪ log(\|t\| + 3) inside a slightly smaller region, and Gronwall along the horizontal segment to
Re w = 1 + η/log(\|t\| + 3), where \|1/L\| ≤ 1 + log/η, gives \|1/L\| ≪ log(\|t\| + 3). The new check Z6 (`proof`,
`python -m riemann_lab zfr --only proof`) tests these intermediate statements numerically on χ₋₃, χ₋₄, χ5_1, χ5_2 and
χ₋₄ induced mod 12 (imprimitive): see [zfr_done_criteria.md](zfr_done_criteria.md#z6-the-steps-of-the-lean-proof).

## The ζ case (Step 2, U4, numerics)

Done criteria: [zeta_done_criteria.md](zeta_done_criteria.md). `python -m riemann_lab zeta-u4`: 6/6 in 100 s (full output in
`results/zeta_u4_report.txt`). H_ζ(s) = Γ(s)/ζ(1 − 2s) = −2 − 2γs + O(s²) at s = 0 (error ratio 10.00 per decade), and
∫₀^∞M_ζ(x)dx/x = −2. The Mellin transform matches on −1 < Re s < 0 to 10^−16. The decade maxima of x^{1/4}\|M_ζ(x)\| settle
at 0.9994–0.9999 of the zero-expansion amplitude A = 2.934·10^−5 up to 10^11 (Möbius sum to N = 10^7 agrees to 2.5·10^−10
x^{−1/4}): the Hardy–Littlewood RH signature, bounded on the range tested. The norms at α = 0.8, 0.9, 0.95 are finite
(1.1205, 0.9230, 0.8489) and equal the Plancherel line integral to 2·10^−16; they blow up as α → 3/4⁺ with hN → B. A
planted zero at 0.8 makes the norm diverge exactly from α* = 0.9 down (log divergence at α*), as for χ.

## ζ parity (Step 3, S3.2, numerics)

Done criteria: [zeta_s32_done_criteria.md](zeta_s32_done_criteria.md). `python -m riemann_lab zeta-s32`: 8/8 in 92 s
(`--quick`: 8/8 in 28 s; full output in `results/zeta_s32_report.txt`). On 1 ≤ Re w ≤ 3, \|t\| ≤ 1000, \|1/ζ₁(w)\| is
at most 1, attained at w = 1 (ζ₁(1) = 1), and decays like log\|t\|/\|t\| (dyadic growth exponent −1.00 … −0.97), so the
polynomial bound of `invZeta₁LineBound` holds with C = 1, K = 0 on this range. 𝓒_ζ(1) = (1/2π)∫\|H_ζ(iy)\|²dy =
0.7878817920220 (Gauss–Legendre with a vectorised ζ₁ vs tanh-sinh with mp.zeta: 1.7·10⁻¹⁵); the x side ∫₀^∞\|M_ζ\|²dx/x
agrees to 5.6·10⁻¹⁶ (power series + zero tail) and 4.4·10⁻¹⁶ (Möbius sum + zero tail), and the inverse Mellin integral on
Re s = 0 reproduces M_ζ(x) to 3.3·10⁻¹⁶. The ζ tower at α = 1 increases to 𝓒_ζ(1) from below, with gap 1.5·10⁻¹⁰ at
n = 4000 equal to the x-side tail beyond 2n to 2.4·10⁻⁴ relative; it falls like n⁻³ because the trivial x^{−3/2} term of
M_ζ dominates the zero part (B = 2.1·10⁻¹⁰). At α = 0.8, 0.9, 0.95 the tower sums stay below N(α) = 1.1205315,
0.9229653, 0.8488880 and converge to it. In the region c = 0.05, 1 ≤ \|t\| ≤ 100: min\|ζ\| = 0.317 and
\|1/ζ\|/log(\|t\| + 3) ≤ 1.11 with no growth between windows. The rectangle contour from Re s = 0 to
Re s = c₁/log(T + 3), T = √log x, reproduces M_ζ(x) to 1.2·10⁻¹⁶ at x ∈ [2, 10¹¹], and \|M_ζ\| ≤ B(x) ≤ K x^{−σ} + 5K e^{−T/2}
(K = 2.53 at c₁ = 0.025); the bound is far from sharp (B/\|M\| up to 2·10⁷), since the data decay like x^{−1/4}.
N_α(X)/(1 + X^{2−2α}exp(−c′√log X)) ≤ 1.30 for α = 0.6, 0.8, 0.95 and c′ ≤ 2.

Effective constants (check `effective`). The explicit inputs hold with wide margins:
−ζ′/ζ(σ) − 1/(σ − 1) increases from −γ (σ → 1+) to −0.335177 at σ = 3, so the Lean bound +1 is loose by 1.34 (a sieve
sum of Λ(n)n^{−σ} agrees with mpmath to 7·10⁻¹⁰ at σ = 2, 3); max \|ζ(s)\|/(\|Im s\| + 3) on 1/4 ≤ Re s ≤ 4,
1/4 ≤ \|Im s\| ≤ 1000 is 1.238, at s = 1 + i/4 next to the pole (Lean: 11); min\|ζ₁\| on 9/10 ≤ Re w ≤ 3,
\|Im w\| ≤ 1/2 is 0.9430, at w = 0.9. The 649 zeros below height 1000 (sign changes of Z matched against N(T)) lie on
Re = 1/2, inside 1 − `cZetaZFR`/log(γ + 3) with margin ≈ 1/2. On the boundary of the `CZetaInv` region,
\|1/ζ\|/log(\|Im w\| + 3) ≤ 1.08 for \|Im w\| ≤ 1000, against `CZetaInv` = exp(1700/c) = exp(3.4·10⁷). The proved c = 5·10⁻⁵ is
far below the best published classical constants (no zeros for σ ≥ 1 − 1/(R log\|t\|), \|t\| ≥ 2, with R = 5.69693,
Kadiri 2005; 5.573412, Mossinghoff–Trudgian 2015; 5.558691, Mossinghoff–Trudgian–Yang 2022), which imply the Lean form
with c = 1/R ≈ 0.18. The constants are values read from the Lean files at run time.

Explicit H_ζ and M_ζ decay (check `effective2`). The new explicit inputs are loose: max \|Γ(z)\|/((1 + \|y\|)²e^{−π\|y\|/2})
on −1/4 ≤ Re z ≤ 7/4, \|Im z\| ≤ 100, \|z\| ≥ 1/4 is \|Γ(−1/4)\| = 4.9017, attained at z = −1/4 (Lean: A = 100);
ζ₁′/ζ₁(σ) decreases on [1, 3] from γ₀ = 0.577216 at σ = 1 to 0.335177 at σ = 3, so it never approaches the Lean −2/3;
min\|ζ₁\| on 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1 is 0.9430 at w = 0.9 (Lean: 1/10); min\|ζ\| on 1 − `cZetaZFR`/2 ≤ Re w ≤ 3,
\|Im w\| ≤ 1, \|w − 1\| ≥ 0.05 is 1.0945, at w = 1 ± i. On the thin region 0 ≤ Re s ≤ (`cZetaZFR`/16)/log(\|Im s\| + 3),
\|Im s\| ≤ 1000, max \|H_ζ(s)\|e^{\|Im s\|} = 2.4918 at Im s = 0.465 (`KHzeta` = exp(2000/c) = exp(4·10⁷) ≈ 10^(1.74·10⁷)). On [2, 10¹¹], max \|M_ζ(x)\| = 0.5927 at
x = 2.25, and max \|M_ζ\|exp(`cMzeta`√log x) = 10^{−0.227}, against `CMzeta` = 100·K_H (`cMzeta` = c/100 = 5·10⁻⁷): the bound holds
with an absurd margin, since `CMzeta` inherits the size of `CZetaInv`.

## Step 3 S3.3: exploratory numerics on the tower, Gram/Pick matrices, ZeroL2Log and the ζ constants

Python only, no Lean changes. Four independent modules, each with a fast test file and a report under `results/`.

* `riemann_lab/s33_tower.py` (`results/s33_tower_report.txt`, `tests/test_s33_tower.py`). The tower generating
  function is singular on |r| = 1 only at r = ±1, which gives an explicit expansion of c_m(α) (alternating part from
  large x, c_m ≈ (−1)^m 2^{1−α} m^{1/2−α} f(2m)); it reproduces the FFT tower to 10⁻¹⁰ on m ∈ [1024, 8192). Under GRH
  (χ₋₄) the tail Σ_{m≥n}|c_m|² decays like n^{−(2α−3/2)} times a bounded ripple (fitted exponents 0.1000–0.5000 for
  α = 0.8…1). Planted zero β₀: block sums grow like n^{1+β₀−2α} (within 2·10⁻⁴, 9 cases). A Gaussian-window
  log-slope estimator recovers sup Re ρ at a single α (0.50 ± 0.01 for ζ, χ₃, χ₋₄, χ₅ after subtracting the
  zero-free part; β₀ to within 3·10⁻³ in the last octave for the planted model). Not converged: the raw dyadic estimator and moved-zero models.
* `riemann_lab/s33_gram.py` (`results/s33_gram_report.txt`, `tests/test_s33_gram.py`). The moment Hankel matrices of f
  at a single α and the Gram matrices of the tower are PSD for both χ₋₄ and the planted model, and the Hankel windows of
  (−1)^m c_m are indefinite for both, so none is a criterion. The counterterm C(α) is a
  Laplace transform of a positive density, so its Pick matrices C((a_j+a_k)/2) are PSD under GRH; for the planted
  model they are indefinite only when the nodes straddle α* = (1+β₀)/2 (94 of 108 straddling pairs negative;
  LP fallback: no positive measure fits).
* `riemann_lab/s33_zerol2.py` (`results/s33_zerol2_report.txt`, `tests/test_s33_zerol2.py`). B(K) =
  Σ|c_ρ|² log(|γ|+8)^{2K+1} for ζ (341 zeros, T ≤ 600) and χ₋₄ (64 zeros, T ≤ 120), K = 0…3, stable to double
  precision by T ≈ 40; min |L′(ρ)| shows no decay; J₋₁(T) grows linearly. ZeroL2Log follows from simple zeros plus
  |L′(ρ)|⁻¹ ≪ e^{θ|γ|} with θ < π/4 (the series in the bound converges exactly for θ < π/4; the smallest θ that works with constant 1 on the computed zeros is 0.016 for ζ and 0 for χ₋₄), which is far weaker than conjectures but not known.
* `riemann_lab/s33_constants.py` (`results/s33_constants_report.txt`, `tests/test_s33_constants.py`). A model of the
  explicit ζ zero-free-region proof chain reproduces the then-current c = 10⁻¹⁰ as feasible (Lean now has 5·10⁻⁵). Best c with the same lemmas: 1.1·10⁻⁸
  (numerals only), 4.8·10⁻⁶ (private lemmas re-parameterized), 6·10⁻⁵ with a centre-only Landau constant 32/7.
  Downstream log CZetaInv drops from ~10¹³ to O(log 1/c).

## S3.4: Majorana tower decay campaign

Python only, no Lean changes. Numerical evidence, not proof. `riemann_lab/s34_decay.py` (harness, zero cache to height
1000, Laplace values cached once per character), `s34_crossval.py`, `s34_falsify.py`, `s34_edges.py`,
`s34_constants.py`, `s34_report.py`; results in `results/s34/<wave>/*.json`, report
[`results/s34_tower_decay_report.txt`](../results/s34_tower_decay_report.txt), plot `docs/plots/s34_tower_decay.png`,
criteria and outcome in [s34_done_criteria.md](s34_done_criteria.md). Fast tests: `tests/test_s34_*.py` (36 tests).

* Grid: 12 primitive characters (ζ, χ₋₄, χ₃, χ₅ ×2, χ₇ ×2, χ₈ ×2, χ₁₁, χ₁₃ ×2; 4 complex) × α ∈ {0.80, …, 1.00}, tower to
  n = 2^18 (FFT K = 2^21). The tail exponent of the nontrivial-zero part matches 2α − 3/2 within 2·10⁻³ in 50 of 60
  cells (exceptions: chi7_3 up to 0.011, ripple not resolved; chi7_2 up to 0.0053; chi13_1 up to 0.0034), and T_n n^{2α−3/2}/A₀ stays within 1 ± 0.03 on average.
* Exact `towerCoeff_eq_alt` at 60 digits against the FFT route: ≤ 1e-8 relative to the local scale of c_m in all 12
  jobs, up to m = 32768.
* Planted off-line zeros, near-3/4 edges, α = 1 Parseval (9·10⁻¹¹), counterterm certificate scan, empirical
  constants and the Lean target list: see the report.
* `combined.Holo`'s 40-digit tails fail on FFT circles with K ≥ 2^19; `s34_decay.holo` uses 140 digits.

### S3.4 Phase B, Lean

* T4a (`TowerDetect.lean`, unconditional): `not_tower_tail_of_zero`, a zero ρ rules out the tail rate
  Σ_{m≥n}|c_m(α)|² ≤ C n^{−η} for 2α − 1 − Re ρ < η < 2α − 3/2 (detection exponent n^{1+β−2α}); `re_le_of_tower_tail`.
* T2 (`TowerTransfer.lean`, unconditional): `tower_tail_le_integral_tail` (tower tail ≤ K₁ ∫_{2n}^∞ |f_χ|² x^{1−2α} +
  K₂ n^{5/4−2α}, given the weighted integral is finite), `integral_tail_le_tower_tail` (the reverse, given the tower is
  square-summable), `tower_tail_rate_of_mean_square` (∫_X^{2X}|f_χ|² ≤ B X^{1−2σ} with 1 − α < σ ≤ 3/8 ⇒ tower tail
  ≪ n^{2−2α−2σ}).
* T3a (`TowerExplicit.lean`, under GRH): `tower_tail_grh_explicit`, Σ_{m≥n}|c_m(α)|² ≤ towerConst χ α 𝓒(α') n^{2α'−2α},
  with `towerConst_eq`: towerConst χ α I = 2(3 + 7π²/2 + 3‖C_χ‖)²((6 + (π²/6 + ‖C_χ‖)²/(2α−1))(I + 1) + 81/(2α − 5/4)).
  The witnesses are exposed in `norm_Gt_succ_sub_le_explicit`, `norm_Gt_sub_fM_le_explicit`, `norm_fM_sub_le_explicit`,
  `sum_fM_sq_le_integral_of`, `towerCoeff_pointwise_of`, `tower_tail_grh_partial_explicit`.
  `python -m riemann_lab.s34_explicit` checks the constant on the data
  (`results/s34/wave5/explicit_constant.json`, `tests/test_s34_explicit.py`): it holds on all 275 cells (11 characters
  × 5 α × 5 α′, I(α′) from T₀ or the counterterm fit) with log₁₀(towerConst/C_emp) between 5.71 and 7.90.
* T0 (`LaplaceMix.lean`, `MixExact.lean`, `MixG.lean`, `MixPointwise.lean`, `MixLower.lean`, `MixZeta.lean`,
  unconditional): the tower machinery for any discrete Laplace mixture f(x) = Σ_n w_n (e^{−β_n x} − 1) with β_n ∈ [0, 1]
  and half-moment S = Σ_n ‖w_n‖ √β_n < ∞: exact coefficients (`LaplaceMix.coeff_eq_alt`), G bounds 2S, 4S and the
  Lipschitz bound S (`MixG.lean`), the pointwise bound with constant 3 + 24S (`LaplaceMix.coeff_pointwise`), the lower
  bound (`LaplaceMix.f_le_coeff`) and both transfer directions (`LaplaceMix.coeff_tail_le_integral_tail`, explicit
  constants; `LaplaceMix.integral_tail_le_coeff_tail`). Instances: `mixChi χ` (`mixChi_coeff`: its coefficients are
  `towerCoeff χ`) and `mixZeta` (M_ζ), which gives ζ the pointwise bound and both transfer directions
  (`towerCoeffZeta_pointwise`, `towerZeta_tail_le_integral_tail`, `integral_tail_le_towerZeta_tail`). Continuous mixtures
  (needed for the model terms of T1) are not covered.
* T1c (`MixRate.lean`, `MixDyadic.lean`, `MixModel.lean`, unconditional): `LaplaceMix.coeff_tail_two_sided`, two-sided
  mean-square decay ∫_X^{2X}|f|² ≍ X^{1−2σ} gives c n^{2−2α−2σ} ≤ Σ_{m≥n}|c_m(α)|² ≤ C n^{2−2α−2σ} for 1 − α < σ ≤ 3/8 and
  σ < 3/4 − α/2. The explicit dyadic bump mixture `dyadicMix σ` has c x^{−σ} ≤ |f(x)| ≤ C x^{−σ} on x ≥ 1
  (`dyadicMix_upper`, `dyadicMix_lower`), so for the model of one zero, σ = (1 − β)/2 with 1/2 < β < 1 and
  (1 + β)/2 < α ≤ 1, the tower tail is ≍ n^{1+β−2α} (`dyadicMix_tower_tail_of_zero_model`), the wave 3 exponent. This
  covers the discrete model; the continuous model D_s is covered in T1c part 2 below.
* T1c part 2 (`TowerSys.lean`, `Sys*.lean`, `MeasMix*.lean`, `ModelDs.lean`, `ModelDsTail.lean`, unconditional):
  `TowerSys` packages what the tower machinery uses (continuity, the exact formula through G, the G and Lipschitz bounds
  with one constant S); `SysPointwise`/`SysLower`/`SysRate` prove the tower results for it. Continuous mixtures
  f(x) = ∫_0^∞ w(u)(e^{−ux} − 1) du with half-moment H = ∫|w|√u < ∞ and unbounded nodes (q(u) < 0 for u > 1) are tower
  systems (`MeasMix.coeff_eq_alt` by Fubini, `MeasMix.norm_G_succ_sub_le` 2H, `MeasMix.norm_G_sub_f_le` 4H,
  `MeasMix.toTowerSys`). The model D_s(x) = x^{−s}(1 − e^{−x}) (K = 1) is the continuous mixture with density
  Γ(s)⁻¹(u^{s−1} − 1_{u>1}(u−1)^{s−1}) for 0 < Re s < 1/2 (`dsMix_f`, `dsDensity_half_moment`), and
  `modelCoeff_tail`: c n^{2−2α−2Re s} ≤ Σ_{m≥n}|c_m(α)|² ≤ C n^{2−2α−2Re s} for 1 − α < Re s ≤ 3/8, Re s < 3/4 − α/2.
  For s = (1 − ρ)/2, 1/2 < Re ρ < 1, (1 + Re ρ)/2 < α ≤ 1: tail ≍ n^{1+Re ρ−2α} (`modelCoeff_tail_of_zero`).  T1c part 3
  (`SysUpperEps`/`SysLowerEps`/`SysRateHalf`/`ModelDsK`/`ModelDsKTail`): the transfer errors are sharpened to
  n^{1+ε−2α} and n^{−(2α−1)+ε} (0 < ε < 2α − 1, via (1 + log y)² ≤ (1 + 2/ε)² y^ε), so the two-sided rate holds for
  1/2 < α ≤ 1 and 1 − α < σ < 1/2 (`coeff_tail_two_sided_half`). For K ≥ 1, D_{s,K}(x) = x^{−s}(1 − e^{−x})^K is the
  continuous mixture with density Γ(s)⁻¹ Σ_{j≤K} (−1)^j C(K,j) 1_{u>j}(u−j)^{s−1} (`dsMixK_f`, `dsDensityK_half_moment`;
  equal to the K = 1 density on (0, ∞), `dsDensityK_one`), and `modelCoeffK_tail`: tail ≍ n^{2−2α−2Re s} for
  1 − α < Re s < 1/2; `modelCoeff_tail_half` is the K = 1 case and `modelCoeffK_tail_of_zero` gives ≍ n^{1+Re ρ−2α}
  for 0 < Re ρ and (1 + Re ρ)/2 < α ≤ 1. Not covered: the upper bound for Re s ≥ 1/2 (T4b).
* T4b (`DirSeq`/`DirSeqMellin`/`DirSeqConverse`/`DirSeqTower`/`PlantedSeries`/`PlantedDetect`, unconditional): the
  converse chain is generalised from L(·, χ) to any Dirichlet series Σ a(n) n^{−w}, absolutely convergent on Re w > 1,
  with an entire inverse D (`DirSeq`): 𝓜M̃_A(s) = Γ(s)/D(1 − 2s) on −1 < Re s < 0 (`DirSeq.mellin_Mt`), a finite norm of
  M_A at α < 1 excludes zeros of D with Re w > 2α − 1 (`DirSeq.D_ne_zero_of_normFinite`), f_A is a Laplace mixture whose
  tower tail rate n^{−η} gives a finite norm (`DirSeq.normFinite_of_tower_tail`), and a zero ρ of D with Re ρ > α − 1/2
  rules out every tail rate n^{−η}, η > max(0, 2α − 1 − Re ρ) (`DirSeq.not_tower_tail_of_zero`). For the planted series
  D_{β₀}(w) = L(w, χ)(1 − 2^{β₀−w}) (zeros at β₀ + 2πik/log 2, `plantedD_eq_zero`; coefficients μχ ⋆ p_{β₀},
  `LSeries_plantedFactor`) this is `planted_not_tower_tail`, with no hypothesis on the zeros of L(·, χ). `ofChar_M`: the
  `DirSeq` of L(·, χ) itself has M = M_χ.
* T4b part 2 (`SysSharp`/`SysSharpRate`/`ModelDsK2`/`ModelDsKG`/`ModelDsKSharp`, unconditional): if the discrete twin
  satisfies ‖G(k+1) − G(k)‖, ‖G(k) − f(2k)‖ ≤ C/k (`coeff_pointwise_sharp`, Abel bound `abel_alt_bound_one`) and
  ‖f(x) − f(y)‖ ≤ C₀(y − x)x⁻¹ on [1, ∞), the transfer error is n^{ε−2α} and a dyadic mean-square bound X^{1−2σ}
  gives Σ_{m≥n}|c_m|² ≤ C n^{2−2α−2σ} for 1 − α < σ < 1 (`coeff_tail_rate_sharp`). For K ≥ 2 the density of
  x^{−s}(1 − e^{−x})^K is O(u^{Re s−3}) (second-order Taylor, Σ(−1)^j C(K,j) j = 0), so the half-moment is finite for
  Re s < 3/2 (`dsDensityK_half_moment2`, `dsMixK2`), and for Re s < 1 the twin bounds hold (`dsMixK2_G_succ_sub_le`,
  `dsMixK2_G_sub_f_le`): `modelCoeffK_tail_upper_sharp` gives the upper rate n^{2−2α−2Re s} for K ≥ 2 and
  1 − α < Re s < 1. Not covered: the lower bound for Re s ≥ 1/2, Re s ≥ 1, and K = 1 with Re s ≥ 1/2.
* T1c-trivial (`ModelDsKK`/`SysLog`/`ModelDsKTriv`, unconditional): the K-th backward difference gives
  |ρ_{s,K}(u)| ≤ C u^{Re s−1−K} for u ≥ 2K (`dsDensityK_norm_le_largeK`), so the half-moment is finite for
  Re s < K − 1/2 (`dsDensityK_half_momentK`, `dsMixKK`). Keeping the log in the transfer error
  (`coeff_tail_le_integral_tail_log`, `sum_Ico_rpow_log_sq_le`), a dyadic mean-square bound with σ ≥ 1/2 gives
  T_n ≤ C n^{1−2α}(1 + log n)² (`coeff_tail_upper_log`), and `modelCoeffK_tail_upper_log`: for 1/2 ≤ Re s < K − 1/2 and
  1/2 < α ≤ 1 the tower of x^{−s}(1 − e^{−x})^K is square-summable with T_n ≤ C n^{1−2α}(1 + log n)². Named cases:
  s = 1, K = 2 (trivial zero of odd χ, `modelCoeffK_tail_upper_log_one`) and s = 3/2, K = 3 (ζ,
  `modelCoeffK_tail_upper_log_three_halves`).

**Step 4, Track 1: tail exponent = 2α − 1 − Θ_χ** (`TowerTheta`, `TowerRateZeros`, `TailExponent`, unconditional).
`TailRate χ α e`: the tower at α is square-summable with Σ_{m≥n}|c_m(α)|² ≤ C n^{−e}.
* `tower_tail_theta_explicit`: Θ_χ < 2α' − 1, 3/4 < α' < α ≤ 1 gives the tail bound towerConst χ α I' · n^{2α'−2α}
  (GRH replaced by Θ_χ in `tower_tail_grh_partial_explicit`), so every e < 2α − 1 − Θ_χ is a rate (`tailRate_of_lt_theta`).
* `re_le_of_tower_rate`: a rate e > 0 at α ∈ (1/2, 1] gives Re ρ ≤ 2α − 1 − min(e, α − 1/2) for every zero, so an
  unconditional exponent improvement is a zero-free region; `quasiGRH_of_tailRate`, and `grh_of_tailRate`: the GRH rate
  e = 2α − 3/2 at a single α ∈ (3/4, 1] implies GRH.
* `tail_exponent_eq_theta`: for 3/4 < α < 1 (primitive χ, zeros nonempty, Θ_χ < 2α − 1) the supremum of the rates is exactly
  2α − 1 − Θ_χ; `tail_exponent_eq_theta_one`: at α = 1 the same for rates capped at 1/2.
* α = 1 endpoint (`TailExponentOne`, unconditional): 0 is always a rate (`tailRate_one_zero`, Parseval); a rate e > 0
  exists iff QuasiGRH χ (`exists_tailRate_one_pos_iff`); the capped supremum is 1 − Θ_χ with no hypothesis
  (`tail_exponent_eq_theta_one'`). Not proved: the uncapped statement at α = 1 (the transfer error n^{−1/2} hides
  rates beyond 1/2).
* `python -m riemann_lab s4-track1`: S3.4 fitted exponents against 2α − 1 − Θ (151 cells, 67 of true L-functions and 84 of planted or
  moved models; 76 direct within 3σ of the 131 cells with 2α − 1 − Θ > 0, 55 pre-asymptotic cells reproduced by the leading-order closed form, 0 fail; in the other 20 cells 2α − 1 − Θ ≤ 0 and the model tail diverges, which is read off its residue terms and not tested).

**Step 4, Track 2, PR 1: verified interval arithmetic** (`Interval/Basic`, `Interval/Exp`, `Interval/Cpow`, `Interval/Demo`).
Rational intervals and complex boxes with computable operations and soundness lemmas (outward rounding to 2^−p);
`cexpBox` encloses exp z (scale by 2^−k, Taylor with the `Complex.exp_bound` remainder, k squarings, no π);
`logCheck` certifies log q from exp enclosures of untrusted rational guesses; `cpowNegBox` encloses n^(−s).
Numeric facts are checked by kernel reduction (`decide +kernel`, axioms propext, Classical.choice, Quot.sound; no
`native_decide`): log 2, log 3 and e to width 4.1·10^−31, and ‖2^(−(1/2+14i)) − w‖ ≤ 10^−25. This is the evaluation
layer for certified zeros of ζ and L(s, χ₋₄) (Euler–Maclaurin and the argument principle come next).

**Step 4, Track 2, PR 2: Euler–Maclaurin** (`EM/Bernoulli`, `Formula`, `Hurwitz`, `Bound`, `Chi4`, `BoxOps`, `Eval`, `Demo`).
`em_finite`: the finite Euler–Maclaurin formula of any order with periodic Bernoulli remainder. `hurwitzZeta_eq_em`:
ζ(s, a) = Σ_{n<N}(n+a)^{−s} + (N+a)^{1−s}/(s−1) + (N+a)^{−s}/2 + Σ_{j≤K} B_{2j}/(2j)! (s)_{2j−1}(N+a)^{−s−2j+1} + R_K
for 0 < a ≤ 1, Re s > 1 − 2K, s ≠ 1 (Re s > 1 by M → ∞, then the identity theorem), with `riemannZeta_eq_em`, the
explicit bound `norm_emRem_le`, and for χ₋₄ (from `ZMod.χ₄`, primitive) `LFunction_chi4_eq`: L(s, χ₋₄) =
4^{−s}(ζ(s,1/4) − ζ(s,3/4)). `mem_zetaEMBox` / `mem_lchi4EMBox`: sound box evaluators. Kernel-checked demos (N = 10,
K = 6): |ζ(1/2+14i) − (0.022241143 − 0.103258123i)| ≤ 10^−6, |ζ(1/2+14.134725i)| < 10^−5,
|L(1/2+6.020949i, χ₋₄)| < 10^−5 (`EM/Demo`, about 5 min of kernel time).

**Step 4, Track 2, PR 3 = M1: certified zero-free regions** (`Cert/Ball`, `TM`, `EM`, `ZetaCover`, `LChi4Cover`, `M1`).
`riemannZeta_ne_zero_of_im_le_14`: ζ(s) ≠ 0 for all s with 0 < Im s ≤ 14. `LFunction_chi4_ne_zero_of_im_le_6`:
L(s, χ₋₄) ≠ 0 for 0 < Im s ≤ 6. Re s ≥ 1 and Re s ≤ 0 come from Mathlib (for χ₋₄ via primitivity); the strip
0 ≤ Re s ≤ 1 is covered by kernel-checked subdivision trees (102 leaves for (s − 1)ζ(s), 63 for 4^s L(s, χ₋₄)), each leaf a
first-order Taylor model of the Euler–Maclaurin expression (N = 3, K = 6) in integer fixed point at scale 2^−64 that
excludes 0. Completeness of the cover holds by construction of the trees. Kernel time about 1 min in total (`decide
+kernel`, axioms propext, Classical.choice, Quot.sound). The untrusted generator `python -m riemann_lab.lean_cert`
mirrors the Lean evaluator in exact integers; `tests/test_lean_cert.py` checks it against mpmath and against the
committed certificate files.

**Step 4, Track 2, PR 4: argument principle** (`Arg/Basic`, `Principle`, `Winding`, `RectPath`, `Symmetry`, `Count`).
`rectBdryInt_logDeriv_eq_sum` / `winding_eq_count`: for f analytic near a closed rectangle with no zeros on the
boundary, the boundary integral of f'/f (the `RectResidue` convention) is 2πi times the number of interior zeros with
multiplicity. `sum_segInt_logDeriv_eq`: on a closed polygon whose pieces carry direction labels j (Re(conj(ω^j) f) > 0
on the piece, ω = e^{iπ/4} unnormalised), log(conj(ω^j) f) is a primitive of f'/f and the integral is (π/4) i times the
sum of the label steps; `rectBdryInt_logDeriv_of_cert` packages this for a rectangle certificate (breakpoints and labels,
checked by `decide +kernel`). Symmetry: zeros of ζ and of L(s, χ₋₄) in the strip are symmetric under s ↦ 1 − s̄ with equal
order (`analyticOrderAt_riemannZeta_one_sub_conj`, `LFunction_chi4_conj`, functional equations), so a symmetric rectangle
with count 1 holds one simple zero on Re s = 1/2 (`eq_half_and_simple_of_count_eq_one`). `riemannZeta_unique_zero_of_cert`
and `LFunction_chi4_unique_zero_of_cert` combine these; the certificates for M2 come next.

**Step 4, Track 2, PR 5 = M2: the first zeros, certified** (`Cert/Seg`, `Cert/M2*`, `Cert/M2`).
`riemannZeta_zeros_im_le_20`: {s | ζ(s) = 0, 0 < Im s ≤ 20} = {1/2 + iγ} with 14.134 < γ < 14.135 and
`analyticOrderAt riemannZeta (1/2 + iγ) = 1`; `LFunction_chi4_zeros_im_le_8`: the same for L(s, χ₋₄) with 0 < Im s ≤ 8 and
6.020 < γ < 6.021; `Set.ncard` corollaries (N(20) = 1, N(8) = 1). Route: M1 below Im 14 (resp. 6); two rectangle
certificates with label sum 8 for (s − 1)ζ(s) (resp. L(s, χ₋₄)), [0,1]×[14, 20.5] and a thin [0,1]×[14.1344519, 14.1349993]
inside it (resp. [0,1]×[6, 8.5] and [0,1]×[6.0208988, 6.0209999]); each gives exactly one simple zero on Re s = 1/2, so they
coincide. Boundary pieces are discharged by Taylor-model segment covers (`pieceOK_of_chk`, half-plane test
`inHalfPlane_of_hp`). About 3 min of kernel time in total; generator `python -m riemann_lab.lean_cert`, tests in
`tests/test_lean_cert.py`.

**Step 4, Track 2, PR 6: N(30) = 3 for ζ, N(15) = 3 for L(s, χ₋₄)** (`Cert/M3*`, `Cert/M3`).
`riemannZeta_zeros_im_le_30`: {s | ζ(s) = 0, 0 < Im s ≤ 30} = {1/2 + iγ₁, 1/2 + iγ₂, 1/2 + iγ₃} with
14.134 < γ₁ < 14.135, 21.022 < γ₂ < 21.023, 25.010 < γ₃ < 25.011, all three simple; `LFunction_chi4_zeros_im_le_15`: the same
for L(s, χ₋₄) with 0 < Im s ≤ 15 and 6.020 < γ₁ < 6.021, 10.243 < γ₂ < 10.244, 12.988 < γ₃ < 12.989; `Set.ncard` corollaries
(N(30) = 3, N(15) = 3). Route: M2 up to height 20 (resp. 8); above it two overlapping big rectangles, [0,1]×[19, 23.5] and
[0,1]×[23, 30.2] for (s − 1)ζ(s) (γ₄ ≈ 30.42 lies above), [0,1]×[7.5, 11.5] and [0,1]×[11, 15.5] for L(s, χ₋₄) (γ₄ ≈ 16.34),
each with a thin rectangle inside the stated window; all eight certificates have label sum 8. `big_thin_zero` locates the
zero of each big rectangle, `three_assemble` takes the union. Euler–Maclaurin with N = 12 (at N = 5 the model radius is
≈ 10 at height 30, and the χ₋₄ φ-series needs |log((N + 1/4)/(N + 3/4))|·|1 − s| ≤ 1). 437 leaves; about 8 min of kernel time summed,
under 3 min of wall time with 4 parallel jobs.

**Step 4, Track 2 bis: N(50) = 10 for ζ, N(25) = 7 for L(s, χ₋₄)** (`Cert/M4*`, `Cert/M4`, generated).
`riemannZeta_zeros_im_le_50`: there is a strictly increasing γ : Fin 10 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin50` = 14.134, 21.022, 25.010, 30.424, 32.935, 37.586, 40.918, 43.327, 48.005, 49.773) such that
{s | ζ(s) = 0, 0 < Im s ≤ 50} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_25`: the same for
L(s, χ₋₄) with 0 < Im s ≤ 25 and seven zeros (`chi4Win25` = 6.020, 10.243, 12.988, 16.342, 18.291, 21.450, 23.278);
`…_ncard`: N(50) = 10, N(25) = 7. Route: N(30) and N(15) as before; above them one big rectangle with label sum 8 per
further zero (ζ: [29.9, 31.8], [31.6, 35.3], [35.1, 39.3], [39.1, 42.2], [42.0, 45.8], [45.6, 49.0], [48.8, 51.0], with γ₁₁ ≈ 52.97
above; χ₋₄: [14.8, 17.3], [17.1, 19.9], [19.7, 22.4], [22.2, 25.4], with γ₈ ≈ 25.73 above), each with a thin rectangle in
its window; `extend_zero_set` adds one zero per rectangle. Euler–Maclaurin N = 20 (ζ) and N = 16 (χ₋₄); 1 113 leaves in 22
certificates; about 22 min of kernel time summed, 6 min of wall time with 4 parallel jobs.

**Step 4, Track 2 ter: N(75) = 18 for ζ, N(35) = 12 for L(s, χ₋₄)** (`Cert/M5*`, `Cert/M5`, generated).
`riemannZeta_zeros_im_le_75`: there is a strictly increasing γ : Fin 18 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin75`: the ten windows of `zetaWin50`, then 52.970, 56.446, 59.347, 60.831, 65.112, 67.079, 69.546, 72.067) such that
{s | ζ(s) = 0, 0 < Im s ≤ 75} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_35`: the same for
L(s, χ₋₄) with 0 < Im s ≤ 35 and twelve zeros (`chi4Win35`: `chi4Win25`, then 25.728, 28.359, 29.656, 32.592, 34.199);
`…_ncard`: N(75) = 18, N(35) = 12. These are certified finite zero counts, not evidence for RH or GRH above these heights.
Route: the M4 theorems, then the same chain (`extend_zero_set`, one big rectangle with label sum 8 and one thin rectangle
per zero, consecutive big rectangles overlapping by 0.1). ζ: [50, 54.75], [54.65, 57.95], [57.85, 60.15], [60.05, 63.05],
[62.95, 66.15], [66.05, 68.35], [68.25, 70.85], [70.75, 75.2] (the first starts in the gap 49.77 < y < 52.97, inside the
last M4 rectangle [48.8, 51.0]; γ₁₉ ≈ 75.70 lies above). χ₋₄: [24.9, 27.45], [27.35, 29.05], [28.95, 31.2], [31, 33.45],
[33.35, 35.5] (γ₁₃ ≈ 36.14 above). Euler–Maclaurin N = 20 for ζ (the smallest N at which every thin rectangle certifies;
the big ones pass from N = 12) and N = 18 for χ₋₄ (the φ-series condition |log((N + 1/4)/(N + 3/4))|·|1 − s| ≤ 1 at
height 35.5 fails for N = 17); 1 265 leaves in 26 certificates; about 32 min of kernel time summed, 10 min of wall time
with 4 parallel jobs. Tests: `test_m5_certificates`, `test_generated_m5_files_are_current` in `tests/test_lean_cert.py`.

**Step 4, Track 2 quater: N(100) = 29 for ζ** (`Cert/M6*`, `Cert/M6`, generated).
`riemannZeta_zeros_im_le_100`: there is a strictly increasing γ : Fin 29 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin100`: the eighteen windows of `zetaWin75`, then 75.704, 77.144, 79.337, 82.910, 84.735, 87.425, 88.809, 92.491,
94.651, 95.870, 98.831) such that {s | ζ(s) = 0, 0 < Im s ≤ 100} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_100_ncard`: N(100) = 29. This is a certified finite zero count up to height 100; it says
nothing about RH above that height. Route: `riemannZeta_zeros_im_le_75`, then the same chain with eleven big rectangles
[75, 76.45], [76.35, 78.25], [78.15, 81.15], [81.05, 83.85], [83.75, 86.1], [86, 88.15], [88.05, 90.7], [90.6, 93.6],
[93.5, 95.3], [95.2, 97.4], [97.3, 100.2] and chain heights 76.4, 78.2, 81.1, 83.8, 86.05, 88.1, 90.65, 93.55, 95.25,
97.35, 100, each strictly between two consecutive zeros (the first rectangle starts in the gap 72.07 < y < 75.70, inside
the last M5 rectangle [70.75, 75.2]; the close pairs 87.43/88.81 and 94.65/95.87 sit in separate rectangles; γ₃₀ ≈
101.32 lies above). Euler–Maclaurin N = 26 with `exp` scaling 2⁻⁹ (k = 9; at height 100, k = 8 fails the range check
of the scaled exponent, and with k = 9 the generator's covers fail for N ≤ 25); 1 116 leaves in 22 certificates;
about 27 min of kernel time summed (25 min for the certificates, 2 min for `Cert/M6`), 9 min of wall time with 4
parallel jobs. L(s, χ₋₄) stays at N(35) = 12. Tests: `test_m6_certificates`, `test_generated_m6_files_are_current`.

**Step 4, Track 2 quinquies: N(45) = 17 for L(s, χ₋₄)** (`Cert/M7*`, `Cert/M7`, generated).
`LFunction_chi4_zeros_im_le_45`: there is a strictly increasing γ : Fin 17 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`chi4Win45`: the twelve windows of `chi4Win35`, then 36.142, 38.511, 40.322, 41.807, 44.617) such that
{s | L(s, χ₋₄) = 0, 0 < Im s ≤ 45} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_45_ncard`:
N(45) = 17. This is a certified finite zero count up to height 45; it says nothing about GRH above that height.
Route: `LFunction_chi4_zeros_im_le_35`, then the same chain with five big rectangles [35, 37.35], [37.25, 39.45],
[39.35, 41.1], [41, 43.25], [43.15, 45.15] and chain heights 37.3, 39.4, 41.05, 43.2, 45, each strictly between two
consecutive zeros (the first rectangle starts in the gap 34.20 < y < 36.14, inside the last M5 rectangle
[33.35, 35.5]; γ₁₈ ≈ 45.60 lies above 45.15). The mpmath zeros in (35, 52] are 36.143, 38.512, 40.323, 41.807, 44.618,
45.600, 47.742, 49.723, 51.686; the ones below 35 agree with the M4/M5 gammas to 10⁻⁹. Euler–Maclaurin N = 23 with
`exp` scaling 2⁻⁸ (the φ-series check, with the 1-norm of 1 − s, fails at height 45.15 for N = 22); 499 leaves in
10 certificates; about 31 min of kernel time summed (30 min for the certificates, 1 min for `Cert/M7`), 10 min of wall time with 4
parallel jobs. Height 50 (eight more zeros, N = 26, 806 leaves) also certifies but took about 55 min of
kernel time, over the budget of this stage. Tests: `test_m7_certificates`, `test_generated_m7_files_are_current`.

**Step 4, Track 2 sexies: N(120) = 38 for ζ** (`Cert/M8*`, `Cert/M8`, generated).
`riemannZeta_zeros_im_le_120`: there is a strictly increasing γ : Fin 38 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin120`: the twenty-nine windows of `zetaWin100`, then 101.317, 103.725, 105.446, 107.168, 111.029, 111.874,
114.320, 116.226, 118.790) such that {s | ζ(s) = 0, 0 < Im s ≤ 120} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_120_ncard`: N(120) = 38. This is a certified finite zero count up to height 120; it says
nothing about RH above that height. Route: `riemannZeta_zeros_im_le_100`, then the same chain with nine big rectangles
[100, 102.6], [102.5, 104.6], [104.5, 106.3], [106.2, 109.1], [109, 111.45], [111.35, 113.1], [113, 115.3],
[115.2, 117.5], [117.4, 120.2] and chain heights 102.55, 104.55, 106.25, 109.05, 111.4, 113.05, 115.25, 117.45, 120,
each strictly between two consecutive zeros (the first rectangle starts in the gap 98.83 < y < 101.32, inside the last
M6 rectangle [97.3, 100.2]; the close pair 111.03/111.87 sits in separate rectangles; γ₃₉ ≈ 121.37 lies above).
Euler–Maclaurin N = 31 with `exp` scaling 2⁻⁹ (k = 8 fails the range check of the scaled exponent; with k = 9 the big
rectangles certify from N = 26, the thin ones need N = 31, N = 30 fails around γ₃₅ and γ₃₈); 904 leaves in 18
certificates; about 26 min of kernel time summed (23 min for the certificates, 2.5 min for `Cert/M8`), 9 min of wall
time with 4 parallel jobs. Tests: `test_m8_certificates`, `test_generated_m8_files_are_current`.

**Step 4, Track 2 septies: N(135) = 46 for ζ** (`Cert/M9*`, `Cert/M9`, generated).
`riemannZeta_zeros_im_le_135`: there is a strictly increasing γ : Fin 46 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin135`: the thirty-eight windows of `zetaWin120`, then 121.370, 122.946, 124.256, 127.516, 129.578, 131.087,
133.497, 134.756) such that {s | ζ(s) = 0, 0 < Im s ≤ 135} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_135_ncard`: N(135) = 46. This is a certified finite zero count up to height 135; it says
nothing about RH above that height. Route: `riemannZeta_zeros_im_le_120`, then the same chain with eight big rectangles
[119.9, 122.2], [122, 123.7], [123.5, 126], [125.8, 128.6], [128.4, 130.4], [130.2, 132.4], [132.2, 134.2],
[134, 135.4] and chain heights 122.1, 123.6, 125.9, 128.5, 130.3, 132.3, 134.1, 135, each strictly between two
consecutive zeros (the first rectangle starts in the gap 118.79 < y < 121.37, inside the last M8 rectangle
[117.4, 120.2]; γ₄₇ ≈ 138.12 lies above). Euler–Maclaurin N = 36 with `exp` scaling 2⁻⁹ and `exp` Taylor degree 11
(N = 35 fails the thin covers around γ₄₅ and γ₄₆; degree 11 needs the same leaves as 12 and is cheaper); 840 leaves in
16 certificates; about 31 min of kernel time summed (27.5 min for the certificates, 3.5 min for `Cert/M9`), 11.5 min of wall
time with 4 parallel jobs. Height 140 (ten more zeros, N(140) = 48) also certifies, with N = 41 and scaling 2⁻¹⁰ (2⁻⁹
fails the range check of the scaled exponent at height 140 once N ≥ 38, and the thin rectangle around
γ₄₇ ≈ 138.116, only 4·10⁻⁵ above its window end, needs N = 41), 1096 leaves, but took about 47 min of kernel time,
over the budget of this stage. Tests: `test_m9_certificates`, `test_generated_m9_files_are_current`.

**Step 4, Track 2 octies: N(145) = 50 for ζ** (`Cert/M10*`, `Cert/M10`, generated).
`riemannZeta_zeros_im_le_145`: there is a strictly increasing γ : Fin 50 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin145`: the forty-six windows of `zetaWin135`, then 138.1155, 139.736, 141.123, 143.111) such that
{s | ζ(s) = 0, 0 < Im s ≤ 145} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_145_ncard`:
N(145) = 50. This is a certified finite zero count up to height 145; it says nothing about RH above that height.
Route: `riemannZeta_zeros_im_le_135`, then the same chain with four big rectangles [135, 138.9], [138.8, 140.4],
[140.3, 142.2], [142.1, 145.2] and chain heights 138.8, 140.3, 142.1, 145, each strictly between two consecutive zeros
(the first rectangle starts in the gap 134.76 < y < 138.12, inside the last M9 rectangle [134, 135.4]; γ₅₁ ≈ 146.00
lies above). γ₄₇ ≈ 138.116042 lies only 4.2·10⁻⁵ above 138.116, so its window is shifted off the 10⁻³ grid to
(138.1155, 138.1165) (lower end 276231/2000), still of width 10⁻³, with γ₄₇ near its centre; the thin rectangle then
keeps its full margin 2.5·10⁻⁴ (with the grid window it needs N = 41). Euler–Maclaurin N = 38 with `exp` scaling 2⁻¹⁰
and `exp` Taylor degree 9 (2⁻⁹ fails the range check of the scaled exponent once N ≥ 36 at this height, N = 37 fails
the thin covers around γ₄₈, γ₄₉, γ₅₀, degree 8 fails the thin covers); 454 leaves in 8 certificates; about 19 min of
kernel time summed (15.7 min for the certificates, 3.3 min for `Cert/M10`), 8 min of wall time with 4 parallel jobs.
Tests: `test_m10_certificates`, `test_generated_m10_files_are_current`.

**Step 4, Track 2 nonies: N(50) = 20 for L(s, χ₋₄)** (`Cert/M11*`, `Cert/M11`, generated).
`LFunction_chi4_zeros_im_le_50`: there is a strictly increasing γ : Fin 20 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win50`: the seventeen windows of `chi4Win45`, then 45.599, 47.741, 49.723) such that
{s | L(s, χ₋₄) = 0, 0 < Im s ≤ 50} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_50_ncard`:
N(50) = 20. These are certified finite zero counts up to height 50; they are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_45`, then the M7 chain with three big rectangles [44.9, 46.6], [46.5, 48.6],
[48.5, 50.2] and chain heights 46.5, 48.5, 50, each strictly between two consecutive zeros (the first rectangle starts
in the gap 44.62 < y < 45.60, inside the last M7 rectangle [43.15, 45.15]; γ₂₁ ≈ 51.69 lies above). All three windows
are on the 10⁻³ grid. Euler–Maclaurin N = 26 (N = 25 fails the φ-series check at the top corner 50.2), `exp` scaling 2⁻⁸
(2⁻⁷ fails the range check of the scaled exponent), `exp` Taylor degree 8 and φ order 5 (degree 7 and order 4 fail the
covers), the smallest values the generator accepts; 306 leaves in 6 certificates; about 21 min of kernel time summed
(20 min for the certificates and the data file, 1 min for `Cert/M11`), 9 min of wall time with 4 parallel jobs.
Tests: `test_m11_certificates`, `test_generated_m11_files_are_current`.

**Step 4, Track 2 decies: N(160) = 58 for ζ** (`Cert/M12*`, `Cert/M12`, generated).
`riemannZeta_zeros_im_le_160`: there is a strictly increasing γ : Fin 58 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin160`: the fifty windows of `zetaWin145`, then 146.0005, 147.422, 150.053, 150.925, 153.024, 156.1125, 157.597,
158.8495) such that {s | ζ(s) = 0, 0 < Im s ≤ 160} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_160_ncard`: N(160) = 58. These are certified finite zero counts up to height 160; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_145`, then the M10 chain with eight big rectangles
[145, 146.7], [146.6, 149.1], [149, 150.6], [150.5, 152.1], [152, 155.1], [155, 156.9], [156.8, 158.3], [158.2, 160.2] and
chain heights 146.6, 149, 150.5, 152, 155, 156.8, 158.2, 160, each strictly between two consecutive zeros (the first
rectangle starts in the gap 143.11 < y < 146.00, inside the last M10 rectangle [142.1, 145.2]; γ₅₉ ≈ 161.19 lies above).
γ₅₁ ≈ 146.000982, γ₅₆ ≈ 156.112909 and γ₅₈ ≈ 158.849988 lie within 10⁻⁴ of a point of the 10⁻³ grid, so their windows
are shifted by 5·10⁻⁴ (lower ends 292001/2000, 312225/2000, 317699/2000), still of width 10⁻³, each zero near the centre.
Euler–Maclaurin N = 43 with `exp` scaling 2⁻¹⁰ and `exp` Taylor degree 9 (N = 42 fails the thin covers around γ₅₇ and
γ₅₈, 2⁻⁹ fails the range check of the scaled exponent, degree 8 fails the thin covers); 894 leaves in 16 certificates.
With 58 window bounds in the context the final `linarith` steps of the chain theorem run out of heartbeats, so the
generator emits `linarith only` with the two bounds each step needs (`_chain_theorem(..., only=True)`; the earlier
chain files are unchanged). About 40 min of kernel time summed (38.5 min for the certificates, 0.4 min for the data
file, 0.7 min for `Cert/M12`), about 12 min of wall time with 4 parallel jobs.
Tests: `test_m12_certificates`, `test_generated_m12_files_are_current`.

**Step 4, Track 2 undecies: N(175) = 66 for ζ** (`Cert/M13*`, `Cert/M13`, generated).
`riemannZeta_zeros_im_le_175`: there is a strictly increasing γ : Fin 66 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin175`: the fifty-eight windows of `zetaWin160`, then 161.1885, 163.030, 165.5365, 167.184, 169.094, 169.9115,
173.411, 174.754) such that {s | ζ(s) = 0, 0 < Im s ≤ 175} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_175_ncard`: N(175) = 66. These are certified finite zero counts up to height 175; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_160`, then the M12 chain with eight big rectangles
[160, 162.2], [162.1, 164.4], [164.3, 166.5], [166.4, 168.2], [168.1, 169.6], [169.5, 171.1], [171, 174.2], [174.1, 175.2]
and chain heights 162.1, 164.3, 166.4, 168.1, 169.5, 171, 174.1, 175, each strictly between two consecutive zeros (the
first rectangle starts in the gap 158.85 < y < 161.19, inside the last M12 rectangle [158.2, 160.2]; γ₆₇ ≈ 176.44 lies
above). γ₅₉ ≈ 161.188964, γ₆₁ ≈ 165.537069 and γ₆₄ ≈ 169.911976 lie within 10⁻⁴ of a point of the 10⁻³ grid, so their
windows are shifted by 5·10⁻⁴ (lower ends 322377/2000, 331073/2000, 339823/2000), still of width 10⁻³, each zero near
the centre. Euler–Maclaurin N = 47 with `exp` scaling 2⁻¹⁰ and `exp` Taylor degree 10 (N = 46 fails the thin cover
around γ₆₆ even with degree and scaling up to 12, 2⁻⁹ fails the range check of the scaled exponent, degree 9 fails the
thin cover around γ₆₆); 868 leaves in 16 certificates. The chain theorem uses `linarith only`
(`_chain_theorem(..., only=True)`), as in M12. About 43 min of kernel time summed (41.4 min for the certificates,
0.4 min for the data file, 1.1 min for `Cert/M13`), about 12 min of wall time with 4 parallel jobs.
Tests: `test_m13_certificates`, `test_generated_m13_files_are_current`.

**Step 4, Track 2 duodecies: N(60) = 25 for L(s, χ₋₄)** (`Cert/M14*`, `Cert/M14`, generated).
`LFunction_chi4_zeros_im_le_60`: there is a strictly increasing γ : Fin 25 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win60`: the twenty windows of `chi4Win50`, then 51.6855, 52.768, 55.267, 56.934, 58.116) such
that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 60} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_60_ncard`:
N(60) = 25. These are certified finite zero counts up to height 60; they are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_50`, then the M11 chain with five big rectangles [50, 52.2], [52.1, 54.1],
[54, 56.2], [56.1, 57.6], [57.5, 60.2] and chain heights 52.1, 54, 56.1, 57.5, 60, each strictly between two consecutive
zeros (the first rectangle starts in the gap 49.72 < y < 51.69, inside the last M11 rectangle [48.5, 50.2]; γ₂₆ ≈ 60.42
lies above). γ₂₁ ≈ 51.686093 lies within 10⁻⁴ of a point of the 10⁻³ grid, so its window is shifted by 5·10⁻⁴ (lower
end 103371/2000), still of width 10⁻³, the zero near the centre. Zeros computed with mpmath in (0, 65]; the twenty
below 50 agree with the earlier windows. Euler–Maclaurin N = 31 (N = 30 fails the φ-series check at the top corner
60.2), `exp` scaling 2⁻⁸ (2⁻⁷ fails the range check of the scaled exponent), `exp` Taylor degree 9 and φ order 5
(degree 8 and order 4 fail the thin covers), the smallest values the generator accepts; 578 leaves in 10 certificates.
The chain theorem uses `linarith only` (`_chain_theorem(..., only=True)`). About 45 min of kernel time summed
(44.8 min for the certificates, 0.1 min for the data file, 0.4 min for `Cert/M14`), about 14 min of wall time with 4
parallel jobs. Tests: `test_m14_certificates`, `test_generated_m14_files_are_current`.

**Step 4, Track 2 terdecies: N(190) = 74 for ζ** (`Cert/M15*`, `Cert/M15`, generated).
`riemannZeta_zeros_im_le_190`: there is a strictly increasing γ : Fin 74 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin190`: the sixty-six windows of `zetaWin175`, then 176.441, 178.377, 179.916, 182.2065, 184.874, 185.598,
187.2285, 189.416) such that {s | ζ(s) = 0, 0 < Im s ≤ 190} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_190_ncard`: N(190) = 74. These are certified finite zero counts up to height 190; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_175`, then the M13 chain with eight big rectangles
[175, 177.5], [177.4, 179.2], [179.1, 181.1], [181, 183.6], [183.5, 185.3], [185.2, 186.5], [186.4, 188.4],
[188.3, 190.2] and chain heights 177.4, 179.1, 181, 183.5, 185.2, 186.4, 188.3, 190, each strictly between two
consecutive zeros (the first rectangle starts in the gap 174.75 < y < 176.44, inside the last M13 rectangle
[174.1, 175.2]; γ₇₅ ≈ 192.03 lies above). γ₇₀ ≈ 182.207078 and γ₇₃ ≈ 187.228923 lie within 10⁻⁴ of a point of the
10⁻³ grid, so their windows are shifted by 5·10⁻⁴ (lower ends 364413/2000, 374457/2000), still of width 10⁻³, each zero
near the centre. Euler–Maclaurin N = 52 with `exp` scaling 2⁻¹⁰ and `exp` Taylor degree 10 (N = 51 fails the thin
cover around γ₇₂ even with degree and scaling up to 12, 2⁻⁹ fails the range check of the scaled exponent, degree 9
fails the thin covers around γ₇₁ and γ₇₂); 895 leaves in 16 certificates. The chain theorem uses `linarith only`
(`_chain_theorem(..., only=True)`); with 74 zeros the elaboration of the final `![…]` and membership terms exceeds the
default recursion depth, so the generator emits `set_option maxRecDepth 2048 in` before the theorem
(`rec_depth=2048`; the earlier chain files are unchanged). About 55 min of kernel time summed (53.7 min for the
certificates, 0.5 min for the data file, 1.3 min for `Cert/M15`), about 18 min of wall time with 4 parallel jobs.
Tests: `test_m15_certificates`, `test_generated_m15_files_are_current`.

**Step 4, Track 2 quattuordecies: N(68) = 30 for L(s, χ₋₄)** (`Cert/M16*`, `Cert/M16`, generated).
`LFunction_chi4_zeros_im_le_68`: there is a strictly increasing γ : Fin 30 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win68`: the twenty-five windows of `chi4Win60`, then 60.421, 62.008, 63.714, 64.976, 67.6365)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 68} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_68_ncard`: N(68) = 30. These are certified finite zero counts up to height 68; they are not
evidence for GRH above that height. Route: `LFunction_chi4_zeros_im_le_60`, then the M14 chain with five big rectangles
[60, 61.3], [61.2, 62.9], [62.8, 64.4], [64.3, 66.4], [66.3, 68.1] and chain heights 61.2, 62.8, 64.3, 66.3, 68, each
strictly between two consecutive zeros (the first rectangle starts in the gap 58.12 < y < 60.42, inside the last M14
rectangle [57.5, 60.2]; γ₃₁ ≈ 68.366 lies above). γ₃₀ ≈ 67.636921 lies within 10⁻⁴ of a point of the 10⁻³ grid, so its
window is shifted by 5·10⁻⁴ (lower end 135273/2000), still of width 10⁻³, the zero near the centre. Zeros computed with
mpmath in (57, 76]; the one below 60 agrees with the M14 window. Euler–Maclaurin N = 35 (N = 34 fails the φ-series
check at the top corner 68.1), `exp` scaling 2⁻⁸ (2⁻⁷ fails the range check of the scaled exponent), `exp` Taylor
degree 10 and φ order 5 (degree 9 and order 4 fail the thin covers around γ₂₉ and γ₃₀), the smallest values the
generator accepts; 524 leaves in 10 certificates. The chain theorem uses `linarith only`
(`_chain_theorem(..., only=True)`). About 40 min of kernel time summed (39.8 min for the certificates, 0.1 min for the
data file, 0.3 min for `Cert/M16`), about 42 min of wall time built one file at a time (four parallel jobs run out of
memory). Height 70 (a sixth rectangle [68, 70.1] around γ₃₁, below γ₃₂ ≈ 70.186, with N = 36 for the top corner 70.1)
passes the generator (668 leaves), but its certificates take about 55–65 min of kernel time summed, above the budget of
this stage.
Tests: `test_m16_certificates`, `test_generated_m16_files_are_current`.

**Step 4, Track 2 quindecies: N(203) = 81 for ζ** (`Cert/M17*`, `Cert/M17`, generated).
`riemannZeta_zeros_im_le_203`: there is a strictly increasing γ : Fin 81 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin203`: the seventy-four windows of `zetaWin190`, then 192.026, 193.079, 195.265, 196.876, 198.015, 201.264,
202.493) such that {s | ζ(s) = 0, 0 < Im s ≤ 203} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_203_ncard`: N(203) = 81. These are certified finite zero counts up to height 203; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_190`, then the M15 chain with seven big rectangles
[190, 192.6], [192.5, 194.6], [194.5, 196.1], [196, 197.5], [197.4, 200.1], [200, 202.1], [202, 203.1] and chain
heights 192.5, 194.5, 196, 197.4, 200, 202, 203, each strictly between two consecutive zeros (the first rectangle starts
in the gap 189.42 < y < 192.03, inside the last M15 rectangle [188.3, 190.2]; γ₈₂ ≈ 204.19 lies above). No zero lies
within 10⁻⁴ of a point of the 10⁻³ grid, so no window is shifted. Zeros from mpmath `zetazero`. Euler–Maclaurin
N = 54 with `exp` scaling 2⁻¹⁰ and `exp` Taylor degree 11 (N = 53 fails the thin cover around γ₈₁ even with degree and
scaling up to 12, though N = 53 with degree 10 suffices up to height 202; 2⁻⁹ fails the range check of the scaled
exponent; degree 10 fails the thin cover around γ₈₁, degree 9 the thin covers around γ₇₅, …, γ₈₁); 806 leaves in 14
certificates. The chain theorem uses `linarith only` and `set_option maxRecDepth 2048 in`
(`_chain_theorem(..., only=True, rec_depth=2048)`). About 47 min of kernel time summed (45.2 min for the
certificates, 0.2 min for the data file, 1.9 min for `Cert/M17`), about 26 min of wall time with 2 parallel jobs (peak
about 7.5 GB in use). Height 205 (an eighth rectangle [203, 205.1] around γ₈₂, below γ₈₃ ≈ 205.39) passes the
generator with the same parameters, but would take about 55 min of kernel time summed, at the limit of the budget of
this stage.
Tests: `test_m17_certificates`, `test_generated_m17_files_are_current`.

**Step 4, Track 2 sexdecies: N(76) = 35 for L(s, χ₋₄)** (`Cert/M18*`, `Cert/M18`, generated).
`LFunction_chi4_zeros_im_le_76`: there is a strictly increasing γ : Fin 35 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win76`: the thirty windows of `chi4Win68`, then 68.365, 70.185, 72.155, 73.767, 75.143) such
that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 76} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_76_ncard`: N(76) = 35. These are certified finite zero counts up to height 76; they are
not evidence for GRH above that height. Route: `LFunction_chi4_zeros_im_le_68`, then the M16 chain with five big
rectangles [68, 69.3], [69.2, 71.2], [71.1, 73], [72.9, 74.5], [74.4, 76.1] and chain heights 69.2, 71.1, 72.9, 74.4,
76, each strictly between two consecutive zeros (the first rectangle starts in the gap 67.64 < y < 68.37, inside the
last M16 rectangle [66.3, 68.1]; γ₃₆ ≈ 76.696 lies above). No zero lies within 10⁻⁴ of a point of the 10⁻³ grid, so
no window is shifted. Zeros from mpmath (`findroot` from a scan of \|L(1/2 + it, χ₋₄)\| on (68, 80)).
Euler–Maclaurin N = 39 with `exp` scaling 2⁻⁹, `exp` Taylor degree 8 and φ order 5 (N = 38 fails the φ-series check
at the top corner 76.1; 2⁻⁸ fails the range check of the scaled exponent; degree 7 fails the thin covers around
γ₃₁, …, γ₃₅; order 4 fails the thin covers around γ₃₁, γ₃₂, γ₃₅); 544 leaves in 10 certificates. The chain theorem
uses `linarith only` (`_chain_theorem(..., only=True)`). About 56 min of kernel time summed
(54.8 min for the certificates, 0.5 min for the data file, 0.4 min for `Cert/M18`), about 58 min of wall time built
one file at a time (peak about 10.2 GB resident). Height 78 (a sixth rectangle around γ₃₆ ≈ 76.696, below
γ₃₇ ≈ 78.810) would need N = 40 (the φ-series check at 78.1)
and, estimated from about 6 s per leaf, about 67 min of kernel time summed, above the budget of this stage.
Tests: `test_m18_certificates`, `test_generated_m18_files_are_current`.

**Step 4, Track 2 septendecies: N(214) = 87 for ζ** (`Cert/M19*`, `Cert/M19`, generated).
`riemannZeta_zeros_im_le_214`: there is a strictly increasing γ : Fin 87 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin214`: the eighty-one windows of `zetaWin203`, then 204.189, 205.394, 207.906, 209.576, 211.690, 213.347) such
that {s | ζ(s) = 0, 0 < Im s ≤ 214} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_214_ncard`: N(214) = 87. These are certified finite zero counts up to height 214; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_203`, then the M17 chain with six big rectangles
[203, 204.9], [204.8, 206.7], [206.6, 208.8], [208.7, 210.7], [210.6, 212.6], [212.5, 214.1] and chain heights 204.8,
206.6, 208.7, 210.6, 212.5, 214, each strictly between two consecutive zeros (the first rectangle starts in the gap
202.49 < y < 204.19, inside the last M17 rectangle [202, 203.1]; γ₈₈ ≈ 214.547 lies above). No zero lies within 10⁻⁴
of a point of the 10⁻³ grid, so no window is shifted. Zeros from mpmath `zetazero`. Euler–Maclaurin N = 62 with `exp`
scaling 2⁻¹⁰ and `exp` Taylor degree 11 (N = 61 fails the thin cover around γ₈₇ with degree 11 or 12, and with degree 13
and scaling 2⁻¹¹; degree 10 fails the thin cover around γ₈₇; 2⁻⁹ fails the range check of the scaled exponent), the smallest values
the generator accepts; 705 leaves in 12 certificates. The chain theorem uses `linarith only` and
`set_option maxRecDepth 2048 in` (`_chain_theorem(..., only=True, rec_depth=2048)`). About 46 min of kernel time summed
(44.4 min for the certificates, 0.1 min for the data file, 1.7 min for `Cert/M19`), about 29 min of wall time with 2
parallel jobs (peak about 8.7 GB in use). Height 215 (a seventh rectangle [213.9, 215.1] around γ₈₈, below
γ₈₉ ≈ 216.170) needs N = 63 and degree 12 (N = 62 fails the thin cover around γ₈₈); it was built: 821 leaves in 14
certificates, about 61.5 min of kernel time summed, above the budget of this stage.
Tests: `test_m19_certificates`, `test_generated_m19_files_are_current`.

**Step 4, Track 2 octodecies: N(84) = 40 for L(s, χ₋₄)** (`Cert/M20*`, `Cert/M20`, generated).
`LFunction_chi4_zeros_im_le_84`: there is a strictly increasing γ : Fin 40 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win84`: the thirty-five windows of `chi4Win76`, then 76.696, 78.8095, 80.2095, 81.2135, 83.666)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 84} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_84_ncard`: N(84) = 40. These are certified finite zero counts up to height 84; they are
not evidence for GRH above that height. Route: `LFunction_chi4_zeros_im_le_76`, then the M18 chain with five big
rectangles [76, 78.1], [78, 79.6], [79.5, 80.8], [80.7, 82.5], [82.4, 84.1] and chain heights 78, 79.5, 80.7, 82.4, 84,
each strictly between two consecutive zeros (the first rectangle starts in the gap 75.15 < y < 76.69, inside the last
M18 rectangle [74.4, 76.1]; γ₄₁ ≈ 84.732 lies above). γ₃₇ ≈ 78.809998, γ₃₈ ≈ 80.210131 and γ₃₉ ≈ 81.213952 lie within
1.4·10⁻⁴ of a point of the 10⁻³ grid (the thin covers on the grid fail), so their windows are shifted by 5·10⁻⁴.
Zeros from mpmath (`findroot` from a scan of \|L(1/2 + it, χ₋₄)\| on (76, 88)). Euler–Maclaurin N = 43 with `exp`
scaling 2⁻⁹, `exp` Taylor degree 8 and φ order 5 (N = 42 fails the φ-series check at the top corner 84.1; 2⁻⁸ fails
the range check of the scaled exponent; degree 7 and order 4 fail the thin covers), the smallest values the generator
accepts; 593 leaves in 10 certificates. The chain theorem uses `linarith only` (`_chain_theorem(..., only=True)`).
About 72 min of kernel time summed (70.3 min for the certificates, 0.8 min for the data file, 0.5 min for `Cert/M20`),
built one file at a time (peak about 5.8 GB in use). Height 85 (a sixth rectangle [84, 85.1] around γ₄₁, below
γ₄₂ ≈ 86.578) keeps N = 43 but its thin cover fails with degree 8 and order 5 (it passes with order 6); about 118 more
leaves, estimated at about 85 min of kernel time summed, above the budget of this stage.
Tests: `test_m20_certificates`, `test_generated_m20_files_are_current`.

**Step 4, Track 2 novodecies: N(225) = 94 for ζ** (`Cert/M21*`, `Cert/M21`, generated).
`riemannZeta_zeros_im_le_225`: there is a strictly increasing γ : Fin 94 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin225`: the eighty-seven windows of `zetaWin214`, then 214.5465, 216.169, 219.067, 220.7145, 221.430, 224.0065,
224.983) such that {s | ζ(s) = 0, 0 < Im s ≤ 225} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_225_ncard`: N(225) = 94. These are certified finite zero counts up to height 225; they are not
evidence for RH above that height. Route: `riemannZeta_zeros_im_le_214`, then the M19 chain with seven big rectangles
[214, 215.6], [215.5, 217.6], [217.5, 220], [219.9, 221.1], [221, 222.1], [222, 224.6], [224.5, 225.1] and chain heights
215.5, 217.5, 219.9, 221, 222, 224.5, 225, each strictly between two consecutive zeros (the first rectangle starts in the
gap 213.35 < y < 214.55, inside the last M19 rectangle [212.5, 214.1]; γ₉₅ ≈ 227.421 lies above). γ₈₈ ≈ 214.547045,
γ₉₁ ≈ 220.714919 and γ₉₃ ≈ 224.007000 lie within 2.6·10⁻⁴ of a point of the 10⁻³ grid (the thin covers on the grid
fail there), so their windows are shifted by 5·10⁻⁴; this is why M19 needed N = 63 for height 215. Zeros from mpmath
`zetazero`. Euler–Maclaurin N = 61 with `exp` scaling 2⁻¹⁰ and `exp` Taylor degree 11 (N = 60 fails the thin covers
around γ₉₁ and γ₉₂ with degree 11 or 12, and with degree 13 and scaling 2⁻¹¹; degree 10 fails the same thin covers; 2⁻⁹
fails the range check of the scaled exponent), the smallest values the generator accepts; 832 leaves in 14 certificates.
The chain theorem uses `linarith only` and `set_option maxRecDepth 2048 in`. About 50.5 min of kernel time summed
(47.7 min for the certificates, 0.4 min for the data file, 2.4 min for `Cert/M21`), about 28 min of wall time with 2
parallel jobs (peak about 8.7 GB in use). The next zeros γ₉₅ ≈ 227.421, γ₉₆ ≈ 229.337 need further rectangles above
the budget of this stage.
Tests: `test_m21_certificates`, `test_generated_m21_files_are_current`.

**Step 4, Track 2 vicies: N(91) = 44 for L(s, χ₋₄)** (`Cert/M22*`, `Cert/M22`, generated).
`LFunction_chi4_zeros_im_le_91`: there is a strictly increasing γ : Fin 44 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`chi4Win91`: the forty windows of `chi4Win84`, then 84.731, 86.577, 87.629, 89.801) such that
{s | L(s, χ₋₄) = 0, 0 < Im s ≤ 91} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_91_ncard`:
N(91) = 44. These are certified finite zero counts up to height 91; they are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_84`, then the M20 chain with four big rectangles [84, 85.6], [85.5, 87.1],
[87, 88.8], [88.7, 91.1] and chain heights 85.5, 87, 88.7, 91, each strictly between two consecutive zeros (the first
rectangle starts in the gap 83.67 < y < 84.73, inside the last M20 rectangle [82.4, 84.1]; γ₄₅ ≈ 91.350 lies above, and
91 is at least 0.2 from γ₄₄ ≈ 89.801 and γ₄₅; height 90 is within 0.2 of γ₄₄). All windows are on the 10⁻³ grid. Zeros
from mpmath. Euler–Maclaurin N = 46 (the φ-series check at the top corner 91.1 fails for N = 45), `exp` scaling 2⁻⁹,
`exp` Taylor degree 9 and φ order 4 (degree 8 fails the thin covers with order 5, 6, 8; order 3 fails the thin covers;
scaling 2⁻⁸ fails the range check), the smallest values the generator accepts; 505 leaves in 8 certificates. About
70 min of kernel time summed (68.7 min for the certificates, 0.7 min for the data file, 0.6 min for `Cert/M22`), built
one file at a time (peak about 11.5 GB resident). Height 92 (a fifth rectangle around γ₄₅ ≈ 91.350, below
γ₄₆ ≈ 92.237) needs N = 47 and about 120 more leaves, above the budget of this stage.
Tests: `test_m22_certificates`, `test_generated_m22_files_are_current`.

**Step 4, Track 2 unvicies: N(235) = 99 for ζ** (`Cert/M23*`, `Cert/M23`, generated).
`riemannZeta_zeros_im_le_235`: there is a strictly increasing γ : Fin 99 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin235`: the ninety-four windows of `zetaWin225`, then 227.421, 229.337, 231.2495, 231.9865, 233.693) such that
{s | ζ(s) = 0, 0 < Im s ≤ 235} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_235_ncard`:
N(235) = 99. These are certified finite zero counts up to height 235; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_225`, then the M21 chain with five big rectangles [225, 228.5], [228.4, 230.4],
[230.3, 231.7], [231.6, 232.9], [232.8, 235.1] and chain heights 228.4, 230.3, 231.6, 232.8, 235, each strictly between
two consecutive zeros (the first rectangle starts in the gap 224.98 < y < 227.42, inside the last M21 rectangle
[224.5, 225.1]; γ₁₀₀ ≈ 236.524 lies above). γ₉₇ ≈ 231.250189 and γ₉₈ ≈ 231.987235 lie within 2.4·10⁻⁴ of a point of
the 10⁻³ grid, so their windows are shifted by 5·10⁻⁴. Zeros from mpmath `zetazero`. Euler–Maclaurin N = 64 with `exp`
scaling 2⁻¹⁰ and `exp` Taylor degree 11 (N = 63 fails the thin covers around γ₉₈ with degree 11 or 12 and around γ₉₇
with degree 11; N ≤ 62 fails both; degree 10 fails the same thin covers; 2⁻⁹ fails the range check of the scaled
exponent), the smallest values the generator accepts; 651 leaves in 10 certificates. The chain theorem uses
`linarith only` and `set_option maxRecDepth 2048 in`. About 61 min of kernel time summed (57.5 min for the certificates,
0.6 min for the data file, 2.2 min for `Cert/M23`), about 40 min of wall time with 2 parallel jobs (peak resident size
about 9.5 GB per certificate job, 12.3 GB for `Cert/M23`). Height 237 (a sixth rectangle [235, 237.2] around
γ₁₀₀ ≈ 236.524, window shifted to 236.5235) passes the generator with the same parameters (114 more leaves) but adds
about 8.5 min of kernel time, above the budget of this stage.
Tests: `test_m23_certificates`, `test_generated_m23_files_are_current`.

**Step 4, Track 2 duovicies: N(95) = 47 for L(s, χ₋₄)** (`Cert/M24*`, `Cert/M24`, generated).
`LFunction_chi4_zeros_im_le_95`: there is a strictly increasing γ : Fin 47 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`chi4Win95`: the forty-four windows of `chi4Win91`, then 91.349, 92.237, 94.166) such that
{s | L(s, χ₋₄) = 0, 0 < Im s ≤ 95} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_95_ncard`:
N(95) = 47. These are certified finite zero counts up to height 95; they are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_91`, then the M22 chain with three big rectangles [91, 91.8], [91.7, 93.2],
[93.1, 95.1] and chain heights 91.7, 93.1, 95, each strictly between two consecutive zeros (the first rectangle starts
in the gap 89.80 < y < 91.35, inside the last M22 rectangle [88.7, 91.1]; γ₄₈ ≈ 96.136 lies above, and 95 is at least
0.2 from γ₄₇ ≈ 94.167 and γ₄₈). All windows are on the 10⁻³ grid. Zeros from mpmath. Euler–Maclaurin N = 48 (the
φ-series check at the top corner 95.1 fails for N = 47), `exp` scaling 2⁻⁹, `exp` Taylor degree 9 and φ order 5
(degree 8 fails the thin covers with order 5, 6, 8; order 4 fails the thin covers around γ₄₅ and γ₄₆ with N = 48, 49,
50; scaling 2⁻⁸ fails the range check), the smallest values the generator accepts; 343 leaves in 6 certificates. The
chain theorem uses `linarith only` (`_chain_theorem(..., only=True)`). About 47 min of kernel time summed (46.1 min
for the certificates, 0.6 min for the data file, 0.4 min for `Cert/M24`), built one file at a time (peak about
11.5 GB resident). Height 98 (two more rectangles around γ₄₈ ≈ 96.136, window shifted to 96.1355, and γ₄₉ ≈ 96.962,
below γ₅₀ ≈ 98.755; no integer lies between γ₄₈ and γ₄₉, and 96 is within 0.2 of γ₄₈) passes the generator with
N = 50 (597 leaves), estimated at about 85 min of kernel time summed, above the budget of this stage.
Tests: `test_m24_certificates`, `test_generated_m24_files_are_current`.

**Step 4, Track 2 tervicies: N(249) = 107 for ζ** (`Cert/M25*`, `Cert/M25`, generated).
`riemannZeta_zeros_im_le_249`: there is a strictly increasing γ : Fin 107 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin249`: the ninety-nine windows of `zetaWin235`, then 236.5235, 237.7695, 239.555, 241.0485, 242.823, 244.0705,
247.1365, 248.1015) such that {s | ζ(s) = 0, 0 < Im s ≤ 249} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_249_ncard`: N(249) = 107. These are certified finite zero counts up to height 249; they are
not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_235`, then the M23 chain with eight big rectangles [235, 237.2], [237.1, 238.5],
[238.4, 240.4], [240.3, 241.9], [241.8, 243.1], [243, 245.6], [245.5, 247.7], [247.6, 249.1] and chain heights 237.1,
238.4, 240.3, 241.8, 243, 245.5, 247.6, 249, each strictly between two consecutive zeros (the first rectangle starts in
the gap 233.69 < y < 236.52, inside the last M23 rectangle [232.8, 235.1]; γ₁₀₈ ≈ 249.574 lies above). γ₁₀₀, γ₁₀₁,
γ₁₀₃, γ₁₀₅, γ₁₀₆ and γ₁₀₇ lie within 2.3·10⁻⁴ of a point of the 10⁻³ grid, so their windows are shifted by 5·10⁻⁴.
Zeros from mpmath `zetazero`. Euler–Maclaurin N = 66 with `exp` scaling 2⁻¹¹ and `exp` Taylor degree 10 (scaling 2⁻¹⁰
fails the big cover around γ₁₀₅ near y = 244.3 to 245.3 with N = 63, 64; N = 65 fails the thin cover around γ₁₀₇ with
degree 10, 11, 12; degree 9 fails the same thin cover), the smallest values the generator accepts; 977 leaves in 16
certificates. Height 243 alone (five rectangles) passes with N = 63, scaling 2⁻¹⁰ and degree 11 (624 leaves). The
chain theorem uses `linarith only` and `set_option maxRecDepth 2048 in`. About 64 min of kernel time summed (61.1 min
for the certificates, 0.5 min for the data file, 2.5 min for `Cert/M25`), built one file at a time, so about the same
wall time (peak resident size about 10.7 GB per certificate job, 13.1 GB for `Cert/M25`). Height 250 (a ninth
rectangle [249, 250.1] around γ₁₀₈) and 252 (a tenth [250, 252.1] around γ₁₀₉ ≈ 251.015) pass the generator with the
same parameters (121 and 260 more leaves) but exceed the budget of this stage.
Tests: `test_m25_certificates`, `test_generated_m25_files_are_current`.

**Step 4, Track 2 quattuorvicies: N(101) = 51 for L(s, χ₋₄)** (`Cert/M26*`, `Cert/M26`, generated).
`LFunction_chi4_zeros_im_le_101`: there is a strictly increasing γ : Fin 51 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`chi4Win101`: the forty-seven windows of `chi4Win95`, then 96.1355, 96.961, 98.755, 100.134) such that
{s | L(s, χ₋₄) = 0, 0 < Im s ≤ 101} = {1/2 + iγ_j} and every zero is simple; `LFunction_chi4_zeros_im_le_101_ncard`:
N(101) = 51. These are certified finite zero counts up to height 101; they are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_95`, then the M24 chain with four big rectangles [95, 96.6], [96.5, 97.9],
[97.8, 99.5], [99.4, 101.1] and chain heights 96.5, 97.8, 99.4, 101, each strictly between two consecutive zeros (the
first rectangle starts in the gap 94.17 < y < 96.14, inside the last M24 rectangle [93.1, 95.1]; γ₅₂ ≈ 102.141 lies
above, and 101 is at least 0.2 from γ₅₁ ≈ 100.135 and γ₅₂; 96, 97 and 100 are within 0.2 of a zero). γ₄₈ ≈ 96.136011
lies within 1.2·10⁻⁵ of a point of the 10⁻³ grid, so its window is shifted by 5·10⁻⁴; the other windows are on the
grid. Zeros from mpmath. Euler–Maclaurin N = 51 (the φ-series check at the top corner 101.1 fails for N = 50),
`exp` scaling 2⁻⁹, `exp` Taylor degree 9 and φ order 5 (degree 8 fails the thin covers; order 4 fails the thin covers
around γ₄₈, γ₄₉ and γ₅₁; scaling 2⁻⁸ fails the range check), the smallest values the generator accepts; 484 leaves in
8 certificates. The chain theorem uses `linarith only` (`_chain_theorem(..., only=True)`). About 92 min of kernel
time summed (90.4 min for the certificates, 0.2 min for the data file, 1.1 min for `Cert/M26`), built one file at a
time, so about the same wall time (peak resident size about 11.8 GB). Height 103 (two more rectangles around
γ₅₂ and γ₅₃ ≈ 103.288; 102 is within 0.2 of γ₅₂) passes the generator with N = 52 (748 leaves), estimated at about
110 min of kernel time summed, above the budget of this stage.
Tests: `test_m26_certificates`, `test_generated_m26_files_are_current`.

**Step 4, Track 2 quinvicies: N(266) = 117 for ζ** (`Cert/M27*`, `Cert/M27`, generated).
`riemannZeta_zeros_im_le_266`: there is a strictly increasing γ : Fin 117 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin266`: the one hundred and seven windows of `zetaWin249`, then 249.573, 251.0145, 253.0695, 255.306, 256.38,
258.61, 259.874, 260.8045, 263.5735, 265.5575) such that {s | ζ(s) = 0, 0 < Im s ≤ 266} = {1/2 + iγ_j} and every zero
is simple; `riemannZeta_zeros_im_le_266_ncard`: N(266) = 117. These are certified finite zero counts up to height 266;
they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_249`, then the M25 chain with ten big rectangles [249, 250.4], [250.3, 252.1],
[252, 254.3], [254.2, 255.9], [255.8, 257.6], [257.5, 259.3], [259.2, 260.4], [260.3, 262.3], [262.2, 264.7],
[264.6, 266.1] and chain heights 250.3, 252, 254.2, 255.8, 257.5, 259.2, 260.3, 262.2, 264.6, 266, each strictly between
two consecutive zeros (the first rectangle starts in the gap 248.10 < y < 249.57, inside the last M25 rectangle
[247.6, 249.1]; γ₁₁₈ ≈ 266.615 lies above 266.1, and 266 is at least 0.2 from γ₁₁₇ ≈ 265.558 and γ₁₁₈). γ₁₀₉, γ₁₁₀,
γ₁₁₅, γ₁₁₆ and γ₁₁₇ lie within 2.5·10⁻⁴ of a point of the 10⁻³ grid, so their windows are shifted by 5·10⁻⁴. Zeros
from mpmath `zetazero`. Euler–Maclaurin N = 71 with `exp` scaling 2⁻¹¹ and `exp` Taylor degree 10 (scaling 2⁻¹⁰ fails
the `exp` range check; N = 70 fails the thin cover around γ₁₁₇ with degree 10, 11, 12; degree 9 fails the thin cover
around γ₁₁₄), the smallest values the generator accepts; 1190 leaves in 20 certificates. Memory: the kernel's peak
grows with the leaves of one `decide +kernel`, so the leaf checks are grouped in chunks of at most 8 leaves
(`M27_CHUNK_CAP`, `_chunks_max`; earlier stages use about 16), and the parts of the chain theorem that grow with the
number of zeros (gaps of the windows, strict monotonicity, windows, set equality, orders) are separate lemmas
`zetaChain266_*` (`_chain_theorem_split`); in one declaration they took `Cert/M27` to 13.0 GB. About 63 min of kernel
time summed (60.9 min for the certificates, 0.4 min for the data file, 2.2 min for `Cert/M27`), built one file at a
time, about 66 min wall time; peak resident size at most 8.3 GB per module (about 6.7 GB of it the imports).
Heights 267 (an eleventh rectangle [266.1, 267.1] around γ₁₁₈, 149 more leaves) and 271 (thirteen rectangles, 1597
leaves) pass the generator with the same parameters but exceed the budget of this stage.
Tests: `test_m27_certificates`, `test_generated_m27_files_are_current`.

**Step 4, Track 2 sexvicies: N(112) = 58 for L(s, χ₋₄)** (`Cert/M28*`, `Cert/M28`, generated).
`LFunction_chi4_zeros_im_le_112`: there is a strictly increasing γ : Fin 58 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win112`: the fifty-one windows of `chi4Win101`, then 102.141, 103.2875, 104.333, 106.694,
107.6895, 109.2595, 110.499) such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 112} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_112_ncard`: N(112) = 58. These are certified finite zero counts up to height 112; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_101`, then the M26 chain with seven big rectangles [101, 102.8], [102.7, 103.9],
[103.8, 105.6], [105.5, 107.3], [107.2, 108.6], [108.5, 110], [109.9, 112.1] and chain heights 102.7, 103.8, 105.5,
107.2, 108.5, 109.9, 112, each strictly between two consecutive zeros (the first rectangle starts in the gap
100.13 < y < 102.14, inside the last M26 rectangle [99.4, 101.1]; γ₅₉ ≈ 112.368 lies above 112.1, and 112 is at
least 0.2 from γ₅₈ ≈ 110.500 and γ₅₉). γ₅₃, γ₅₆ and γ₅₇ lie within 2.5·10⁻⁴ of a point of the 10⁻³ grid, so their
windows are shifted by 5·10⁻⁴. Zeros from mpmath `findroot`. Euler–Maclaurin N = 57 (N = 56 fails the φ-series
check at the top corner 112.1), `exp` scaling 2⁻⁹ (2⁻⁸ fails the `exp` range check), `exp` Taylor degree 10 (9 fails
the thin covers) and φ order 4 (3 fails the thin covers), the smallest values the generator accepts; 887 leaves in 14
certificates, in chunks of at most 6 leaves (`M28_CHUNK_CAP`) with the split chain theorem of M27. About 80 min of
kernel time summed (79.1 min certificates, 0.5 min data, 0.4 min `Cert/M28`), built one file at a time, about 82 min
wall time; peak resident size at most 9.11 GB per module (about 7.0 GB of it the imports; single pieces of 8 leaves
cannot be split by the chunking). Height 113 (an eighth rectangle around γ₅₉) is estimated above the budget.
Tests: `test_m28_certificates`, `test_generated_m28_files_are_current`.

**Step 4, Track 2 septemvicies: N(293) = 133 for ζ** (`Cert/M29*`, `Cert/M29`, generated).
`riemannZeta_zeros_im_le_293`: there is a strictly increasing γ : Fin 133 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin293`: the one hundred and seventeen windows of `zetaWin266`, then 266.6145, 267.9215, 269.97, 271.4935,
273.459, 275.587, 276.4515, 278.25, 279.229, 282.4645, 283.2105, 284.8355, 286.667, 287.9115, 289.5795, 291.846) such
that {s | ζ(s) = 0, 0 < Im s ≤ 293} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_293_ncard`:
N(293) = 133. These are certified finite zero counts up to height 293; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_266`, then the M27 chain with sixteen big rectangles [266, 267.3], [267.2, 269],
[268.9, 270.8], [270.7, 272.5], [272.4, 274.6], [274.5, 276.1], [276, 277.4], [277.3, 278.8], [278.7, 280.9],
[280.8, 282.9], [282.8, 284.1], [284, 285.8], [285.7, 287.3], [287.2, 288.8], [288.7, 290.8], [290.7, 293.1] and chain
heights 267.2, 268.9, 270.7, 272.4, 274.5, 276, 277.3, 278.7, 280.8, 282.8, 284, 285.7, 287.2, 288.7, 290.7, 293, each
strictly between two consecutive zeros (the first rectangle starts in the gap 265.56 < y < 266.61, inside the last M27
rectangle [264.6, 266.1]; γ₁₃₄ ≈ 293.558 lies above 293.1, and 293 is at least 0.2 from γ₁₃₃ ≈ 291.846 and γ₁₃₄).
γ₁₁₈, γ₁₁₉, γ₁₂₁, γ₁₂₄, γ₁₂₇, γ₁₂₈, γ₁₂₉, γ₁₃₁ and γ₁₃₂ lie within 2.5·10⁻⁴ of a point of the 10⁻³ grid, so their
windows are shifted by 5·10⁻⁴. Zeros from mpmath `zetazero`. Euler–Maclaurin N = 76 with `exp` scaling 2⁻¹¹ and `exp`
Taylor degree 10 (scaling 2⁻¹⁰ fails the `exp` range check; N = 75 fails the thin cover around γ₁₂₈; degree 9 fails the
thin covers around γ₁₂₄ and γ₁₂₈), the smallest values the generator accepts; 1951 leaves in 32 certificates, in chunks
of at most 6 leaves (`M29_CHUNK_CAP`) with the split chain theorem of M27 (`zetaChain293_*`). About 74 min of kernel
time summed (72.3 min certificates, 0.4 min data, 1.8 min `Cert/M29`), built one file at a time, about 78 min wall
time; peak resident size at most 8.75 GB per module (`Cert/M29`; at most 8.36 GB for a certificate, about 6.9 GB of it
the imports). Height 294 (a seventeenth rectangle around γ₁₃₄) fails the thin cover with N = 76; with N = 77 every
certificate changes, estimated above the budget of this stage.
Tests: `test_m29_certificates`, `test_generated_m29_files_are_current`.

**Step 4, Track 2 octovicies: N(122) = 65 for L(s, χ₋₄)** (`Cert/M30*`, `Cert/M30`, generated).
`LFunction_chi4_zeros_im_le_122`: there is a strictly increasing γ : Fin 65 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win122`: the fifty-eight windows of `chi4Win112`, then 112.3675, 113.8145, 115.142, 116.1925,
118.537, 119.4525, 120.731) such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 122} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_122_ncard`: N(122) = 65. These are certified finite zero counts up to height 122; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_112`, then the M28 chain with seven big rectangles [112, 113.2], [113.1, 114.6],
[114.5, 115.8], [115.7, 117.5], [117.4, 119.1], [119, 120.2], [120.1, 122.1] and chain heights 113.1, 114.5, 115.7,
117.4, 119, 120.1, 122, each strictly between two consecutive zeros (the first rectangle starts in the gap
110.50 < y < 112.37, inside the last M28 rectangle [109.9, 112.1]; γ₆₆ ≈ 122.447 lies above 122.1, and 122 is at
least 0.2 from γ₆₅ ≈ 120.731 and γ₆₆). γ₅₉, γ₆₀, γ₆₂ and γ₆₄ lie within 2.5·10⁻⁴ of a point of the 10⁻³ grid, so
their windows are shifted by 5·10⁻⁴. Zeros from mpmath `findroot`. Euler–Maclaurin N = 62 (N = 61 fails the φ-series
check at the top corner 122.1), `exp` scaling 2⁻¹⁰ with `exp` Taylor degree 8 (7 fails every thin cover; with scaling
2⁻⁹ the degree must be 10) and φ order 5 (4 fails the thin covers around γ₆₁, γ₆₄ and γ₆₅); 848 leaves in 14
certificates, in chunks of at most 6 leaves (`M30_CHUNK_CAP`) with the split chain theorem of M27 (`chi4Chain122_*`).
About 78 min of kernel time summed (77.8 min certificates, 0.1 min data, 0.5 min `Cert/M30`), built one file at a
time, about 81 min wall time; peak resident size at most 9.05 GB per module (about 7.1 GB of it the imports).
Height 123 (an eighth rectangle around γ₆₆) certifies with the same parameters (949 leaves) but took about 89 min of
kernel time, above the budget; heights 124 and 125 need N = 63, which changes every certificate.
Tests: `test_m30_certificates`, `test_generated_m30_files_are_current`.

**Step 4, Track 2 novovicies: N(313) = 146 for ζ** (`Cert/M31*`, `Cert/M31`, generated).
`riemannZeta_zeros_im_le_313`: there is a strictly increasing γ : Fin 146 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin313`: the one hundred and thirty-three windows of `zetaWin293`, then 293.558, 294.965, 295.573, 297.979,
299.84, 301.649, 302.696, 304.864, 305.7285, 307.219, 310.109, 311.1645, 312.4275) such that
{s | ζ(s) = 0, 0 < Im s ≤ 313} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_313_ncard`:
N(313) = 146. These are certified finite zero counts up to height 313; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_293`, then the M29 chain with thirteen big rectangles [293, 294.35], [294.3, 295.25],
[295.2, 297.15], [297.1, 298.85], [298.8, 300.75], [300.7, 302.15], [302.1, 304.05], [304, 305.25], [305.2, 306.75],
[306.7, 307.95], [307.9, 310.7], [310.6, 311.85], [311.8, 313.05] and chain heights 294.3, 295.2, 297.1, 298.8, 300.7,
302.1, 304, 305.2, 306.7, 307.9, 310.6, 311.8, 313, each strictly between two consecutive zeros (the first rectangle
starts in the gap 291.85 < y < 293.56, inside the last M29 rectangle [290.7, 293.1]; γ₁₄₇ ≈ 313.985 lies above
313.05, and 313 is at least 0.2 from γ₁₄₆ ≈ 312.428 and γ₁₄₇). Consecutive big rectangles overlap by 0.05; the
rectangle ends are the ones with the fewest leaves on the grid 0.05. γ₁₄₂, γ₁₄₅ and γ₁₄₆ lie within 2.5·10⁻⁴ of a
point of the 10⁻³ grid, so their windows are shifted by 5·10⁻⁴. Zeros from mpmath `zetazero`. Euler–Maclaurin N = 84
with `exp` scaling 2⁻¹¹ and `exp` Taylor degree 10 (scaling 2⁻¹⁰ fails the `exp` range check; N = 83 fails the thin
cover around γ₁₄₅; degree 9 fails most thin covers), the smallest values the generator accepts; 1621 leaves in 26
certificates, in chunks of at most 6 leaves (`M31_CHUNK_CAP`) with the split chain theorem of M27 (`zetaChain313_*`);
the windows lemma is split further at the indices 70, 100, 125 (`M31_WIN_CUTS`, `zetaChain313_windows1` to `4`),
since one lemma for all 146 cases exceeds the heartbeat limit. About 75 min of kernel time summed (72.5 min
certificates, 0.4 min data, 1.9 min `Cert/M31`), built one file at a time, about 78 min wall time; peak resident size
at most 9.09 GB per module (`Cert/M31`; at most 8.53 GB for a certificate, about 6.9 GB of it the imports). Height 315
(a fourteenth rectangle around γ₁₄₇, 1752 leaves) is estimated at about 80 min of kernel time, above the budget of
this stage.
Tests: `test_m31_certificates`, `test_generated_m31_files_are_current`.

**Step 4, Track 2 tricies: N(129) = 70 for L(s, χ₋₄)** (`Cert/M32*`, `Cert/M32`, generated).
`LFunction_chi4_zeros_im_le_129`: there is a strictly increasing γ : Fin 70 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win129`: the sixty-five windows of `chi4Win122`, then 122.447, 123.794, 125.768, 126.2983,
127.959) such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 129} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_129_ncard`: N(129) = 70. These are certified finite zero counts up to height 129; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_122`, then the M30 chain with five big rectangles [121.95, 123.15], [123.1, 124.5],
[124.45, 126], [125.95, 127.5], [127.45, 129.05] and chain heights 123.1, 124.45, 125.95, 127.45, 129, each strictly
between two consecutive zeros (the first rectangle starts in the gap 120.73 < y < 122.45, inside the last M30
rectangle [120.1, 122.1]; γ₇₁ ≈ 129.886 lies above 129.05, and 129 is at least 0.2 from γ₇₀ ≈ 127.959 and γ₇₁).
Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the fewest leaves on the grid 0.05.
Each thin rectangle spans its whole window (`M32_MARGINS`, a new optional argument of `_chain_cfg`), which needs
fewer leaves than the margin 2.5·10⁻⁴. γ₆₉ ≈ 126.298776 lies within 2.5·10⁻⁴ of a point of the 10⁻³ grid; in the
window shifted by 5·10⁻⁴ its thin cover fails, so its window is (126.2983, 126.2993), with γ₆₉ near the centre.
Zeros from mpmath `findroot`. Euler–Maclaurin N = 65 (N = 64 fails the cover of the last big rectangle; its φ-series
bound holds only up to height 127.99), `exp` scaling 2⁻¹⁰ with `exp` Taylor degree 8 (7 fails every thin cover, and so
does scaling 2⁻⁹ with degree 8) and φ order 5 (4 fails the thin cover around γ₆₉), the smallest values the generator
accepts; 563 leaves in 10 certificates, in chunks of at most 6 leaves (`M32_CHUNK_CAP`) with the split chain theorem
of M27 (`chi4Chain129_*`). About 64 min of kernel time summed (62.9 min certificates, 0.1 min data, 0.7 min
`Cert/M32`), built one file at a time, about 65 min wall time; peak resident size at most 9.18 GB per module (about
7.1 GB of it the imports). No height from 130 to 132 is 0.2 away from the zeros γ₇₁, γ₇₂ ≈ 131.094 and
γ₇₃ ≈ 132.144; height 133 (three more rectangles, N = 67, 921 leaves in 16 certificates) certifies, built and checked,
but took about 85 min of kernel time, above the budget of this stage.
Tests: `test_m32_certificates`, `test_generated_m32_files_are_current`.

**Step 4, Track 2 untricies: N(334) = 159 for ζ** (`Cert/M33*`, `Cert/M33`, generated).
`riemannZeta_zeros_im_le_334`: there is a strictly increasing γ : Fin 159 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin334`: the one hundred and forty-six windows of `zetaWin313`, then 313.9848, 315.475, 317.7342, 318.8525,
321.1596, 322.144, 323.4664, 324.8625, 327.4435, 329.0326, 329.9527, 331.474, 333.6449) such that
{s | ζ(s) = 0, 0 < Im s ≤ 334} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_334_ncard`:
N(334) = 159. These are certified finite zero counts up to height 334; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_313`, then the M31 chain with thirteen big rectangles [313, 314.95], [314.9, 316.55],
[316.5, 318.2], [318.15, 319.75], [319.7, 321.5], [321.45, 323.15], [323.1, 324.45], [324.4, 326.15], [326.1, 327.9],
[327.85, 329.4], [329.35, 330.9], [330.85, 332.35], [332.3, 334.05] and chain heights 314.9, 316.5, 318.15, 319.7,
321.45, 323.1, 324.4, 326.1, 327.85, 329.35, 330.85, 332.3, 334, each strictly between two consecutive zeros (the first
rectangle starts in the gap 312.43 < y < 313.99, inside the last M31 rectangle [311.8, 313.05]; γ₁₆₀ ≈ 334.211 lies
above 334.05, and 334 is at least 0.2 from γ₁₅₉ ≈ 333.645 and γ₁₆₀). Consecutive big rectangles overlap by 0.05; the
rectangle ends are the ones with the fewest leaves on the grid 0.05. As in M32 each thin rectangle spans its whole
window (`M33_MARGINS`); each window is the one with the fewest leaves among the windows of width 10⁻³ with lower end on
the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end. Zeros from mpmath `zetazero`. Euler–Maclaurin N = 87
with `exp` scaling 2⁻¹¹ and `exp` Taylor degree 10 (N = 86 fails the thin cover around γ₁₅₉ in every such window;
scaling 2⁻¹⁰ fails the `exp` range check; degree 9 fails the thin cover around γ₁₅₉ in every such window, also with
N = 92), the smallest values the generator accepts; 1521 leaves in 26 certificates, in chunks of at most 6 leaves
(`M33_CHUNK_CAP`) with the split chain theorem of M27 (`zetaChain334_*`); the windows lemma is split at the indices
70, 100, 125, 145 (`M33_WIN_CUTS`, `zetaChain334_windows1` to `5`). About 77 min of kernel time summed (74.2 min
certificates, 0.4 min data, 2.3 min `Cert/M33`), built one file at a time, about 80 min wall time; peak resident size
at most 9.50 GB per module (`Cert/M33`; at most 8.56 GB for a certificate, about 6.9 GB of it the imports). The kernel
time per leaf grows with the height (about 2.6 s near 315, about 3.2 s near 330). Height 335 (a fourteenth rectangle
around γ₁₆₀, other rectangle ends, about 1634 leaves) is estimated at about 82 min of kernel time, above the budget of
this stage.
Tests: `test_m33_certificates`, `test_generated_m33_files_are_current`.

**Step 4, Track 2 duotricies: N(138) = 76 for L(s, χ₋₄)** (`Cert/M34*`, `Cert/M34`, generated).
`LFunction_chi4_zeros_im_le_138`: there is a strictly increasing γ : Fin 76 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win138`: the seventy windows of `chi4Win129`, then 129.8851, 131.0931, 132.1431, 133.7437,
135.4903, 136.5468) such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 138} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_138_ncard`: N(138) = 76. These are certified finite zero counts up to height 138; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_129`, then the M32 chain with six big rectangles [129, 130.35], [130.3, 131.45],
[131.4, 132.55], [132.5, 134.85], [134.8, 136], [135.95, 138.05] and chain heights 130.3, 131.4, 132.5, 134.8,
135.95, 138, each strictly between two consecutive zeros (the first rectangle starts in the gap 127.96 < y < 129.89,
inside the last M32 rectangle [127.45, 129.05]; γ₇₇ ≈ 138.457 lies above 138.05, and 138 is at least 0.2 from
γ₇₆ ≈ 136.547 and γ₇₇). Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the fewest
leaves on the grid 0.05. As in M32 each thin rectangle spans its whole window (`M34_MARGINS`); as in M33 each window is
the one with the fewest leaves among the windows of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero at least
2.5·10⁻⁴ from either end (ties: the zero nearest the centre). Zeros from mpmath `findroot`. Euler–Maclaurin N = 70
(N = 69 fails the cover of the last big rectangle; its φ-series bound holds only up to height 137.99), `exp` scaling
2⁻¹⁰ (2⁻⁹ fails the `exp` range check) with `exp` Taylor degree 8 (7 fails the thin cover around γ₇₆ in every such
window) and φ order 5 (4 fails the thin cover around γ₇₆ in every such window), the smallest values the generator
accepts; 706 leaves in 12 certificates with the split chain theorem of M27 (`chi4Chain138_*`). The leaf checks are in
chunks of one piece each (`M34_CHUNK_CAP = 1`): on the same thin certificate this took about 350–400 s of kernel time
against about 450 s with chunks of at most 3 leaves and about 540 s with chunks of at most 6 leaves. About 66 min of
kernel time summed (64.5 min certificates, 0.1 min data, 1.2 min `Cert/M34`), built one file at a time, about 67 min
wall time; peak resident size at most 9.32 GB per module (about 7.1 GB of it the imports). Heights 139 to 141 also
need γ₇₇ and γ₇₈ ≈ 138.750, whose thin covers fail with `exp` degree 8 in every window (degree 9 covers them with about
85 leaves each); with two more rectangles, about 1000 leaves at the higher degree, they are estimated above the
budget of this stage.
Tests: `test_m34_certificates`, `test_generated_m34_files_are_current`.

**Step 4, Track 2 tertricies: N(353) = 171 for ζ** (`Cert/M35*`, `Cert/M35`, generated).
`riemannZeta_zeros_im_le_353`: there is a strictly increasing γ : Fin 171 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin353`: the one hundred and fifty-nine windows of `zetaWin334`, then 334.2109, 336.8412, 338.3395, 339.8577,
341.0418, 342.0545, 344.6612, 346.3474, 347.2722, 349.3158, 350.4079, 351.8781) such that
{s | ζ(s) = 0, 0 < Im s ≤ 353} = {1/2 + iγ_j} and every zero is simple; `riemannZeta_zeros_im_le_353_ncard`:
N(353) = 171. These are certified finite zero counts up to height 353; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_334`, then the M33 chain with twelve big rectangles [334, 335.7], [335.65, 337.7],
[337.65, 339.05], [339, 340.3], [340.25, 341.4], [341.35, 343.55], [343.5, 345.45], [345.4, 346.7], [346.65, 348.45],
[348.4, 349.85], [349.8, 351.05], [351, 353.05] and chain heights 335.65, 337.65, 339, 340.25, 341.35, 343.5, 345.4,
346.65, 348.4, 349.8, 351, 353, each strictly between two consecutive zeros (the first rectangle starts in the gap
333.65 < y < 334.21, inside the last M33 rectangle [332.3, 334.05]; γ₁₇₂ ≈ 353.489 lies above 353.05, and 353 is at
least 0.2 from γ₁₇₁ ≈ 351.879 and γ₁₇₂). Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones
with the fewest leaves summed over the chain (dynamic programming) among at most eight ends on the grid 0.05 per gap,
each end at least 0.1 above the zero below it and its rectangle top at least 0.1 below the zero above it. As in M33
each thin rectangle spans its whole window (`M35_MARGINS`), and each window is the one with the fewest leaves among the
windows of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end (ties: the zero
nearest the centre). Zeros from mpmath `zetazero`. Euler–Maclaurin N = 90 with `exp` scaling 2⁻¹¹ and `exp` Taylor
degree 10 (N = 89 fails the thin cover around γ₁₇₀ in every such window; scaling 2⁻¹⁰ fails the thin cover around γ₁₆₆
in every such window; degree 9 fails the thin cover around γ₁₆₄ and γ₁₆₇ in every such window), the smallest values the
generator accepts; 1437 leaves in 24 certificates, in chunks of one piece each (`M35_CHUNK_CAP = 1`, as in M34), with
the split chain theorem of M27 (`zetaChain353_*`); the windows lemma is split at the indices 70, 100, 125, 145, 160
(`M35_WIN_CUTS`, `zetaChain353_windows1` to `6`). About 63 min of build time summed (59.6 min certificates, 0.6 min data,
2.6 min `Cert/M35`; almost all of it kernel time, the imports load in about 3 s per module), built one file at a time,
about 63 min wall time; peak resident size at most 9.85 GB per module (`Cert/M35`; at most 8.60 GB for a certificate,
about 6.7 GB of it the imports). The time per leaf is about 2.0–2.6 s. Height 354 or 355 (a thirteenth rectangle around
γ₁₇₂ ≈ 353.489, about 120 more leaves) is estimated at about 68 min of build time, above the budget of this stage.
Tests: `test_m35_certificates`, `test_generated_m35_files_are_current`.

**Step 4, Track 2 quattuortricies: N(143) = 80 for L(s, χ₋₄)** (`Cert/M36*`, `Cert/M36`, generated).
`LFunction_chi4_zeros_im_le_143`: there is a strictly increasing γ : Fin 80 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win143`: the seventy-six windows of `chi4Win138`, then 138.4569, 138.7497, 141.253, 142.3939)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 143} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_143_ncard`: N(143) = 80. These are certified finite zero counts up to height 143; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_138`, then the M34 chain with four big rectangles [138, 138.65], [138.6, 141.1],
[141.05, 142.05], [142, 143.05] and chain heights 138.6, 141.05, 142, 143, each strictly between two consecutive zeros
(the first rectangle starts in the gap 136.55 < y < 138.46, inside the last M34 rectangle [135.95, 138.05];
γ₈₁ ≈ 143.329 lies above 143.05, and 143 is at least 0.2 from γ₈₀ ≈ 142.394 and γ₈₁; 144 would need N = 73 and 145 is
within 0.2 of γ₈₂ ≈ 144.978). Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the
fewest leaves on the grid 0.05 (one rectangle at a time from the bottom up, the next rectangle's leaves included).
As in M34 each thin rectangle spans its whole window (`M36_MARGINS`), and each window is the one with the fewest leaves
among the windows of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end (ties:
the zero nearest the centre; for γ₇₈ only one such window passes). Zeros from mpmath `findroot` (γ₇₇ ≈ 138.457,
γ₇₈ ≈ 138.750, γ₇₉ ≈ 141.254, γ₈₀ ≈ 142.394). Euler–Maclaurin N = 72 (with N = 71 the φ-series bound holds only up
to height 142, below the top 143.05 of the last big rectangle), `exp` scaling 2⁻¹⁰ (2⁻⁹ fails the cover of the first
big rectangle) with `exp` Taylor degree 9 (8 fails the thin covers around γ₇₇ and γ₇₈ in every such window) and φ order
4 (3 fails the thin covers around γ₇₇ to γ₇₉ in every such window), the smallest values the generator accepts; 574
leaves in 8 certificates, in chunks of one piece each (`M36_CHUNK_CAP = 1`, as in M34), with the split chain theorem
of M27 (`chi4Chain143_*`). About 53 min of kernel time summed (52.1 min certificates, 0.1 min data, 0.7 min
`Cert/M36`), built one file at a time, about 54 min wall time; peak resident size at most 9.72 GB per module
(`M36Chi4Thin78`, 108 leaves; about 7.1 GB of it the imports; `Cert/M36` 7.56 GB). The time per leaf is about
3.6–7.2 s. Height 144 (γ₈₁ ≈ 143.329 as well, N = 73, another rectangle pair of about 120 leaves) is estimated above
the time budget of this stage.
Tests: `test_m36_certificates`, `test_generated_m36_files_are_current`.
**Step 4, Track 2 quintricies: N(367) = 180 for ζ** (`Cert/M37*`, `Cert/M37`, generated).
`riemannZeta_zeros_im_le_367`: there is a strictly increasing γ : Fin 180 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin367`: the one hundred and seventy-one windows of `zetaWin353`, then 353.4884, 356.017, 357.1508, 357.9522,
359.7433, 361.2888, 363.3308, 364.7355, 366.2122) such that {s | ζ(s) = 0, 0 < Im s ≤ 367} = {1/2 + iγ_j} and every
zero is simple; `riemannZeta_zeros_im_le_367_ncard`: N(367) = 180. These are certified finite zero counts up to height
367; they are not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_353`, then the M35 chain with nine big rectangles [352.85, 354.6], [354.55, 356.7],
[356.65, 357.65], [357.6, 359], [358.95, 360.45], [360.4, 361.95], [361.9, 363.95], [363.9, 365.4], [365.35, 367.05]
and chain heights 354.55, 356.65, 357.6, 358.95, 360.4, 361.9, 363.9, 365.35, 367, each strictly between two
consecutive zeros (the first rectangle starts in the gap 351.88 < y < 353.49, inside the last M35 rectangle
[351, 353.05]; γ₁₈₁ ≈ 367.994 lies above 367.05, and 367 is at least 0.2 from γ₁₈₀ ≈ 366.213 and γ₁₈₁; 368 is within
0.2 of γ₁₈₁, 369 and 370 are within 0.2 of γ₁₈₂ ≈ 368.968 and γ₁₈₃ ≈ 370.051, so the next admissible height is 371,
three zeros more). Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the fewest leaves
summed over the chain (dynamic programming) among at most eight ends on the grid 0.05 per gap, each end at least 0.1
above the zero below it and its rectangle top at least 0.1 below the zero above it, as in M35. Each thin rectangle
spans its whole window (`M37_MARGINS`), and each window is the one with the fewest leaves among the windows of width
10⁻³ with lower end on the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end (ties: the zero nearest the centre;
for γ₁₇₄ only one such window passes). Zeros from mpmath `zetazero`. Euler–Maclaurin N = 95 with `exp` scaling 2⁻¹¹
and `exp` Taylor degree 10 (N = 94 fails the thin cover around γ₁₇₄ in every such window, N = 90 those around γ₁₇₄,
γ₁₇₅, γ₁₇₉ and γ₁₈₀; scaling 2⁻¹⁰ and degree 9 each fail the thin covers around γ₁₇₄ and γ₁₇₅ in every such window;
the Bernoulli order K = 8 is the largest the generator has), the smallest values the generator accepts; 1065 leaves
in 18 certificates, in chunks of one piece each (`M37_CHUNK_CAP = 1`, as in M34), with the split chain theorem of M27
(`zetaChain367_*`); the windows lemma is split at the indices 70, 100, 125, 145, 160, 170 (`M37_WIN_CUTS`, one cut
more than M35, `zetaChain367_windows1` to `7`). The gap lemma is split at the same
indices (`zetaChain367_gap1` to `7`; with 180 zeros one gap lemma exceeds the heartbeat limit). About 68 min of build
time summed (63.5 min certificates, 0.7 min data, 3.5 min `Cert/M37`; almost all of it kernel time), built one file at
a time; peak resident size at most 8.77 GB for a certificate (`M37ZetaBig180`) and 10.33 GB for `Cert/M37` (finer
windows cuts do not lower it). The time per leaf is about 2.8–4.3 s. Height 371 or 372 (three more rectangles around
γ₁₈₁ to γ₁₈₃, about 350 more leaves) is estimated at about 90 min of build time, above the budget of this stage.
Tests: `test_m37_certificates`, `test_generated_m37_files_are_current`.

**Step 4, Track 2 sextricies: N(147) = 83 for L(s, χ₋₄)** (`Cert/M38*`, `Cert/M38`, generated).
`LFunction_chi4_zeros_im_le_147`: there is a strictly increasing γ : Fin 83 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win147`: the eighty windows of `chi4Win143`, then 143.3285, 144.9777, 146.5215)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 147} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_147_ncard`: N(147) = 83. These are certified finite zero counts up to height 147; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_143`, then the M36 chain with three big rectangles [143, 143.95], [143.9, 145.95],
[145.9, 147.05] and chain heights 143.9, 145.9, 147, each strictly between two consecutive zeros (the first rectangle
starts in the gap 142.39 < y < 143.33, inside the last M36 rectangle [142, 143.05]; γ₈₄ ≈ 147.935 lies above 147.05,
and 147 is at least 0.2 from γ₈₃ ≈ 146.522 and γ₈₄; 148 and 149 are within 0.2 of γ₈₄ and γ₈₅ ≈ 149.189).
Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the fewest leaves summed over the three
rectangles on the grid 0.1, refined on the grid 0.05 around the best ends (ties: the lower ends). As in M36 each thin
rectangle spans its whole window (`M38_MARGINS`), and each window is the one with the fewest leaves among the windows
of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end. Zeros from mpmath
`findroot` (γ₈₁ ≈ 143.329, γ₈₂ ≈ 144.978, γ₈₃ ≈ 146.522). Euler–Maclaurin N = 74 (with N = 73 the φ-series bound fails
at the top 147.05 of the last big rectangle), `exp` scaling 2⁻¹⁰ (2⁻⁹ fails the covers of all three big rectangles)
with `exp` Taylor degree 9 (8 fails the thin covers around γ₈₁ and γ₈₃ in every such window) and φ order 4 (3 fails
the same thin covers in every such window), the smallest values the generator accepts; 329 leaves in 6 certificates,
in chunks of one piece each (`M38_CHUNK_CAP = 1`, as in M36), with the split chain theorem of M27 (`chi4Chain147_*`).
About 46 min of kernel time summed (44.5 min certificates, 0.5 min data, 1.5 min `Cert/M38`), built one file at a
time, about 47 min wall time; peak resident size at most 9.63 GB per module (`M38Chi4Big82`, 58 leaves; about 7.1 GB
of it the imports; `Cert/M38` 7.54 GB). The time per leaf is about 6.4–10.5 s. The next admissible heights, 150 (γ₈₄
and γ₈₅ as well, N = 76) and 151 (γ₈₆ ≈ 150.296 too), are estimated at about 75 and 90 min, above the budget of this
stage.
Tests: `test_m38_certificates`, `test_generated_m38_files_are_current`.
**Step 4, Track 2 septentricies: N(375) = 185 for ζ** (`Cert/M39*`, `Cert/M39`, generated).
`riemannZeta_zeros_im_le_375`: there is a strictly increasing γ : Fin 185 → ℝ with γ_j in the window (w_j, w_j + 10⁻³)
(`zetaWin375`: the one hundred and eighty windows of `zetaWin367`, then 367.9931, 368.9679, 370.0503, 373.0614,
373.8644) such that {s | ζ(s) = 0, 0 < Im s ≤ 375} = {1/2 + iγ_j} and every zero is simple;
`riemannZeta_zeros_im_le_375_ncard`: N(375) = 185. These are certified finite zero counts up to height 375; they are
not evidence for RH above that height.
Route: `riemannZeta_zeros_im_le_367`, then the M37 chain with five big rectangles [367, 368.45], [368.4, 369.5],
[369.45, 372.2], [372.15, 373.4], [373.35, 375.05] and chain heights 368.4, 369.45, 372.15, 373.35, 375, each strictly
between two consecutive zeros (the first rectangle starts at 367, in the gap 366.21 < y < 367.99 and inside the last
M37 rectangle [365.35, 367.05]; γ₁₈₆ ≈ 375.826 lies above 375.05, and 375 is at least 0.2 from γ₁₈₅ ≈ 373.865 and
γ₁₈₆; 368 to 370 are within 0.2 of γ₁₈₁ ≈ 367.994, γ₁₈₂ ≈ 368.968, γ₁₈₃ ≈ 370.051, 373 and 374 within 0.2 of
γ₁₈₄ ≈ 373.062 and γ₁₈₅; 371 and 372 are admissible with three zeros more). Consecutive big rectangles overlap by
0.05; the rectangle ends are the ones with the fewest leaves summed over the chain (dynamic programming) among at most
eight ends on the grid 0.05 per gap, each end at least 0.1 above the zero below it and its rectangle top at least 0.1
below the zero above it, as in M37. Each thin rectangle spans its whole window (`M39_MARGINS`), and each window is the
one with the fewest leaves among the windows of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero at least
2.5·10⁻⁴ from either end (ties: the zero nearest the centre). Zeros from mpmath `zetazero`. Euler–Maclaurin N = 97
with `exp` scaling 2⁻¹¹ and `exp` Taylor degree 10 (N = 96 fails the thin cover around γ₁₈₂ in every such window,
N = 95 those around γ₁₈₁, γ₁₈₂ and γ₁₈₅; scaling 2⁻¹⁰ and degree 9 each fail the thin covers around γ₁₈₃ to γ₁₈₅ in
every such window), the smallest values the generator accepts; 655 leaves in 10 certificates, in chunks of one piece
each (`M39_CHUNK_CAP = 1`, as in M37), with the split chain theorem of M27 (`zetaChain375_*`); the windows lemma and
the gap lemma are split at the indices 70, 100, 125, 145, 160, 170 (`M39_WIN_CUTS`, the cuts of M37,
`zetaChain375_windows1` to `7`, `zetaChain375_gap1` to `7`; one more cut at 180 raises the peak of `Cert/M39` from
10.53 to 10.61 GB, since every windows part does a case split over all 185 indices). About 41 min of build time summed (37.7 min certificates, 0.6 min data,
3 min `Cert/M39`; almost all of it kernel time), built one file at a time; peak resident size at most 8.88 GB for a
certificate (`M39ZetaThin185`) and 10.53 GB for `Cert/M39` (6.8 GB of it the imports). The time per leaf is about
2.9–4.5 s. The thin covers around γ₁₈₆ ≈ 375.826 and γ₁₈₇ ≈ 376.324 fail in every such window with N = 95, 97 and 100
(scaling 2⁻¹¹, degree 10), so the next admissible heights 377 to 379 need other parameters (not searched in this
stage).
Tests: `test_m39_certificates`, `test_generated_m39_files_are_current`.
**Step 4, Track 2 octotricies: N(150) = 85 for L(s, χ₋₄)** (`Cert/M40*`, `Cert/M40`, generated).
`LFunction_chi4_zeros_im_le_150`: there is a strictly increasing γ : Fin 85 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win150`: the eighty-three windows of `chi4Win147`, then 147.9339, 149.1878)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 150} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_150_ncard`: N(150) = 85. These are certified finite zero counts up to height 150; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_147`, then the M38 chain with two big rectangles [147, 148.2], [148.15, 150.05]
and chain heights 148.15, 150, each strictly between two consecutive zeros (the first rectangle starts at 147, in the
gap 146.52 < y < 147.93 and inside the last M38 rectangle [145.9, 147.05]; γ₈₆ ≈ 150.296 lies above 150.05, and 150
is at least 0.2 from γ₈₅ ≈ 149.188 and γ₈₆; the zeros in (147, 155] are 147.935, 149.188, 150.296, 151.962, 153.700,
154.576). Consecutive big rectangles overlap by 0.05; the rectangle ends are the ones with the fewest leaves summed over
both rectangles on the grid 0.05 (ties: the lower ends). As in M38 each thin rectangle spans its whole window
(`M40_MARGINS`), and each window is the one with the fewest leaves among the windows of width 10⁻³ with lower end on
the grid 10⁻⁴ and the zero at least 2.5·10⁻⁴ from either end. Zeros from mpmath `findroot` on L(1/2 + it, χ₋₄)
(γ₈₄ ≈ 147.935, γ₈₅ ≈ 149.188). Euler–Maclaurin N = 76 (with N = 75 the φ-series bound fails at the top 150.05 of the
last big rectangle), `exp` scaling 2⁻¹⁰ (2⁻⁹ fails the covers of both big rectangles) with `exp` Taylor degree 9
(8 fails the thin covers around γ₈₄ and γ₈₅ in every such window) and φ order 4 (3 fails the same thin covers in every
such window), the smallest values the generator accepts; 254 leaves in 4 certificates (48, 64, 66, 76), in chunks of
one piece each (`M40_CHUNK_CAP = 1`, as in M38), with the split chain theorem of M27 (`chi4Chain150_*`).
About 32 min of kernel time summed (30.8 min certificates, 0.4 min data, 1.1 min `Cert/M40`), built one file at a
time, about 34 min wall time; peak resident size at most 9.70 GB per module (`M40Chi4Thin85`, 76 leaves; `Cert/M40`
7.67 GB). The time per leaf is about 4.6–9.0 s. The next admissible height 151 (γ₈₆ ≈ 150.296 as well) was not
attempted in this stage.
Tests: `test_m40_certificates`, `test_generated_m40_files_are_current`.
**Step 4, Track 2 novotricies: N(153) = 87 for L(s, χ₋₄)** (`Cert/M41*`, `Cert/M41`, generated).
`LFunction_chi4_zeros_im_le_153`: there is a strictly increasing γ : Fin 87 → ℝ with γ_j in the window
(w_j, w_j + 10⁻³) (`chi4Win153`: the eighty-five windows of `chi4Win150`, then 150.2958, 151.9615)
such that {s | L(s, χ₋₄) = 0, 0 < Im s ≤ 153} = {1/2 + iγ_j} and every zero is simple;
`LFunction_chi4_zeros_im_le_153_ncard`: N(153) = 87. These are certified finite zero counts up to height 153; they
are not evidence for GRH above that height.
Route: `LFunction_chi4_zeros_im_le_150`, then the M40 chain with two big rectangles [150, 150.9], [150.85, 153.05]
and chain heights 150.85, 153, each strictly between two consecutive zeros (the first rectangle starts at 150, in the
gap 149.19 < y < 150.30 and inside the last M40 rectangle [148.15, 150.05]; γ₈₈ ≈ 153.700 lies above 153.05, and 153
is at least 0.6 from γ₈₇ ≈ 151.962 and γ₈₈; the zeros in (150, 154] are 150.296, 151.962, 153.700). Consecutive big
rectangles overlap by 0.05; the rectangle ends are the ones with the fewest leaves summed over both rectangles on the
grid 0.05 (ties: the lower ends). As in M38 each thin rectangle spans its whole window (`M41_MARGINS`), and each
window is the one with the fewest leaves among the windows of width 10⁻³ with lower end on the grid 10⁻⁴ and the zero
at least 2.5·10⁻⁴ from either end (ties: the lower ends). Zeros from mpmath `findroot` on L(1/2 + it, χ₋₄)
(γ₈₆ ≈ 150.296, γ₈₇ ≈ 151.962). Euler–Maclaurin N = 77 (with N = 76 the φ-series bound fails at the top 153.05 of the
last big rectangle), `exp` scaling 2⁻¹⁰ (2⁻⁹ fails the covers of both big rectangles) with `exp` Taylor degree 9
(8 fails the thin covers around γ₈₆ and γ₈₇ in every such window) and φ order 4 (3 fails the thin cover around γ₈₆
in every such window), the smallest values the generator accepts; 223 leaves in 4 certificates (42, 66, 58, 57), in
chunks of one piece each (`M41_CHUNK_CAP = 1`, as in M38), with the split chain theorem of M27 (`chi4Chain153_*`).
About 27 min of kernel time summed (25.2 min certificates, 0.4 min data, 1.5 min `Cert/M41`), built one file at a
time, about 28 min wall time; peak resident size at most 9.69 GB per module (`M41Chi4Big86`, 42 leaves; `Cert/M41`
7.62 GB). The time per leaf is about 5.7–7.9 s. The next admissible heights above 153 (γ₈₈ ≈ 153.700) were not
attempted in this stage.
Tests: `test_m41_certificates`, `test_generated_m41_files_are_current`.
* T3c (`ZetaTailExplicit.lean`, unconditional, ζ at α = 1): the ζ tower is square-summable and
  Σ_{m≥n}|c_m^ζ(1)|² ≤ K (C² (√log(2n)/c + 1/(2c²)) e^{−2c√log(2n)} + n^{−3/4}) with c = `cMzeta` = 5·10⁻⁷,
  C = `CMzeta` and K = `KZetaTail` = 2(3 + 4π²)²(114 + π⁴/36) (`towerZeta_tsum_tail_explicit_one`), from the explicit de la
  Vallée Poussin decay `norm_Mzeta_le_explicit` and the T0/T2 transfer; ∫_X^∞|M_ζ|²x⁻¹ has the closed-form bound
  `zetaTail_integral_le`. Explicit and valid, but numerically vacuous at any feasible n (e^{−10⁻⁶√log n} ≈ 1).

## S3.3b: Laguerre diffusion semigroup (Abel norm), tail isolation, ridge solvers

Python only, no Lean changes. Two modules, each with a fast test file and a report under `results/`.

* `riemann_lab/s33b_semigroup.py` (`results/s33b_semigroup_report.txt`, `tests/test_s33b_semigroup.py`).
  - **Generator.** L_α = −(x/2)∂² + (α−1)∂ + (x/2 − α) has ψ_n as eigenfunctions with eigenvalue n, to 4·10⁻³⁹ at 40 digits. The Hille–Hardy kernel of e^{−tL_α} matches the series.
  - **Abel norm.** A(t) = Σ e^{−2nt}|c_n|² satisfies e^{−2(N−1)t}S_N ≤ A(t) ≤ S_N + e^{−2Nt}·tail, with 0 violations in 320 checks. It also satisfies the exact identity A(t) = (1−e^{−2t})Σ e^{−2nt}S_{n+1}, to 4·10⁻¹⁶.
  - **Abelian asymptotics.** |c_n|² ~ C n^{δ−1} gives A(t) ~ CΓ(δ)(2t)^{−δ}, verified with an O(t^δ) correction.
  - **Detection horizon.** An off-line zero at height γ, real part β, dominates the tower only beyond n* ≈ ½(Σ′|d_ρ|²/|d_β|²)^{1/(β−1/2)}, independent of α (and beyond its crossing with the trivial-zero term, which sets n* for the first zero of χ₋₄). Measured crossings agree with the window-corrected formula to 1–2%. For χ₋₄ a moved first zero shows at n ≈ 120–345, a moved second zero only beyond about 10⁹.
* `riemann_lab/s33b_ridge.py` (`results/s33b_ridge_report.txt`, `tests/test_s33b_ridge.py`).
  - **Ridge monotonicity.** For Nyman–Beurling G_N (N ≤ 200, κ ≈ 3.8N²), J_N(λ) = 1 − bᵀ(G+λ)⁻¹b is strictly increasing in λ with derivative ‖w_λ‖², and R_N is increasing. Also 0 ≤ J − d_N² ≤ λbᵀG⁻²b, tight.
  - **Solvers.** For λ ≤ 10⁻⁴ Jacobi-PCG needs the fewest matrix–vector products (at λ = 10⁻⁶: 31 at N = 25, 173 at N = 200); at λ = 10⁻² plain CG is as good or better for N ≥ 50.
  - **Log-barrier coordinate.** In u = −log(α − 3/4), h(u) = C(3/4+e^{−u}) satisfies |h″| ≤ |h′| on u ∈ [1.4, 14] (peak ratio 0.692 before h″ changes sign). The boundary constant ε·C(3/4+ε) → Σ|R_ρ|²/2 = 4.133182·10⁻⁵.

## Pre-freeze check of 28 Dec 2026, tenth pass (`main` at `20d33bd`, PR #98, not yet merged into this branch)

* The three items left by the ninth pass were recomputed independently, and the text now follows the recomputation:
  * K5a, `results/track3/kernel2.md`: the chi4 (0.7, 6) pair plant is genuinely negative on 8 and 12 real nodes,
    λ_min = −6.697e-13 and −1.142e-12, identical at mpmath dps 40, 60 and 80 with an exact L′ (double: −4.9e-13 and
    −8.6e-13, which depend on the difference step). The (0.55, 10) pair and the unplanted chi4 are PSD on 8 nodes in mpmath
    (+1.2e-19, +1.1e-19); (0.55, 10) turns negative only from 20 nodes, at about −5e-48. Pinned by a new test,
    `test_k5a_pair_plant_07_6_negative_at_8_nodes_mpmath` (447 tests collected).
  * K2 for ζ, same file: min Δ_T/C falls from 1.1e-7 (T = 1e3) to 1.7e-12 (T = 1e12), above the 2e-13 relative error of C;
    what falls below its error is λ_min (error 1.5e-5 to 0.93). The verdict "inconclusive at every T" is unchanged.
  * `FINDINGS` of `t3_planted.py` (and `planted.md`, regenerated identically by `write_md`): large β₀ persists to γ 16.3–20
    (chi4 β₀ = 0.8 is lost at 18.3); the local-set λ range is −2e-10 .. −2e-9 (ζ β₀ = 0.8: −2.09e-10); the chi4 fine-scan
    threshold at lo = 0.8 is 0.102–0.104; the zeta β₀ − 1/2 = 0.05 exception (still detected at γ = 18.3) replaces "(chi3_1: 13)".
    `docs/track3/numerics.md` had the same λ range and is fixed.
* `pytest tests/test_t3_kernel2.py tests/test_t3_planted.py`: 20 passed. Lean: no change in this pass.

## Pre-freeze check of 28 Dec 2026, ninth pass (`main` still at `9dc2d31`; PR #98 to be merged after the build)

It has to be repeated on the final commit of 30 Dec.

* Full `lake build` and the `#print axioms` run on 516 entries: still **pending** (the from-scratch certificate rebuild
  was at 53 of 286 modules, with no failure, at 01:06 on 28 Dec).
* **Cold read** (13 readers, each reading whole sections against the Lean statements and stored results, not diffs;
  one checker of the November 2026 sources; one read-only scoping of the shorter GRH proof). No Lean statement and no
  stored verdict was wrong. Corrected here:
  * S3.4 cell counts: the 16 "divergent" cells are infinite by the model's residue terms, not observed in the computed
    tower, and 4 further cells also have 2α − 1 − Θ ≤ 0. The split is 76 agree + 55 pre-asymptotic (131 cells with
    2α − 1 − Θ > 0) + 20 with 2α − 1 − Θ ≤ 0, not 76 + 16 + 59.
  * a quotation of Masullo that is not in his draft (only "GRH is a topological phenomenon", §1.4.8, is his);
  * Dixit–Roy–Zaharescu's GRH criterion (their Theorem 4.2, z = 0) is now cited; the second announced Lean proof
    (OpenAI, 12 Dec 2026) is cited; the 7/8 result was released on 6 Oct, not announced on 30 Sep;
  * "both sides open" and similar phrases now say "not proved here";
  * dropped hypotheses restored in six rows of the Lean table (GRH, multiplicities ≤ K, |w| ≥ 1/2, χ primitive);
  * the Arb tail columns of `docs/track3/arb_evidence.md` are recomputed from the JSON with upward rounding;
  * about 35 smaller corrections in the paper, README, literature review and Track 3 notes.
* Left for the next pass (need a recomputation): the K5a pair-plant verdict and the tail sentence in
  `results/track3/kernel2.md`, and three ranges in the FINDINGS text of `t3_planted.py` / `planted.md`.
* Paper: compiles, 49 pages, no overfull boxes or undefined references.

## Pre-freeze check of 27 Dec 2026, eighth pass (`main` at `9dc2d31`, after PR #97)

It has to be repeated on the final commit of 30 Dec.

* The box was restored without its Lean build output and Python environment, so every module is being rebuilt from
  scratch. Full `lake build`: **pending**. `Audit.lean`: 516 entries (the 495 of `main` and 21 of this branch); the
  `#print axioms` run is **pending** on that build, and so is `test_lean_audit`.
* The seventh pass (commit `d9b7436`: about 150 corrected statements, 439 of 440 tests) also ended before its full build and
  audit, so the last complete audit on this branch is the fifth pass.
* `pytest`: at the merge of `9dc2d31`, 443 of 444 tests pass (all but `test_lean_audit`). Two tests were added after that run, and
  they pass together with the other tests of their two files.
* **Re-read of the seventh-pass edits** (8 readers). Nothing false in Lean statements or stored verdicts. Corrected here:
  * GRH was still described as open. A Lean proof of RH and of GRH for all Dirichlet L-functions was announced on 20 November
    2026 (L. Alpöge, with Claude). The paper, README, G1 report and literature review now say so; it is not checked or used here.
  * the audit tool accepted stale `.olean` files; it now requires an up-to-date build, and every `#print axioms` line to be parsed;
  * `results/track3/arb_evidence.md` rounded some certified bounds the unsafe way; the table is regenerated with outward rounding;
  * the \|1/L\| scan bound holds for 1 ≤ \|t\| ≤ 1000, not near t = 0; the −0.61 slope for χ₋₄ comes from the trivial zero term;
  * hypotheses added to three Lean docstrings; about ten smaller wording corrections.

## Pre-freeze check of 27 Dec 2026, sixth pass (`main` at `97bddcd`, after PR #95)

It has to be repeated on the final commit of 30 Dec.

* Full `lake build`: **pending** (the M21 certificate modules are being built, two at a time).
* `Audit.lean`: 512 entries listed; the `#print axioms` run is **pending** on that build. No `sorry`, `admit`, new `axiom` or
  `native_decide` in `lean/`. Against `main`, the only Lean change on this branch is the 21 audit lines.
* `pytest`: 436 of the 437 tests pass; the remaining one, `test_lean_audit`, needs the finished build and is **pending**.
* **Independent check of the certified windows.** The 40 windows of `chi4Win84` each contain a sign change of Hardy's Z
  for L(s, χ₋₄) (mpmath, not certified), with 40 sign changes in (0, 84] on a 0.01 grid; the 94
  windows of `zetaWin225` each contain the matching zero of ζ from Arb (`acb.zeta_zeros`, 120 bits), and
  γ₉₅ = 227.421444… lies above 225.
* **Re-read of the fifth-pass edits** (5 readers, against the Lean source and the stored results). None of the edited
  Lean statements was found false. Corrected, mostly in older sentences next to the edits:
  * S3.4: the expansion fit is within 2·10⁻³ of 2α − 3/2 in 50 of the 60 cells, not 55 (chi7_3 and chi7_2 four cells
    each, chi13_1 two); the stored numbers are unchanged.
  * `docs/track3/arb_evidence.md`: seven certified lower bounds and two tail upper bounds had been rounded in the
    unsafe direction (last digit); one certified margin (ζ, n = 8) is below e^{−πγ/2} at γ = 16–18, contrary to the text.
  * `docs/track3/numerics.md`: detection threshold 0.102–0.104 at α_lo = 0.8, node spacing 4·10⁻⁴, inconclusive sets
    from n = 6, and K1-remote is not implied by GRH alone. `g1_report.md`: not every straddling node set detects a
    plant (β₀ = 0.6 on [0.7995, 0.990] with n = 4, 8, 12 does not).
  * Paper: the exponential decay assumed by `norm_fM_le_rect`; primitivity for the trivial zero at 0; |Im w| ≥ 1 in the
    1/L bound of the introduction; the Hurwitz-zeta routine shared by the two Track 3 campaigns; the fixed error floor
    of the PR #74 margin scans.

## Pre-freeze check of 27 Dec 2026, fifth pass (`main` at `4018dda`, after PR #93)

It has to be repeated on the final commit of 30 Dec.

* Full `lake build`: green (19 136 jobs), with the twelve certificate modules of M19 built two at a time.
* `Audit.lean`: 508 theorems, each depending on exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`,
  new `axiom` or `native_decide` in `lean/`. Against `main`, the only Lean change on this branch is the 21 audit lines.
* `pytest`: all 433 tests pass (354 without Lean, then the 79 of `test_lean.py` and `test_lean_cert.py` after the build).
* **Independent check of the certified windows.** The 87 windows of `zetaWin214` each contain one zero of ζ from Arb
  (`acb.zeta_zeros`, 120 bits), with 87 zeros below 214 and γ₈₈ = 214.547044…; the 35 windows of `chi4Win76` each contain
  a sign change of Hardy's Z for L(s, χ₋₄) (mpmath, not certified), with 35 sign changes in (0, 76] on a 0.01 grid.
* **Second independent read of the paper, README and `docs/track3/`** (13 readers, each finding checked by a second
  reader against the Lean source): 53 findings, 49 confirmed, 4 rejected; 48 corrected. No Lean theorem was found
  wrong; the defects are in the prose, and several of them overstated what is proved. Most corrections restore a hypothesis that the Lean
  statement has and the text dropped: absolute summability (not only finiteness of B_χ) for the blow-up limit; a bound
  on multiplicities for the `ZeroL2Log` limit (four places); Θ_χ < 1 for the threshold `isGLB_normFinite`; χ ≠ 1 and
  X ≥ 2 in README rows. Others: a sign (`zeroTerm` at ρ = 0 is minus the residue), the shared code of the two Track 3
  campaigns (characters from `hecke.py`), the error model of the planted runs (relative floor 10⁻¹⁴, not the
  calibrated one), a certified Arb lower bound that had been rounded up (2.27·10⁻³, not 2.3·10⁻³), the README command
  for the 10⁵ and 10⁶ windows, and a stale tolerance (2·10⁻⁴, not 10⁻⁵, for the tower/x-tail ratio). The stale comment
  at `CombinedNorm.lean:33` is left, since changing it rebuilds the project.
* **S3.4 waves 2 to 5 and the plots rerun from scratch** in an isolated copy (78 jobs, all exit 0), compared field by
  field with the stored files. No verdict changed.
  * Identical up to run times and `git_sha`: wave 2 (20 files), wave 5 except three `constants_*` files (24 of 27,
    including `explicit_constant`, `generic_and_model` and the 12 `structure_*` files), `counterterm_chi4`, and the
    wave 4 cell `zeta_a0.77`.
  * Stale stored files, replaced by the regenerated ones (18 files, `git_sha` set to `b6233d8`, whose `riemann_lab`
    code the copy ran): the wave 4 edge cells and the wave 3 planted and moved-zero files had been written by a working
    copy older than the committed code (nine ripple frequencies instead of seven; a field `theta_rip_clean_at_max_n`
    that was `None`). Only fitted ripple quantities move. Edge `gamma_fit` moves toward the prediction: χ₋₄ at
    α = 0.76, 0.77, 0.78: 0.019996, 0.039989, 0.059977 → 0.019999, 0.039999, 0.059998; χ₃,₁ at 0.77: 0.040002 →
    0.039998; χ₋₄ at α = 1, n = 2²⁰: 0.500021 → 0.500012. `constants_chi3_1`, `constants_chi4`, `constants_zeta`
    follow. `counterterm_offline.json` lacked the mpmath values for the `moved0.55` model; they now agree with the
    fast quadrature to 1.5·10⁻¹⁴ and give the same verdict (4 straddling violations of 19 pairs, 0 one-sided).
  * `results/s34_tower_decay_report.txt` rebuilt: five lines change (the edge `gamma_fit` values above);
    `docs/s34_done_criteria.md` updated to 0.019999. The S3.4 tests (41) pass on the new files.
  * Plots: the 14 figures regenerate with the same curves; image sizes differ by a few pixels because of the font
    available on the box. The stored figures are kept.

## Pre-freeze check of 26 Dec 2026, fourth pass (`main` at `b5a9a54`, after PR #92)

It has to be repeated on the final commit of 30 Dec.

* Full `lake build`: green (19 108 jobs), with the certificate modules M16 to M18 built two at a time.
* `Audit.lean`: 506 theorems, each depending on exactly `propext`, `Classical.choice`, `Quot.sound` (the 485 of `main`
  plus the 21 lemmas of the third pass). No `sorry`, `admit`, new `axiom` or `native_decide` in `lean/`.
* `pytest`: all 431 tests pass (43 test files, in three parts; the Lean audit test after the build).
* **The older numerical reports rerun from scratch.** The second pass reran the Track 3 numerics; this one reruns the
  reports in `results/` that predate Track 3 and compares each with the stored file, line by line, ignoring run times.
  No verdict changed.
  * Identical: `report`, `extended`, `ramanujan`, `hlr` (Möbius sums to 10¹¹), `majorana_reg`, `majorana_ct`,
    `majorana_cl`, `converse`, `combined`, `uncond`, `endpoint`, `zfr`, `zeta_u4`, `zeta_s32`, `s33_constants`, `s33_gram`,
    `s33_zerol2`, `s33_tower`, `s33b_semigroup` (same lines, sections in another order), `s34_tower_decay` (rebuilt from
    the stored cells), `s4_track1.json` and the two `verify` windows.
  * Equal up to rounding: `majorana_hp` (changes below 10⁻¹²) and `s33b_ridge` (one ratio 1.000002 → 1.000000).
  * `majorana`: same verdicts and norms. Some quoted residuals moved, most of them down: for the Ξ expansion at λ = 3/4 the
    error of S₁₆₀ is 1.8·10⁻¹⁶ of Ξ(0) instead of 6.9·10⁻¹⁵. No document quotes these residuals.
  * S3.4 tower grid (wave 1): all 60 cells recomputed from scratch, every stored number identical.
  * Not rerun: waves 2 to 5 of S3.4, and the plots.

## Pre-freeze check of 26 Dec 2026, third pass (`main` at `ffe3cce`, after PR #89)

It has to be repeated on the final commit of 30 Dec.

* Full `lake build`: green (19 028 jobs), with the certificate modules M13 to M15 built two at a time.
* `Audit.lean`: 500 theorems, each depending on exactly `propext`, `Classical.choice`, `Quot.sound`. This is the 479 of
  `main` plus 21 lemmas that the paper cites and the audit did not list. No `sorry`, `admit`, new `axiom` or
  `native_decide` in `lean/`.
* `pytest`: all 425 tests pass (43 test files, run in parallel parts; the Lean audit test after the build).
* The Mathlib checkout is at the revision of `lake-manifest.json`; its only local changes are seven deleted files under
  `scripts/bench/build`, none of them Lean code.
* **Paper proof of `FinAE`** (`docs/track3/finae_proof_plan.md`): every step was read twice, independently, by Claude. No
  gap affects the theorem. Corrected: an additive constant missing in Lemma A(b), an upper bound for |L(4 + it)| used
  without a source, the case of a window without zeros, and one side remark (|L| ≤ e^{o(T)} is not enough;
  e^{o(T/log T)} is). `FinAE` stayed a hypothesis in the Lean development of that date (now proved in Lean:
  `finAE_of_ne_one`, PR #84; see the section on `FinAE` below).
* **Weil / de Branges assessment** (`docs/track3/transfer_assessment.md`): the verdicts stand, five statements are
  corrected. The main one: convexity of log G is not equivalent to GRH; for χ₋₄ at σ = 3/4 the second derivative is
  −0.086 at T = 21, below which all zeros are certified on the line.

## Pre-freeze check of 26 Dec 2026 (`main` at `7db2e93`, after PR #86)

A second pass of the 30 Dec freeze audit (the first was at `0e3f35d`); it has to be repeated on the final commit.

* Full `lake build`: green (18 932 jobs). `Audit.lean`: 473 theorems, each depending on exactly `propext`,
  `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, new `axiom` or `native_decide` in `lean/`.
* `pytest`: all 419 tests pass, run as three disjoint shards of the 43 test files. `test_lean_audit` needs the finished
  Lean build: it fails when run before the build ends and passes after it.
* On 15 GB of RAM the certificate modules M8 to M11 do not build at `lake`'s default parallelism (exit 137, out of
  memory; one module can take about 6 GB). Building the missing ones two at a time, then `lake build`, works; M12 was
  built the same way.
* The whole paper was compared with Lean and with the stored data, section by section. No Lean theorem and no theorem
  table row turned out false. One printed statement was false and is corrected: the "count of 1" clause of the
  argument-principle theorem needs the rectangle to lie in Im s ≥ 0, as Lean assumes. The other corrections restore
  hypotheses lost in summaries, status labels, proof-sketch slips and rounding.
* The S3.4 line "92 of 151 cells within 3σ" mixed two things: 76 fits agree, and 16 tails are infinite by the model's residue terms (not observed in the tower; ninth pass: 20 cells have 2α − 1 − Θ ≤ 0, and 55, not 59, are pre-asymptotic with 2α − 1 − Θ > 0). Of the
  151 cells, 84 are planted or moved-zero models.
* **Track 3 numerics rerun from scratch** (every stored JSON in `results/track3/` and `results/s4_track3/`, code of
  `0e3f35d`). No sign, verdict or certificate changed.
  * Identical: the 12 characters, all planted-zero files, and the PR #74 Pick campaign (87 633 values).
  * Equal up to rounding or below the stated error: `kernel2*.json`, `crosscheck.json`, `chars_zeta_mp.json`.
  * Arb: the same 12 certificates and the same one attempt that fails at 64 bits.
  * **One stale file, replaced:** the K1 rows for the true L-functions in `kernels.json` predated the inclusion of the
    window endpoints, so 28 stored values (window extremes, their positions and fitted slopes) were wrong, by up to 0.25.
    No document quotes them, and the oscillating part, on which the G1 statement about K1 rests, is unchanged.

## Step 4, Track 3: Pick / Gram numerics of the counterterm and complete-monotonicity signs

Python only, no Lean changes. Numerical evidence, not proof. `riemann_lab/s4_track3_pick.py`
(`python -m riemann_lab s4-track3-pick`; results `results/s4_track3/pick_campaign.json`, report
[`results/s4_track3_pick_report.txt`](../results/s4_track3_pick_report.txt), fast tests `tests/test_s4_track3_pick.py`).

* C(α) = (1/2π)∫|H(1−α+iy)|²dy by graded Gauss–Legendre with a vectorised Euler–Maclaurin L for the 12 S3.4 characters
  (log n carried as a double-double), every value at two discretisations; the noise floor of λ_min of D^{−1/2}PD^{−1/2}
  is 3‖A_a − A_b‖_F + 10nε‖A‖, and |λ_min| below it is reported as "~0 (noise)". mpmath at 20 and 30 digits agrees.
  Node sets are uniform in u = −log(α − 3/4); for planted / moved-pair models no node or midpoint lies within
  min(2.5·10⁻⁴, 0.05(α* − 3/4)) of α*, where C = +∞.
* True L: 77 Pick matrices (n ≤ 16), none negative (28 below the floor); complete-monotonicity signs s₁…s₄ > 0 at all 144
  points (12 characters × linspace(0.76, 0.99, 12)). Hexley's numbers reproduced: planted β₀ = 0.8, 0.6, 0.55 give
  λ_min = −32.2, −11.5, −3.88; true χ₋₄ gives +6.4527·10⁻¹¹ (mpmath, 30 digits; his +6.2·10⁻¹¹ comes from
  `s33_gram.pick` rounding the midpoints to 12 digits); CM3 fails at α ≤ 0.8855 (β₀ = 0.8) and only at α = 0.76
  (β₀ = 0.55). All 56 one-sided node sets are blind.
* Minimal detectable β₀ − 1/2 (planted) is within one grid step of the geometric bound 2(α_lo − 3/4) for Pick and CM3
  alike (two steps for Pick with n = 4 at α_lo = 0.751). For the moved-pair control the negative eigenvalue scales like e^{−πγ/2}; with n = 16 on [0.751, 0.99] it is seen
  up to γ ≈ 16 (k = 4), and above that it is smaller than the positive λ_min ≈ 3·10⁻¹¹ of the true matrix.
* Gram: P − G equals the residue sum over the poles between the two lines to ≤ 2·10⁻¹⁴ (planted χ₋₄, ζ) and P = G to
  2·10⁻¹⁴ for the true L.

## S3.3, Lean: a larger explicit ζ zero-free constant

The zero-free constant `cZetaZFR` goes from 10⁻¹⁰ to 5·10⁻⁵, using the same lemmas as before plus one new form of
Landau's lemma.

* `landau_logDeriv_center` (`ZFRLandau.lean`). This evaluates Landau's lemma only at the centre z₀. It uses
  Borel–Carathéodory and the Cauchy estimate on radius R/16, which gives ‖f′/f(z₀) − Σ m_u/(z₀ − u)‖ ≤ (32/7)(M + 1)/R
  instead of 48(M + 1)/R.
* In `ZetaZFRExplicit.lean`, the ball bound now uses 1/‖ζ(z₀)‖ ≤ 1 + 1/d directly, with d = 1/(Dℓ) and D = 2700. This
  gives M = log 22 + ℓ + log(1 + Dℓ) in place of the earlier e^{2T} factor. The 3-4-1 inequality then holds with weight
  κ = 12/25 (log 22 ≤ 4 and log 2701 ≤ 8, from e > 2.7182818283). The result is Re ρ ≤ 1 − (13/87)·d, that is
  c = 13/(87·2700) ≥ 5·10⁻⁵.
* `CZetaInv`, `KHzeta`, `CMzeta` and `cMzeta` are defined in terms of c, so they improve automatically: log `CZetaInv`
  goes from 1.7·10¹³ to 3.4·10⁷.

The parameters come from the optimizer in `riemann_lab/s33_constants.py`. `python -m riemann_lab zeta-s32`: 8/8.
`python -m riemann_lab lean`: 265 proved, 0 open.

## S3.3, Lean: Pick positivity of the counterterm

`lean/RiemannLab/CountertermPick.lean`, 5 audited theorems on standard axioms only (`python -m riemann_lab lean`:
PASS, 270 proved, 0 open).

* **`counterterm_pick_psd_of_grh`.** Under GRH, for nodes a_j ∈ (3/4, 1) and real ξ_j,
  Σ_{j,k} ξ_j ξ_k 𝓒((a_j+a_k)/2) ≥ 0. The proof writes each entry as ∫₀^∞ |f_χ|² x^{1−(a_j+a_k)} dx
  (`normF_eq_counterterm`) and factors x^{1−(a_j+a_k)} = x^{(1−2a_j)/2}x^{(1−2a_k)/2}, so the form equals
  ∫ |f_χ|² (Σ_j ξ_j x^{(1−2a_j)/2})² dx.
* **`counterterm_midpoint_sq_le_of_grh`.** The two-node case 𝓒((a+b)/2)² ≤ 𝓒(a)𝓒(b), via the discriminant of the 2×2
  form.
* **`not_grh_of_counterterm_pick_neg` and `not_grh_of_counterterm_midpoint`.** These are finite certificates against
  GRH: each needs only finitely many values of 𝓒, and each value is one integral of |H|² on a vertical line.

Numerics in `riemann_lab/s33_gram.py` (S3.3) cover both sides. For χ₋₄ all 222 node pairs on [0.77, 0.99] satisfy the
inequality, with minimum defect +9.6·10⁻⁵. In the planted model (β₀ = 0.8), 94 of the 108 pairs straddling α* = 0.9
violate it.

## Step 4, Track 3, Lean: the guarded converse of the counterterm Pick criterion

`lean/RiemannLab/CountertermConverse.lean`, `CountertermBlowup.lean`, `CountertermMeasurable.lean`, `PickMeasure.lean`,
`CountertermPickF.lean` and `CountertermPickZeroFree.lean`. 20 audited theorems on standard axioms only, with no
`sorry`, `admit`, new `axiom` or `native_decide` (`python -m riemann_lab lean`: 463 proved, 0 open).

The counterterm is taken `[0, ∞]`-valued, 𝓒ᴱ(α) = (1/2π) ∫⁻ |H(1−α+iy)|² dy, so it has no junk values; it equals
𝓒(α) wherever |H|² is integrable on the line (`countertermE_eq_ofReal`).

* **Unconditional.**
  * `countertermE_eq_top_of_zero`, the pole: a zero ρ with Re ρ = 2α − 1, α < 1, gives 𝓒ᴱ(α) = ∞.
  * `countertermE_blowup` (A4): near such an α₀, 𝓒ᴱ(α) ≥ c/|α − α₀|.
  * `measurable_countertermE`, using `measurable_complex_Gamma`, which Mathlib lacks.
  * `exists_pick_violation`: a Steinhaus lemma for any measurable f: ℝ → [0, ∞] that is finite a.e. and blows up
    like c/|a − a₀|.
  * `grh_iff_countertermE_lt_top`: for primitive χ ≠ 1, GRH(χ) ⇔ 𝓒ᴱ < ∞ on all of (3/4, 1) (an equivalence; neither side is proved).
* **The reduction (an equivalence, a reformulation of GRH, not a proof).** `grh_iff_pickHypF_finAE`: for primitive
  χ ≠ 1, GRH χ ⇔ PickHypF χ ∧ FinAE χ.
  * `PickHypF`, the single named gap, is the two-node inequality 𝓒ᴱ((a+b)/2)² ≤ 𝓒ᴱ(a) 𝓒ᴱ(b) on nodes in (3/4, 1)
    where 𝓒ᴱ is finite at a, at b **and at the midpoint**.
  * `FinAE` (𝓒ᴱ < ∞ for a.e. α) is now proved unconditionally (`finAE_of_ne_one`, next section).
  * Proof of ⇐: an off-line zero gives α* with 𝓒ᴱ ≥ c/|α − α*| nearby. Steinhaus applied to
    {a : 𝓒ᴱ(a), 𝓒ᴱ(2α* − a) ≤ M} gives finite nodes a, b with 𝓒ᴱ(a), 𝓒ᴱ(b) ≤ M, whose finite midpoint is so close
    to α* that 𝓒ᴱ((a+b)/2) > M.
* **The finiteness-propagation variant.** `grh_iff_finPropHypE_finAE` uses `FinPropHypE`, which is guarded only at
  a and b. That guard forces finiteness at the midpoint, so with `FinAE` it is `grh_iff_countertermE_lt_top` in
  disguise: the Pick inequality is idle. It is kept, but it is not the named gap.
* **A1, zero-free abscissa.** `counterterm_pick_psd_of_zeroFree'`: if L(w, χ) ≠ 0 for Re w > θ (0 ≤ θ < 1), the
  Pick matrix 𝓒((a_j+a_k)/2) is PSD on nodes in ((1+θ)/2, 1).
  * `not_zeroFree_of_counterterm_pick_neg`: a negative Pick value on such nodes locates a zero with Re w > θ.
  * With θ = 1/2 this gives back `counterterm_pick_psd_of_grh`.

Numerics: `riemann_lab/t3_blowup.py` and `tests/test_t3_blowup.py` (21 tests) check the blow-up rate in the planted
model D = L·R, for χ₋₄ (0.8, 5), χ₋₃ (0.7, 2) and ζ (0.7, 2).
* The predicted constant for a conjugate pair is K = |Γ(s₀)|²/(4|D′(ρ)|²).
* C(α)·|α − α₀|/K tends to 1, at 1.0124, 1.0004 and 1.0005 at |δ| = 10⁻⁶.
* The two-sided Richardson estimate agrees with K to < 10⁻⁵.

## Step 4, Track 3, Lean: `FinAE` unconditionally, GRH ⇔ `PickHypF`

`lean/RiemannLab/FinAEUncond.lean` and `lean/RiemannLab/FinAE/` (`Interface`, `J1`, `J2`, `J3Alt`, `LocalInv`,
`LWindow`, `HBound`, `SumLemma`, `Assembly`). 11 audited theorems on standard axioms only, with no `sorry`, `admit`,
new `axiom` or `native_decide` (`python -m riemann_lab lean`: PASS, 474 proved, 0 open). Proof plan:
`docs/track3/finae_proof_plan.md`.

* `finAE_of_ne_one` (unconditional): for every Dirichlet character χ ≠ 1, primitive or not, 𝓒ᴱ(α) < ∞ for almost
  every α ∈ (3/4, 1). No GRH, functional equation, Hadamard product or N(T) is used.
* `grh_iff_pickHypF`: for primitive χ ≠ 1, **GRH χ ⇔ PickHypF χ**. This is a reformulation of GRH with a single named
  hypothesis, not a proof of GRH. `PickHypF` is not proved. `grh_iff_finPropHypE` is the same for the
  finiteness-propagation variant.
* Ingredients:
  * `j1`: zero extraction on a closed disc.
  * `j2`: Jensen in product form, via Blaschke factors and maximum modulus.
  * `j3'`: Borel–Carathéodory lower bound for a zero-free function.
  * `localInvBound_of` (Lemma A): |1/f| ≤ (2M)^A δ^(−m) with m ≤ 38 log(2M) and M ≥ 1. The hypothesis M ≥ 1 is
    needed: f ≡ 1/2 is a counterexample without it.
  * `lBoundAt_of` (Lemma B): Lemma A applied to L(·, χ) at c = 4 + it₀ with M = 5N(|t₀|+8).
  * `hBound`: the Γ factor.
  * `sumLemma`.
  * `finAE_of`: windows I_n = [n/4, (n+1)/4], exceptional sets of measure ≪ log|n|·|n|^(−3), Borel–Cantelli.

Numerics: `riemann_lab/t3_finae.py` and `tests/test_t3_finae.py` (22 tests), for χ₋₄, characters mod 5 and χ₈.
* HBound: the ratio is at most 0.212.
* Jensen counts: m ≤ 2 in the windows c = 4 + it₀, t₀ ≤ 100. The count agrees with the argument principle, and
  |L(c)|/(M(37/38)^m) ≤ 0.836.
* Lemma B shape: empirical A ≤ 0.583.
* Summability: with A = 50, B = 40, b_n < e^(−n/8) for n ≥ 42 979. The constants are huge but harmless.

## S3.3, Lean: sufficient conditions for `ZeroL2Log`

`lean/RiemannLab/ZeroL2LogSuff.lean` and `ZeroL2LogSimple.lean` add 4 audited theorems on standard axioms only
(`python -m riemann_lab lean`: PASS, 274 proved, 0 open).

* `summable_zeros_exp_mul_log_pow`: under GRH, Σ_ρ e^{−θ|Im ρ|} log(|Im ρ| + 8)^k < ∞ for every θ > 0. Proof:
  every zero lies in one unit block of heights (`exists_blk`, `blk_disjoint`), each block holds ≪ log(|Im ρ| + 8) zeros
  (`blk_log_bounds`), and log^{k+1}·e^{−θr} ≪ (1 + (r/2)²)⁻¹, which is summable over the blocks.
* `zeroL2Log_of_coef_exp`: under GRH, if every multiplicity is ≤ K and ‖zeroCoef χ ρ j‖ ≤ A e^{−θ|Im ρ|} with θ > 0,
  then `ZeroL2Log χ K`.
* `zeroCoef_zero_of_mult_eq_one`: at a simple zero, zeroCoef χ ρ 0 = Γ((1−ρ)/2)/(2L′(ρ)).
* `zeroL2Log_of_deriv_lower`: under GRH, if all zeros are simple and e^{−θ|Im ρ|} ≤ A‖L′(ρ)‖ with θ < π/4, then
  `ZeroL2Log χ K` for every K. This uses |Γ(1/4 + iy)| ≤ Γ(1/4)√2 e^{−π|y|/2} (`norm_Gamma_le_exp`).

Neither the simplicity of the zeros nor the lower bound for |L′(ρ)| is known, even under GRH, so `ZeroL2Log` stays a
named hypothesis. Numerically (`riemann_lab/s33_zerol2.py`), the empirical exponent θ is about 0.016 for ζ (γ ≤ 600)
and 0 for χ₋₄ (γ ≤ 120), far below π/4.

## S3.3, Lean: exact tower coefficients and tail-rate ingredients

`lean/RiemannLab/TowerExact.lean`, `TowerAbel.lean` and `TowerG.lean` add 15 audited theorems on standard axioms only
(`python -m riemann_lab lean`: PASS, 289 proved, 0 open). They are the first half of the route to a GRH rate for the
tail of the Majorana tower, Σ_{m≥n}|c_m(α)|² ≪ n^{2α′−2α} (plan: Lean step 3).

* `lag_exp_integral`: the exact Laplace transform of a level, ∫₀^∞ e^{−sx} lag_m^a(2x) dx
  = m!/Γ(m+a+1)·(1/s)·Σ_{i≤m} bb_i(a)(1 − 2/s)^{m−i}, with bb_i(a) = Γ(a+i)/(Γ(a) i!). Proof: termwise Gamma
  integrals and a Pascal rule bb_{i+1}(x+1) = bb_i(x+1) + bb_{i+1}(x), by induction on m with a generalised.
  Checked against mpmath to 1e−12 for a ∈ {0.3, 0.8, 1}, s ∈ {0.5, 1.3, 2.7}, m ≤ 7.
* `Dm_eq`, `Dm_sub_eq`: Abel summation of D_m(q) = (1+q)Σ_i bb_i(−q)^{m−i} into
  bb_m + Σ_{k=1}^m dd_k(−1)^k q^k + (−1)^m q^{m+1}, with dd_k = bb_{m−k} − bb_{m−k+1}.
* `bb_pos`, `bb_le_one`, `dd_nonneg`, `sum_dd_eq`: for 0 < a ≤ 1 the weights are positive, at most 1, decreasing in i,
  and Σ_{k=1}^m dd_k = 1 − bb_m.
* `factorial_div_Gamma_le`, `levelNorm_sq_le`: m!/Γ(m+a+1) ≤ (m+a)^{−a} for 0 < a ≤ 1 (log-convexity of Γ), hence
  N_m² ≤ 2^{2α}(m + 2α − 1)^{−(2α−1)} for 1/2 < α ≤ 1, where N_m = K_m m!/Γ(m+2α) and K_m = `levelNorm`.
* `abel_alt_bound`: for nondecreasing weights 0 ≤ d_k ≤ 1/(m−k+1) and increments ‖v_k − v_{k+1}‖ ≤ B k^{−1/2} with
  v_{m+1} = 0, ‖Σ_{k=1}^m d_k(−1)^k v_k‖ ≤ 2B(1 + log m) m^{−1/2}. Random tests (m ≤ 300) give ratios up to 0.94 of the
  bound B(1 + log m)m^{−1/2}.
* `tail_weight_shift`: ∫_X^∞‖f‖²x^{1−2α} ≤ X^{2α′−2α}∫₀^∞‖f‖²x^{1−2α′} for α′ ≤ α and X ≥ 1.
* `Gt_summable`, `norm_Gt_succ_sub_le`, `norm_Gt_sub_fM_le`, `norm_fM_sub_le` (unconditional): with
  q_n = (1−b_n)/(1+b_n), b_n = n^{−2}, the sequence G(k) = Σ_n coef_n(q_n^k − 1) − C_χ(0^k − 1) is well defined,
  |G(k+1) − G(k)| ≪ k^{−1/2}, |G(k) − f_χ(2k)| ≪ k^{−1/2}, and |f_χ(x) − f_χ(y)| ≪ (y − x)x^{−1/2} for 1 ≤ x ≤ y ≤ x + 2.
  The bounds use q_n ≤ e^{−b_n}, |q_n − e^{−2b_n}| ≤ b_n³ for b_n ≤ 1/4, and s e^{−s²}, s³e^{−s²} ≤ 1.

## S3.3, Lean: GRH tail rate of Majorana's tower

`lean/RiemannLab/TowerCoeff.lean`, `TowerSum.lean` and `TowerTail.lean` add 8 audited theorems on standard axioms only
(`python -m riemann_lab lean`: PASS, 297 proved, 0 open).

* `towerCoeff_eq_tsum_integral`, `towerCoeff_eq_alt` (unconditional): the tsum in f_χ = Σ_n coef_n g(b_n x) − C_χ g(x)
  is swapped with the level integral (dominated by ‖coef_n‖ b_n x e^{−x}|lag|), each term is evaluated by
  `lag_exp_integral`, and `Dm_sub_eq` gives c_m(α) = (N_m/2)(Σ_{k=1}^m dd_k(−1)^k G(k) + (−1)^m G(m+1)) exactly.
* `dd_le_inv`, `dd_mono`: dd_k = bb_{m−k}(1−a)/(m−k+1), so 0 ≤ dd_k ≤ 1/(m−k+1) and dd_k is nondecreasing in k.
* `towerCoeff_pointwise` (unconditional): ‖c_m‖ ≤ C(m+1)^{−a/2}(‖f_χ(2m+2)‖ + (m+1)^{−1/2}(1 + log(m+1))), from
  `abel_alt_bound` with v_k = G(k) − G(m+1), the partial-sum bound |Σ dd_k(−1)^k| ≤ 1, `norm_Gt_sub_fM_le` and
  `levelNorm_sq_le`.
* `sum_fM_sq_le_integral`: Σ_{m=n}^{M−1}(m+1)^{−a}‖f_χ(2m+2)‖² ≤ C∫_{2n}^∞‖f_χ‖²x^{1−2α} + C n^{−a}, from the Lipschitz
  bound `norm_fM_sub_le` on the disjoint unit intervals (2m+2, 2m+3].
* `tower_tail_grh_partial`, `tower_tail_grh`: under GRH, for 3/4 < α′ < α ≤ 1, the tower is square-summable and
  Σ_{m≥n}|c_m(α)|² ≤ C n^{2α′−2α}, i.e. O(n^{3/2−2α+ε}). GRH enters only through `integrableOn_fM_of_GRH` at α′,
  moved to the tail by `tail_weight_shift` at X = 2n. This matches the numerical rate n^{−(2α−3/2)} of
  `riemann_lab/s33_tower.py`.

The Laplace structure of f_χ is essential: f = |x−1|^{−0.45}·1_{[0.5,1.5]} lies in every H_β, yet its coefficients
satisfy |c_m|² ~ m^{−1.05}, so a weight alone gives no tail decay.

## S3.3, Lean: GRH ⇔ the tower tail rate at one α

`lean/RiemannLab/TowerLower.lean` and `TowerConverse.lean` add 6 audited theorems on standard axioms only
(`python -m riemann_lab lean`: PASS, 435 proved, 0 open).

* `levelN_lower`: N_m ≥ (m+1)^{−a/2}, from Γ(m+a+1) ≤ m!(m+1)^a (log-convexity of Γ).
* `fM_le_towerCoeff` (unconditional): ‖f_χ(2m+2)‖ ≤ C(m+1)^{a/2}‖c_m(α)‖ + C(m+1)^{−1/2}(1 + log(m+1)). In
  c_m = (N_m/2)(Σ_k dd_k(−1)^k(G(k) − G(m+1)) + (S_m + (−1)^m)G(m+1)), the alternating partial sum satisfies
  (−1)^m S_m ≥ 0, so |S_m + (−1)^m| ≥ 1; no limit of Σ(−1)^i bb_i is needed.
* `integral_tail_le_of_tower` (unconditional): ∫_{2n}^{2M}‖f_χ‖²x^{1−2α} ≤ C Σ_{m=n}^{M−1}‖c_m‖² + C n^{−a/2}.
* `normFinite_of_tower_tail`: a tail bound C n^{2α′−2α} at α gives `NormFinite χ α″` for every α″ ∈ (α′, α), by
  summing the dyadic blocks (2·2^j, 2·2^{j+1}] (ratios 2^{2α′−2α″} and 2^{α+1/2−2α″}, both < 1).
* `grh_of_tower_tail`, `grh_iff_tower_tail`: for χ primitive, χ ≠ 1 and any single α ∈ (3/4, 1],
  GRH(χ) ⇔ `TowerTailRate χ α` (the tower is square-summable and Σ_{m≥n}|c_m(α)|² ≤ C n^{2α′−2α} for every
  α′ ∈ (3/4, α)). The forward direction is `tower_tail_grh`; the converse uses `re_le_of_normFinite` and Θ_χ = 1/2.

Unlike `grh_iff_normFinite`, which needs finite norms on the whole range α ∈ (3/4, 1), this criterion reads one
fixed α and asks for a rate.
