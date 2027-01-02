# riemann-test-py

A numerical and formal lab around the Riemann Hypothesis and its generalisation to Dirichlet L-functions (GRH),
built alongside a reading of A. M. Masullo's draft *The Music of the Primes* (2026), which claims a proof of GRH
through a trace formula. The Python package is `riemann_lab`; the Lean 4 project is in [`lean/`](lean/).

**Nothing here proves RH or GRH.** Every statement below carries one of three labels: **proved** (machine-checked
in Lean, or a classical theorem), **conditional** (true under stated hypotheses, such as GRH), or **numerical**
(floating-point evidence, not a certificate).

Paper: [docs/paper/combined_norm.pdf](docs/paper/combined_norm.pdf) (arXiv style, with the Lean proof).
Detailed results of every run: [docs/TESTS.md](docs/TESTS.md). Index of all notes: [docs/README.md](docs/README.md).

## Status

**RH and GRH are not proved in this repository.** What is proved in Lean is a set of equivalences and classical
theorems. The central equivalence, `grh_iff_pickHypF`, says that GRH for a primitive character χ ≠ 1 is equivalent to
the named hypothesis `PickHypF` (a log-convexity inequality for the counterterm). `PickHypF` is not proved, so neither
is GRH. The truncated and finite-height Pick statements proved later are unconditional but do not imply `PickHypF`.

Release: [v1.0 — verified lab of GRH criteria](https://github.com/loretoparisi/riemann-test-py/releases/tag/v1.0).

## What is proved in Lean

All entries are registered in `PROVED` in [`riemann_lab/lean_bridge.py`](riemann_lab/lean_bridge.py) and audited through
[`lean/Audit.lean`](lean/Audit.lean): each depends only on Lean's three standard axioms. This list names the main
families; it is not exhaustive.

| Family | Main Lean names | Where |
| --- | --- | --- |
| Combined norm identity, and GRH(χ) ⟺ finite norms on (3/4, 1) | `combined_norm_identity_unconditional`, `grh_iff_finite_norm` | [`CombinedNormFull.lean`](lean/RiemannLab/CombinedNormFull.lean), [`GRHIff.lean`](lean/RiemannLab/GRHIff.lean) |
| GRH(χ) ⟺ `PickHypF`, with `FinAE` proved unconditionally | `finAE_of_ne_one`, `grh_iff_pickHypF` | [`FinAEUncond.lean`](lean/RiemannLab/FinAEUncond.lean) |
| Certified zero counts: N(375) = 185 for ζ, N(153) = 87 for L(s, χ₋₄) | `Cert.riemannZeta_zeros_im_le_375`, `Cert.LFunction_chi4_zeros_im_le_153` | [`lean/RiemannLab/Cert/`](lean/RiemannLab/Cert/) |
| Landau's theorem for Dirichlet series with nonnegative coefficients, with poles, and the one-sided Mellin forms | `LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane`, `ne_zero_of_partialSum_le` | [`LandauNonneg.lean`](lean/RiemannLab/LandauNonneg.lean), [`LandauMellin.lean`](lean/RiemannLab/LandauMellin.lean), [`LandauMellinPoles.lean`](lean/RiemannLab/LandauMellinPoles.lean) |
| One-sided bounds on prime sums ⇒ no zeros to the right of β (conditional bridges) | `riemannZeta_ne_zero_of_psi_le`, `zeroFree_chi4_of_psi_le` | [`LandauMellinPrimes.lean`](lean/RiemannLab/LandauMellinPrimes.lean) |
| de la Vallée Poussin zero-free region, also in explicit form | `exists_zeroFree_riemannZeta`, `exists_zeroFree_LFunction`, `riemannZeta_zeroFree_explicit`, `LFunction_zeroFree_explicit` | [`ZeroFreeRegion.lean`](lean/RiemannLab/ZeroFreeRegion.lean), [`ZetaZFRExplicit.lean`](lean/RiemannLab/ZetaZFRExplicit.lean), [`ZFRExplicitDirichlet.lean`](lean/RiemannLab/ZFRExplicitDirichlet.lean) |
| L(σ, χ₋₄) > 0 for real σ > 0 | `LFunction_chi4_real_pos` | [`Chi4RealPos.lean`](lean/RiemannLab/Chi4RealPos.lean) |
| Schmidt's oscillation theorem ψ(n) − n = Ω±(√n), and Landau–Ingham oscillations from a zero | `psi_sub_omega_pm_sqrt`, `frequently_psi_rpow_of_zero` | [`OmegaPsiHalf.lean`](lean/RiemannLab/OmegaPsiHalf.lean), [`OmegaPsiZero.lean`](lean/RiemannLab/OmegaPsiZero.lean) |
| Hardy's theorem (1914): ζ has infinitely many zeros on the critical line | `hardy_theorem`, `hardy_theorem_infinite` | [`Hardy.lean`](lean/RiemannLab/Hardy.lean), [`Hardy/`](lean/RiemannLab/Hardy/) |
| Mertens' three theorems (1874) with explicit constants: Σ_{n≤x} Λ(n)/n and Σ_{p≤x} log p/p = log x + O(1), Σ_{p≤x} 1/p = log log x + O(1), ∏_{p≤x} (1 − 1/p)⁻¹ ≍ log x | `MertensFirst.abs_mertensSum_sub_log_le`, `MertensSecond.abs_primeRecipSum_sub_loglog_le`, `MertensThird.abs_log_mertensProd_sub_loglog_le`, `MertensThird.mertensProd_mem` | [`MertensFirst.lean`](lean/RiemannLab/MertensFirst.lean), [`MertensPrimeTail.lean`](lean/RiemannLab/MertensPrimeTail.lean), [`MertensSecond.lean`](lean/RiemannLab/MertensSecond.lean), [`MertensThird.lean`](lean/RiemannLab/MertensThird.lean) |
| Mertens' first theorem in the progressions mod 4 (explicit, Dirichlet's method; n ≥ 1): Σ_{p≤x, p≡a (4)} log p/p = ½ log x + O(1) with \|error\| ≤ 12 for a = 1, 3; \|Σ_{n≤x} χ₋₄(n)Λ(n)/n\| ≤ (4/π)(log 3/3 + 2(log 4 + 4)) | `MertensAP4.abs_P1_sub_half_log_le_twelve`, `MertensAP4.abs_P3_sub_half_log_le_twelve`, `MertensAP4.abs_B_le` | [`MertensAP4.lean`](lean/RiemannLab/MertensAP4.lean), [`MertensAP4/`](lean/RiemannLab/MertensAP4) |
| Mertens' second theorem in the progressions mod 4 (explicit; n ≥ 2): Σ_{p≤x, p≡a (4)} 1/p = ½ log log x + O(1) with \|error\| ≤ 19 for a = 1, 3, hence both sums diverge (quantitative Dirichlet mod 4) | `MertensSecondAP4.abs_R1_sub_half_loglog_le`, `MertensSecondAP4.abs_R3_sub_half_loglog_le`, `MertensSecondAP4.tendsto_R1_atTop`, `MertensSecondAP4.tendsto_R3_atTop` | [`MertensSecondAP4.lean`](lean/RiemannLab/MertensSecondAP4.lean) |
| Mertens' third theorem in the progressions mod 4 (explicit; n ≥ 2): exp(−19)·√(log x) ≤ ∏_{p≤x, p≡a (4)} (1 − 1/p)⁻¹ ≤ exp(20)·√(log x) for a = 1, 3, i.e. log of the product = ½ log log x + O(1), hence ∏_{p≤x, p≡a (4)} (1 − 1/p) → 0 | `MertensThirdAP4.prodAP1_mem`, `MertensThirdAP4.prodAP3_mem`, `MertensThirdAP4.logEulerAP1_sub_half_loglog_mem`, `MertensThirdAP4.tendsto_inv_prodAP1_zero` | [`MertensThirdAP4.lean`](lean/RiemannLab/MertensThirdAP4.lean) |
| Hardy's theorem for L(s, χ₋₄): infinitely many zeros on the critical line (classical; not GRH) | `hardy_theorem_chi4`, `hardy_theorem_chi4_infinite` | [`HardyChi4.lean`](lean/RiemannLab/HardyChi4.lean), [`HardyChi4/`](lean/RiemannLab/HardyChi4/) |
| Pólya–Vinogradov inequality | `PolyaVinogradov.polyaVinogradov` | [`PolyaVinogradov.lean`](lean/RiemannLab/PolyaVinogradov.lean) |
| \|L(1, χ)\| ≤ 2 + log N for every nontrivial χ mod N | `LOneBound.norm_LFunction_one_le_two_add_log` | [`LOneBound.lean`](lean/RiemannLab/LOneBound.lean) |
| Truncated Pick positivity for χ₋₄ at every height (finite height, not `PickHypF`) | `countertermTrunc_pick_ge_chi4_cert153_full_window` | [`Chi4PickTruncCertWindow153.lean`](lean/RiemannLab/Chi4PickTruncCertWindow153.lean) |

The Python tests are numerical companions: each `tests/test_*.py` file says in its module docstring what it checks,
and the companions of Lean files name the Lean file they support. Passing tests are floating-point evidence, not proofs.

## Continuous integration

Three checks run on every pull request and on every push to `main`:

| Check | Workflow | What it does |
| --- | --- | --- |
| `pytest` | [tests.yml](.github/workflows/tests.yml) | The full Python suite, split into six shards balanced by measured file durations ([`.github/scripts/pytest_shard.py`](.github/scripts/pytest_shard.py)). The `pytest` job passes only if every shard passes. Tests marked `lean` are left to `python-lean`. |
| `lean` | [lean.yml](.github/workflows/lean.yml) | `lake build` of the whole Lean project, with the certificate modules built one at a time to stay within memory, and cached builds. |
| `python-lean` | [lean.yml](.github/workflows/lean.yml) | After `lean`, reusing its build cache: `python -m riemann_lab lean --skip-build` (axiom audit and numerical cross-checks), a check that every registered proved theorem has a `#print axioms` line in `lean/Audit.lean` and every audited name is registered, and the pytest tests marked `lean`. |

Locally:

```bash
pip install -e .[test,rigorous] sympy
pytest -q                          # full Python suite; the lean-marked audit test skips without a built lean/
cd lean && lake build && cd ..     # Lean build (needs elan)
python -m riemann_lab lean --skip-build   # axiom audit + numerical cross-checks
pytest -q -m lean                  # the Lean-marked tests
```

## Main results

### 1. The combined norm identity, formally verified (and half of the GRH equivalence)

For a Dirichlet character χ, let M̃_χ(x) = Σ_n μ(n)χ(n)/n · (e^{−x/n²} − 1), which is the
Hardy–Littlewood–Ramanujan function M_χ minus its limit 1/L(1, χ) at 0. Lean 4 + Mathlib checks, with no
`sorry`, no named hypothesis and no axiom beyond Lean's standard three:

    ∫₀^∞ x^{s−1} M̃_χ(x) dx = Γ(s) / L(1 − 2s, χ)        for −1 < Re s < 0          (mellin_Mt)

    ∫₀^∞ |M̃_χ(x)|² x^{1−2α} dx = (1/2π) ∫_ℝ |Γ(1−α+it) / L(2α−1−2it, χ)|² dt      for 1 < α < 2
                                                              (combined_norm_identity_unconditional)

The second line used to rest on a named hypothesis (Mellin–Plancherel). That is now proved too: Plancherel in
integral form for L¹ ∩ L² functions (`plancherel`, derived from Mathlib's L² Fourier isometry and tempered
distributions), its Mellin form on a vertical line (`mellin_plancherel`), and the two integrability conditions for
M̃_χ (`MtBounds.lean`).

Lean also checks the GRH-sensitive half as an equivalence (Hardy–Littlewood 1918 for ζ, Garg–Maji 2022 for χ):

    for χ primitive, χ ≠ 1:
    GRH(χ)  ⟺  ∫₀^∞ |M_χ(x)|² x^{1−2α} dx < ∞ for every α ∈ (3/4, 1)          (grh_iff_finite_norm)

⇐ (`grh_of_finiteNorms'`): K(s) = s(∫₀¹ x^{s−1}M̃_χ + ∫₁^∞ x^{s−1}M_χ) + 1/L(1, χ) continues holomorphically to
−1 < Re s < 1/4, K(s) L(1 − 2s, χ) = Γ(s + 1) there by the identity theorem, and the functional equation plus
L(s, χ⁻¹) = conj L(conj s, χ) handle the zeros left of 1/2.

⇒ (`finiteNorms_of_GRH`): Abel summation gives |L(s, χ)| ≤ N|s|/Re s on Re s > 0; under GRH, a holomorphic
logarithm of L on discs in Re w > 1/2 and Borel–Carathéodory turn that into |1/L(w, χ)| ≤ C(|Im w| + 8)^K on
1/2 + δ ≤ Re w ≤ 3; with |Γ(s)| |Im s|^k ≤ Γ(Re s + k) this makes the Mellin transform of M̃_χ − (e^{−x} − 1)/L(1, χ)
decay like (1 + Im² s)⁻¹ on −1/2 ≤ Re s ≤ 1 − α. Mellin inversion, a rectangle contour shift and Plancherel then give
the finite norm.

This is an equivalence, not a proof of GRH: neither side is proved, and nothing here says the norms are finite.

This is the unconditional half of the combined Ramanujan + Majorana + Masullo equation: the left side is the
Ramanujan/Laplace side, which equals Majorana's discrete-series norm ‖F_χ‖²_{D⁺_α} (checked numerically), and the
right side is Masullo's line seminorm.

| Status | What |
| --- | --- |
| **proved** (Lean) | shifted Euler integral ∫x^{s−1}(e^{−x} − 1) = Γ(s); the Tonelli bound and Fubini interchange; the Mellin identity; Plancherel for L¹ ∩ L²; Mellin–Plancherel; the norm identity on 1 < α < 2; Σ μ(n)χ(n)/n = 1/L(1, χ) and the convergence of the series for M_χ; GRH(χ) ⟺ finite norms for every α ∈ (3/4, 1) |
| **proved, unconditional** (Lean) | the classical zero-free region for every χ ≠ 1, primitive or not: L(w, χ) ≠ 0 and \|1/L(w, χ)\| ≤ C log(\|Im w\| + 3) on \|Im w\| ≥ 1, 1 − c/log(\|Im w\| + 3) ≤ Re w ≤ 3 (`zeroFreeRegion_holds`, discharging the former named hypothesis `ZeroFreeRegion`). Proof: Landau's lemma for f′/f minus the nearby zeros (the zeros in the half-radius disc factored out, then maximum modulus, Borel–Carathéodory and Cauchy, with no zero count; `landau_logDeriv`), the 3-4-1 inequality for −L′/L (`logDeriv_341`) and Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + C give de la Vallée Poussin's region for zeros with \|Im ρ\| ≥ 1/2 (`exists_zeroFree_LFunction`); then \|L′/L\| ≪ log(\|t\| + 3) in the region and Gronwall from Re w = 1 + η/log(\|t\| + 3) give 1/L ≪ log t. Corollaries: \|M_χ(x)\| ≤ C exp(−c′√log x) for x ≥ 2 (`norm_M_le_uncond`) and ∫₀^X\|M_χ\|²x^{1−2α} ≤ C(1 + X^{2−2α}exp(−c′√log X)) for α < 1 (`truncNormSq_le_uncond`), constants ineffective. Far weaker than GRH's x^{−1/4} |
| **proved, unconditional** (Lean, ζ) | the same results for ζ, with M_ζ(x) = Σ μ(n)/n · (e^{−x/n²} − 1) (no constant term) and H_ζ(s) = Γ(s)/ζ(1 − 2s) = −2Γ(s + 1)/ζ₁(1 − 2s), ζ₁(w) = (w − 1)ζ(w). The α = 1 endpoint: \|1/ζ₁(w)\| ≤ C(\|Im w\| + 2)^K on 1 ≤ Re w ≤ 3 (`invZeta₁LineBound`), M_ζ is the inverse Mellin transform of H_ζ on Re s = 0 (`Mzeta_eq_mellinInv_zero`), and ∫₀^∞\|M_ζ\|²x⁻¹dx = 𝓒_ζ(1) = (1/2π)∫\|H_ζ(iy)\|²dy (`normMzeta_eq_countertermZeta_one`). Majorana's tower for ζ: the partial sums Σ_{m<n}\|c_m^ζ(α)\|² are bounded iff ∫₀^∞\|M_ζ\|²x^{1−2α} < ∞ for 0 < α < 1 (`towerZeta_bounded_iff_normFiniteZeta`), so RH ⟺ bounded tower sums for every α ∈ (3/4, 1) (`riemannHypothesis_iff_towerZeta_bounded`), and Parseval Σ_m\|c_m^ζ(1)\|² = 𝓒_ζ(1) holds unconditionally (`towerZeta_hasSum_countertermZeta_one`). The classical zero-free region for ζ with \|1/ζ(w)\| ≤ C log(\|Im w\| + 3) (`exists_zeroFree_riemannZeta`, `zeroFreeRegion_zeta`), and from it \|M_ζ(x)\| ≤ C exp(−c′√log x) for x ≥ 2 (`norm_Mzeta_le_zfr`) and ∫₀^X\|M_ζ\|²x^{1−2α} ≤ C(1 + X^{2−2α}exp(−c′√log X)) for α < 1 (`truncNormSqZeta_le_zfr`), constants ineffective. Checked numerically by `python -m riemann_lab zeta-s32`|
| **proved, unconditional** (Lean, ζ, effective) | the zero-free region for ζ with explicit constants: every zero ρ with \|Im ρ\| ≥ 1/2 has Re ρ ≤ 1 − c/log(\|Im ρ\| + 3) with c = `cZetaZFR` = 5·10⁻⁵ (`riemannZeta_zeroFree_explicit`), and ζ(w) ≠ 0, \|1/ζ(w)\| ≤ C log(\|Im w\| + 3) with C = `CZetaInv` = exp(1700/c) = exp(3.4·10⁷) on \|Im w\| ≥ 1, 1 − (c/4)/log(\|Im w\| + 3) ≤ Re w ≤ 3 (`norm_inv_riemannZeta_le_explicit`); ζ(w) ≠ 0 on Re w ≥ 9/10, \|Im w\| ≤ 1/2, w ≠ 1 (`riemannZeta_ne_zero_low_explicit`). Explicit inputs: Σ Λ(n)n^{−σ} ≤ 1/(σ − 1) + 1 on (1, 3] (`vonMangoldt_sum_le_explicit`), \|ζ(s)\| ≤ 11(\|Im s\| + 3) on 1/4 ≤ Re s ≤ 4, \|Im s\| ≥ 1/4 (`norm_riemannZeta_strip_le_explicit`), Landau's lemma at the centre of the disc with constant 32/7 (`landau_logDeriv_center`) and ζ₁(w) ≠ 0 on Re w ≥ 9/10, \|Im w\| ≤ 1/2 (`riemannZeta₁_ne_zero_low`). The constants are far from the best known (c = 1/5.558691 for \|t\| ≥ 2, Mossinghoff–Trudgian–Yang); the point is that they are numerals. Checked numerically by `python -m riemann_lab zeta-s32` (check `effective`) |
| **proved, unconditional** (Lean, ζ, effective decay) | the decay of M_ζ with explicit constants: \|H_ζ(s)\| ≤ K_H e^{−\|Im s\|} with H_ζ holomorphic on 0 ≤ Re s ≤ (c/16)/log(\|Im s\| + 3), c = `cZetaZFR`, K_H = `KHzeta` = exp(2000/c) = exp(4·10⁷) ≈ 10^(1.74·10⁷) (`Hzeta_bound_explicit`), and \|M_ζ(x)\| ≤ C_M exp(−c_M√log x) for x ≥ 2 with C_M = `CMzeta` = 100·K_H, c_M = `cMzeta` = c/100 = 5·10⁻⁷ (`norm_Mzeta_le_explicit`; the rectangle shift of `norm_Mzeta_le_zfr` from Re s = 0 with T = √log x). Explicit inputs: \|Γ(z)\| ≤ 100(1 + \|Im z\|)²e^{−π\|Im z\|/2} on −1/4 ≤ Re z ≤ 7/4, \|z\| ≥ 1/4 (`norm_Gamma_upper_strip_explicit`); Re ζ₁′/ζ₁(σ) ≥ −2/3 on [1, 3] (`logDeriv_riemannZeta₁_ge_explicit`); \|ζ₁(w)\| ≥ 1/10 on 9/10 ≤ Re w ≤ 3, \|Im w\| ≤ 1 (`norm_riemannZeta₁_ge_box`); ζ(w) ≠ 0 on \|Im w\| ≤ 1, Re w ≥ 1 − c/2, w ≠ 1 (`riemannZeta_ne_zero_strip_explicit`). Numerically the true values are far below the Lean constants (max \|Γ\|/shape = 4.90 at z = −1/4; ζ₁′/ζ₁ ∈ [0.335, 0.577]; min\|ζ₁\| = 0.943; max \|H_ζ\|e^{\|Im s\|} = 2.49; \|M_ζ\| ≤ 0.593 on [2, 10¹¹]). Checked numerically by `python -m riemann_lab zeta-s32` (check `effective2`) |
| **proved, certified zero counts** (Lean, finite computation) | N(375) = 185 for ζ and N(153) = 87 for L(s, χ₋₄): the zeros with 0 < Im s ≤ 375 (resp. ≤ 153) are exactly 185 (resp. 87) simple zeros on Re s = 1/2, each in a window of width 10⁻³ (`riemannZeta_zeros_im_le_375`, `LFunction_chi4_zeros_im_le_153`, extending N(367) = 180, N(353) = 171, N(334) = 159, N(313) = 146, N(293) = 133, N(266) = 117, N(249) = 107, N(235) = 99, N(225) = 94, N(214) = 87, N(203) = 81, N(190) = 74, N(175) = 66, N(160) = 58, N(145) = 50, N(135) = 46, N(120) = 38, N(100) = 29, N(75) = 18, N(50) = 10 for ζ and N(150) = 85, N(147) = 83, N(143) = 80, N(138) = 76, N(129) = 70, N(122) = 65, N(112) = 58, N(101) = 51, N(95) = 47, N(91) = 44, N(84) = 40, N(76) = 35, N(68) = 30, N(60) = 25, N(50) = 20, N(45) = 17, N(35) = 12, N(25) = 7 for L(s, χ₋₄)). Proof: argument-principle certificates on rectangles, every boundary leaf checked in the kernel by `decide +kernel` with Euler–Maclaurin interval models (generator `python -m riemann_lab.lean_cert`). These are finite zero counts up to the stated heights, not evidence for RH or GRH beyond them |
| **conditional** (Lean, as an equivalence) | GRH(χ) itself and the finiteness of the norms on (3/4, 1): each is equivalent to the other, neither is proved |
| **proved under GRH** (Lean) | the zero expansion M_χ(x) = Σ_ρ c_ρ x^{−(1−ρ)/2} + r(x) for x > 1, c_ρ = Γ((1−ρ)/2)/(2L′(ρ)), ∫₁^∞\|r\|² x^{−1/2} dx < ∞ (`zeroExpansion_of_GRH`), and from it the blow-up (α − 3/4)‖M_χ‖² → B_χ = (1/8)Σ_ρ\|Γ((1−ρ)/2)/L′(ρ)\|² (`blowup_limit`), for χ primitive, χ ≠ 1, under GRH, simple zeros and Σ_ρ\|Γ/L′\| < ∞. Proof: a contour shift of the inverse Mellin integral from Re s = 1/8 to Re s = 3/8 past all the zeros, along rectangles whose horizontal sides sit at good heights where \|1/L\| ≤ exp(O(log²\|T\|)) (Jensen zero count, Borel–Carathéodory), against the e^{−π\|T\|/2} decay of Γ; the line Re s = 3/8 is bounded through the functional equation. Without simple zeros: if all zeros have multiplicity ≤ K, (α − 3/4)^{2K−1}‖M_χ‖² → ((2K−2)!/2^{2K−1})Σ_{mult ρ = K}\|a_ρ\|² (`blowup_limit_mult`), and the same for the tower (`tower_blowup_mult`). The cutoff laws hold relative to the truncated exponential e_{2K−2}(2h log X) (`xcutoff_law_mult`, `tower_cutoff_law_mult`); at K = 1, e_0 = 1 and blowupConst χ 1 = B_χ (`blowupConst_one`), so these reduce to the simple-zero laws. Under GRH alone, with no summability hypothesis, the blow-up holds from below: liminf (α − 3/4)^{2K−1}𝓒(α) ≥ topConst K Σ_{ρ∈S}\|a_ρ\|² for every finite set S of zeros of multiplicity K (`counterterm_lower_mult`), and a bounded blow-up forces Σ_{mult ρ = K}\|a_ρ\|² < ∞ (`summable_zeroCoef_of_bounded`); if that sum diverges, the rescaled counterterm tends to ∞ (`counterterm_atTop_of_not_summable`). The x-side cutoff law also holds under the named hypothesis `ZeroTailSmall` in place of Σ\|zeroCoef\| < ∞: the normalised tail of f_χ minus the zeros with \|Im ρ\| ≤ T is uniformly small for large T (`xcutoff_law_of_tailSmall`), and the summability hypothesis implies it (`zeroTailSmall_of_summable`). At X = 1 the named hypothesis is equivalent to the blow-up limit itself: under GRH and multiplicities ≤ K, the tail at X = 1 is small (`ZeroTailSmallOn χ K {1}`) if and only if the normalised tail of f_χ at X = 1 tends to blowupConst χ K (`tendsto_iff_zeroTailSmallOne`). The converse direction pairs f_χ against the truncated zero sum on the Mellin side and shows that the cross term tends to the top-coefficient sum (`tendsto_cross_term`). A square-summable condition with a logarithmic weight, `ZeroL2Log χ K`: Σ_ρ(Σ_j\|zeroCoef_j\|²)·log(\|Im ρ\| + 8)^{2K+1} < ∞, implies the tail condition at X = 1 (`zeroTailSmallOne_of_L2Log`) and with it the blow-up (α − 3/4)^{2K−1}‖M_χ‖²_α → blowupConst χ K (`blowup_limit_of_L2Log`). The proof cuts the line Re s = 1 − α into blocks between good heights; on each block H minus the principal parts of its own zeros is bounded by the maximum principle, the zero count per block is O(log), and the zeros above height T enter through Plancherel for finite sums. Removing the summability hypothesis from the upper bound needs lower bounds on \|L^{(K)}(ρ)\| at the zeros, which are open. Sufficient conditions for `ZeroL2Log` are proved: exponential decay of the coefficients with bounded multiplicity (`zeroL2Log_of_coef_exp`), or simple zeros with e^{−θ\|Im ρ\|} ≤ A\|L′(ρ)\| for some θ < π/4 (`zeroL2Log_of_deriv_lower`). Both inputs are open even under GRH. Toward a GRH rate for the tail of the Majorana tower, the tower coefficients of e^{−λx} have an exact finite form (`lag_exp_integral`, `Dm_sub_eq`) with Γ-binomial weights bounded by log-convexity (`levelNorm_sq_le`), and from them, under GRH, the tower tail obeys Σ_{m≥n}\|c_m(α)\|² ≪ n^{2α′−2α} for every 3/4 < α′ < α ≤ 1 (`tower_tail_grh`). The proof uses the Laplace structure of f_χ: c_m = (N_m/2)(Σ_k dd_k(−1)^k G(k) + (−1)^m G(m+1)) exactly (`towerCoeff_eq_alt`), so \|c_m\| ≪ m^{−(2α−1)/2}(\|f_χ(2m+2)\| + m^{−1/2}log m) unconditionally (`towerCoeff_pointwise`); for a general f in H_{α′} the tail need not decay. Conversely, the tail rate at one fixed α forces GRH: for χ primitive, GRH ⇔ Σ_{m≥n}\|c_m(α)\|² ≪ n^{2α′−2α} for all α′ ∈ (3/4, α), at any single α ∈ (3/4, 1] (`grh_iff_tower_tail`). The proof bounds \|f_χ(2m+2)\| by \|c_m(α)\| from below (`fM_le_towerCoeff`), turns the tail rate into ∫_{2n}^{4n}\|f_χ\|²x^{1−2α} ≪ n^{2α′−2α} + n^{−(2α−1)/2}, and sums dyadic blocks to get a finite norm at every α″ ∈ (α′, α) (`normFinite_of_tower_tail`). No theorem is left with `sorry` |
| **definition note** | M_χ is defined in Lean as M̃_χ + 1/L(1, χ). That is now a theorem, not a convention: Lean proves Σ_{n≤X} μ(n)χ(n)/n → 1/L(1, χ) for χ ≠ 1 (`tendsto_sum_mu_div`, via the prime number theorem in progressions and Landau's Σ μχ = o(X)), and that the partial sums of Σ μ(n)χ(n)/n · e^{−x/n²} converge to the Lean M_χ(x) for every x > 0 (`tendsto_M_partial`). So nothing is assumed in `grh_iff_finite_norm`. A Lean `tsum` is still not usable here, because the series converges only conditionally and such a `tsum` is 0 |
| **numerical** | the four-way equality of the norm, the blow-up constant, the off-line-zero controls ([docs/TESTS.md](docs/TESTS.md)) |

Run it: `python -m riemann_lab lean` (needs [elan](https://lean-lang.org); the first build downloads the Mathlib cache).
The Lean build and the axiom audit run on every pull request and every push to `main`; see [Continuous integration](#continuous-integration).

### 2. Tests

| Suite | Command | Result |
| --- | --- | --- |
| Unit tests | `pytest -q` | 1213 tests collected: 1212 pass and 1 (the Lean audit test, marked `lean`) is left to the `python-lean` check |
| Lean build + audit + numerics | `python -m riemann_lab lean` | run by the `python-lean` check; see [Continuous integration](#continuous-integration) |
| Original checks | `python -m riemann_lab report` | zeros on the line in 3 windows to t = 10^6, Robin, Lagarias, Mertens, Li, Weil, GUE |
| Extended criteria | `python -m riemann_lab extended` | 7/7 consistent |
| Ramanujan × Masullo | `python -m riemann_lab ramanujan` | 8/8 consistent |
| Majorana × Masullo | `python -m riemann_lab majorana` | 8/8 consistent |
| Hardy–Littlewood–Ramanujan | `python -m riemann_lab hlr` | 6/6 consistent |
| Combined norm | `python -m riemann_lab combined` | 5/5 consistent |
| Majorana tower as Hilbert–Pólya frame | `python -m riemann_lab majorana-hp` | 5/5 consistent |
| Majorana regularisation of the norm | `python -m riemann_lab majorana-reg` | 5/5 consistent |
| Majorana counterterm at a fixed cutoff | `python -m riemann_lab majorana-ct` | 5/5 consistent |
| Converse on a planted off-line zero | `python -m riemann_lab converse` | 8/8 consistent |
| Unconditional statements (M → 0, α > 1 tail) | `python -m riemann_lab uncond` | 5/5 consistent |
| The α = 1 endpoint (C(1), tower Parseval, 1/L on Re s = 1) | `python -m riemann_lab endpoint` | 5/5 consistent |
| Zero-free region (proved in Lean) ⇒ exp(−c√log x) decay of M | `python -m riemann_lab zfr` | 6/6 consistent |
| ζ case: H_ζ analytic at 0, x^{1/4}M_ζ bounded, norms | `python -m riemann_lab zeta-u4` | 6/6 consistent |
| ζ parity: 1/ζ₁ on 1 ≤ Re w ≤ 3, endpoint Plancherel, tower Parseval, zero-free region, decay, effective constants, explicit H_ζ and M_ζ decay | `python -m riemann_lab zeta-s32` | 8/8 consistent |
| Majorana tower cutoff law | `python -m riemann_lab majorana-cl` | 8/8 consistent |

Raw output is in [`results/`](results/); what each check measures, and the convergence log of every run, is in
[docs/TESTS.md](docs/TESTS.md).

### 3. Majorana's infinite-component tower as a Hilbert–Pólya frame (numerical)

Majorana's infinite-component equations live in lowest-weight representations D⁺_k of SL(2, ℝ). Their compact
generator gives his discrete mass spectrum; the noncompact one, the boost K₁, has spectral measure |Γ(k + iE)|² dE on
the lowest state. That is the weight of Masullo's line Re z = k, so the combined norm is
⟨v₀| |L(1 − 2k − 2iK₁, χ)|⁻² |v₀⟩ in D⁺_k. At k = 1/4 (α = 3/4, the critical line) D⁺_k is the even sector of one
harmonic oscillator, the boost is −(xp + px)/4 (Berry–Keating's xp), and M_χ(x²) is a Möbius sum of squeezed vacua.

As k → 1/4 the Jacobi matrix of |Γ(k + iE)/L(1 − 2k − 2iE)|² dE (a finite symmetric matrix computed from values of L on
a line, with no zeros as input) has eigenvalues that converge to −γ/2 for each zero 1/2 + iγ, with error ∝ 1/4 − k,
and (1/4 − k) × weight → |Γ((1−ρ)/2)|²/(8|L′(ρ)|²), each zero's share of the blow-up constant B_χ. Checked for ζ and
χ mod 3, 4, 5 (weights to 0.2% or better, positions to 10⁻⁴ at 1/4 − k = 10⁻⁵). So the zeros on the critical line are the point spectrum of a
renormalised Majorana boost: a Hilbert–Pólya-type construction.

It is not a proof route on its own. The operator is built from L, so a zero β + iγ off the line would show up only in
D⁺_k with k = (1 − β)/2, not at k = 1/4 (checked with a model L). Showing that no D⁺_k with k < 1/4 has such point
spectrum is the statement L ≠ 0 on 1/2 < Re s < 1, which is GRH. A finite tower is also a poor quadrature near the
line: its eigenvalues near height E are spaced ~π/log(n/E). Prior art: the boost spectral measure is the classical
Meixner–Pollaczek weight, xp is Berry–Keating's (1999) Hamiltonian, and that zeros appear as resonances or absorption
lines of an operator built from ζ is the picture of Connes (1999) and Berry–Keating; what is checked here is the specific
form in Majorana's representations and its link to the Lean blow-up constant. Criteria and convergence log:
[docs/majorana_hp_done_criteria.md](docs/majorana_hp_done_criteria.md), [docs/TESTS.md](docs/TESTS.md).

### 4. Can the Majorana tower regularise the norm? No, and Lean says why

Adding the Majorana tower to the combined norm as a regularisation, either as a cut-off at n tower levels or as a
Tikhonov term ⟨v₀|(|L(1/2 − 2iK₁)|² + ε)⁻¹|v₀⟩, gives a quantity that is finite for every character at a fixed n or
ε. A quantity that is finite with or without off-line zeros cannot detect them, so at a fixed parameter it is not a
GRH criterion. In the limit it gives back the original criterion and nothing more. Lean proves both halves for the
cut-off: `truncNorm_integrable` (∫₀^T |M_χ|² x^{1−2α} < ∞ for every χ, unconditionally) and
`grh_iff_truncNorm_bounded` (GRH ⟺ these are bounded in T for every α ∈ (3/4, 1)). Numerically
(`python -m riemann_lab majorana-reg`):

- The tower cut-off converges slowly, like n^{−2(1−α)}, because M_χ(0) = 1/L(1, χ) ≠ 0.
- With an off-line zero, the fixed cut-off gives the same value as for the true L to 10⁻⁴.
- The Tikhonov version diverges exactly like S/√ε, where S sums over the zeros on the line only.

So the term is rejected. Lean also checks the tower itself: the D⁺_k commutators, the Casimir k(k − 1)
and Majorana's decreasing mass spectrum (`MajoranaTower.lean`).

### 5. A counterterm that keeps the cutoff fixed and still sees off-line zeros

The term that works sits between the two above. Keep the x-side cutoff T fixed and finite, and subtract the boost-side
expectation in D⁺_{1−α}, read off L on the line Re w = 2α − 1 with no cutoff and no ε:

    f_χ(x) = M_χ(x) − e^{−x}/L(1, χ),      N_T(α) = ∫₀^T |f_χ|² x^{1−2α} dx,
    C(α) = (1/2π) ∫ |Γ(1−α+iy) (1/L(2α−1−2iy, χ) − 1/L(1, χ))|² dy,      Δ_T(α) = N_T(α) − C(α).

Subtracting e^{−x}/L(1) removes the constant M_χ(0) that made the tower cut-off slow, and changes no finiteness.
C(α) does not depend on T, so it leaves the T-dependence of N_T alone, including an off-line divergence
T^{β+1−2α}. Under GRH, Plancherel gives C(α) = N_∞(α), so Δ_T < 0 at every cutoff. With an off-line zero β > 2α − 1,
C(α) stays finite but stops matching the norm, and Δ_T turns positive at a finite T.

Lean (`Counterterm.lean`, no `sorry`): `normF_eq_counterterm` (GRH ⇒ N_∞ = C) and `grh_iff_counterterm`: GRH(χ) ⟺
N_T(α) ≤ C(α) for every α ∈ (3/4, 1) and every T ≥ 0. Each inequality compares two finite numbers at a fixed cutoff,
and `not_grh_of_cutoff_excess` says that one violation refutes GRH. The Lean value `counterterm χ α` equals the
true C(α) only when L has no zero on Re w = 2α − 1 (guaranteed under GRH); without that, `1/0 = 0` in Lean can make
it a different finite number, so a computed C(α) is a refutation target only together with that check. `tower_bessel_le_counterterm` gives the same bound
for the Majorana tower sums Σ_{m<n}|c_m|² under GRH (Bessel), given a named identification of the D⁺_α vector.
`CountertermPick.lean` adds a cutoff-free positivity test. Under GRH, every Pick matrix C((a_j + a_k)/2) with nodes
in (3/4, 1) is positive semidefinite (`counterterm_pick_psd_of_grh`); in particular C((a+b)/2)² ≤ C(a)C(b). A single
negative form value, or a single pair of nodes with C(a)C(b) < C((a+b)/2)², refutes GRH (`not_grh_of_counterterm_midpoint`).
The same caveat about the zeros of L on the node lines applies.

Numerically (`python -m riemann_lab majorana-ct`, χ4 and χ3_1, T up to 10⁸):

- C(α) equals the full x-side norm to 10⁻¹⁴. For the true L, Δ_T < 0 at every T and rises to 0 like T^{−(2α−3/2)}.
- With χ4's first zero pair moved off the line, Δ_T > 0 from T = 10³ (β = 0.8, α = 0.8) or 10⁴ (β = 0.8 at α = 0.85,
  β = 0.7 at α = 0.8, β = 0.6 at α = 0.76). After that it grows like T^{β+1−2α}. With no crossed zero (β = 0.8,
  α = 0.95) it stays negative.
- With the same counterterm, the Majorana tower changes sign for the model by level n = 256 (α = 0.8) and
  n = 4096 (α = 0.85), and never for the true L. The plain tower cut-off could not separate the two at any n.

Limits: a finite T with Δ_T ≤ 0 never proves GRH, it only fails to refute it. The crossing cutoff grows without
bound as β → 1/2 or α → (1+β)/2: (β, α) = (0.6, 0.79) has not crossed by T = 10⁸. That an off-line zero forces
Δ_T > 0 at an explicit T is numerical here, not proved. Criteria:
[docs/majorana_counterterm_done_criteria.md](docs/majorana_counterterm_done_criteria.md).

### 6. Majorana's tower as a concrete orthonormal basis (Lean)

Level n of Majorana's tower D⁺_α on L²((0, ∞), x^{1−2α} dx) is
ψ_n(x) = K_n x^{2α−1} e^{−x} λ_n(2x), where K_n = √(2^{2α} Γ(n+2α)/n!) and
λ_n(y) = Σ_{j≤n} (−1)^j C(n, j) y^j / Γ(2α + j). This is the generalised Laguerre polynomial
L_n^{(2α−1)} rescaled by n!/Γ(n+2α). `MajoranaBasis.lean` proves the following with no `sorry`:

- `lag_orthogonal`: ∫₀^∞ y^a e^{−y} λ_m λ_n dy = δ_{mn} n!/Γ(n+a+1) for a > −1. Mathlib has no Laguerre
  polynomials, so this is proved from scratch. The inner sums are n-th forward differences of Pochhammer
  polynomials, which vanish below degree n and give (−1)^n n! at degree n.
- `levelFun_orthonormal` and `levelVec_orthonormal`: the ψ_n are orthonormal in L²(x^{1−2α} dx), as concrete
  vectors in Lean's L²((0, ∞)).
- `tower_sum_le_counterterm`: under GRH, for α ∈ (3/4, 1) and every level n,
  Σ_{m<n} |c_m|² ≤ C(α), where c_m = ∫₀^∞ ψ_m f_χ x^{1−2α} dx. The identification hypothesis of
  `tower_bessel_le_counterterm` is gone.

These ψ_n are the functions whose coefficients the Python FFT computes: the two agree to 10⁻¹⁴ in
`tests/test_majorana_counterterm.py`.

### 7. The Majorana tower is equivalent to GRH (Lean)

`MajoranaComplete.lean` closes the converse, with no `sorry` and standard axioms only:

- `ae_eq_zero_of_moments` (moment uniqueness on the half-line): if u ∈ L²(0, ∞), ∫|u| e^{δx} < ∞ for some
  δ > 0, and ∫ x^k u = 0 for every k, then u = 0 a.e. The twisted moments ∫ x^k e^{isx} u are carried from
  s = 0 to every real s in steps shorter than δ by expanding e^{itx} under the integral (dominated convergence),
  so the Fourier transform of u·1_{x>0} vanishes and Plancherel gives ∫|u|² = 0. No complex analysis.
- `levelVec_orthogonal_eq_bot`, `levelBasis`: completeness of the generalised Laguerre system. For every α > 0
  the ψ_n form a Hilbert basis of L²((0, ∞), x^{1−2α} dx). A vector orthogonal to all levels has all moments
  ∫ x^{(2α−1)/2} e^{−x} x^k g = 0 (triangular elimination: λ_m has degree m and a nonzero leading coefficient),
  and moment uniqueness applied to x^{(2α+1)/2} e^{−x} g gives g = 0.
- `memLp_fVecFun_of_bounded`: the coefficients c_m = ∫ ψ_m f_χ x^{1−2α} dx exist for every χ (|f_χ| grows at
  most linearly). If sup_n Σ_{m<n} |c_m|² < ∞, Riesz–Fischer gives G = Σ c_m φ_m in L², and f_χ − G has every
  tower coefficient zero, so f_χ ∈ L²((0, ∞), x^{1−2α} dx).
- `grh_iff_tower`: for primitive χ ≠ 1, **GRH(χ) ⟺ Σ_{m<n} |c_m(α)|² ≤ C(α) for every α ∈ (3/4, 1) and every
  level n**. `grh_of_tower_bounded` needs only some finite bound for each α.
- `tower_hasSum_counterterm` (Parseval): under GRH, Σ_m |c_m(α)|² = C(α) exactly.

The proof uses no zero expansion of L(s, χ). What remains is the same as for every equivalent form here: an
equivalence is not a proof. A finite computation can refute GRH (one level above C(α)) but cannot confirm it,
because the tower sums approach C(α) from below at a rate set by the zeros.

### 8. The cutoff law of the Majorana tower (numerical)

How much does the tower lose at level n? Put h = α − 3/4 and S_n(α) = Σ_{m<n} |c_m(α)|². Under GRH the zero expansion
gives |f_χ(x)|² a mean of 2B_χ x^{−1/2} for large x, with B_χ = (1/8) Σ_ρ |Γ((1−ρ)/2)/L′(ρ)|². The basis function ψ_m
lives on t ≲ 2m, the turning point of e^{−t} L_m(2t). Together these predict the **cutoff law**

    C(α) − S_n(α) ≈ (B_χ / h) · (2n)^{−2h}.

It is the counterterm of the cutoff with an explicit constant. At fixed n, as α ↓ 3/4, the tail is ~ B_χ/h, which is
the blow-up (α − 3/4) C(α) → B_χ of the full tower (`tower_blowup` in `TowerBlowup.lean`, on its own PR). At fixed α it
holds up to a bounded oscillation from pairs of zeros, not as a limit in n.

Numerically (`python -m riemann_lab majorana-cl`, χ4 and χ3_1, α ∈ {0.76, 0.8, 0.85, 0.9, 0.95}, n up to 16384):

- **The law holds.** For χ4 it is within 8% from n = 512 on, and the fitted scale is 2.00–2.02 at every α. χ3_1, whose
  B is 20 times smaller, reaches the regime at n ≈ 8192, where it is within 3.5% and the scale is 1.95.
- **The scale 2n is the Laguerre turning point.** On the x side the same law holds with X in place of 2n (scale
  1.00–1.01), and the tower tail equals the x-tail at X = 2n to 10⁻⁵ relative from n = 512.
- **(α − 3/4) C(α) → B_χ:** Richardson matches B_χ to 8·10⁻¹⁰ (χ4) and 10⁻¹³ (χ3_1).
- **Earlier detection when B_χ is known.** Adding the law's tail to S_n flags χ4 with an off-line pair at
  n = 64 (β = 0.8, α = 0.8), 1024 (β = 0.8, α = 0.85), 64 (β = 0.7, α = 0.8) and 32 (β = 0.6, α = 0.76). The raw
  excess S_n − C crosses zero only at 256, 4096, 2048 and 4096. There is no false alarm for the true L or for the
  uncrossed model.
- **Without B_χ, partly.** Richardson extrapolation with the rate 2h alone, judged against the true χ4's own
  oscillation level at the same α, fires by n = 512 for three of the four models. That is earlier than the raw
  excess there, but later for (0.8, 0.8), and the level is calibrated on the true L itself.

Limits: the law comes from the zero expansion, so it holds under GRH, and the earlier detection needs B_χ, which
means the low zeros must be known. Criteria: [docs/majorana_cutoff_law_done_criteria.md](docs/majorana_cutoff_law_done_criteria.md).

## Methodology

1. **Criteria before code.** Each run starts from a done-criteria file in [`docs/`](docs/) that fixes what
   "converged" means (agreement of two precisions, two truncations, two independent methods, or a closed form).
   When a criterion turns out to be wrong rather than the numbers, it is amended in that file with the reason.
2. **Independent methods.** Each quantity is computed at least two ways that share no code path: power series
   against Möbius sums against zero expansions; the x side of a norm against the Mellin side, which uses no zeros.
3. **Exact inputs.** Character values come from one table of exact roots of unity, and every cancellation-prone
   step runs at a working precision chosen for it, because x³-type amplification turns 10^−16 into 10^−1.
4. **Controls.** Every criterion is also run on a model with an injected off-line zero, to show it would fail.
   The visibility estimate (weight e^{−π|γ|/4}) records which zeros a check can see at all.
5. **Full run, fix, re-run until converged**, with each failure and its fix logged.
6. **Formal layer.** Statements that can be proved from Mathlib are proved in Lean; anything else is a named
   hypothesis or a `sorry`, and the axiom audit keeps the two lists honest.

## Prior art and what is new

**Prior art, up front.** The central statements of the fifth and sixth runs are known theorems:

| Year | Result | Reference |
| --- | --- | --- |
| 1918 | RH ⇔ Σ (−x)^k/(k! ζ(2k+1)) = Σ μ(n)/n e^{−x/n²} = O(x^{−1/4+ε}); the αβ = π identity (Ramanujan's lost-notebook claim, corrected), assuming simple zeros | G. H. Hardy, J. E. Littlewood, Acta Math. 41 (1918), 119–196, §2.5 |
| 2012 | Character analogues of the αβ identity for even and odd primitive χ (normalised with αβ = 1 and Gauss sums), assuming simple zeros | A. Dixit, Pacific J. Math. 255 (2012), 317–348, Thms 1.9–1.10 ([arXiv:1102.2680](https://arxiv.org/abs/1102.2680)) |
| 2022 | GRH for primitive χ ⇔ Σ χ(n)μ(n) n^{−k} e^{−x/n^ℓ} = O(x^{−k/ℓ+1/(2ℓ)+ε}) (k = 1, ℓ = 2 is our M_χ), plus a one-sided zero expansion | M. Garg, B. Maji ([arXiv:2208.07596](https://arxiv.org/abs/2208.07596)), Thms 2.1–2.2 |

**What is new here, and of what kind.** None of it is a new result about where the zeros are, and none of it
brings RH closer. Each item is labelled by kind: *reformulation* (an equivalent restatement), *corollary* (a
short consequence with a proof sketch, conditional where marked), *numerical extension* or *new test*.

1. **The combined norm identity**, beyond Hardy–Littlewood and Garg–Maji (*reformulation*). Their criterion is a
   sup bound on M_χ. Here it becomes membership in a Hilbert scale, with one norm computed four ways:

       ||F_χ||²_{D⁺_α} = ∫|M_χ(t)|² t^{1−2α} dt = ∫|M_χ(x)|² x^{2c} dx/x = (1/2π)∫|Γ(c+it)/L(1−2c−2it, χ)|² dt,   c = 1 − α,

   with F_χ(w) = Σ μ(n)χ(n) n/(1 − i n² w) the holomorphic (Majorana discrete-series) vector.
   *Statement:* GRH for χ ⇔ F_χ ∈ D⁺_α for every α ∈ (3/4, 1). The proof is the Hardy–Littlewood argument with
   Cauchy–Schwarz and Mellin–Plancherel. ⇒: M_χ = O(x^{−1/4+ε}) and M_χ → 1/L(1, χ) at 0 make every line norm
   finite. ⇐: finite norms on two lines c₁ < c₂ give absolute convergence of the Mellin integral on c₁ < Re s < c₂,
   so Γ(s)/L(1−2s, χ) has no poles in 0 < Re s < 1/4. The same identity for M_χ − 1/L(1, χ) on α ∈ (1, 2) is
   unconditional. *Example:* χ5_2 (even, mod 5) at α = 0.9 has ||F||² = 27.31576149, the same from the x side and
   from |Γ/L|² alone (no zeros), to 4·10^−16.
2. **The critical-line blow-up constant**, beyond Hardy–Littlewood and Garg–Maji (*corollary, conditional*).
   Assume GRH for χ, simple zeros, and that the zero expansion of M_χ converges absolutely. Then
       lim_{α→3/4⁺} (α − 3/4) ||F_χ||²_{D⁺_α} = B_χ = (1/8) Σ_ρ |Γ((1−ρ)/2)/L′(ρ, χ)|².
   *Sketch:* x^{1/4}M_χ(e^u) = f(u) + O(e^{−u/4}), with f(u) = Σ c_ρ e^{iγu/2} almost periodic and Σ|c_ρ| < ∞. Then
   (α − 3/4)∫|M|² x^{1−2α}dx = h∫e^{−2hu}|f(u)|²du + O(h) → (1/2)·mean|f|² = (1/2)Σ|c_ρ|² (Parseval for
   absolutely convergent almost periodic series; distinct ordinates follow from simplicity). It is a mean-square
   version of the amplitude bound, and the fastest-diverging line pins Re ρ: an off-line zero with real part β
   moves the divergence to α = (1+β)/2. We have not found this limit stated in the three papers above. It is
   elementary, so it may well be known elsewhere. *Example:* for ζ, B = 2.139767·10^−10, matched by the
   extrapolated norm to 1·10^−15 relative (`critical-blowup`).
3. **Reciprocity with αβ = π/q, written out in full**, beyond Dixit (*reformulation + new test*). Even χ:
   M_χ(α²) = ε̄ √(π/q)/α · (M_χ̄(β²) − 1/L(1, χ̄)) + Z_χ(α²) + √π/(2α L′(0, χ)). Odd χ:
   N_χ(α²) = ε̄ √(π/q)/α · N_χ̄(β²) + Z^odd_χ(α²), with N_χ(x) = √x Σ μχ(n)/n² e^{−x/n²}. Here ε is the root number.
   It is derived here independently, by a contour shift, with the constant 1/L(1, χ̄) and the trivial-zero term at
   s = 1/2 shown explicitly. We have not checked whether Dixit's normalisation absorbs them. The new part is the
   test: it holds to ≤ 3·10^−14 for ζ and all 32 primitive characters mod 3, 4, 5, 7, 8, 11, 13, at three α and two
   zero heights.
4. **Large-x evidence**, beyond all three (*numerical extension*). Möbius sums to N = 10^7, with exact character
   values and order-3 tails (rigorous Taylor remainder), match the zero expansion up to x = 10^11 for 33
   L-functions. The budget is 2.5·10^−10 x^{−1/4}, and the measured differences are ~10^−13. We did not find
   comparable computations in the three papers.
5. **What the criterion can see**, beyond all three (*elementary estimate + new test*). An off-line zero at height γ
   enters with weight |Γ((1−ρ)/2)| ≈ e^{−π|γ|/4}. At x ≤ 10^11 it is detectable only for γ ≲ 35 (measured, with
   injected zeros). Making it dominant at the RH-verified height 3·10^12 needs log10 x ≈ 4·10^12. Hence agreement at
   reachable x is not evidence about high zeros.
6. **Precision of the classical statements** (*corrections, not new theorems*). The Mellin identity holds
   unconditionally only for M_χ − 1/L(1, χ) on −1 < Re s < 0, by Fubini, not by RMT. Hardy's RMT hypothesis holds
   on each closed half-plane Re z ≥ −δ, δ < 1/4, under GRH, never uniformly on the open one.

## Install and run

```bash
pip install -e .[test,rigorous]   # numpy, scipy, mpmath, matplotlib (+ pytest, python-flint)
pytest -q                   # the full Python suite (tests marked `lean` need lake and a built lean/)
python -m riemann_lab report --quick      # original checks, ~10 s
python -m riemann_lab report              # bigger ranges, ~1 min
python -m riemann_lab extended --quick    # new criteria with convergence verdicts, ~1.5 min
python -m riemann_lab extended            # full run, ~11 min (results/extended_report.txt)
python -m riemann_lab ramanujan --quick   # Ramanujan x Masullo checks, ~6 min
python -m riemann_lab ramanujan           # full run, ~12 min on 4 cores (results/ramanujan_report.txt)
python -m riemann_lab majorana --quick    # Majorana x Masullo checks, ~5 min
python -m riemann_lab majorana           # full run, ~7 min on 4 cores (results/majorana_report.txt)
python -m riemann_lab hlr                # Hardy-Littlewood-Ramanujan investigation, ~28 min (results/hlr_report.txt)
python -m riemann_lab combined           # Ramanujan + Majorana + Masullo combined norm, ~60 min (results/combined_report.txt)
python -m riemann_lab majorana-hp        # Majorana tower as a Hilbert-Polya frame, ~10 min (results/majorana_hp_report.txt)
python -m riemann_lab majorana-reg       # Majorana regularisation of the norm, ~6 min (results/majorana_reg_report.txt)
python -m riemann_lab majorana-ct        # Majorana counterterm at a fixed cutoff, ~5 min (results/majorana_ct_report.txt)
python -m riemann_lab majorana-cl        # Majorana tower cutoff law, ~11 min (results/majorana_cl_report.txt)
python -m riemann_lab lean             # Lean 4: lake build + axiom audit + numerics (needs elan)
python -m riemann_lab turing 1e6 1.0005e6 # Turing's method on one window
python -m riemann_lab verify 100000 102000  # Turing-style check of one window
python -m riemann_lab plots --out docs/plots
```

## Modules

| Module | What it checks | Key functions |
| --- | --- | --- |
| `zeta` | Riemann–Siegel θ and Z(t) (vectorised numpy + mpmath reference), Gram points, N(T) = θ(T)/π + 1 + S(T) by the argument principle | `Z`, `Z_mp`, `gram_point`, `S`, `N_exact` |
| `zeros` | Locates zeros as sign changes of Z and certifies a window: if #sign changes = N(T2) − N(T1), every zero there is on the line (Turing's method) | `find_zeros`, `verify_window`, `gram_law_stats` |
| `primes` | π(x), Li(x), Riemann R(x), Riemann's explicit formula for π(x) and von Mangoldt's for ψ(x), Schoenfeld's RH bound | `pi_explicit`, `psi_explicit`, `check_schoenfeld` |
| `criteria` | Robin (brute force and at colossally abundant numbers up to 10^96000), Lagarias, Mertens, Keiper–Li coefficients λ_n | `robin_bruteforce`, `robin_at_ca`, `lagarias_bruteforce`, `mertens_summary`, `li_coefficients` |
| `explicit_formula` | Guinand–Weil explicit formula with Gaussian test functions; residual ~1e-16 with true zeros; injecting an off-line zero or dropping one breaks it | `check`, `scan` |
| `rmt` | Unfolded spacings vs GUE / GOE / Poisson (KS distance), Montgomery pair correlation | `spacings`, `ks_distances`, `pair_correlation` |
| `toy_trace` | Masullo's Example 1.8.1.1: trace of convolution on R>0/γ^Z computed spectrally, by Poisson summation and as a literal matrix trace | `demo`, `trace_spectral`, `trace_geometric`, `trace_matrix` |
| `turing` | Turing's method: N(g_n) exactly from Trudgian's bound on ∫S(t)dt, no argument principle; sign changes accepted only above Gabcke's Riemann–Siegel error bound | `turing_verify`, `turing_anchor` |
| `dbn` | de Bruijn–Newman heat flow H_t via Gauss–Hermite averaging of ξ; backward collision times of close zero pairs (finite-window Λ estimates); argument-principle check that H_{t0} has no zeros with Im z ≥ y0 for Re z ≤ X | `H`, `window_estimate`, `exact_collision_time`, `rectangle_zero_free` |
| `nyman_beurling` | Báez-Duarte distances d_N (Vasyunin's Gram formula, mpmath Cholesky at two precisions) | `distances`, `summary` |
| `weil` | Weil positivity on families of Gaussian test functions: the Weil matrix built from primes must be positive semidefinite | `check_family`, `weil_matrix`, `scalar_scan` |
| `li_rigorous` | Keiper–Li λ_n to n = 10^4 in Arb ball arithmetic (python-flint), mpmath.iv fallback | `li_coefficients_rigorous`, `summary` |
| `riesz_redheffer` | Riesz function R(x) to 10^10 with a rigorous truncation bound, checked against its zero expansion; det(Redheffer) = M(n) | `riesz`, `riesz_from_zeros`, `redheffer_check` |
| `extended` | Runs the six new checks and gives each a convergence/consistency verdict | `run` |
| `hecke` | Dirichlet L-functions = Hecke L-functions over Q (Masullo's GL(1) case): primitive characters mod 3, 4, 5, 7, 8, 11, 13, Z_χ(t), zeros on the line, argument-principle zero count in the strip, Weil explicit formula for χ, partial Euler products on the 1-line, Nicolas' primorial criterion | `primitive_characters`, `line_zeros`, `winding_count`, `explicit_formula`, `euler_product_1line`, `nicolas_primorials` |
| `ramanujan` | Ramanujan's Master Theorem (Hardy's form) with Bernoulli-number coefficients of L(s, χ); Masullo's Hardy–Sobolev norms via RMT + Mellin–Plancherel; the Hardy–Littlewood–Ramanujan function Σμ(n)χ(n)/n e^{−x/n²} three ways (power series, Möbius sum, zero expansion); Ramanujan's αβ = π identity; Robin's constant at colossally abundant numbers; Ramanujan sums; τ(n) and zeros of L(Δ, s) | `rmt_check`, `hardy_sobolev_check`, `hl_series`, `MobiusTable`, `hl_zero_expansion`, `ramanujan_alpha_beta`, `tau_checks`, `DeltaL` |
| `majorana` | Majorana's infinite-component tower (Gel'fand–Naimark matrices, mass spectrum m/(s+½), tachyonic branch, spectral zeta); D⁺_α of SL(2,ℝ) carried by Cayley + Laplace + Mellin to Masullo's line norms; local RH for the basis (Meixner–Pollaczek); Ξ in that basis; Majorana stars of Jensen polynomials; class D/C BdG matrices and quadratic Dirichlet zeros (theta integral); Majorana's Thomas–Fermi series and its Mellin transform; Norton–Sakuma algebras in exact arithmetic, j coefficients, Rademacher, Weil | `tower_check`, `hardy_sobolev_chain`, `local_rh`, `xi_mp_coefficients`, `majorana_stars`, `bdg_samples`, `QuadraticL`, `tf_series`, `TFMajorana`, `norton_sakuma_check` |
| `majorana_checks` | Runs the eight Majorana × Masullo checks against criteria fixed before they were built ([docs/majorana_done_criteria.md](docs/majorana_done_criteria.md)) | `run` |
| `ramanujan_checks` | Runs the eight Ramanujan × Masullo checks against criteria fixed before they were built ([docs/ramanujan_done_criteria.md](docs/ramanujan_done_criteria.md)) | `run` |
| `hlr` | The Hardy–Littlewood–Ramanujan function M_χ(x) = Σμ(n)χ(n)/n e^{−x/n²} with exact character values: power series, Möbius sum with order-J tails (to x = 10^11 at N = 10^7), residue expansion, Mellin transform on −1 < Re s < 0, Hardy's hypothesis at its edge, the α β = π/q reciprocity for even and odd χ, amplitude, off-line-zero sensitivity | `Series`, `MobiusSum`, `ZeroExpansion`, `mellin_strip`, `reciprocity`, `amplitude_sup`, `log10_x_to_see` |
| `hlr_checks` | Runs the six HLR checks ([docs/hlr_done_criteria.md](docs/hlr_done_criteria.md)) | `run` |
| `combined` | One norm, four computations: Majorana's D⁺_α (holomorphic F_χ(w) = Σμχ(n) n/(1 − i n² w), Paley–Wiener), the Laplace side, Masullo's line seminorm on Re z = 1 − α, and RMT + Plancherel (|Γ/L|² on the line); blow-up at the critical line; an off-line-zero model | `line_norm_x`, `line_norm_mellin`, `Holo`, `hline_integral`, `laplace_weighted`, `B_from_zeros`, `moved_zero_L` |
| `combined_checks` | Runs the five combined checks ([docs/combined_done_criteria.md](docs/combined_done_criteria.md)) | `run` |
| `majorana_hp` | Majorana's tower as a Hilbert–Pólya frame: oscillator realisation of D⁺_{1/4} ⊕ D⁺_{3/4} and xp, the boost K₁ of D⁺_k as the Gauss rule of \|Γ(k + iE)\|², the combined norm as a tower sum, the Jacobi matrix of \|Γ/L\|² dE and its eigenvalues locking onto the zeros | `oscillator_check`, `tower_rule`, `tower_norm`, `arithmetic_measure`, `lanczos_rule`, `point_mass_pred` |
| `majorana_hp_checks` | Runs the five checks ([docs/majorana_hp_done_criteria.md](docs/majorana_hp_done_criteria.md)) | `run` |
| `majorana_reg` | Regularisations of the combined norm by the Majorana tower: coefficients of M_χ in the D⁺ basis by FFT of a generating function, cut-off norms, an off-line-zero model with exact binomial coefficients, Tikhonov on the boost | `tower_coeffs_true`, `tower_coeffs_model`, `partial_norms`, `tikhonov_critical` |
| `majorana_reg_checks` | Runs the five checks ([docs/majorana_reg_done_criteria.md](docs/majorana_reg_done_criteria.md)) | `run` |
| `majorana_counterterm` | Fixed-cutoff norm of f_χ = M_χ − e^{−x}/L(1) from the Möbius sum, the Mellin-side counterterm C(α), tower coefficients of f_χ, off-line models | `counterterm`, `truncated_norms`, `tower_coeffs_f`, `first_crossing` |
| `majorana_counterterm_checks` | Runs the five checks ([docs/majorana_counterterm_done_criteria.md](docs/majorana_counterterm_done_criteria.md)) | `run` |
| `lean_bridge` | Launcher for the Lean 4 project in `lean/`: `lake build`, `#print axioms` audit (proved vs `sorry`), mpmath checks of the Lean statements | `build`, `audit`, `classify`, `numerics`, `run` |
| `plots` | The figures below | `make_all` |

## Figures

| | |
| --- | --- |
| ![](docs/plots/01_hardy_Z.png) | ![](docs/plots/02_prime_staircase.png) |
| ![](docs/plots/03_robin.png) | ![](docs/plots/04_mertens.png) |
| ![](docs/plots/05_li_coefficients.png) | ![](docs/plots/06_gue.png) |
| ![](docs/plots/07_explicit_formula_scan.png) | ![](docs/plots/08_toy_trace.png) |
| ![](docs/plots/09_turing.png) | ![](docs/plots/10_de_bruijn_newman.png) |
| ![](docs/plots/11_nyman_beurling.png) | ![](docs/plots/12_weil.png) |
| ![](docs/plots/13_li_rigorous.png) | ![](docs/plots/14_riesz_redheffer.png) |

## Extending

* Higher windows: `zeros.verify_window(1e6, 1.001e6)` works; numpy Z is O(√t) per point.
* New test functions for the explicit formula: supply `h`/`g` pairs in `explicit_formula`.
* Masullo's restricted-strip trace formula: for F = Q it says the geometric side equals
  the sum over zeros with |Re ρ − 1/2| ≤ α only. `explicit_formula.check(..., extra_zeros=...)`
  shows what an off-line zero would do to that identity.
* Dirichlet L-functions are in `hecke` (Hecke characters of other number fields are not).
* Not implemented: the large-x (asymptotic) half of a de Bruijn–Newman upper bound;
  interval arithmetic outside `li_rigorous`.
