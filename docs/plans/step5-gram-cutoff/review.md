# Independent review: theory-cutoff-removal.md and theory-residue-symmetric.md

Reviewer: independent Claude session, 2027-01-01. Scope: mathematical correctness,
circularity, equivalence to GRH. No Lean build. Numerics: system `python3` + mpmath/numpy
(`OMP_NUM_THREADS=1`, scripts in `/tmp/rev_gram/`, not committed).
Lean definitions checked against `Counterterm.lean` (`counterterm`, `H_eq`, `M_eq_fM_add`),
`GRHToNorm.lean` (`H`, `phi`, `fM`), `CountertermPickF.lean` (`PickHypF`,
`grh_iff_pickHypF_finAE`), `CountertermPickZeroFree.lean`, `CountertermPickTrunc.lean`,
`GRHFromNorm.lean` (`FiniteNorms`), `FinAEUncond.lean` (`finAE_of_ne_one`).

## 1. Beta/Fourier kernel and "G_N depends only on a+b": CONFIRMED

* Kernel `(1/2π)∫Γ(c+iy)Γ(c'−iy)x^{−iy}dy = Γ(c+c') x^c (1+x)^{−c−c'}`: correct (inverse Mellin
  of `(1+u)^{−κ}`, whose Mellin transform is `B(s, κ−s)`). mpmath at `(0.2, 0.13, 2.7)`:
  `2.1443097657957641368` on both sides (imaginary part ~1e−29).
* Bilinear form: the `(m,n)` term is `β_m conj β_n n^{2c_j} m^{2c_k} Γ(κ)(m/n)^{2c_j}(1+m²/n²)^{−κ}
  = Γ(κ) β_m conj β_n (m^{−2}+n^{−2})^{−κ}`, so the exponents `c_j, c_k` enter only through
  `κ = c_j + c_k`. Hence `G_N(a,b) = D_N((a+b)/2)`; `[G_N]` is a Hankel/Pick matrix of `D_N`, PSD
  for every N unconditionally. Independent check (χ₋₄, N = 20, a = 0.82, b = 0.90):
  y-integral `0.048949197630424418869`, bilinear sum `…418871`, midpoint diagonal `…418869`.
* Same fact from the contour viewpoint: `H_N` has no poles in `0 < Re s`, so Theorem 1 of the
  residue note applies with no zero hypothesis. The two notes are mutually consistent.

## 2. Growth N^{2−2σ}, GRH equivalence, limit = x-side norm

* **Absolute double sum ≍ N^{2κ} = N^{2−2σ}: CONFIRMED.** numpy, χ₋₄, N = 500…8000, local
  log₂ slopes: α = 0.80 → 0.81, 0.82, 0.81, 0.81 (predicted 0.8); α = 0.85 → 0.64 … 0.62 (0.6);
  α = 0.95 → 0.38 … 0.32 (0.2; slow approach, consistent with log corrections near σ = 1).
* Signed `D_N(α)` stays bounded and oscillates around the directly computed counterterm
  (`𝓒(0.85) = 0.09861`, `D_8000 = 0.09858`; `𝓒(0.95) = 0.08121`, `D_N ∈ [0.078, 0.090]`),
  as expected since GRH is numerically true at the heights that matter for χ₋₄.
* **`GRH χ ⇔ ∀α∈(3/4,1) D_N(α) → 𝓒(α) ⇔ ∀α sup_N D_N(α) < ∞`: CONFIRMED** (as a chain of
  standard facts, not formalised). (⇒) standard GRH tail bound
  `Σ_{n>N} μχ(n) n^{−w} ≪ N^{1/2−σ+ε}(1+|t|)^ε`; (⇐) Fatou + `grh_of_finiteNorms'`, using
  `M χ = fM χ + C e^{−x}` (`M_eq_fM_add`) and the pointwise limit `f_N → fM`, which needs
  `Σ μχ(n)/n = 1/L(1,χ)` (PNT in APs). The note correctly flags that input.
  Remark: the chain does not actually use Littlewood's criterion; Littlewood is background.
  It is an equivalence with GRH, so the route is **circular** as a proof strategy: agreed.
* **Limit = 𝓝(α), log-convex by Hölder: CONFIRMED with one gap.** `𝓝(α) = ∫|f|² x^{1−2α}dx`
  is a Laplace-type integral of a positive measure in `−2α`, hence log-convex in [0,∞]
  (Hölder), and `[𝓝((a_j+a_k)/2)]` is a Gram matrix whenever finite. Fatou gives
  `liminf D_N ≥ 𝓝` unconditionally. **Gap:** "when `lim D_N(α)` exists it equals `𝓝(α)`" is only
  sketched (§2.3 tail bound). At a single α, a finite limit strictly above 𝓝 (mass escaping at
  `x ≈ N²`) is not excluded by what is written; the global statement (all α) is fine because
  bounded `D_N` on (3/4,1) ⇒ GRH ⇒ `D_N → 𝓒 = 𝓝`. Reword as "`liminf ≥ 𝓝`; `= 𝓝` under a
  zero-free half-plane `Re w > σ' `, `σ' < σ`".
* §3 "(∀α D_N → 𝓒) ⇒ PickHypF; the guard is then automatic": the implication holds, but
  "automatic" is loose: `counterterm` is the real Bochner integral (junk 0 if not integrable),
  so `D_N → counterterm` does not by itself force `countertermE < ⊤`. Harmless because
  PickHypF is guarded.
* §2.2 (MV with effective length `T = O(1)`) and §2.5 (mollifiers) are heuristic; conclusions
  plausible, not checked in detail.
* Repo note: `lean/RiemannLab/GramCutoff.lean` (untracked in this worktree) already contains
  items 2–3 of the note's "residual statements" (`truncGram_psd`, `truncGram_cutoff_removal`,
  `counterterm_gram_psd_of_tendsto`). Items 1 (`G_N = D_N(midpoint)`, bilinear sum) and 4
  (`grh_of_bounded_partial_gram`) are not there.

## 3. Residue formula and symmetric pairs

* `F_jk(s) = H(s)H^*(σ−s)`, `F = |H|²` on `Re s = m`, reflection `F(σ−conj s) = conj F(s)`,
  `Res_{σ−conj p}F = −conj Res_p F`: **CONFIRMED** (algebra rechecked).
* Theorem 2 sign/factor: rectangle `[c_j,m]` counterclockwise gives
  `P_jk − G_jk = Σ_{c_j<Re p<m} Res_p F` with the `1/2πi` normalisation; **CONFIRMED**.
  Pole sets (A) `β ∈ (a_j+a_k−1, 2a_j−1)` and (B) `β ∈ (2a_k−1, a_j+a_k−1)` (zeros of `L(·,χ)`
  itself, not of `L(·,χ̄)`): **CONFIRMED**. `R_ρ = −Γ(s_ρ)/(2L'(ρ))`, `ρ^♯ = 2(1−σ) − conj ρ`
  (same height), explicit (A) residue and (B) = `−conj(A)`: **CONFIRMED**.
  Toy `L = w − ρ`, `ρ = 0.86+3.7i`: reproduced the table row (0.03, 0.20) to 12 digits, and added
  an explicit case-(B) check `(c_j,c_k) = (0.02, 0.10)`: quadrature `0.136987633712+0.003480556i`
  = `−conj(R·H^*(σ−s_ρ))`. Pole-free row gives ~1e−35.
* Good heights: `F(x+iT)` uses `H` at height `T` on both factors; `|Γ(s)Γ(σ−s)| ≍ T^{σ−1}e^{−πT}`.
  **CONFIRMED.** Near-midpoint asymptotic `Res ≈ |Γ(m−iγ/2)|²/(4|L'|²(β−(1−σ)))` and
  "`Re S → +∞` from both sides": **CONFIRMED** (algebra).
* **CORRECTED (sign), §1 last paragraph and §3 "f_+":** moving the inverse-Mellin line from the
  `fM` line (left of all poles, as in `fM_eq_mellinInv_of_zeroFree`) rightwards across `s_ρ`
  gives `f_W = f_χ + Σ Res_{s_ρ}(H(s)x^{−s})`, not minus. Toy check at x = 1.5:
  `(1/2πi)(∫_{(0.2)} − ∫_{(0.02)}) H x^{−s} ds = 0.0286884632955 − 0.0424291130996i`
  `= +R_ρ x^{−s_ρ}`. Same sign fix for `f_+ = f_χ + Σ_ρ Res`.
* **Minor overstatement:** "`normF_eq_counterterm_of_zeroFree` proves both `P_jk` and `G_jk`
  equal `∫|f_χ|²x^{σ−1}`": the Lean theorem only identifies the counterterm (diagonal/midpoint
  P-entries) with the x-side norm; off-diagonal Gram entries `G_jk` do not appear in Lean.
* FE mirror: for `w = 1−2s`, `ρ ↦ 1−conj ρ` becomes `s ↦ 1/2 − conj s` (reflection in
  `Re s = 1/4`), `c ↦ 1/2−c`, `a ↦ 3/2−a`, `u ↦ 1−u`: **CONFIRMED**. FE of `K = Γ(s)/L(1−2s)`:
  rederived from the completed L-function; mpmath at `s = 0.13+2.3i`: even quadratic mod 5
  (no cot factor) and χ₋₄ (with `cot πs`, `ε = 1`) agree to 25 digits. **CONFIRMED.**
  `C_K(α) = (q/π)^{4α−3}C_K(3/2−α)` (even) and the congruence weights: **CONFIRMED**.
* Symmetric pairs: `a_j + a_k = 3/2` forces one node in (3/4,1) and the other in (1/2,3/4), so the
  pair is outside `PickHypF`'s node set by construction. Midpoint node 3/4 ↔ `Re s = 1/4` ↔
  `Re w = 1/2`; critical-line zeros (e.g. `1/2 + 6.0209…i` for χ₋₄) make `|H|² ≍ |y−y₀|^{−2}`
  there, so `𝓒(3/4) = +∞` (Lean: junk real value). `ρ^♯ = 1 − conj ρ` is the FE partner. All
  **CONFIRMED**; conclusion "degenerate, no sign" agreed.
* Verdict §4 ("reformulation, equivalent to GRH globally via `grh_iff_pickHypF_finAE`";
  exponentially weak detection `e^{−πγ/2}`): **CONFIRMED**. Item 2 (local converse on a window W)
  is plausible but unchecked: the blow-up argument of `grh_of_pickHypF_finAE` may need
  nodes near the pole α* that straddle W; state the window conditions explicitly before
  formalising.

## 4. Is "P = G on a zero-free strip" new?

* Full-height, strip (not half-plane) version: **not in the repo.** `ZeroFreeRe χ θ` is a
  half-plane (`θ < Re w`); `normF_eq_counterterm_of_zeroFree`, `counterterm_pick_psd_of_zeroFree'`
  use it. grep found no full-height hypothesis of the form `lo ≤ Re w ≤ hi → L ≠ 0`.
* **But the finite-height strip mechanism already exists:** `CountertermPickTrunc.lean`
  (`pair_shift_bound`, `countertermTrunc_pick_ge`) shifts exactly the kernel
  `F(s)·conj F(conj(σ+τ−s))` on a box `lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y` (zeros right of `hi`
  allowed), with edge error `K e^{−πY}(M+|C_χ|)²`. Theorem 1 is essentially its `Y → ∞` limit
  under (Z)+(D) (need `M(Y)² e^{−πY} → 0`, which (D) provides). So: new as a statement,
  low novelty; reuse `pair_shift_bound` rather than rebuilding from `RectResidue`.
* Unconditional applicability: none (no full-height zero-free strip in `(1/2,1)` is known), as
  the note itself says.

## Summary table

| Claim | Status |
|---|---|
| Beta kernel identity | confirmed (numeric + proof) |
| `G_N(a,b) = D_N((a+b)/2)`, PSD unconditionally | confirmed |
| Absolute double sum ≍ N^{2−2σ} | confirmed (slopes) |
| GRH ⇔ D_N → 𝓒 ⇔ D_N bounded | confirmed (standard; circular as strategy) |
| lim D_N = 𝓝 whenever it exists (pointwise α) | gap: only liminf ≥ 𝓝 shown |
| 𝓝 log-convex (Hölder) | confirmed |
| P − G residue formula, (A)/(B), ρ^♯, signs | confirmed (incl. new case-B check) |
| `f_W = f_χ − ΣRes`, `f_+ = f_χ − ΣRes` | corrected: `+ΣRes` |
| zero-free Lean thm gives G_jk too | overstated (only P / counterterm) |
| FE mirror `s ↦ 1/2 − conj s`, K FE (even/odd) | confirmed (25 digits) |
| Symmetric pair ⇒ node 3/4 ⇒ 𝓒 = +∞ | confirmed; pair leaves (3/4,1) |
| Strip P = G new vs repo | new at full height; finite-height strip version exists (`CountertermPickTrunc`) |
