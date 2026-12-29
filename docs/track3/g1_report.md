# Track 3, Gate G1: positivity of the counterterm `C(α)`. Report

Status: Gate G1 report for Step 4, Track 3. Written 2026-12-26 on top of `main` at `338735c` (PR #72, literature review).
Inputs: [`literature_review.md`](literature_review.md); the vault notes on Weil/Li/Bombieri, on Pick/Nevanlinna/de Branges, and on
the converse of Pick (`grok2claude/docs/track3/claude-*.md`); and two numerical campaigns in this repository:

- **[R1]** `riemann_lab/s4_track3_pick.py`, `results/s4_track3_pick_report.txt`, `results/s4_track3/pick_campaign.json`:
  Pick and Gram matrices of `C`, complete-monotonicity signs, planted margins.
- **[R2]** `riemann_lab/s4_track3_kernels.py`, `results/s4_track3_kernels_report.txt`, `results/s4_track3/kernels.json`:
  second-kernel candidates K1, K1′, K2, K3.

Their tests pass on those commits (`tests/test_s4_track3_pick.py`: 9 passed; `tests/test_s4_track3_kernels.py`: 10 passed).

Labels: **[Lean]** proved in Lean on `main` (no `sorry`); **[proved]** complete short argument, not formalised;
**[sketch]** argument given in outline only; **[equiv]** proved, or sketched, to be equivalent to GRH; **[open]**;
**[num]** numerical evidence only (double precision unless stated; no number below is a certificate).

## 1. Summary

Nothing in this report proves GRH, RH, or any new zero-free region. Track 3 looked for a positivity property of the
counterterm `C(α) = (1/2π)∫|H(1−α+iy)|² dy`, `H(s) = Γ(s)(1/L(1−2s) − 1/L(1))`, that holds without GRH and forces GRH.
None was found. What we have: (i) the forward direction (GRH ⇒ Pick PSD) is in Lean, together with refutation
certificates; (ii) Pick PSD of `C` holds *unconditionally* on node sets to the right of a zero-free abscissa (in Lean) and, by a sketch, inside any zero-free band, so finite Pick tests
are blind unless the nodes straddle a pole line `α* = (1+β)/2`; (iii) the converse "Pick PSD ⇒ GRH" can be stated
without junk values and without assuming integrability on every line, and in that form it is equivalent to GRH under an
a.e.-finiteness hypothesis `FinAE` that was proved on paper at G1 (now proved in Lean for every `χ ≠ 1`: `finAE_of_ne_one`, PR #84, so for primitive `χ ≠ 1` GRH ⇔ `PickHypF` alone, `grh_iff_pickHypF`; `PickHypF` is open). That equivalence is a reformulation.
It is the one concrete, checkable claim we propose for the 28–29 Dec Lean reduction. Numerically, none of the 77 Pick matrices for
the 12 true L-functions has a negative eigenvalue beyond the noise floor (28 are undecided), each of the 7 planted or moved
`χ₋₄` control models of §3.3 (real zeros, or a pair at `γ = 6.02`) is detected by some straddling node set, none of the 56 one-sided node sets
gives a negative eigenvalue, and on the fixed span `[0.751, 0.99]` detection of a moved zero pair dies at height `γ ≈ 16–18` for `χ₋₄`
(node sets placed close to `α*` see further; `numerics.md` §2).
This matches the predicted `e^{−πγ/2}` horizon. Of the four second-kernel candidates, K2 is a true equivalence with
GRH that adds nothing new logically, K1 needs extra inputs and its Pick form K1′ is numerically weak, and K3 is false in
the form stated.

## 2. What is proved, conditional, equivalent, open

`χ` is a primitive Dirichlet character, `χ ≠ 1`, unless said otherwise. `C` is the Lean `counterterm` where the line
integrand is integrable; elsewhere `C_E ∈ [0,∞]` denotes the `lintegral` version.

| # | Statement | Status | Lean name on `main` / source |
|---|---|---|---|
| 1 | GRH ⇒ `Σ ξ_jξ_k C((a_j+a_k)/2) ≥ 0` for nodes in `(3/4,1)` | [Lean], conditional on GRH | `counterterm_pick_psd_of_grh` |
| 2 | GRH ⇒ `C((a+b)/2)² ≤ C(a)C(b)` | [Lean], conditional | `counterterm_midpoint_sq_le_of_grh` |
| 3 | negative Pick form, or failed midpoint inequality, ⇒ ¬GRH | [Lean], unconditional | `not_grh_of_counterterm_pick_neg`, `not_grh_of_counterterm_midpoint` |
| 4 | GRH ⇒ `C(α) = ∫₀^∞ |f_χ|² x^{1−2α} dx` | [Lean], conditional | `normF_eq_counterterm` |
| 5 | GRH ⇔ `N_T(α) ≤ C(α)` for all `α ∈ (3/4,1)`, `T ≥ 0` | [Lean], [equiv] | `grh_iff_counterterm` |
| 6 | GRH ⇔ finite weighted norms on `(3/4,1)` | [Lean], [equiv] | `grh_iff_finite_norm`, `grh_iff_normFinite` |
| 7 | `ZeroFreeRe χ (Θ χ)`; `Θ = 1/2 ⇔ GRH`; `ZeroFreeRe χ (1/2) ⇔ GRH` | [Lean] | `zeroFreeRe_Theta`, `Theta_eq_half_iff`, `zeroFreeRe_half_iff` |
| 8 | `ZeroFreeRe χ θ`, `θ < 1` ⇒ `‖H(s)‖ ≤ E(1+Im² s)⁻¹` on `−1/2 ≤ Re s ≤ c' < (1−θ)/2` | [Lean] | `norm_H_le_of_zeroFree` |
| 9 | `N_T` is finite and its Pick matrices are PSD for every `χ`, `T` | finiteness [Lean]; PSD [proved] | `truncF_integrable`, `rpow_midpoint_weight` |
| 10 | Junk: line not integrable ⇒ Lean `counterterm χ α = 0` exactly | [proved] (one line: `integral_undef`) | — |
| 11 | zero `ρ` with `β ∈ (1/2,1)` ⇒ `C_E((1+β)/2) = ∞` | [proved] | converse note §1.2–1.4 |
| 12 | integrable on every line of `(3/4,1)` ⇒ GRH | [proved] (pole bound + Mathlib `not_intervalIntegrable_of_sub_inv_isBigO_punctured` + row 7) | converse note §1.4 |
| 13 | blow-up `C(α) ≥ c/|α−α*|` on both sides of `α*` | [proved, sketch] | converse note (F3) |
| 14 | rate `C(α) = |Res H|²/(2|α−α*|) + O(1)` (simple zero, isolated line) | [sketch] | lit. review §6.3 |
| 15 | Pick PSD on `((1+θ)/2, 1)` given `ZeroFreeRe χ θ`, `θ < 1` | [proved, sketch] | converse note (F1) |
| 16 | `P − G =` residue sum (§4, A3) | [sketch]; [num] to `1e−14` | [R1] §4 |
| 17 | `FinAE`: `C_E(α) < ∞` for a.e. `α ∈ (3/4,1)` | [proved] unconditional; paper proof at G1, now in Lean (`finAE_of_ne_one`, `FinAEUncond.lean`, PR #84) | lit. review §6.4; `finae_proof_plan.md` |
| 18 | GRH ⇔ `FinAE ∧ GuardedPick` | [equiv], [sketch] at G1; two-node form now in Lean (`grh_iff_pickHypF_finAE`) | §4 B2 |
| 19 | GRH ⇔ `QuasiGRH ∧ LineDense ∧ GuardedPick` | [equiv], [sketch] | §4 B3; `QuasiGRH` on `main` (`ConverseTheta.lean`) |
| 20 | K2: GRH ⇔ `P − P^T ⪰ 0` for all `T` and node sets | [equiv]; ⇐ by row 5 | §4 B4 |
| 21 | K1: one-sided bound ⇒ GRH, given no real zeros in `(1/2,1)` | [sketch]; converse needs simple zeros and `Σ|Γ/L′| < ∞` [open] | Pick/Nevanlinna note |
| 22 | GRH ⇒ complete monotonicity of `C` | [open]; not implied by the Laplace representation | lit. review §6.5 |
| 23 | K3: number of negative eigenvalues = fixed function of crossed lines | **false** on the planted test bed [num] | [R2] K3 |

At the time of G1, nothing beyond rows 1–8 (and the finiteness half of row 9) was in Lean. Since then rows 11–13 and 15 and the two-node form of row 18 (`grh_iff_pickHypF_finAE`, with `FinAE` a hypothesis) are in Lean, and since PR #84 so is row 17 (`finAE_of_ne_one`), which removes that hypothesis: `grh_iff_pickHypF : GRH χ ↔ PickHypF χ` for primitive `χ ≠ 1`; see `docs/TESTS.md`.

## 3. Numerical results

All numbers in this section are **numerical evidence, not proof**. Planted models are test beds, not L-functions:
"planted `β₀`" is `D = L(w,χ₋₄)(1 − 2^{β₀−w})`, with zeros `β₀ + 2πik/log 2` and `α* = (1+β₀)/2`; "moved `k`" replaces the `k`-th
zero pair `1/2 ± iγ_k` of `L(·,χ₋₄)` by `β ± iγ_k`, `1−β ± iγ_k`. Pick matrices are diagonally rescaled,
`A = D^{−1/2} P D^{−1/2}`. The noise floor comes from two independent discretisations. "~0" means `|λ_min|` is below
the floor, and no sign is claimed for it.

### 3.1 Pick matrices on the 12 S3.4 characters [R1 §1b]

Nodes are uniform in `u = −log(α − 3/4)` on `[α_lo, 0.99]`. Entries give `λ_min` for `n = 4` and `n = 8`. Larger `n`
gives smaller positive values, or ~0.

| character | `α_lo = 0.751`, n=4 | n=8 | `α_lo = 0.9`, n=4 | n=8 |
|---|---|---|---|---|
| ζ | +4.0e−08 | +2.3e−11 | +3.3e−10 | ~0 |
| χ₋₄ | +6.3e−03 | +9.7e−06 | +9.9e−09 | ~0 |
| χ3_1 | +1.2e−04 | +2.2e−07 | +7.4e−10 | ~0 |
| χ5_2 | +1.7e−04 | +1.6e−07 | +8.2e−09 | ~0 |
| χ5_1 | +5.3e−02 | +1.9e−04 | +1.1e−07 | ~0 |
| χ7_2 | +2.7e−03 | +4.9e−06 | +1.1e−08 | ~0 |
| χ7_3 | +9.5e−02 | +3.4e−04 | +3.4e−07 | ~0 |
| χ8a | +2.7e−03 | +4.9e−06 | +1.1e−08 | ~0 |
| χ8b | +1.2e−01 | +4.1e−04 | +5.8e−07 | ~0 |
| χ11_5 | +1.2e−01 | +4.1e−04 | +4.8e−07 | ~0 |
| χ13_1 | +1.2e−01 | +4.0e−04 | +4.1e−07 | ~0 |
| χ13_6 | +3.5e−02 | +8.5e−05 | +6.7e−08 | ~0 |

Over all 77 true-L matrices, 49 are resolved positive, 28 are ~0 (floor about `1e−12`), and none is negative. Hexley's
node set (8 nodes on `[0.755, 0.985]`) gives `+6.45e−11` for χ₋₄, and mpmath at 20 and 30 digits agrees
(`6.45266841929e−11`). Hexley's `+6.2e−11` comes from rounding the midpoints to 12 digits; the same code with that
rounding gives `+6.28e−11`. Planted `β₀ = 0.55, 0.6, 0.7, 0.8` give `−3.88, −11.5, −31.9, −32.2`; moved `k=1`
(`γ = 6.021`) with `β = 0.6, 0.75, 0.9` gives `−2.13e−2, −2.25e−2, −5.86e−2` [R1 §1a]. ζ is included numerically
only. The Lean statements assume `χ ≠ 1`.

### 3.2 Planted margins versus node span [R1 §3]

Minimal detectable `β₀ − 1/2` for the planted χ₋₄ model. The grid is `0.002 … 0.45`. The geometric bound is the
smallest `β₀ − 1/2` whose pole line `α*` lies above `α_lo`, i.e. `2(α_lo − 3/4)`.

| `α_lo` | bound | Pick n=4 | n=8 | n=12 | n=16 | CM3 (4 / 12 points) |
|---|---|---|---|---|---|---|
| 0.751 | 0.002 | 0.005 | 0.003 | 0.003 | 0.002 | 0.003 / 0.003 |
| 0.755 | 0.010 | 0.02 | 0.02 | 0.01 | 0.01 | — |
| 0.76 | 0.020 | 0.03 | 0.03 | 0.02 | 0.02 | 0.03 / 0.03 |
| 0.775 | 0.050 | 0.1 | 0.1 | 0.1 | 0.05 | — |
| 0.8 | 0.100 | 0.15 | 0.15 | 0.15 | 0.1 | 0.15 / 0.15 |
| 0.85 | 0.200 | 0.3 | 0.3 | 0.3 | 0.2 | — |
| 0.9 | 0.300 | 0.45 | 0.3 | 0.3 | 0.3 | 0.45 / 0.45 |
| 0.95 | 0.400 | 0.45 | 0.45 | 0.45 | 0.45 | — |

With 16 nodes, the margin reaches the geometric bound at every grid point, to grid resolution (the grid has nothing
between 0.3 and 0.45). The margin does not collapse in `β₀`. It is set by the node span alone: a zero is seen as soon
as its line lies inside the span. The pointwise test `(log C)'' < 0` never fires: 0 of 8 cells, and 0 of 1346 points
over all models [R1 §2, §3].

### 3.3 One-sided node sets [R1 §1c]

56 node sets lie entirely on one side of `α*`, over 7 planted and moved models. None of them is negative. Example,
planted `β₀ = 0.8` (`α* = 0.9`): the span `[0.751, 0.990]` gives `−10.4, −21.9, −34.6, −48.7` for `n = 4…16`, while
right-only `[0.905, 0.990]` gives `+2.3e−3, +6.2e−9, ~0, ~0` and left-only `[0.751, 0.895]` gives
`+1.1e−5, +1.2e−8, +1.0e−11, ~0`. This matches table row 15 and lit. review §6.2: Pick is blind on both sides.

### 3.4 Moved pair versus height: the detection horizon [R1 §3]

χ₋₄ with the `k`-th pair moved to `β − 1/2 = 0.05`, Pick on `[0.751, 0.99]`, `n = 16`:

| k | γ_k | λ_min | minimal detectable `β − 1/2` (n=8 / n=16) |
|---|---|---|---|
| 1 | 6.021 | −1.33e−01 | 0.01 / 0.025 |
| 2 | 10.244 | −2.26e−05 | none / 0.025 |
| 3 | 12.988 | −1.02e−07 | none / 0.025 |
| 4 | 16.343 | −3.47e−10 | none / none (0.025 detected, not monotone) |
| 5–10 | 18.29–29.66 | +1.85e−11 to +3.26e−11 | none / none |

The floor is `1e−12`. From `k` to `k+1`, `|λ_min|` falls by factors of `1.7e−4`, `4.5e−3` and `3.4e−3`. The factors
`e^{−πΔγ/2}` for the same steps are `1.3e−3`, `1.3e−2` and `5.1e−3`. So the observed decay is at least as fast as
`e^{−πγ/2}`, as lit. review §6.3 predicts (`|Res H|² ∝ |Γ(s₀)|² ∝ e^{−π|γ|/2}`, times `|L′(ρ)|^{−2}`). We did not fit a
law. CM3 detects `k = 1`, and `k = 2` only non-monotonically (at 0.025).

### 3.5 Complete-monotonicity signs [R1 §2]

`s_k = (−1)^k C^{(k)}(α)`, `k = 1…4`, are computed by Cauchy circles at Hexley's 12 points `linspace(0.76, 0.99, 12)`.
The two circles agree to a relative error of at most `4e−5`.

- True L, all 12 characters: CM3 and CM4 hold at all 144 points, and `(log C)'' > 0` everywhere.
- Planted χ₋₄: `β₀ = 0.55` fails at `α = 0.76` only. `β₀ = 0.6` fails at 0.76 and 0.7809. `β₀ = 0.7` fails at 5 points,
  up to 0.8436. `β₀ = 0.8` fails at all 7 points `≤ 0.8855` and holds at the 5 points above `α* = 0.9`. This matches
  Hexley's preliminary check.
- Moved `k = 1`: `β = 0.75` fails at the 3 points 0.8227–0.8645, just left of `α* = 0.875`. `β = 0.9` fails
  at the 4 points 0.8855–0.9482, left of 0.95.

CM detects from the **left** of `α*`, which fits blow-up from below (lit. review §6.5, Correction 2).

### 3.6 Gram identity `P − G` [R1 §4]

`G_jk = (1/2π)∫ H(c_j+it) conj H(c_k+it) dt`, `c = 1 − a`, with 6 nodes on `[0.755, 0.985]`.

| model | same-side pairs: max `|P−G|/P` | straddling pairs: `|P−G|/P` | after subtracting the predicted residue sum |
|---|---|---|---|
| χ₋₄ true | 2.2e−14 (15 pairs) | — | — |
| χ₋₄ planted 0.8 | 3.6e−15 (10) | 1.0 (5) | 1.8e−14 |
| χ₋₄ planted 0.6 | 6.4e−15 (6) | 1.0–1.1 (9) | 7.5e−15 |
| ζ true | 2.2e−15 (15) | — | — |
| ζ planted 0.8 | 4.0e−15 (10) | 1.0 (5) | 2.0e−14 |
| ζ planted 0.6 | 6.7e−15 (6) | 1.0–1.1 (9) | 6.0e−15 |

### 3.7 Second-kernel candidates [R2]

- **K1, one-sided bound** `Re f_χ(x) ≥ −K x^{−1/4}`, with `x ≤ 1e11`. For all 12 true characters, the almost-periodic part
  stays within `±A`, where `A = Σ|c_ρ|`: `−min/A` lies in `[0.902, 1.000]` and `max/A ≤ 0.9998`. Every part changes
  sign at least 3 times in `[1e6, 1e11]`. So the bound holds with `K ≈ A` and fails for `K = 0`. Planted pairs with
  `β = 0.7, 0.6` at `τ = 3` give `m(1e11) = −1.503, −0.577` (true χ₋₄: about `±1.3e−2`), with envelope slopes
  `0.096 / 0.056` against the predicted `0.10 / 0.05`. **The planted real zero at `β = 0.7` keeps `m > 0` (`+5.5e−5`)
  and is not detected.** Verdict: it survives on the true data and kills the planted pairs. It is blind to real zeros, so
  it needs "no real zero in `(1/2,1)`" as a separate input.
- **K1′, Pick form of K1** `Ψ_K(σ) = Re H(σ) + KΓ(1/4−σ) + K′Γ(1+σ)` on `(−1, 1/4)`. True χ₋₄, χ3_1 and ζ are PSD for
  every `K` tested. **The planted pairs are PSD for every `K ≥ 1e−4`, although their `g` is negative (`−1.49` at
  `x ≈ 3.2e9`).** An exhaustive lattice scan (129777 windows, 2–6 nodes) finds no negative window. Only `K = 0` gives
  negative eigenvalues, of size `−1e−15` to `−1e−26`, confirmed at 100 and 200 digits. The real-zero plant is
  "detected" only through non-positive diagonal entries, i.e. the real pole inside the node range. Verdict: weak.
  Finite node sets do not see a violation of `g ≥ 0` that occurs at large `x`.
- **K2, Loewner domination** `P − P^T ⪰ 0`, with `T = 56 … 1e16`. True χ₋₄: no failure on 5 node sets. Planted real
  `β₀ = 0.8` and planted pair `(0.7, 3)`: first failure at `T = 56`–`178` on every straddling or left-only node set, and no
  failure on right-only sets. Off-diagonal entries detect earlier than the diagonal `N_T ≤ C`: for `[0.8617, 0.9417]`
  the Loewner test fails at `T = 56` and the diagonal at `T = 1e4`; for the pair on `[0.7617, 0.8817]`, at `56` and
  `1e3`. A band check confirms that `C` equals the residue-corrected x-side norm `‖f − crossed‖²` to `3e−14` – `3e−13`
  at `α = 0.80, 0.85, 0.88`. Verdict: it is a true equivalence (row 20) and gives earlier certificates. It adds nothing
  logically new.
- **K3, eigenvalue count.** Over 50 Pick matrices (5 planted configurations with 1–3 lines, several node sets each), the number of negative eigenvalues equals
  the number of crossed lines in only 13 cases. It equals `Σ_lines min(#left, #right)` in 32. For one line
  (`β₀ = 0.8`) it grows with `n`: 1, 2, 3, 4, 5 negatives for `n = 4, 6, 8, 10, 12`. mpmath at 25 digits confirms two
  rows. Verdict: false as stated.

## 4. Candidate claims

Common notation: `C_E(α) := (1/2π)∫⁻ |H(1−α+iy)|² dy ∈ [0,∞]`; `α*(ρ) = (1+Re ρ)/2`;
`LineIntegrable χ α :⇔ y ↦ |H(1−α+iy)|²` is integrable (equivalently `C_E(α) < ∞`, given a.e.-measurability on the line).

### (a) Provable now, unconditionally (not yet formalised)

**A1. Pick positivity right of a zero-free abscissa.** Let `χ ≠ 1`, `0 ≤ θ < 1`, `ZeroFreeRe χ θ`. Then for all `n`,
nodes `a_j ∈ ((1+θ)/2, 1)` and `ξ ∈ ℝⁿ`, every midpoint line is integrable and `Σ ξ_jξ_k C((a_j+a_k)/2) ≥ 0`. With
`θ = Θ χ` (`zeroFreeRe_Theta`) this is Pick PSD on `((1+Θ)/2, 1)`, an empty interval when `Θ = 1`. *Proof plan:* copy
`normF_eq_counterterm` using `fM_eq_mellinInv_of_zeroFree`, `norm_H_le_of_zeroFree` and `weighted_norm_eq_of_mellinInv`.
The body of `counterterm_pick_psd_of_grh` then goes through unchanged. [proved, sketch]. *Consequence:* a certificate
whose nodes all lie in `((1+Θ)/2,1)` can never refute GRH.

**A2. Integrability on every line is GRH.** Let `χ` be primitive, `χ ≠ 1`. If `LineIntegrable χ α` for every
`α ∈ (3/4,1)`, then `GRH χ`. Also, ¬`LineIntegrable χ α` ⇒ `counterterm χ α = 0`. *Proof:* a zero `ρ` with
`Re ρ ∈ (1/2,1)` gives `‖H(s)‖ ≥ κ/‖s − s₀‖` near `s₀ = (1−ρ)/2` (`eventually_L_eq`, `Lfac_spec`, `H_eq`). That is not
integrable on the line through `s₀`. Then apply `zeroFreeRe_half_iff`. [proved]. This statement is the reason the
converse must not assume integrability everywhere.

**A3. Residue identity `P − G`.** Let `χ` be real, `χ ≠ 1`, and `0 < c_j < c_k < 1/4`, with `S = c_j + c_k` and
`m = S/2`. Assume: (i) no pole of `H` lies on `Re s ∈ {c_j, m, c_k}`; (ii) the poles in the strip `c_j < Re s < c_k`
have residues `r_p` with `Σ_p |r_p|·|H(S − p̄)| < ∞`; (iii) there are heights `T_n → ∞` on which
`sup_{c_j ≤ Re s ≤ c_k} |H(s)H(S−s)| → 0`. Then

`C(1−m) − G_jk = Σ_{c_j<Re p<m} r_p · conj H(S − p̄) − Σ_{m<Re p<c_k} conj(r_p) · H(S − p̄)`.

Under GRH both sums are empty, so `P = G`. *Proof:* shift the contour of `F(z) = H(z)H(S−z)` from `Re z = c_j` to
`Re z = m`. [sketch]. Hypothesis (iii) holds with `|Γ|² ≍ e^{−π|t|}` once `1/L` grows sub-exponentially on a suitable
`T_n` (Vault Pitfall 4: classical for ζ, but needs checking for `L(·,χ)`). [num] to `1e−14` (§3.6). This identity is
the Weil-type "two pairings agree" structure. It is not a positivity statement.

**A4. Blow-up.** If `L(ρ,χ) = 0` with `Re ρ ∈ (1/2,1)`, then `C_E(α*) = ∞`, and there are `c, δ > 0` such that
`C_E(α) ≥ c/|α−α*|` for `0 < |α−α*| < δ`. [proved, sketch] (converse note F3; on non-integrable lines `C_E = ∞`).

### (b) Equivalent to GRH (reformulations, not progress)

**B1. Hyp_PickF** (lit. review §6.4): for all `a, b ∈ (3/4,1)` with `C_E(a), C_E(b), C_E((a+b)/2) < ∞`,
`C_E((a+b)/2)² ≤ C_E(a) C_E(b)`.

**B2. `GRH ⇔ FinAE ∧ GuardedPick`.** Here `FinAE :⇔ C_E < ∞` a.e. on `(3/4,1)`, and
`GuardedPick :⇔ Σ ξ_jξ_k C_E((a_j+a_k)/2) ≥ 0` whenever every midpoint value is finite.
⇒: GRH gives `C_E < ∞` everywhere (`H_line_mem`), and row 1 gives the form. ⇐ [sketch]: take a zero with
`α* ∈ (3/4,1)` and `r₀` with `[α*−2r₀, α*+2r₀] ⊂ (3/4,1)`. Choose `K₀` with `|{C_E > K₀}| < r₀/2`. This needs
measurability of `α ↦ C_E(α)` and continuity from above. By A4 and `FinAE`, pick `m` with `|m−α*| < r₀` and
`K₀ < C_E(m) < ∞`. A measure count gives `h ∈ (0,r₀)` with `C_E(m±h) ≤ K₀`. The 2-node guarded form then gives
`C_E(m)² ≤ K₀² < C_E(m)²`, a contradiction. So `ZeroFreeRe χ (1/2)`, and GRH follows by `zeroFreeRe_half_iff`.
*Checked against the converse analysis note:* this route needs no `QuasiGRH`. It uses only the `n = 2` case, so
`GuardedPick` may be replaced by B1. The Pick content is not idle, unlike Hyp_PickE (lit. review §6.4), because the
quantitative inequality meets the blow-up.

**B3. `GRH ⇔ QuasiGRH ∧ LineDense ∧ GuardedPick`** (converse note H_C). `LineDense :⇔` integrable lines are dense in
`(3/4,1)`. ⇐ [sketch, with a lemma-by-lemma Lean plan; not compiled]: take a zero with `Re ρ₀ > Θ − η`. Use `QuasiGRH`
(`Θ < 1`) and `norm_H_le_of_zeroFree` to get a uniform bound `C(b) ≤ K` on `[b₀,1)`, `b₀ > (1+Θ)/2`. Use `LineDense` to
choose `a < α* < m_n ↓ α*`, `b_n = 2m_n − a ∈ [b₀,1)`. Then `C(m_n)² ≤ C(a)K` contradicts A4. I checked every step of
that note's §2.2 against the definitions on `main`. The interval for `j₀` is nonempty because `Θ > 1/2` gives
`θ* = (1+Θ)/2 > 3/4`. I find no gap beyond the stated new lemmas (F2, F3, the pole bound). **Precision:** that note
calls `PickConverse := GuardedPick → GRH` "the named hypothesis". Under B3 it is a *theorem* given `QuasiGRH ∧ LineDense`.
Under B2 together with `FinAE` (a sketch at G1, now in Lean: `finAE_of_ne_one`) it is an unconditional theorem. So the converse-of-Pick implication is not
where the difficulty lies. The difficulty is `GuardedPick` itself, which is equivalent to GRH. B2 is preferable to B3:
`QuasiGRH` is not proved here (proofs of it, and in November 2026 of GRH itself, have been announced by others; not checked and not used here, see the introduction of the paper), while `FinAE` is proved (a paper proof at G1; in Lean since PR #84, `finAE_of_ne_one`). Also, `FinAE ⇒ LineDense`.

**B4. K2.** GRH ⇔ for all `T ≥ 0` and all node sets in `(3/4,1)`, `[C(m_jk) − N_T(m_jk)]_{jk} ⪰ 0`. ⇒: under GRH the
matrix is the Pick matrix of `∫_T^∞ |f|² x^{1−2α}`. ⇐: the `1×1` case is `grh_iff_counterterm`. [proved] from Lean rows 4
and 5 plus the weight factorisation. It is formalisable now, but it is a strengthening of a Lean equivalence, not new.

**B5. K1** (not an equivalence). Assume `L(σ,χ) ≠ 0` for `σ ∈ (1/2,1)` and `Re f_χ(x) ≥ −K x^{−1/4}` for `x ≥ x₀`. Then
GRH holds, all zeros are simple, and `|Γ((1−ρ)/2)/(2L′(ρ))| ≤ K + O(1)` [sketch: Landau]. The converse needs GRH,
simple zeros and `Σ_ρ |Γ((1−ρ)/2)/L′(ρ)| < ∞` [open]. So K1 is "GRH plus extra", carries a Conrey–Li-type risk, and its
numerical support is §3.7.

### (c) Named-hypothesis Lean reduction proposed for 28–29 Dec

Goal: the entire gap to GRH is one named hypothesis, the guarded converse of Pick, stated in `[0,∞]`. It must not
assume integrability on every line (A2 shows that would be GRH trivially), and it must not use the junk value (row 10
shows that would make the unguarded form trivial). Draft statements only. Nothing below has been compiled.

```lean
import RiemannLab.CountertermPick
import RiemannLab.ConverseTheta
import RiemannLab.ZeroFreeNorm
import RiemannLab.ZeroMult
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RiemannLab
variable {N : ℕ} [NeZero N]

/-- `C(α) ∈ [0, ∞]`: the counterterm as a lower integral, without junk values. -/
noncomputable def countertermE (χ : DirichletCharacter ℂ N) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) *
    ∫⁻ y : ℝ, ENNReal.ofReal (‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2)

/-- Finiteness for almost every exponent in `(3/4, 1)`. Unconditional on paper (`finae_proof_plan.md`) at G1; now proved in Lean (`finAE_of_ne_one`). -/
def FinAE (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ᵐ α ∂(volume.restrict (Ioo (3 / 4 : ℝ) 1)), countertermE χ α < ∞

/-- Guarded Pick positivity: PSD on every node set whose midpoint values are all finite. -/
def GuardedPickE (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ (n : ℕ) (a ξ : Fin n → ℝ), (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) →
    (∀ j k, countertermE χ ((a j + a k) / 2) < ∞) →
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * (countertermE χ ((a j + a k) / 2)).toReal

/-- **The named hypothesis: the guarded converse of Pick.** -/
def PickHyp (χ : DirichletCharacter ℂ N) : Prop := FinAE χ ∧ GuardedPickE χ

-- bridges and vacuity guards
theorem counterterm_eq_toReal_countertermE (χ : DirichletCharacter ℂ N) {α : ℝ}
    (h : countertermE χ α < ∞) : counterterm χ α = (countertermE χ α).toReal
theorem counterterm_eq_zero_of_countertermE_eq_top (χ : DirichletCharacter ℂ N) {α : ℝ}
    (h : countertermE χ α = ∞) : counterterm χ α = 0
theorem countertermE_eq_top_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ0 : 1 / 2 < ρ.re) (hρ1 : ρ.re < 1) (hL : LFunction χ ρ = 0) :
    countertermE χ ((1 + ρ.re) / 2) = ∞
theorem grh_of_forall_countertermE_lt_top (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (h : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, countertermE χ α < ∞) : GRH χ   -- A2: the trivial version

-- analytic ingredient (A4)
theorem countertermE_ge_near_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ0 : 1 / 2 < ρ.re) (hρ1 : ρ.re < 1) (hL : LFunction χ ρ = 0) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ α : ℝ, 0 < |α - (1 + ρ.re) / 2| → |α - (1 + ρ.re) / 2| < δ →
      ENNReal.ofReal (c / |α - (1 + ρ.re) / 2|) ≤ countertermE χ α
theorem measurable_countertermE (χ : DirichletCharacter ℂ N) : Measurable (countertermE χ)

-- the reduction
theorem guardedPickE_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hG : GRH χ) : GuardedPickE χ
theorem finAE_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hG : GRH χ) : FinAE χ
theorem grh_of_pickHyp (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (h : PickHyp χ) : GRH χ
theorem grh_iff_pickHyp (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ PickHyp χ

-- fallback route B3 (no measure theory in α)
def LineDense (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ a b : ℝ, 3 / 4 ≤ a → a < b → b ≤ 1 → ∃ α ∈ Ioo a b, countertermE χ α < ∞
theorem grh_of_quasiGRH_lineDense_guardedPickE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hQ : QuasiGRH χ) (hD : LineDense χ) (hP : GuardedPickE χ) : GRH χ
end RiemannLab
```

Honest reading of `grh_iff_pickHyp`: `PickHyp` is equivalent to GRH. The theorem renames the gap; it does not close it.
`FinAE` is a non-Pick conjunct, proved unconditionally (paper proof at G1; in Lean since PR #84, `finAE_of_ne_one`), so in that sense the remaining content of the gap is
`GuardedPickE`. At G1, formalising `FinAE` was put out of scope for 29 Dec; the inputs of its paper proof are
listed in `finae_proof_plan.md` (it has since been formalised: `FinAEUncond.lean`, PR #84). The main Lean risks at the time of G1 were `measurable_countertermE` (joint measurability of `H` along
lines), the pole lower bound behind `countertermE_ge_near_zero`, and the measure count in B2. All three have since been
proved in Lean: `measurable_countertermE` (`CountertermMeasurable.lean`, for `χ ≠ 1`), `countertermE_blowup`
(`CountertermBlowup.lean`) and `exists_pick_violation` (`PickMeasure.lean`), used in `grh_of_pickHypF_finAE`. The size estimate at G1 was 400–600 lines. This was an
estimate, not a commitment. If B2's measure theory stalls, B3 is the fallback; it needs F2 from `norm_H_le_of_zeroFree`.

## 5. Negative results

1. **K3 is false as stated** (§3.7): the number of negative eigenvalues is not a fixed function of the crossed lines,
   and it grows with the number of nodes. Numerical, on planted test beds.
2. **CM is not implied by GRH by any known argument.** Under GRH, `C` is a *two-sided* Laplace transform
   (exponentially convex), not a one-sided one. CM holds at all 144 true-L points (§3.5), which is evidence only.
   Using `Mon` or CM as a hypothesis would mean assuming more than GRH, with Conrey–Li risk.
3. **One-sided node sets are blind:** proved to the right of a zero-free abscissa (A1, row 15), sketched for other zero-free bands, and confirmed on 56 sets with 0 negatives (§3.3). The same
   holds for K2 on right-only sets (§3.7). The fixed-cutoff `N_T` is PSD for every `χ` (row 9), so no fixed-`T`
   positivity can force GRH.
4. **K1′ is weak** (§3.7): its finite Pick forms miss K1 violations that occur at `x ≈ 3e9`.
5. **K1 misses real zeros** (§3.7): that case needs a separate certified real-zero check.
6. **Detection horizon** `≈ e^{−π|γ|/2}·|L′(ρ)|^{−2}` (§3.4): on fixed node sets, no detection of small `β₀ − 1/2` beyond `γ ≈ 16–18` in double precision (§1). GRH is
   verified far higher for small moduli, so finite certificates on true L-functions can only test the machinery and
   cannot be expected to find zeros.
7. **Vacuity traps:** global integrability (A2), the junk value `0` (row 10) and Hyp_PickE (finiteness propagation only)
   each make the Pick hypothesis idle.
8. **The pointwise log-convexity test `(log C)'' < 0` never fires** (0 of 1346 points), because planted `C` is
   log-convex on each side of `α*`.

## 6. Recommendation for G1

No second positive kernel emerged that holds without GRH and implies GRH. **No candidate for new mathematics survives
G1.**

The one concrete, checkable claim we propose is the formal reduction **`grh_iff_pickHyp`** (§4 B2, Lean draft in §4(c)),
stated with `[0,∞]` values. It does not assume integrability on every line, and the hypothesis is
`FinAE ∧ GuardedPickE`. It should be described as an equivalence with GRH, a reformulation in which Pick positivity is
genuinely used, not as progress toward GRH. As supporting unconditional lemmas, in the same PR: A2
(`grh_of_forall_countertermE_lt_top`, which documents the trivial version) and A1 (Pick PSD right of a zero-free
abscissa, which explains one-sided blindness). Route B3 is the fallback if the measurability step fails. K2 (B4) and the
residue identity A3 are optional and should not displace the main item. Following the 25 Dec note, no new Lean theorem
is opened until this report has been reviewed.
