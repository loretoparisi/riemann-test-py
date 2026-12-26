# Track 3, Gate G1 report: positivity of the counterterm `C(α)` (draft)

Status: draft for Gate G1 (due 27 Dec 2026), Step 4 Track 3 of `riemann-test-py`. Written 2026-12-25.
Plan: `grok2claude/docs/plans/eoy-2026-timeline-dec25-31.md`. Literature basis: `docs/track3/literature_review.md`
(PR #72) and the vault notes `grok2claude/docs/track3/claude-lit-weil-li-bombieri.md`,
`claude-lit-pick-nevanlinna-debranges.md`, `claude-pick-converse-analysis.md`.

## 0. Summary and honesty statement

**Nothing in this report proves RH or GRH, for any character.** Every claim below carries exactly one label:

- **PROVED IN LEAN**: a named theorem with 0 `sorry`, no `admit`, no new `axiom`, no `native_decide`.
  "(branch)" means it is on the unmerged branch `box/track3-lean-converse` (commit `d9ca02a`, built locally,
  not yet reviewed, not on `main`, not yet listed in `Audit.lean`).
- **PROVED ON PAPER**: a complete or sketched argument written here or in the cited note, not formalised.
- **EQUIVALENT TO GRH**: proved equivalent to GRH; both sides open.
- **CONDITIONAL ON GRH**: proved assuming GRH.
- **NUMERICAL EVIDENCE**: floating-point computation, not a certificate.
- **FALSE**: refuted numerically (a counterexample within the stated hypotheses, or a planted control).

Outcome of the gate, in one paragraph. No unconditional positivity statement that implies GRH emerged. What
emerged is (i) a precise map of where Pick positivity of `C` carries information (only on node sets that straddle a
crossing `α* = (1+β₀)/2`, with a signal that decays like `e^{-π|γ|/2}`), (ii) one concrete, checkable,
non-vacuous **equivalence** suitable as the single named hypothesis for the 28–29 Dec Lean reduction
(`PickHypF`, §4), and (iii) one equivalence with better numerical sensitivity (K2, cutoff-Loewner domination),
whose converse direction is already on `main`. Both are **reformulations of GRH**, not progress towards it.

## 1. Setup

### 1.1 Objects

For a primitive nontrivial Dirichlet character `χ` of modulus `q`, `L(w) = L(w, χ)`, `w = 1 − 2s`:

```
H(s)  = Γ(s) (1/L(1−2s) − 1/L(1))                    (Lean: H, H_eq, GRHToNorm.lean / Counterterm.lean)
C(α)  = (1/2π) ∫_ℝ |H(1−α+iy)|² dy,  α ∈ (3/4, 1)    (Lean: counterterm, Counterterm.lean:116)
f_χ(x) = M_χ(x) − e^{−x}/L(1),  M_χ(x) = Σ μ(n)χ(n) n^{−1} e^{−x/n²}   (Lean: fM)
N_T(α) = ∫_0^T |f_χ|² x^{1−2α} dx                     (cutoff; always finite, truncF_integrable)
P_{jk} = C((a_j+a_k)/2)                                (Pick matrix on nodes a_1..a_n ∈ (3/4,1))
```

A zero `ρ₀ = β₀ + iγ₀` with `β₀ ∈ (1/2, 1)` puts a pole of `H` at `s₀ = (1−ρ₀)/2`, on the line of
`α* = (1+β₀)/2 ∈ (3/4, 1)`. Lean's `counterterm` is a Bochner integral, so on a non-integrable line its value is
exactly `0` (`integral_undef`); the `[0,∞]`-valued version is

```
Cᴱ(α) = (1/2π) ∫⁻ |H(1−α+iy)|² dy ∈ [0, ∞]            (Lean: countertermE, branch)
```

with `Cᴱ = ofReal C` wherever the integrand is integrable (`countertermE_eq_ofReal`, branch).

### 1.2 The 12 S3.4 labels

From `riemann_lab/s34_decay.py` (`LABELS`) and `results/s34_tower_decay_report.txt` (lowest ordinate `γ₁`):

| label | type | `γ₁` | | label | type | `γ₁` |
|---|---|---|---|---|---|---|
| `zeta` | real even | 14.135 | | `chi8a` | real even | 4.900 |
| `chi4` | real odd | 6.021 | | `chi8b` | real odd | 3.576 |
| `chi3_1` | real odd | 8.040 | | `chi11_5` | real odd | 2.477 |
| `chi5_2` | real even | 6.648 | | `chi13_6` | real even | 3.119 |
| `chi5_1` | complex odd | 4.133 | | `chi13_1` | complex odd | 2.345 |
| `chi7_2` | complex even | 4.356 | | `chi7_3` | real odd | 4.476 |

Nine real (including `zeta`), three complex. Caveat: all Lean anchors below are for `χ ≠ 1`. For `zeta` there is
`countertermZeta` (`ZetaEndpoint.lean`), but no Pick theorem on `(3/4,1)`; numerics for `zeta` have no Lean anchor.

### 1.3 Lean anchors (exact names)

On `main` (`338735c`):

| name | file | content |
|---|---|---|
| `counterterm` | `Counterterm.lean` | definition of `C(α)` (Bochner, junk `0` off integrable lines) |
| `normF_eq_counterterm` | `Counterterm.lean` | GRH ⇒ `∫_0^∞ |f_χ|² x^{1−2α} = C(α)`, `α ∈ (3/4,1)` |
| `truncF_le_counterterm_of_GRH` | `Counterterm.lean` | GRH ⇒ `N_T(α) ≤ C(α)` |
| `grh_iff_counterterm` | `Counterterm.lean` | primitive `χ ≠ 1`: GRH ⇔ `∀ α ∈ (3/4,1), ∀ T ≥ 0, N_T(α) ≤ C(α)` |
| `counterterm_pick_psd_of_grh` | `CountertermPick.lean` | GRH ⇒ `Σ ξ_j ξ_k C((a_j+a_k)/2) ≥ 0` |
| `counterterm_midpoint_sq_le_of_grh` | `CountertermPick.lean` | GRH ⇒ `C((a+b)/2)² ≤ C(a) C(b)` |
| `not_grh_of_counterterm_pick_neg`, `not_grh_of_counterterm_midpoint` | `CountertermPick.lean` | finite refutation certificates |
| `grh_iff_finite_norm`, `grh_of_finiteNorms'` | `GRHIff.lean` | GRH ⇔ finite weighted norms of `M_χ` |
| `QuasiGRH`, `Theta` | `ConverseTheta.lean` | `Θ_χ = sup Re ρ`, `QuasiGRH := Θ_χ < 1` |

On branch `box/track3-lean-converse` (`lean/RiemannLab/CountertermConverse.lean`, 337 lines, grep shows no
`sorry`/`admit`/`axiom`/`native_decide`):
`countertermE`, `countertermE_eq_ofReal`, `countertermE_eq_top_of_zero`,
`LFunction_ne_zero_of_countertermE_lt_top`, `grh_of_countertermE_lt_top`, `grh_iff_countertermE_lt_top`,
`PickHypE`, `FinAE`, `grh_of_pickHypE_finAE`, `pickHypE_of_grh`, `finAE_of_grh`, `grh_iff_pickHypE_finAE`.

## 2. Candidate claims

Throughout, `χ` is primitive and nontrivial, and nodes lie in `(3/4, 1)`.

### C1. Pick PSD under GRH — **PROVED IN LEAN** (`counterterm_pick_psd_of_grh`)

*Statement.* `GRH χ ⇒ ∀ n, a, ξ ∈ ℝⁿ, Σ_{j,k} ξ_j ξ_k C((a_j+a_k)/2) ≥ 0`. Two-node form:
`counterterm_midpoint_sq_le_of_grh`. Contrapositive certificates: `not_grh_of_counterterm_pick_neg`.
*Note.* Under GRH, `C(α) = ∫_ℝ e^{−2αu} w(u) du`, `w(u) = |f_χ(e^u)|² e^{2u} ≥ 0`: a two-sided Laplace transform of
a positive measure (exponential convexity, Bernstein–Widder). The proof uses no arithmetic beyond analyticity of
`H` in `0 < Re s < 1/4`.

### C2. Laplace structure on zero-free intervals; one-sided blindness — **PROVED ON PAPER** (sketch)

*Statement.* Let `J ⊂ (3/4,1)` be open with the strip `{Re w ∈ 2J − 1}` at positive distance from all zeros of
`L` (locally uniformly on compacts of `J`). Then for `α ∈ J`,
`C(α) = ∫_0^∞ |f_J(x)|² x^{1−2α} dx`, `f_J = f_χ − Σ_{ρ: α*(ρ) > sup J} R_ρ x^{−s_ρ}` (residue-corrected),
so every Pick matrix whose midpoints all lie in `J` is PSD, **whatever the zeros elsewhere do**.
*Sketch* (literature review §6.2; Pick note (F5)). Local bound `|1/L(w)| ≪ (q|t|)^{A}` on lines at distance
`≥ δ_K` from zeros; contour shift from `Re s ∈ (−1,0)` to `Re s = 1−α`, horizontal pieces killed by `e^{−π|T|/2}`;
Plancherel (`weighted_norm_eq_of_mellinInv`).
*Consequences.* (a) A negative Pick form requires `[min a_j, max a_j]` to contain some `α*`. (b) To the right of
`(1+Θ_χ)/2`, `C` is the honest norm of `f_χ` and Pick PSD holds unconditionally (converse note (F1); proposed
Lean name `counterterm_pick_psd_of_zeroFree`, not written). (c) Pick on the truncated `N_T` is PSD for every `χ`
(fixed-cutoff barrier, **PROVED ON PAPER**, immediate from `truncF_integrable`).
*Evidence.* **NUMERICAL EVIDENCE** consistent: all one-sided node sets were blind (§3.2).

### C3. Singularity at `α*` and the detection window

- (a) `Cᴱ(α*) = ∞` at the line of any zero `ρ₀` with `Re ρ₀ = 2α* − 1`, `α* < 1` — **PROVED IN LEAN (branch)**:
  `countertermE_eq_top_of_zero`. Corollary `grh_iff_countertermE_lt_top`: GRH ⇔ `Cᴱ < ∞` on `(3/4,1)`
  — **PROVED IN LEAN (branch)**; the hypothesis side is **EQUIVALENT TO GRH**.
- (b) Two-sided blow-up `Cᴱ(α) ≥ κ²/(2π|α − α*|)` for `0 < |α−α*| < δ` — **PROVED ON PAPER** (converse note
  (F3): `|H(s)| ≥ κ/|s − s₀|` near `s₀`, integrate over `|y − y₀| ≤ |α−α*|`). Elementary; the pole lower bound
  already exists inside the proof of `countertermE_eq_top_of_zero`.
- (c) Rate for a simple isolated zero: `C(α) = |Γ(s₀)|² / (8 |L'(ρ₀)|² |α−α*|) + O(1)` on both sides — **PROVED ON
  PAPER** (sketch; literature review §6.3, constant corrected there).
- (d) Detection window. Since `|Γ(s₀)| ≍ |γ₀/2|^{−β₀/2} e^{−π|γ₀|/4}`, a zero at height `γ₀` lifts `C` above a level
  `K` only on an `α`-window of width `≈ |Res|²/(2K) ∼ e^{−π|γ₀|/2}` (times `|L'(ρ₀)|^{−2}`) — **PROVED ON PAPER**
  (heuristic constant; no unconditional upper bound on `1/|L'(ρ₀)|`). **NUMERICAL EVIDENCE**: moved-pair `λ_min`
  falls like `e^{−πγ/2}` (§3.3). Consequence: finite Pick certificates on true `L` can only confirm the machinery
  at heights far below the verified range; they cannot find new zeros.

### C4. Complete monotonicity versus log-convexity

- (a) *CM*: `(−1)^k C^{(k)}(α) ≥ 0` for all `k`, `α ∈ (3/4,1)`. **Not known to follow from GRH** (open). Under GRH
  `C = C₊ + C₋` with `C₊` (from `x > 1`) CM and `C₋` (from `x < 1`, `f ≢ 0` there) absolutely monotone, so `C` is
  not a one-sided Laplace transform, and CM is a strictly stronger, unproved property. Status of CM as a hypothesis:
  **stronger than GRH, open** (Conrey–Li risk). `Mon ∧ Fin ⇒ GRH` (`Mon`: `C` nonincreasing on its finiteness
  domain) — **PROVED ON PAPER** (sketch, literature review §6.5).
  CM signs `k = 1..4` on 12 points in `[0.76, 0.99]` for all 12 characters — **NUMERICAL EVIDENCE** (§3.1).
- (b) *Strict log-convexity*: `GRH ⇒ (log C)'' > 0` on `(3/4,1)` — **CONDITIONAL ON GRH**, **PROVED ON PAPER**:
  `C` is a Laplace transform of a non-degenerate positive measure, analytic on the open convergence interval, and
  `C C'' − C'² = ½ ∬ (2u − 2v)² e^{−2α(u+v)} w(u)w(v) du dv > 0` (Cauchy–Schwarz). Two-node discrete form:
  `counterterm_midpoint_sq_le_of_grh` (**PROVED IN LEAN**).
- (c) *Why (b) never fires locally*: near a pole `C ≈ K/|α−α*|`, so `log C ≈ −log|α−α*|` and
  `(log C)'' ≈ |α−α*|^{−2} > 0`. Pointwise log-convexity holds on each side of `α*`; only the midpoint inequality
  **across** `α*` can fail. This is why CM signs detect from the left of `α*` (since `C ↑ ∞` as `α ↑ α*` forces
  `C' > 0` there, **PROVED ON PAPER**) whereas Pick needs straddling nodes.

### C5. The Pick converse — the named gap

- (a) *Naive converse with integrability on every line*: "`∀ α, |H|²` integrable on the line, and Pick PSD ⇒ GRH".
  True but **vacuous**: integrability on every line alone gives GRH (`grh_of_countertermE_lt_top`, **PROVED IN LEAN
  (branch)**; equivalently converse note §1.4). Rejected as a deliverable.
- (b) *Unguarded real-valued converse*: "Pick PSD of `counterterm` on all node sets ⇒ GRH". Holds through the junk
  value: at an off-line zero `counterterm χ α* = 0`, so `{α*, b}` gives determinant `−C(m)² < 0`. **PROVED ON PAPER**
  (given `QuasiGRH` or density of integrable lines), but the Pick content is an artefact of `integral_undef`. Rejected.
- (c) `PickHypE ∧ FinAE ⇒ GRH` with
  `PickHypE χ := ∀ a b ∈ (3/4,1), Cᴱ(a) < ∞ → Cᴱ(b) < ∞ → Cᴱ((a+b)/2)² ≤ Cᴱ(a) Cᴱ(b)` and
  `FinAE χ := Cᴱ < ∞ for a.e. α ∈ (3/4,1)` — **PROVED IN LEAN (branch)**: `grh_of_pickHypE_finAE`,
  `grh_iff_pickHypE_finAE`. **Caveat**: the proof uses only that `{Cᴱ < ∞}` is midpoint-convex
  (`∞ ≤ finite` is false); the quantitative inequality is idle (literature review §6.4).
- (d) **`PickHypF ∧ FinAE ⇒ GRH`** with the guard on all three values:
  `PickHypF χ := ∀ a b ∈ (3/4,1), Cᴱ(a), Cᴱ(b), Cᴱ((a+b)/2) < ∞ → Cᴱ((a+b)/2)² ≤ Cᴱ(a) Cᴱ(b)`.
  **PROVED ON PAPER** (sketch, literature review §6.4): fix `r₀` with `[α*−2r₀, α*+2r₀] ⊂ (3/4,1)`; by `FinAE` choose
  `K₀` with `|{α ∈ (3/4,1) : Cᴱ(α) > K₀}| < r₀/2`; by C3(b) and `FinAE` choose `m` with `|m−α*| < r₀`,
  `K₀ < Cᴱ(m) < ∞`; the bad sets of `h ∈ (0,r₀)` for `m ± h` each have measure `< r₀/2`, so some `h` has
  `Cᴱ(m±h) ≤ K₀`; then `Cᴱ(m)² > K₀² ≥ Cᴱ(m−h)Cᴱ(m+h)` with all three finite. Converse: `pickHypE_of_grh`
  adapts verbatim. Hence `GRH ⇔ PickHypF ∧ FinAE`: **EQUIVALENT TO GRH**. Here the quantitative inequality and the
  blow-up rate are genuinely used.
- (e) *Status of `FinAE`*: implied by GRH (`finAE_of_grh`, **PROVED IN LEAN (branch)**). Unconditional by a
  Borel–Cantelli argument (zeros ordered by height, exclude `|σ − β_n| < e^{−√|γ_n|}`, sub-exponential bound for
  `1/L` against `|Γ|² ≍ e^{−π|t|/2}`) — **PROVED ON PAPER** (sketch only; needs the local formula
  `log|L(w)| = Σ_{|γ−t|<1} log|w−ρ| + O(log q|t|)`, not in Mathlib). Kept as an explicit hypothesis in Lean.
  If the sketch survives review, `PickHypF` **alone** is equivalent to GRH.
- (f) *Alternative route* (converse note, H_C): `QuasiGRH ∧ LineDense ⇒ (GuardedPick ⇒ GRH)`. Plan only, more side
  conditions than (d) (`QuasiGRH` is itself a famous open problem). Superseded by (d).

### C6. K2 — Loewner domination by cutoff Pick matrices — **EQUIVALENT TO GRH**

*Statement.* `P^T_{jk} := N_T((a_j+a_k)/2)`. `GRH χ ⇔ ∀ T ≥ 0, ∀ nodes, P − P^T ⪰ 0`.
- `⇒`: under GRH, `P − P^T` is the Pick matrix of `∫_T^∞ |f|² x^{1−a_j−a_k} dx`, a Laplace transform of a positive
  measure — **PROVED ON PAPER** (short; the proof of `counterterm_pick_psd_of_grh` with `Ioi T` in place of `Ioi 0`).
- `⇐`: the `1×1` case is `N_T(α) ≤ C(α)`, which is `grh_iff_counterterm` — **PROVED IN LEAN**. It works with the
  junk-valued real `counterterm`, since a junk `0` is below `N_T > 0`.
- *Honest reading.* Logically the off-diagonal entries are idle for the converse: K2 is `grh_iff_counterterm` plus
  extra necessary conditions. Its value is numerical: it kills both planted models, including on node sets that do
  not straddle `α*` (**NUMERICAL EVIDENCE**, §3.4). Theory (C2) predicts K2 is blind for node sets entirely to the
  **right** of every `α*`, since there `P − P^T` is again a positive Laplace transform; the reported one-sided
  successes must therefore be left-of-`α*` node sets. `TBD(box)`: confirm the side.

### C7. K1 — one-sided Landau bound for `f_χ`

*Statement* (Pick note §4, K1). Hypotheses: `L(σ, χ) ≠ 0` for `σ ∈ (1/2, 1)` (finite, certifiable). Claim: if
`Re f_χ(x) ≥ −K x^{−1/4}` for `x ≥ x₀`, then GRH for `χ`, all zeros simple, and
`|Γ((1−ρ)/2)/(2L'(ρ))| ≤ K + O(1)`.
- Sufficiency — **PROVED ON PAPER** (sketch: Landau's theorem on the Mellin transform of the nonnegative function
  `Re f_χ + K x^{−1/4} e^{−1/x}`).
- Necessity — **CONDITIONAL ON GRH**, plus simple zeros and `Σ_ρ |Γ((1−ρ)/2)/L'(ρ)| < ∞` (unproved). So K1 is
  ≈ GRH + simplicity + a mild bound on `1/L'`, not ≡ GRH.
- **NUMERICAL EVIDENCE** (remote Claude): true data satisfy it only with `K ≈ A = Σ|c_ρ|` (no slack); the pair plant
  needs `K ≈ 100·A` (killed); the real-zero plant `L(w)(1 − 2^{β₀−w})` is invisible to it, as predicted.
- K1′ (Pick form of `Ψ_K = H_sym + K·W`): **NUMERICAL EVIDENCE** that it is weak (misses the pair plant at
  `K = 1.05 A`).

### C8. K3 — negative-eigenvalue count equals number of crossed lines — **FALSE** (as formulated, on plants)

*Statement* (Bombieri-type count, Weil note K3 / Pick note K0′): for node sets dense across each crossing, the number
of negative eigenvalues of `P` equals the number of crossed pole lines. **NUMERICAL EVIDENCE** against: the count
grows with `n`. **Caveat**: Bombieri's theorem assumes finitely many off-line zeros. The real-zero plant has
infinitely many off-line zeros (`β₀ + 2πik/log 2`, `k ∈ ℤ`) on one line, so it is outside that hypothesis.
`TBD(box)`: whether the growth persists for the moved-pair model (finitely many off-line zeros).

### C9. Gram/Pick residue identity

*Statement.* `G_{jk} := (1/2π) ∫ H(c_j+it) conj H(c_k+it) dt`, `c_j = 1 − a_j`. Then (i) `G` is Hermitian PSD
whenever each line is integrable, **unconditionally** — **PROVED ON PAPER** (it is a Gram matrix), with
`G_{jj} = C(a_j)`; (ii) `P_{jk} − G_{jk} = sgn(c_k − c_j) Σ_{ρ : (1−Re ρ)/2 strictly between c_j, c_k} R_{jk}(ρ)`,
`R_{jk}(ρ) = −Γ(s_ρ) H♯(c_j + c_k − s_ρ)/(2L'(ρ))` for simple zeros (plus the mirror `H♯` terms), where
`H♯(s) = conj H(conj s)` — **PROVED ON PAPER** (derived, modulo vanishing horizontal integrals, Weil note §4
pitfall 4; for infinitely many off-line zeros, convergence of the sum is an extra hypothesis).
Consequences: GRH ⇒ `P = G ⪰ 0` (second proof of C1); `D = P − G` has zero diagonal, so any off-line zero adds an
indefinite perturbation.
**NUMERICAL EVIDENCE**: identity holds to `2e-14` (planted `χ₋₄` and `ζ`); `P = G` for true data.
*Weil-note variant* "GRH ⇔ `P = G` on all finite-entry pairs": `⇐` is **open** (needs non-cancellation of residue
sums).

### Label concordance (the sources use K1/K2/K3 inconsistently)

| this report | remote Claude numerics note | Weil note | Pick note |
|---|---|---|---|
| C9 Gram/Pick identity | "Gram identity" | K1 | — |
| C6 K2 cutoff domination | K2 | K2 | (cf. K4 discussion) |
| C7 K1 one-sided bound | K1 / K1′ | — | K1 / K1′ |
| C8 K3 eigenvalue count | K3 | K3 | K0′ |

## 3. Numerics

Two sources. **Remote Claude**: numbers reported in `grok2claude/inbox/grokbot/2026-12-25-2246-claude-track2bis-pr73-numerics.md`
(computed locally there; PR pending, scripts not yet in this repo). **Box**: this worktree's own runs, to be filled
in as `TBD(box)`. Hexley's preliminary numbers are from the 15:56 note. Precision: remote Claude reports checks at 20
and 30 digits. All entries are NUMERICAL EVIDENCE.

### 3.1 True characters (12 labels)

Remote Claude, aggregate: 77 Pick matrices (`n ≤ 16`), none negative; 28 at the noise floor (`≈ 1e-12`). CM signs
`k = 1..4` hold for all 12 characters at all 12 sampled `α ∈ [0.76, 0.99]`. Reference value (`χ₋₄`, 8 nodes on
`[0.755, 0.985]`, rescaled `λ_min`): `+6.45e-11` at 20 and 30 digits (remote Claude); `+6.2e-11` (Hexley);
`+6.28e-11` when midpoints are rounded to 12 digits as in `s33_gram.pick`, which explains the gap.

| label | real/complex | node set (`u = −log(α−3/4)` grid) | n | `λ_min` (rescaled) | digits | CM k=1..4 |
|---|---|---|---|---|---|---|
| `zeta` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi4` | real | `[0.755, 0.985]` uniform | 8 | `+6.45e-11` (remote) / TBD(box) | 20, 30 | pass (remote) |
| `chi3_1` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi5_2` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi8a` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi8b` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi7_3` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi11_5` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi13_6` | real | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi5_1` | complex | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi7_2` | complex | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |
| `chi13_1` | complex | TBD(box) | TBD(box) | TBD(box) | TBD(box) | TBD(box) |

For complex `χ`, `P` is real symmetric while `G` is Hermitian (C9); report both `λ_min(P)` and `λ_min(G)`.

### 3.2 Planted real-zero model `L(w)(1 − 2^{β₀−w})`: thresholds versus `α_lo`

Hexley (8 nodes, `[0.755, 0.985]`): `λ_min = −32` (`β₀ = 0.8`), `−11.5` (`0.6`), `−3.9` (`0.55`); reproduced by
remote Claude as `−32.2, −11.5, −3.88`. CM: `β₀ = 0.8` fails exactly for `α ≤ 0.8855`; `β₀ = 0.55` fails only at
`α = 0.76` (both sources agree). Remote Claude: all 56 one-sided node sets blind.

Minimal detectable `β₀ − 1/2` (Pick, `n = 4–16`; rule: detection needs `α* > α_lo`):

| `α_lo` | floor `2α_lo − 3/2` | remote Claude | box | box CM3 |
|---|---|---|---|---|
| 0.751 | 0.002 | 0.005–0.002 | TBD(box) | TBD(box) |
| 0.76 | 0.02 | 0.03–0.02 | TBD(box) | TBD(box) |
| 0.80 | 0.10 | 0.15–0.10 | TBD(box) | TBD(box) |
| 0.90 | 0.30 | 0.45–0.30 | TBD(box) | TBD(box) |

The second column is the theoretical floor `β₀ = 2α_lo − 1`; the measured ranges sit at or slightly above it.
Remote Claude reports CM3 detection "about the same". Box: repeat for at least `chi4`, `chi5_1` (complex), `zeta`.

### 3.3 Moved pair (`ρ, conj ρ` moved to `β = 1/2 + Δ`) versus height `γ`

Remote Claude: 16 nodes on `[0.751, 0.99]`; detected from `Δ = 0.025` for `γ ≤ 13`; partial at `γ = 16.3`; nothing
for `γ ≥ 18.3`. `λ_min` falls like `e^{−πγ/2}`, and the mask is the true matrix's own `λ_min`, not precision.

| `γ` | smallest detected `Δ` (remote) | `λ_min` at `Δ = 0.025` | box: smallest `Δ` | box: `λ_min` | box: digits |
|---|---|---|---|---|---|
| ≤ 13 | 0.025 | not reported | TBD(box) | TBD(box) | TBD(box) |
| 16.3 | partial | not reported | TBD(box) | TBD(box) | TBD(box) |
| ≥ 18.3 | none | not reported | TBD(box) | TBD(box) | TBD(box) |

Box: fit `log|λ_min|` against `γ`; the C3(d) prediction is slope `−π/2 ≈ −1.571`. Fitted slope: TBD(box).

### 3.4 Second-kernel tests

| kernel | true data (remote) | real-zero plant (remote) | pair plant (remote) | box |
|---|---|---|---|---|
| K2 (`P − P^T ⪰ 0`) | holds to `T ≈ 1e12` (then noise floor) | killed, also one-sided | killed, also one-sided | TBD(box), incl. side of `α*` |
| K1 (`Re f ≥ −K x^{−1/4}`) | only with `K ≈ A` | invisible (as predicted) | killed (needs `≈ 100·A`) | TBD(box) |
| K1′ (Pick form) | — | — | missed at `K = 1.05 A` | TBD(box) |
| K3 (count) | — | count grows with `n` | not reported | TBD(box), moved-pair model |

### 3.5 Cross-check and noise floor

| check | remote Claude | box |
|---|---|---|
| Gram identity `|P − G − residues|` | `2e-14` (planted `χ₋₄`, `ζ`) | TBD(box) |
| `P = G` on true data | holds | TBD(box) |
| Pick noise floor (rescaled `λ_min`) | `≈ 1e-12` | TBD(box) |
| 20 vs 30 digit agreement of `λ_min` | agree (`χ₋₄` reference) | TBD(box) |
| independent engine (PARI/GP `lfun` / Octave `eig`) | — | TBD(box) |

## 4. Recommended Lean target for 28–29 Dec

**One named hypothesis: `PickHypF χ`** (the guarded two-node Pick inequality for the `[0,∞]`-valued counterterm),
with `FinAE χ` as an explicit finiteness hypothesis. It is non-vacuous: it never assumes integrability on any
particular line, only uses the inequality where all three values are finite, and its quantitative content is used
(unlike `PickHypE`, §C5(c)). It is weaker than `PickHypE` (so the new theorem subsumes `grh_of_pickHypE_finAE`) and
is implied by the full guarded `n`-node Pick PSD.

```lean
/-- The named hypothesis: two-node Pick on triples where `𝓒ᴱ` is finite at both nodes and the midpoint. -/
def PickHypF (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ a b : ℝ, a ∈ Ioo (3 / 4 : ℝ) 1 → b ∈ Ioo (3 / 4 : ℝ) 1 →
    countertermE χ a < ⊤ → countertermE χ b < ⊤ → countertermE χ ((a + b) / 2) < ⊤ →
      countertermE χ ((a + b) / 2) ^ 2 ≤ countertermE χ a * countertermE χ b

/-- Quantitative pole (two-sided blow-up), no integrability assumed. -/
theorem countertermE_ge_near_zero (χ) (hχ : χ ≠ 1) {ρ : ℂ} (hρ : LFunction χ ρ = 0)
    (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ α, 0 < |α - (1 + ρ.re) / 2| → |α - (1 + ρ.re) / 2| < δ →
      ENNReal.ofReal (c / |α - (1 + ρ.re) / 2|) ≤ countertermE χ α

theorem grh_of_pickHypF_finAE (χ) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hP : PickHypF χ) (hF : FinAE χ) : GRH χ

theorem pickHypF_of_grh (χ) (hχ : χ ≠ 1) (hGRH : GRH χ) : PickHypF χ
theorem grh_iff_pickHypF_finAE (χ) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ PickHypF χ ∧ FinAE χ
```

Proof plan. (1) `countertermE_ge_near_zero`: extract the bound `‖H s‖ ≥ κ/‖s − s₀‖` on a punctured ball from the
proof of `countertermE_eq_top_of_zero` (`LFunction_local_of_zero`, `Gamma_local_lower`, `H_eq`), then
`setLIntegral_le_lintegral` on `|y − y₀| ≤ d` with `‖s − s₀‖² ≤ 2d²`. (2) Measure step: `α ↦ countertermE χ α` is
measurable (joint measurability of `(α, y) ↦ ‖H‖ₑ²`, `Measurable.lintegral_prod_right'`); the sets
`{α ∈ J : Cᴱ α > K}` decrease to `{Cᴱ = ⊤} ∩ J`, null by `FinAE`, so `tendsto_measure_iInter_atTop` gives `K₀`.
(3) Choose `m`, then `h` by a measure count as in C5(d); (4) contradiction in `ℝ≥0∞`. `pickHypF_of_grh` is
`pickHypE_of_grh` with one extra unused hypothesis. Risks: the measurability lemma (2) and the `ℝ≥0∞`
bookkeeping; estimated 250–400 lines on top of the branch. Python tests: the C3(b) lower bound and the C5(d)
construction on the planted model (explicit `a, m, b` triples with all three values finite and the inequality
violated). Paper wording: "GRH ⇔ `PickHypF ∧ FinAE`; `FinAE` is implied by GRH and argued unconditional on paper;
this is a reformulation, not a proof."

Fallback if (2) stalls: land `grh_iff_pickHypE_finAE` (branch, already built) plus `countertermE_ge_near_zero`, and
state `PickHypF` with the paper proof. Optional, cheap: K2 `⇒` direction as `counterterm_sub_cutoff_pick_psd_of_grh`.

## 5. Open questions

1. Is the Borel–Cantelli sketch for `FinAE` (C5(e)) correct? If yes, `PickHypF` alone ⇔ GRH; the local formula for
   `log|L|` would then be the only missing Lean input. The converse note's "`LineDense` not known unconditionally"
   is inconsistent with this sketch (a.e. finiteness implies density) and must be reconciled.
2. Does K2 detect any plant with node sets entirely to the right of `α*`? Theory (C2) says no.
3. K3: does the negative-eigenvalue count stabilise for models with finitely many off-line zeros (moved pair)?
4. Is there a signed object (K1-type) whose positivity is not automatic, holds on all 12 true characters with
   slack, and is not stronger than GRH (Conrey–Li trap)? K1 holds only with `K ≈ A`, i.e. no slack.
5. Does CM (or `Mon`) hold for every true character tested, at more points and higher `k`? If it fails for one,
   CM is a dead end; if it holds, it is a conjecture stronger than GRH.
6. `zeta`: add a Pick theorem for `countertermZeta` on `(3/4,1)` under RH, or drop `zeta` from Lean-anchored claims.
7. Horizontal-integral decay in C9 needs an unconditional sub-exponential lower bound for `|L|` on a sequence of
   heights; the exact statement must be checked before any Lean version of the residue identity.
