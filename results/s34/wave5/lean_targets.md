# S3.4 wave 5: Lean targets from the tower-decay constants

Numerical evidence, not proof. Every number below comes from finite computation (`riemann_lab/s34_constants.py`,
`results/s34/wave5/constants_<label>.json`, `structure_<label>.json`, `generic_and_model.json`). A tail rate is an
asymptotic statement, and no finite computation proves one. The targets below are what a Lean proof could
establish. None of them is equivalent to GRH. The GRH-equivalent statement `TowerTailRate χ α` (`grh_iff_tower_tail`)
is not a target.

Notation (as on `main`): `a = 2α − 1`, `c_m = towerCoeff χ α m`, `T_n = Σ_{m ≥ n} |c_m|²`,
`f_χ = fM χ = M_χ − C_χ g` with `g(x) = e^{−x} − 1`, `C_χ = 1/L(1, χ)`,
`f_χ(x) = Σ_n coef_n (e^{−x/n²} − 1) − C_χ (e^{−x} − 1)`, `coef_n = μ(n)χ(n)/n`.

## 0. What the constants look like (summary of the data)

| χ | type | γ₁ | T₀ = C(α) (α=0.9) | C_raw = T₁ (α=0.9) | argmax n raw | A0 (α=0.9) | κ = C_clean/(A0·16^{3/2−2α′}) | r_χ = R/(2α−3/2) | pair bound/(2α−3/2) | p in (raw−clean)/clean ~ n^{−p} | log10(Lean const / C_raw) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| zeta | real even | 14.13 | 0.923 | 0.436 | 1–1 | 1.16e-09 | 1.01–1.11 | 0.072 | 0.073 | 2.29…2.38 | n/a |
| chi4 | real odd | 6.02 | 0.089 | 0.0454 | 1–1 | 0.000224 | 0.92–1.04 | 0.186 | 0.195 | 0.80…0.82 | 7.1–7.2 |
| chi3_1 | real odd | 8.04 | 0.327 | 0.144 | 1–1 | 1.02e-05 | 0.91–1.00 | 0.185 | 0.200 | 0.92…0.95 | 6.6–6.7 |
| chi5_2 | real even | 6.65 | 2.73 | 1.72 | 1–1 | 5.13e-05 | 1.01–1.04 | 0.240 | 0.272 | 0.49…0.50 | 5.7–5.9 |
| chi5_1 | cplx odd | 4.13 | 0.0404 | 0.0197 | 1–1 | 0.00372 | 0.98–1.00 | 0.076 | 0.083 | 0.60…0.74 | 7.3–7.6 |
| chi7_2 | cplx even | 4.36 | 1.19 | 0.761 | 1–1 | 0.00126 | 0.95–0.99 | 0.137 | 0.162 | 0.53…0.56 | 5.9–6.1 |
| chi7_3 | real odd | 4.48 | 0.00876 | 0.00795 | 1–2 | 0.00346 | 1.00–1.01 | 0.367 | 0.399 | 0.86…0.95 | 7.6–7.9 |
| chi8a | real even | 4.90 | 0.778 | 0.52 | 1–1 | 0.00084 | 0.99–1.03 | 0.322 | 0.345 | 0.47…0.48 | 6.0–6.2 |
| chi8b | real odd | 3.58 | 0.0132 | 0.0106 | 1–5 | 0.0111 | 0.86–1.05 | 0.308 | 0.322 | 0.79…0.83 | 7.3–7.9 |
| chi11_5 | real odd | 2.48 | 0.0703 | 0.067 | 1–21 | 0.0791 | 1.02–1.14 | 0.414 | 0.426 | 0.36…0.85 | 6.5–7.1 |
| chi13_1 | cplx odd | 2.35 | 0.104 | 0.0527 | 1–6 | 0.0574 | 0.95–1.02 | 0.221 | 0.255 | 0.37…0.58 | 6.6–7.2 |
| chi13_6 | real even | 3.12 | 0.371 | 0.25 | 1–1 | 0.0135 | 1.01–1.05 | 0.351 | 0.375 | 0.19…0.24 | 6.3–6.5 |

All 12 characters × 5 α on the wave 1 grid (α′ = the 5 values of `alpha_primes(α)` in (3/4, α)), plus the wave 4 edge cells (α = 0.76–0.78 and α = 1 at nmax 2^19–2^20). Full table: `constants_<label>.json:C_emp` (columns `C_raw, argmax_n_raw, C_clean, argmax_n_clean`) and `cells` (structure).

Findings that shape the targets:

1. **The raw sup sits at `n = 1`.** For 42 of 60 grid cells (at every α′ of the cell), `C_emp(α, α′) = T_1(α)`, the
   whole tower minus `|c_0|²`. `T_1/T_0` lies in 0.29–0.99 and `T_0 = C(α)` (the counterterm) under GRH. So the
   raw empirical constant is essentially the counterterm and does not depend on α′. The exceptions have small
   `γ_1` and a large diagonal amplitude (χ₇,₃ argmax n = 2, χ₈b n = 3–5, χ₁₃,₁ n = 6, χ₁₁,₅ n = 20–21 at the
   smallest α′ where `A0 > T_1`). Even there `C_raw / T_1 ≤ 1.67`.
2. **The clean constant is the diagonal amplitude at the cut.** `C_emp_clean(α, α′) = κ · A0(α) · 16^{3/2 − 2α′}`
   with `κ ∈ [0.86, 1.14]` over all cells and α′. Here 16 is the cleaning cut `m0`, and
   `A0 = 2^{3/2−2α} Σ_ρ |d_ρ|² / (2α − 3/2)`. So the clean constant is finite as α′ ↓ 3/4 at fixed α. It blows up
   only as α ↓ 3/4, like `1/(2α − 3/2)`.
3. **The ripple scales exactly with the GRH rate.** `R = max_n |T_n^clean n^{2α−3/2}/A0 − 1|` satisfies
   `R/(2α − 3/2) = r_χ`, constant in α to within 5 % (0.1–4.7 % spread per character). `r_χ` ranges over 0.07 (ζ) … 0.42 (χ₁₁,₅) and matches the pair
   bound `Σ_{i≠j}|W_ij/E_ij| / Σ_i W_ii/E_ii` of `s34_edges.ripple_scale` (ratio 0.83–0.99). For real
   characters `r_χ γ_1 ≈ 1.0–1.65`, because the pair `(γ_1, −γ_1)` dominates. For complex characters there is no ±
   pairing and `r_χ γ_1 ≈ 0.3–0.6`.
4. **The unconditional part is lower order.** `(T_n^raw − T_n^clean)/T_n^clean` decays like `n^{−p}` with measured
   `p` ≈ 0.8–0.95 for real odd characters (χ₁₁,₅: 0.36–0.85) and 0.37–0.74 for complex odd ones. The prediction is
   3/4 for the cross term of the zero part with the trivial zero `s = 1` and 3/2 for its square. For even
   characters `p` ≈ 0.19–0.56 (predicted 1/4 for the cross term with `s = 1/2`, 1/2 for its square). For ζ
   `p` ≈ 2.3 (predicted 5/4 … 5/2, trivial zero `s = 3/2`, whose square dominates because ζ's zero amplitudes are
   tiny, `A0 ≈ 10⁻⁹`). The cross terms oscillate, so these fits are rough. The exponents agree with the T1 model for
   the trivial terms.
5. **The Lean constant is explicit apart from one integral, and loose.** The constant that the proof of
   `tower_tail_grh_partial` builds is explicit except for `I(α′) = ∫₀^∞ |f_χ|² x^{1−2α′} dx`, which equals `C(α′)`
   under GRH (see T3). With `I(α′)` taken from the data, the proof constant is 3.8e+05–1.6e+06, which is
   10^5.7–10^7.9 times `C_emp`. The terms `81/δ` (from `(1 + log y)² ≤ 81 y^{1/4}`) and
   `2 C_p² ≈ 3–4·10³` (`C_p = 3 + 21ζ(2) + 3|C_χ|`) dominate it.

Structural property behind the decay (task 2; `structure_<label>.json`):

* `f_χ` is a **Laplace mixture with a finite half-moment**:
  `f_χ(x) = ∫ (e^{−βx} − 1) dμ_χ(β)`, `μ_χ = Σ_n coef_n δ_{1/n²} − C_χ δ_1`, `∫ β^{1/2} d|μ_χ| = ζ(2) + |C_χ|`.
  Every unconditional constant in TowerG/TowerTail is a multiple of this half-moment:
  `C1 = 2ζ(2)`, `C2 = 3ζ(2) + |C_χ|`, `C0 = ζ(2) + |C_χ|`.
* Consequence 1, smoothness on the Laguerre scale: `|f_χ′(x)| ≤ C0 x^{−1/2}` (`norm_fM_sub_le`). Measured:
  `sup_{1≤x≤10^5} x^{1/2}|f′| = 0.011–0.141 × C0`, so the Lean constant is loose by 7–90×. The true decay is
  faster. On `100 ≤ x ≤ 10⁵` the fitted slope of `|f′|` is −1.18 … −1.29 (≈ −5/4, zeros) for the 7 characters whose
  zero part dominates there. It is −1.5 when a trivial-zero term still dominates (even χ: `s = 1/2`; χ₃,₁) and −2.30
  for ζ (`s = 3/2`).
* Consequence 2, the sampling rule. The exact Laguerre coefficients of each exponential (`lag_exp_integral`,
  `towerCoeff_eq_alt`) give `c_m ≈ (−1)^m 2^{1−α} m^{1/2−α} f_χ(2m)`, so
  `|c_m|² ≈ 2^{2−2α} m^{1−2α} |f_χ(2m)|²`. Measured against the true `f_χ` from the Möbius sum (no zeros used),
  the block-ℓ² relative error on `[n, 2n)` at n = 2048 is 2.5·10⁻⁴ – 1.9·10⁻³ for 10 of 12 characters at
  α ∈ {0.8, 0.9, 1}. It falls like `n^{−0.9…−1.1}` (an O(|s|/m) correction). The exceptions are ζ at α = 0.8 / 0.9
  (3.5 % / 12 %, not decaying) and χ₃,₁ (4·10⁻³ / 1.3·10⁻²). There, `|f(2m)|` is so small (trivial-zero dominated,
  tiny zero amplitudes) that the non-alternating small-x part of `c_m`, of size `m^{α−5/2}`, competes with it.
  That part vanishes at α = 1 (ζ: error 8·10⁻⁴ at α = 1), and Lean's pointwise bound carries it in its error term
  `(m+1)^{−α}(1 + log(m+1))`. Block mass ratio: 1 ± 0.014 everywhere (n ≥ 512).
* Consequence 3, under GRH: `f_χ(x) ≍ x^{−1/4}` in mean square. Measured over `10³ ≤ x ≤ 10⁵`:
  `sup x^{1/4}|f_χ| = (0.91–1.08) × Σ_ρ|d_ρ|` (zeros up to T = 60) for the 7 zero-dominated characters. It is
  2–86× for the rest, because a trivial-zero term `d_t x^{−s_t}` still dominates at these x (ζ: 86×). Hence
  `|c_m|² ~ m^{1/2−2α}` and `T_n ~ n^{3/2−2α}`.
* A generic `f ∈ H_{α′}` has no such representation. The plan's counterexample `|x − 1|^{−0.45} 1_{[1/2, 3/2]}`
  has `|c_m|² ~ m^{−1.10}` (fitted block slope on m ∈ [64, 4096] at α = 0.85, 0.9, 1; the local slopes oscillate
  between −0.89 and −1.17 around the predicted −1.05, which the singularity fixes independently of α). For
  comparison, `f_χ` under GRH gives `m^{1/2−2α} = m^{−1.3}` at α = 0.9. So `Σ m^{2α−2α′}|c_m|²` diverges for α = 0.9, α′ = 0.8, although the function lies in
  every `H_β`. Laguerre coefficients measure smoothness at scale `√(x/m)`, and a weight alone gives nothing.

## Targets

Dependency order: **T2 → T3a** and **T4a** need only `main`. **T0 → T1c**, and **T0 + T2 → T3c**. **T0 → T4b**.
T3b and T4c are research on top of T3a and T4a. **T5** is independent. "Proved-in-principle" means every analytic ingredient is already on `main` or in Mathlib, and the
work is formalization. "Research" means a missing mathematical input.

### T0. Tower machinery for Laplace mixtures (refactor, unconditional) — proved-in-principle, medium

```lean
/-- A Laplace mixture `f(x) = ∫ w(β) (e^{-βx} - 1) dν(β)` with finite half-moment. `ν` = counting measure on
`{1/n²} ∪ {1}` gives `fM χ`; Lebesgue measure with density `t^{s-1}/Γ(s)` (and shifts) gives the model terms of T1. -/
structure LaplaceMix where
  ν : Measure ℝ
  w : ℝ → ℂ
  supp : ∀ᵐ β ∂ν, 0 ≤ β
  half_moment : Integrable (fun β => ‖w β‖ * Real.sqrt β) ν      -- the constant S below
  small_moment : Integrable (fun β => ‖w β‖ * min 1 β) ν         -- absolute convergence of f and of G(k)

def LaplaceMix.f (F : LaplaceMix) (x : ℝ) : ℂ := ∫ β, F.w β * ((Real.exp (-(β * x)) : ℂ) - 1) ∂F.ν
def LaplaceMix.G (F : LaplaceMix) (k : ℕ) : ℂ := ∫ β, F.w β * ((qOf β : ℂ)^k - 1) ∂F.ν
def LaplaceMix.coeff (F : LaplaceMix) (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi 0, (levelFun α m x : ℂ) * F.f x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

theorem LaplaceMix.coeff_eq_alt (F) (hα : 1/2 < α) (m) : F.coeff α m = (levelN α m / 2) *
    (Σ k ∈ Icc 1 m, dd a m k * (-1)^k * F.G k + (-1)^m * F.G (m+1))      -- generalises towerCoeff_eq_alt
theorem LaplaceMix.coeff_pointwise (F) (hα : 1/2 < α) (hα1 : α ≤ 1) : ∀ m ≥ 1,
    ‖F.coeff α m‖ ≤ Cp F * (m+1)^(-a/2) * (‖F.f (2m+2)‖ + (m+1)^(-1/2) * (1 + log (m+1)))
-- with Cp F = 3/2 (2 + 4·(2 S) + 2·(3 S)), S = ∫ ‖w β‖ √β dν  (the half-moment; S = ζ(2) + |C_χ| for fM χ)
theorem LaplaceMix.f_le_coeff ...            -- generalises fM_le_towerCoeff (TowerLower)
```

* Formalizes: the sampling rule (task 2, `structure_*.json:pointwise`) and the half-moment constants
  (`lean_constant`: `C1 = 2ζ(2)`, …).
* Exists on `main`: `towerCoeff_eq_alt`, `norm_Gt_succ_sub_le`, `norm_Gt_sub_fM_le`, `norm_fM_sub_le`,
  `towerCoeff_pointwise`, `sum_fM_sq_le_integral`, `fM_le_towerCoeff`, `integral_tail_le_of_tower`. All are proved
  for the specific family `w n = coef χ n`, `β n = 1/n²` and one extra atom `−C_χ δ_1`.
* New: the same statements for an arbitrary `LaplaceMix`, plus the instance `fM χ = (laplaceMix χ).f` and its ζ
  analogue (no `C` term). The discrete case alone (ν counting) already covers χ, ζ and the planted models. T1
  needs the measure version. The existing proofs only use the half-moment bound, through
  `β e^{−kβ} ≤ β^{1/2} k^{−1/2}` (`mul_exp_neg_sq_le`) and `|q(β) − e^{−2β}| ≤ β³` (`abs_qOf_sub_exp_le`). The
  atom at `β = 1` (`q = 0`) needs one extra case for `β > 1/4`.
* Why first: it gives ζ, every χ, and the planted Wave 3 models (which are Dirichlet series, so `LaplaceMix`
  with `|w| ≤ 2^{kβ₀}/n` at `β = 1/n²`, `n = 2^k m`, half-moment `Σ_k 2^{k(β₀−2)} ζ(2) < ∞`) in one go. Without it, each needs its own copy of about 1500 lines.

### T1. Exact model decay of a single residue term (unconditional) — proved-in-principle, medium-hard

Model: `D_s(x) = x^{−s}(1 − e^{−x})^K`, `Re s > 0`, `K ≥ 1`. It is a continuous Laplace mixture:
`x^{−s} = Γ(s)^{−1} ∫₀^∞ t^{s−1} e^{−tx} dt`, so `D_s` has density `Γ(s)^{−1} Σ_k (K choose k)(−1)^k (t−k)_+^{s−1}`,
which is `~ t^{Re s−1−K}` at ∞. Its half-moment is finite iff `Re s < K − 1/2`.

```lean
def modelCoeff (α : ℝ) (s : ℂ) (K m : ℕ) : ℂ :=
  ∫ x in Ioi 0, (levelFun α m x : ℂ) * (x : ℂ)^(-s) * (1 - Real.exp (-x))^K * ((x ^ (1 - 2*α) : ℝ) : ℂ)

-- T1a, exact formula (via `lag_exp_integral` and Fubini in t)
theorem modelCoeff_eq (hα : 1/2 < α) (hs : 0 < s.re) (hs1 : s.re < 1) (K m : ℕ) :
    modelCoeff α s K m = (levelN α m / 2) * (Gamma s)⁻¹ *
      ∫ t in Ioi 0, (t : ℂ)^(s-1) * Σ k ∈ range (K+1), (K.choose k) * (-1)^k * Dm a m (qOf (t + k))

-- T1b, leading asymptotics (alternating part); error one power of m smaller
theorem modelCoeff_asymp (hα : α ∈ Ioc (3/4) 1) (hs : 0 < s.re) (hs1 : s.re < 1/2) (hK : 1 ≤ K) :
    ∃ C, ∀ m ≥ 1, ‖modelCoeff α s K m - (-1)^m * 2^(1 - s - 2*α) * (m : ℂ)^(-s) * levelN α m‖
      ≤ C * (m : ℝ)^(-s.re - 1) * levelN α m + C * (m : ℝ)^(-α) * (1 + log m)

-- T1c, tail rate, two-sided (the case d = 1; linear in |d|²)
theorem modelCoeff_tail (same hyps) : ∃ c C, 0 < c ∧ ∀ n ≥ 1,
    c * n^(2 - 2*α - 2*s.re) ≤ ∑' m, ‖modelCoeff α s K (m+n)‖^2 ∧
    ∑' m, ‖modelCoeff α s K (m+n)‖^2 ≤ C * n^(2 - 2*α - 2*s.re)
```

* Formalizes: `generic_and_model.json:model_terms`. The exact binomial series of `D_s` matches the four-term
  alternating expansion to 1.4·10⁻⁹ … 3.3·10⁻⁴ at m ≈ 2000 (for `Re s ≤ 1`, `K = 3`). The block exponent of `|c_m|²`
  equals `1 − 2α − 2 Re s` to within 0.006, so `T_n ~ n^{2−2α−2 Re s}`. At `s = 3/2` the small-x part is of
  relative size `m^{2Re s + 2α − 2 − K}` and needs `K > 2Re s + 2α − 2`. At `K = 3` it is visible (rel. 0.38 at
  α = 1), but the exponent is still right to 0.011. At `Re s = 1/4` the tail constant is
  `A0 = 2^{3/2−2α}|d|²/(2α − 3/2)`, and wave 1 confirms it: `A0_ratio` = 1 ± 0.01 for all 60 cells.
* Trivial-zero and small-x parts, the same lemma with other parameters: trivial zero `s = (1+a_χ)/2 + j`, i.e.
  `s = 1/2` (even χ) or `s = 1` (odd χ), and ζ: `s = 3/2`. Take `K > Re s + 1/2`. For `Re s ≥ 1/2` the T0 route gives
  the upper bound `T_n ≪ n^{1−2α} log² n` (the square of the T0 error term). That is the unconditional statement the
  campaign needs: these parts are lower order than the zero part `n^{3/2−2α}`. Small-x Taylor part: `e^{−x} x^j` has a closed-form tower via `lag_exp_integral`,
  nothing new is needed, only the exponent `m^{α − 5/2 − j}` (j ≥ 1, since `b_0 = 0`).
* Exponent check: `|c_m|² ~ m^{1−2α−2Re s}` and `T_n ~ n^{2−2α−2Re s}`. For a nontrivial zero `s = (1−ρ)/2`
  this is `n^{1+β−2α}` with `β = Re ρ`.
* Exists: `lag_exp_integral`, `Dm_sub_eq`, `levelNorm_sq_le`, `levelN_lower`, `abel_alt_bound`. New: the
  Mellin–Fubini step (T1a) and the asymptotics of `Dm a m q` integrated against `t^{s−1}` (T1b). T1b can be avoided:
  T0's two-sided pointwise bounds applied to `D_s` give T1c directly, since the error `(m+1)^{−α}(1+log)` squared
  sums to `n^{1−2α} log² n = o(n^{2−2α−2Re s})` exactly when `Re s < 1/2`. **Recommended route: T0 ⇒ T1c, skipping
  T1b.**

### T2. Transfer lemma, two-sided (unconditional) — proved-in-principle, easy after T0

```lean
theorem tower_tail_le_integral_tail (χ) {α} (hα : α ∈ Ioc (3/4) 1)
    (hint : IntegrableOn (fun x => ‖fM χ x‖^2 * x^(1-2*α)) (Ioi 1)) (n M : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖^2
      ≤ K₁ χ α * ∫ x in Ioi (2*n), ‖fM χ x‖^2 * x^(1-2*α) + K₂ χ α * n^(5/4 - 2*α)

theorem integral_tail_le_tower_tail ... -- = integral_tail_le_of_tower (TowerLower), M → ∞:
    ∫ x in Ioi (2*n), ‖fM χ x‖^2 * x^(1-2*α) ≤ K₃ * ∑' m, ‖towerCoeff χ α (m+n)‖^2 + K₃ * n^(1/2 - α)

-- corollary: singular terms with Re s ≥ s₀ in mean square ⇒ rate
theorem tower_tail_rate_of_mean_square {σ : ℝ} (hσ : σ < 3/8)
    (hms : ∃ B, ∀ X ≥ 1, ∫ x in Ioc X (2*X), ‖fM χ x‖^2 ≤ B * X^(1 - 2*σ)) :
    ∃ C, ∀ n ≥ 1, ∀ M, ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖^2 ≤ C * n^(2 - 2*α - 2*σ)
```

with explicit `K₁ = 2C_p² C₃`, `K₂ = 2C_p²(C₃ + 81/δ)` (δ = 2α − 5/4; `n^{1−2α} ≤ n^{5/4−2α}`), `C_p = 3 + 21ζ(2) + 3|C_χ|`,
`C₃ = 6 + (ζ(2)+|C_χ|)²/(2α−1)`.

* Formalizes: the two halves of every wave 1 measurement, the tail of the tower against the weighted tail of
  `f_χ`, which the expansion fixes. Measured: `T_n^clean` against the expansion tail at the `n` of
  `T_n_expansion`, relative difference ≤ 10⁻⁸ (`expansion_residual`).
* Exists: the first inequality is the body of `tower_tail_grh_partial` with GRH used only at the last step
  (`integrableOn_fM_of_GRH`). The second is `integral_tail_le_of_tower`.
* New: state them without GRH, with an integrability hypothesis, and expose the constants. Mean-square
  corollary: dyadic summation as in `normFinite_of_tower_tail`. The `σ < 3/8` restriction comes from the crude
  `(1 + log y)² ≤ 81 y^{1/4}` (`one_add_log_sq_le`). With `one_add_log_sq_le_rpow` (any ε) it becomes `σ < 1/2`.
* Not a target: the sharp GRH endpoint `σ = 1/4` (`T_n ≤ C n^{3/2−2α}`, which the data support with
  `C = A0(1 + R)`). On `main` the GRH route goes through Plancherel on `Re s = 1 − α′ < 1/4`. The endpoint
  `Re s = 1/4` is the critical line, where `1/L` has poles. Reaching it needs the zero expansion with
  `Σ_ρ |Γ(s_ρ)/L′(ρ)|² < ∞` and simple zeros. **Research**, and not implied by GRH alone.

### T3. Effective constant in `tower_tail_grh` — proved-in-principle, easy (T3a) / research (T3b)

```lean
-- T3a: explicit up to the counterterm
theorem tower_tail_grh_explicit (χ) (hχ : χ ≠ 1) (hGRH : GRH χ) (hα : α ∈ Ioc (3/4) 1) (hα' : α' ∈ Ioo (3/4) α)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑' m, ‖towerCoeff χ α (m+n)‖^2 ≤ towerConst χ α (counterterm χ α') * n^(2*α' - 2*α)

def towerConst (χ) (α I : ℝ) : ℝ :=
  let S := ζ(2) + ‖1 / LFunction χ 1‖
  let Cp := 3/2 * (2 + 4 * (2 * ζ(2)) + 2 * (3 * ζ(2) + ‖1 / LFunction χ 1‖))
  2 * Cp^2 * ((6 + S^2/(2*α - 1)) * (I + 1) + 81 / (2*α - 5/4))
```

* Formalizes: the constants table. The data give `towerConst(α, C(α′)) / C_emp(α, α′) ≈ 10^5.7–10^7.9`,
  so the bound holds with a large margin (T3a can be checked against the data, but it is loose by 6–8 orders of magnitude).
  `C(α′)` is read off the fit `T_0(α) = Σ|d|²/(2α−3/2) + u + w(2α−3/2)`, max misfit 8%.
* Exists: `tower_tail_grh` (∃ C) and each of its inputs with explicit witnesses inside the proofs:
  `norm_Gt_succ_sub_le` ⟨2·Σ b_n⟩, `norm_Gt_sub_fM_le` ⟨3·Σ b_n + ‖C_χ‖⟩, `norm_fM_sub_le` ⟨Σ b_n + ‖C_χ‖⟩,
  `sum_fM_sq_le_integral` ⟨6 + K²/(2α−1)⟩, `towerCoeff_pointwise` ⟨3/2 K⟩, plus `normF_eq_counterterm` for `I′`.
  `Σ' n, b n = ζ(2)` with `b 0 = 0` is `hasSum_zeta_two`.
* New: restate those lemmas with the witnesses exposed (refactor, no new mathematics). `Σ' n, b n = π²/6`.
* **What explicit constants exist on `main`, honestly:** ζ has an explicit zero-free region (`cZetaZFR = 5·10⁻⁵`),
  an explicit `1/ζ` bound (`CZetaInv = exp(1700/cZetaZFR) = exp(3.4·10⁷)`), and explicit de la Vallée Poussin decay
  of `M_ζ` (`cMzeta = cZetaZFR/100`, `CMzeta = 100·KHzeta`). All are unconditional, for ζ only, and not about GRH.
  Under GRH, `1/L(w, χ)` on `Re w ≥ 1/2 + d` is bounded by `norm_inv_LFunction_le`. Its statement is existential,
  but its proof gives `C = exp(16c₁/d)(2N)^{32/d}`, `K = 32/d`, `c₁ = 1 + |log ζ(4)| + π` (Borel–Carathéodory).
  The Γ decay that beats it costs `Γ(Re s + K + 2)`.
* T3b (fully explicit, no counterterm): substitute the explicit `I(α′) ≤ (1/2π) ∫ |H(1−α′+iy)|² dy` into T3a.
  It is formally possible after exposing the witnesses of `norm_inv_LFunction_le` and `norm_H_le`, but at α′ = 0.8
  (`d = 0.1`, `K = 320`) the bound is about 10^1252, against `C(0.8) ≈ 0.02–3.9` measured (`T_0` at α = 0.8). A useful explicit
  `I(α′)` needs GRH-conditional bounds of Littlewood type, `log|1/L(σ+it)| ≪ log t / log log t`, which are not on
  `main`: **research**.
* T3c (unconditional, α = 1, ζ first): `T_n(1) ≤ K (CMzeta² · √log(2n)/cMzeta · e^{−2cMzeta √log(2n)} + n^{−3/4})`,
  from T2 and `norm_Mzeta_le_explicit` (for χ: `norm_fM_le_uncond`, existential). Proved-in-principle once T0 covers
  ζ. Valid and explicit, but numerically vacuous (`e^{−10⁻⁶ √log n}` ≈ 1 for any feasible n). It is still the only
  unconditional, explicit tail rate available.

### T4. Detection of an off-line zero — T4a easy (new corollary), T4b proved-in-principle, T4c research

```lean
-- T4a (Ω-rate in the convergent regime, unconditional): new
theorem tower_tail_not_isBigO_of_zero (χ) (hχ : χ ≠ 1) {ρ} (hρ : ρ ∈ zeros χ) (hβ : 1/2 < ρ.re)
    {α} (hα : α ∈ Ioc (3/4) 1) {η} (hη : 2*α - 1 - ρ.re < η) :
    ¬ ∃ C, ∀ n ≥ 1, ∀ M, ∑ m ∈ Ico n M, ‖towerCoeff χ α m‖^2 ≤ C * (n : ℝ)^(-η)
```

* Proof: lower η so that α′ := α − η/2 ∈ (3/4, (1+β)/2). The hypothesis gives summability and the tail rate with
  exponent `2α′ − 2α`. `normFinite_of_tower_tail` with `α″ ∈ (α′, min α ((1+β)/2))` then gives `NormFinite χ α″`,
  which contradicts `not_normFinite_of_zero` (α″ < (1+β)/2). About 30 lines, a reshuffle of `grh_of_tower_tail`.
  The partial-sum form avoids `tsum = 0` for non-summable towers and covers the divergent regime at the same time.
* Divergent regime α ≤ (1+β)/2: already `tower_tendsto_atTop_of_zero` (ConverseEndpoint). `truncNormSq_not_isBigO`
  (ConverseRates) is the integral-side analogue, about `N_α(X)`, not the tower. What is new in T4a: the
  **quantitative** Ω statement in the convergent regime, with the exponent `1 + β − 2α` tied to β. `main` has only
  the qualitative contrapositive inside `grh_of_tower_tail`.
* **Exponent correction:** the plan's Phase B item 4 states `T_n ≫ n^{β − 2α + 1/2}`. The data and the model
  (T1c with `s = (1−ρ)/2`) give `T_n ≍ n^{1 + β − 2α}`. Wave 3 planted fits at α = 0.9: fitted decay
  0.290/0.280/0.250/0.200/0.100 for β₀ = 0.51/0.52/0.55/0.6/0.7, against `2α − 1 − β₀` = 0.29/0.28/0.25/0.20/0.10.
  `Θ̂` recovers β₀ to within 0.003. At β = 1/2 this is the GRH rate `n^{3/2−2α}`, as it must be.
* T4b (formal Wave 3): the same statement for the planted series `D_{β₀} = L(χ₋₄)(1 − 2^{β₀−w})`, whose zeros on
  `Re w = β₀` are explicit, unconditionally. It needs T0, and the Converse chain (`NormFinite` ⇔ `1/D` holomorphic)
  generalised from `LFunction χ` to this `D`: proved-in-principle, large.
* T4c (sharp, no ε): `limsup T_n n^{2α−1−β} > 0`, i.e. `T_n ≥ c n^{1+β−2α}` along a subsequence. It would need an
  endpoint argument like `not_normFinite_of_zero_le` (ConverseEndpoint) on the tail side: **research**,
  medium-hard.

### T5. Finite certified bounds (optional) — proved-in-principle, low value

* Certified **lower** bounds on the counterterm under GRH: `Σ_{m<n} |c_m|² ≤ C(α)` is `tower_sum_le_counterterm`.
  A kernel-checked interval for `c_0, c_1` at α = 1 for χ₋₄ (rational Γ values, `C_χ = 4/π` from Mathlib's π
  bounds, Möbius sum to N ≈ 100 with tail `≤ k/N²` from `|q_n^k − 1| ≤ 2k/n²`) gives `C(1) ≥ |c_0|² + |c_1|²`.
  Data: `T_0(1) = 0.07478`, `|c_0|² = 0.04668`. Use `norm_num` and interval arithmetic only, no
  `native_decide`.
* Certified **upper** bounds on `T_n` are not finitely checkable. They need T3.
* With the Pick certificates of `CountertermPick.lean`, lower bounds alone cannot refute or confirm GRH.

## Dependency order and difficulty

| id | statement | status | difficulty | depends on |
|----|-----------|--------|------------|------------|
| T0 | tower machinery for `LaplaceMix` (half-moment) | proved-in-principle (refactor) | medium | main |
| T1c | model term `x^{-s}(1-e^{-x})^K`: `T_n ≍ n^{2-2α-2Re s}` | proved-in-principle | medium (via T0) | T0 |
| T1a/b | exact Mellin formula and leading asymptotics | proved-in-principle | medium-hard | main |
| T2 | two-sided transfer, unconditional, explicit `K₁, K₂, K₃` | proved-in-principle | easy | main (T0 for ζ) |
| T3a | `tower_tail_grh` with `towerConst χ α (counterterm χ α')` | proved-in-principle | easy | T2 |
| T3b | fully explicit constant under GRH | explicit but ~10^1252; useful version is research | research | T3a |
| T3c | unconditional explicit tail rate at α = 1 (ζ) | proved-in-principle, numerically vacuous | medium | T0, T2 |
| T4a | Ω-rate: zero with β > 1/2 ⇒ `T_n ≠ O(n^{-η})`, η > 2α−1−β | proved-in-principle | easy | main |
| T4b | the same for the planted series (formal Wave 3) | proved-in-principle | hard | T0 |
| T4c | sharp Ω, no ε | research | medium-hard | T4a |
| T5 | certified lower bound on `C(1)` for χ₋₄ | proved-in-principle | easy-medium | main |

Suggested PR order: **T4a** (small, independent), then **T2 + T3a** (exposes constants, no new mathematics),
then **T0**, then **T1c**, then **T3c / T4b**. T3b, T4c and the sharp endpoint of T2 stay as research notes.
