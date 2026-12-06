import RiemannLab.MajoranaBasis

/-!
# Completeness of Majorana's tower and the two-sided tower criterion

`MajoranaBasis.lean` realises the levels of Majorana's tower as an orthonormal family
`φ_n = x^{(1-2α)/2} ψ_n` in `L²((0, ∞), dx)` (equivalently `ψ_n` in `L²((0,∞), x^{1-2α} dx)`) and
proves the one-sided bound `Σ_{m<n} |c_m|² ≤ C(α)` under GRH. This file proves the converse.

**Proved here (no `sorry`, standard axioms).**

* `ae_eq_zero_of_moments` (moment uniqueness on the half-line): if `u ∈ L²(0, ∞)`,
  `∫₀^∞ |u| e^{δx} < ∞` for some `δ > 0`, and every moment `∫₀^∞ x^k u` vanishes, then `u = 0`
  a.e. Proof: the integrals `∫ x^k e^{isx} u` are propagated from `s = 0` to every `s ∈ ℝ` in steps
  of length `< δ` by expanding `e^{itx}` in its power series under the integral (dominated by
  `x^k e^{|t|x} |u| ≤ C e^{δx} |u|`). So the Fourier transform of `u·1_{x>0}` vanishes identically,
  and Plancherel (`plancherel`) gives `∫ |u|² = 0`. No complex analysis is used.
* `levelVec_orthogonal_eq_bot`, `levelBasis`: for every `α > 0` the level vectors span a dense
  subspace, so they form a Hilbert basis of `L²((0, ∞))`. A vector orthogonal to all `φ_m` has, by
  triangular elimination (`λ_m` has degree `m` with nonzero leading coefficient), all moments
  `∫ x^{(2α-1)/2} e^{-x} x^k g = 0`; moment uniqueness applied to `x^{(2α+1)/2} e^{-x} g` gives
  `g = 0`. This is the classical completeness of the generalised Laguerre functions.
* `memLp_fVecFun_of_bounded` (bounded tower sums ⇒ `L²`): if `Σ_{m<n} |c_m|² ≤ C` for all `n`,
  where `c_m = ∫₀^∞ ψ_m f_χ x^{1-2α} dx` (these integrals converge for every `χ`, with no
  hypothesis), then `f_χ ∈ L²((0,∞), x^{1-2α} dx)`. Riesz–Fischer gives `G = Σ c_m φ_m ∈ L²`, and
  `x^{(1-2α)/2} f_χ - G` has all tower coefficients zero, so it vanishes by the moment argument.
* `grh_iff_tower`: for primitive nontrivial `χ`,
  `GRH(χ) ⟺ ∀ α ∈ (3/4, 1), ∀ n, Σ_{m<n} |c_m(α)|² ≤ C(α)`.
  `grh_of_tower_bounded` needs only some finite bound for each `α`.
* `tower_hasSum_counterterm` (Parseval): under GRH, `Σ_m |c_m(α)|² = C(α)` exactly.

The proof uses no zero expansion of `L(s, χ)`.
-/

open MeasureTheory Set Filter Finset
open scoped InnerProductSpace ComplexConjugate Nat FourierTransform ENNReal

noncomputable section

namespace RiemannLab

/-! ### Elementary bounds -/

lemma integrableOn_rpow_exp {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-(c * x))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hc).congr_fun (fun x _ => ?_)
    measurableSet_Ioi
  show x ^ s * Real.exp (-c * x ^ (1 : ℝ)) = x ^ s * Real.exp (-(c * x))
  rw [Real.rpow_one, neg_mul]

lemma integrableOn_pow_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (integrableOn_rpow_exp (s := n) (by linarith) hc).congr_fun (fun x _ => ?_)
    measurableSet_Ioi
  show x ^ (n : ℝ) * Real.exp (-(c * x)) = x ^ n * Real.exp (-(c * x))
  rw [Real.rpow_natCast]

lemma memLp_rpow_exp {s c : ℝ} (hs : -1 / 2 < s) (hc : 0 < c) :
    MemLp (fun x : ℝ => ((x ^ s * Real.exp (-(c * x)) : ℝ) : ℂ)) 2 νpos := by
  have hcont : ContinuousOn (fun x : ℝ => ((x ^ s * Real.exp (-(c * x)) : ℝ) : ℂ)) (Ioi 0) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ s) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    have h2 : Continuous fun x : ℝ => Real.exp (-(c * x)) := by fun_prop
    exact Complex.continuous_ofReal.comp_continuousOn (h1.mul h2.continuousOn)
  rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable measurableSet_Ioi)]
  refine IntegrableOn.congr_fun (integrableOn_rpow_exp (s := 2 * s) (c := 2 * c) (by linarith)
    (by linarith)) (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  have e1 : x ^ (2 * s) = x ^ s * x ^ s := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have e2 : Real.exp (-(2 * c * x)) = Real.exp (-(c * x)) * Real.exp (-(c * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show x ^ (2 * s) * Real.exp (-(2 * c * x)) = ‖((x ^ s * Real.exp (-(c * x)) : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, e1, e2]
  ring

/-- `x^p e^{-x} ≤ (2p)^p e^{-x/2}` for `p > 0`, `x ≥ 0`. -/
lemma rpow_mul_exp_neg_le {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x ^ p * Real.exp (-x) ≤ (2 * p) ^ p * Real.exp (-(x / 2)) := by
  have hp2 : (2 * p) ≠ 0 := by positivity
  set y := x / (2 * p) with hy
  have hy0 : 0 ≤ y := div_nonneg hx (by positivity)
  have hxy : x = 2 * p * y := by
    rw [hy]
    field_simp
  have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : y ^ p ≤ Real.exp (x / 2) := by
    calc y ^ p ≤ Real.exp y ^ p := Real.rpow_le_rpow hy0 h1 hp.le
      _ = Real.exp (y * p) := (Real.exp_mul y p).symm
      _ = Real.exp (x / 2) := by
          congr 1
          rw [hxy]
          ring
  have h3 : x ^ p = (2 * p) ^ p * y ^ p := by
    conv_lhs => rw [hxy]
    exact Real.mul_rpow (by positivity) hy0
  have h4 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : 0 ≤ (2 * p) ^ p := Real.rpow_nonneg (by positivity) _
  rw [h3, ← h4]
  calc (2 * p) ^ p * y ^ p * Real.exp (-x)
      ≤ (2 * p) ^ p * Real.exp (x / 2) * Real.exp (-x) := by
        have := mul_le_mul_of_nonneg_left h2 h5
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = (2 * p) ^ p * (Real.exp (x / 2) * Real.exp (-x)) := by ring

/-- `x^k e^{rx} ≤ k!/(δ-r)^k · e^{δx}` for `r < δ`, `x ≥ 0`. -/
lemma pow_mul_exp_le {k : ℕ} {r δ x : ℝ} (hr : r < δ) (hx : 0 ≤ x) :
    x ^ k * Real.exp (r * x) ≤ (k ! / (δ - r) ^ k) * Real.exp (δ * x) := by
  have hd : 0 < δ - r := by linarith
  have hdk : 0 < (δ - r) ^ k := pow_pos hd k
  have hdk' : (δ - r) ^ k ≠ 0 := hdk.ne'
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp ((δ - r) * x) (mul_nonneg hd.le hx) k
  have h' : (δ - r) ^ k * x ^ k ≤ Real.exp ((δ - r) * x) * k ! := by
    rw [← mul_pow]
    exact (div_le_iff₀ hf).mp h
  have he : Real.exp (δ * x) = Real.exp ((δ - r) * x) * Real.exp (r * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc x ^ k * Real.exp (r * x)
      = ((δ - r) ^ k * x ^ k) * Real.exp (r * x) / (δ - r) ^ k := by
        field_simp <;> ring
    _ ≤ (Real.exp ((δ - r) * x) * k !) * Real.exp (r * x) / (δ - r) ^ k := by
        gcongr
    _ = (k ! / (δ - r) ^ k) * Real.exp (δ * x) := by
        rw [he]
        ring

/-! ### Moment uniqueness on the half-line -/

/-- `x^k e^{isx} u(x)`. -/
def momIntegrand (u : ℝ → ℂ) (s : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((x ^ k : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) * u x

/-- `∫₀^∞ x^k e^{isx} u(x) dx`. -/
def momF (u : ℝ → ℂ) (s : ℝ) (k : ℕ) : ℂ := ∫ x, momIntegrand u s k x ∂νpos

/-- The `n`-th term of the expansion of `x^k e^{i(s+t)x} u` in powers of `t`. -/
def momTerm (u : ℝ → ℂ) (s t : ℝ) (k n : ℕ) (x : ℝ) : ℂ :=
  (Complex.I * t) ^ n / (n ! : ℂ) * momIntegrand u s (n + k) x

/-- Its majorant. -/
def momBound (u : ℝ → ℂ) (t : ℝ) (k n : ℕ) (x : ℝ) : ℝ :=
  (|t| * x) ^ n / n ! * (x ^ k * ‖u x‖)

/-- **Propagation step.** If all twisted moments vanish at `s`, they vanish at `s + t`, `|t| < δ`. -/
lemma momF_shift {u : ℝ → ℂ} {δ : ℝ} (hu : AEStronglyMeasurable u νpos)
    (hint : Integrable (fun x => ‖u x‖ * Real.exp (δ * x)) νpos) {s t : ℝ} (ht : |t| < δ)
    (h0 : ∀ k, momF u s k = 0) (k : ℕ) : momF u (s + t) k = 0 := by
  have hmeas : ∀ n, AEStronglyMeasurable (momTerm u s t k n) νpos := by
    intro n
    have hc : Continuous fun x : ℝ => (Complex.I * t) ^ n / (n ! : ℂ) *
        (((x ^ (n + k) : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    refine (hc.aestronglyMeasurable.mul hu).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, momTerm, momIntegrand]
    ring
  have hbound : ∀ n, ∀ᵐ x ∂νpos, ‖momTerm u s t k n x‖ ≤ momBound u t k n x := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    apply le_of_eq
    simp only [momTerm, momIntegrand, momBound, norm_mul, norm_div, norm_pow, Complex.norm_I,
      Complex.norm_real, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs,
      one_mul, mul_one, abs_of_nonneg hx0]
    ring
  have hsumm : ∀ᵐ x ∂νpos, Summable fun n => momBound u t k n x := by
    refine Eventually.of_forall fun x => ?_
    exact (Real.summable_pow_div_factorial (|t| * x)).mul_right (x ^ k * ‖u x‖)
  have htsum : ∀ x, ∑' n, momBound u t k n x = Real.exp (|t| * x) * (x ^ k * ‖u x‖) := by
    intro x
    have h := (NormedSpace.expSeries_div_hasSum_exp (|t| * x)).mul_right (x ^ k * ‖u x‖)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.tsum_eq
  have hbint : Integrable (fun x => ∑' n, momBound u t k n x) νpos := by
    simp only [htsum]
    have hd : |t| < δ := ht
    have hm : AEStronglyMeasurable (fun x => Real.exp (|t| * x) * (x ^ k * ‖u x‖)) νpos := by
      have hc : Continuous fun x : ℝ => Real.exp (|t| * x) * x ^ k := by fun_prop
      refine (hc.aestronglyMeasurable.mul hu.norm).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      ring
    refine (hint.const_mul ((k ! : ℝ) / (δ - |t|) ^ k)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hle := pow_mul_exp_le (k := k) hd hx0
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp (|t| * x) * (x ^ k * ‖u x‖))]
    calc Real.exp (|t| * x) * (x ^ k * ‖u x‖) = (x ^ k * Real.exp (|t| * x)) * ‖u x‖ := by ring
      _ ≤ ((k ! / (δ - |t|) ^ k) * Real.exp (δ * x)) * ‖u x‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (k ! : ℝ) / (δ - |t|) ^ k * (‖u x‖ * Real.exp (δ * x)) := by ring
  have hlim : ∀ᵐ x ∂νpos, HasSum (fun n => momTerm u s t k n x) (momIntegrand u (s + t) k x) := by
    refine Eventually.of_forall fun x => ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * t * x)).mul_right
      (((x ^ k : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) * u x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    · funext n
      simp only [momTerm, momIntegrand, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · have he : Complex.exp (((s : ℂ) + t) * x * Complex.I)
          = Complex.exp ((s : ℂ) * x * Complex.I) * Complex.exp (Complex.I * t * x) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      simp only [momIntegrand, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
      rw [he]
      ring
  have hsum := hasSum_integral_of_dominated_convergence (momBound u t k) hmeas hbound hsumm hbint
    hlim
  have hF : (fun n => ∫ x, momTerm u s t k n x ∂νpos) = fun _ => 0 := by
    funext n
    simp only [momTerm]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (h0 (n + k))
  rw [hF] at hsum
  exact hsum.unique hasSum_zero

lemma momF_eq_zero {u : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : AEStronglyMeasurable u νpos)
    (hint : Integrable (fun x => ‖u x‖ * Real.exp (δ * x)) νpos) (h0 : ∀ k, momF u 0 k = 0)
    (s : ℝ) (k : ℕ) : momF u s k = 0 := by
  have key : ∀ N : ℕ, ∀ s : ℝ, |s| ≤ N * (δ / 2) → ∀ k, momF u s k = 0 := by
    intro N
    induction N with
    | zero =>
      intro s hs k
      have hs' : |s| ≤ 0 := by simpa using hs
      have : s = 0 := abs_nonpos_iff.mp hs'
      subst this
      exact h0 k
    | succ N ih =>
      intro s hs k
      have hN : (0 : ℝ) < N + 1 := by positivity
      have hN' : (N : ℝ) + 1 ≠ 0 := hN.ne'
      have hs' : |s| ≤ (N + 1) * (δ / 2) := by push_cast at hs; linarith
      have hq0 : 0 ≤ (N : ℝ) / (N + 1) := by positivity
      have h1 : |s * (N / (N + 1))| ≤ N * (δ / 2) := by
        rw [abs_mul, abs_of_nonneg hq0]
        calc |s| * (N / (N + 1)) ≤ (N + 1) * (δ / 2) * (N / (N + 1)) :=
              mul_le_mul_of_nonneg_right hs' hq0
          _ = N * (δ / 2) := by field_simp
      have h2 : |s / (N + 1)| < δ := by
        rw [abs_div, abs_of_pos hN, div_lt_iff₀ hN]
        nlinarith [abs_nonneg s, mul_pos hN hδ]
      have h := momF_shift hu hint h2 (ih _ h1) k
      rwa [show s * (N / (N + 1)) + s / (N + 1) = s by field_simp] at h
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| / (δ / 2))
  exact key N s (by rwa [div_le_iff₀ (by positivity)] at hN) k

/-- **Moment uniqueness on `(0, ∞)`.** A function in `L²(0,∞)` with `∫ |u| e^{δx} < ∞` whose
moments `∫ x^k u` all vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_moments {u : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hu2 : MemLp u 2 νpos)
    (hint : Integrable (fun x => ‖u x‖ * Real.exp (δ * x)) νpos)
    (hmom : ∀ k : ℕ, ∫ x, ((x ^ k : ℝ) : ℂ) * u x ∂νpos = 0) : u =ᵐ[νpos] 0 := by
  have hu := hu2.aestronglyMeasurable
  have h0 : ∀ k, momF u 0 k = 0 := by
    intro k
    unfold momF momIntegrand
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact hmom k
  have hall := momF_eq_zero hδ hu hint h0
  have hv1 : Integrable ((Ioi (0 : ℝ)).indicator u) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    refine hint.mono' hu ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hv2 : MemLp ((Ioi (0 : ℝ)).indicator u) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hu2
  have hF : ∀ ξ, 𝓕 ((Ioi (0 : ℝ)).indicator u) ξ = 0 := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hfun : (fun y : ℝ => Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) •
        (Ioi (0 : ℝ)).indicator u y)
        = (Ioi (0 : ℝ)).indicator (momIntegrand u (-2 * Real.pi * ξ) 0) := by
      funext y
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hy, indicator_of_mem hy, momIntegrand, smul_eq_mul, pow_zero,
          Complex.ofReal_one, one_mul, show -2 * Real.pi * y * ξ = -2 * Real.pi * ξ * y by ring]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [hfun, integral_indicator measurableSet_Ioi]
    exact hall _ 0
  have hp := plancherel hv1 hv2
  have hz : ∫ ξ, ‖𝓕 ((Ioi (0 : ℝ)).indicator u) ξ‖ ^ 2 = 0 := by simp [hF]
  rw [hz] at hp
  have hint2 : Integrable (fun x => ‖(Ioi (0 : ℝ)).indicator u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hv2.aestronglyMeasurable).mp hv2
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg ‖(Ioi (0 : ℝ)).indicator u x‖) hint2).mp hp.symm
  have h' := ae_restrict_of_ae (s := Ioi (0 : ℝ)) hae
  filter_upwards [h', ae_restrict_mem measurableSet_Ioi] with x hx hxpos
  simpa [indicator_of_mem hxpos] using hx

/-! ### Admissible functions and triangular elimination -/

/-- `x^{(2α-1)/2} e^{-x} x^j`: the monomials spanning the first levels of the tower. -/
def wfun (α : ℝ) (j : ℕ) (x : ℝ) : ℝ := x ^ ((2 * α - 1) / 2) * Real.exp (-x) * x ^ j

lemma continuousOn_wfun (α : ℝ) (j : ℕ) : ContinuousOn (fun x => (wfun α j x : ℂ)) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ => x ^ ((2 * α - 1) / 2)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have he : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
  have hp : Continuous fun x : ℝ => x ^ j := by fun_prop
  have h : ContinuousOn (fun x => wfun α j x) (Ioi 0) :=
    (h1.mul he.continuousOn).mul hp.continuousOn
  exact Complex.continuous_ofReal.comp_continuousOn h

lemma continuousOn_wfun_exp (α : ℝ) :
    ContinuousOn (fun x => ((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ)) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ => x ^ ((2 * α - 1) / 2)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have he : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
  have hp : Continuous fun x : ℝ => x ^ 1 := by fun_prop
  have he4 : Continuous fun x : ℝ => Real.exp (x / 4) := by fun_prop
  have h : ContinuousOn (fun x => wfun α 1 x * Real.exp (x / 4)) (Ioi 0) :=
    ((h1.mul he.continuousOn).mul hp.continuousOn).mul he4.continuousOn
  exact Complex.continuous_ofReal.comp_continuousOn h

lemma wfun_nonneg (α : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ wfun α j x := by
  unfold wfun
  positivity

lemma wfun_pos (α : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 < wfun α j x := by
  unfold wfun
  positivity

lemma wfun_one_eq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    wfun α 1 x = x ^ ((2 * α - 1) / 2 + 1) * Real.exp (-x) := by
  rw [wfun, Real.rpow_add hx, Real.rpow_one, pow_one]
  ring

lemma memLp_wfun {α : ℝ} (hα : 0 < α) (j : ℕ) : MemLp (fun x => (wfun α j x : ℂ)) 2 νpos := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (memLp_rpow_exp (s := (2 * α - 1) / 2 + j) (c := 1) (by linarith) one_pos).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  show ((x ^ ((2 * α - 1) / 2 + j) * Real.exp (-(1 * x)) : ℝ) : ℂ) = (wfun α j x : ℂ)
  rw [Real.rpow_add hx0, Real.rpow_natCast, one_mul, wfun]
  congr 1
  ring

lemma memLp_wfun_exp {α : ℝ} (hα : 0 < α) :
    MemLp (fun x => ((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ)) 2 νpos := by
  refine (memLp_rpow_exp (s := (2 * α - 1) / 2 + 1) (c := 3 / 4) (by linarith)
    (by norm_num)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  show ((x ^ ((2 * α - 1) / 2 + 1) * Real.exp (-(3 / 4 * x)) : ℝ) : ℂ)
    = ((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ)
  have he : Real.exp (-(3 / 4 * x)) = Real.exp (-x) * Real.exp (x / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.rpow_add hx0, Real.rpow_one, he, wfun, pow_one]
  congr 1
  ring

/-- The integrability conditions under which a function's tower coefficients are defined and the
moment argument applies. -/
structure TowerAdmissible (α : ℝ) (D : ℝ → ℂ) : Prop where
  int : ∀ j : ℕ, Integrable (fun x => (wfun α j x : ℂ) * D x) νpos
  memL2 : MemLp (fun x => (wfun α 1 x : ℂ) * D x) 2 νpos
  intExp : Integrable (fun x => ((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ) * D x) νpos

lemma TowerAdmissible.sub {α : ℝ} {D E : ℝ → ℂ} (hD : TowerAdmissible α D)
    (hE : TowerAdmissible α E) : TowerAdmissible α (D - E) where
  int j := ((hD.int j).sub (hE.int j)).congr (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    ring)
  memL2 := MemLp.ae_eq (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    ring) (hD.memL2.sub hE.memL2)
  intExp := (hD.intExp.sub hE.intExp).congr (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    ring)

/-- Every `g ∈ L²(0, ∞)` is admissible (for `α > 0`). -/
lemma admissible_of_memLp {α : ℝ} (hα : 0 < α) {G : ℝ → ℂ} (hG : MemLp G 2 νpos) :
    TowerAdmissible α G where
  int j := (memLp_wfun hα j).integrable_mul hG
  memL2 := by
    have hp : 0 < (2 * α - 1) / 2 + 1 := by linarith
    have hC0 : 0 ≤ (2 * ((2 * α - 1) / 2 + 1)) ^ ((2 * α - 1) / 2 + 1) :=
      Real.rpow_nonneg (by linarith) _
    refine (hG.const_mul (((2 * ((2 * α - 1) / 2 + 1)) ^ ((2 * α - 1) / 2 + 1) : ℝ) : ℂ)).of_le
      (((continuousOn_wfun α 1).aestronglyMeasurable measurableSet_Ioi).mul hG.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hw0 := wfun_nonneg α 1 hx0
    have hw : wfun α 1 x ≤ (2 * ((2 * α - 1) / 2 + 1)) ^ ((2 * α - 1) / 2 + 1) := by
      rw [wfun_one_eq α hx0]
      calc x ^ ((2 * α - 1) / 2 + 1) * Real.exp (-x)
          ≤ (2 * ((2 * α - 1) / 2 + 1)) ^ ((2 * α - 1) / 2 + 1) * Real.exp (-(x / 2)) :=
            rpow_mul_exp_neg_le hp hx0.le
        _ ≤ (2 * ((2 * α - 1) / 2 + 1)) ^ ((2 * α - 1) / 2 + 1) :=
            mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by linarith))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0,
      Real.norm_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  intExp := (memLp_wfun_exp hα).integrable_mul hG

/-- The level vector expanded in the monomials `wfun`. -/
lemma levelVec_expand (α : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    levelFun α m x * x ^ ((1 - 2 * α) / 2)
      = ∑ j ∈ range (m + 1), (levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j) * wfun α j x := by
  have hr : x ^ (2 * α - 1) * x ^ ((1 - 2 * α) / 2) = x ^ ((2 * α - 1) / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  unfold levelFun lag wfun
  calc levelNorm α m * x ^ (2 * α - 1) * Real.exp (-x) *
        (∑ j ∈ range (m + 1), lagC (2 * α - 1) m j * (2 * x) ^ j) * x ^ ((1 - 2 * α) / 2)
      = (levelNorm α m * Real.exp (-x) * (x ^ (2 * α - 1) * x ^ ((1 - 2 * α) / 2))) *
          ∑ j ∈ range (m + 1), lagC (2 * α - 1) m j * (2 * x) ^ j := by ring
    _ = ∑ j ∈ range (m + 1), (levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j) *
          (x ^ ((2 * α - 1) / 2) * Real.exp (-x) * x ^ j) := by
        rw [hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        ring

/-- Tower coefficients of an admissible function, expanded in its moments. -/
lemma integral_levelVecFun_mul {α : ℝ} {D : ℝ → ℂ} (hD : TowerAdmissible α D) (m : ℕ) :
    Integrable (fun x => levelVecFun α m x * D x) νpos ∧
    ∫ x, levelVecFun α m x * D x ∂νpos
      = ∑ j ∈ range (m + 1), ((levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j : ℝ) : ℂ) *
          ∫ x, (wfun α j x : ℂ) * D x ∂νpos := by
  have hae : (fun x => levelVecFun α m x * D x) =ᵐ[νpos] fun x =>
      ∑ j ∈ range (m + 1), ((levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j : ℝ) : ℂ) *
        ((wfun α j x : ℂ) * D x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [levelVecFun, levelVec_expand α m hx, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hint : ∀ j ∈ range (m + 1), Integrable (fun x =>
      ((levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j : ℝ) : ℂ) * ((wfun α j x : ℂ) * D x)) νpos :=
    fun j _ => (hD.int j).const_mul _
  refine ⟨(integrable_finsetSum _ hint).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **Triangular elimination.** If all tower coefficients of an admissible `D` vanish, so do all
its moments `∫ x^{(2α-1)/2} e^{-x} x^j D`. -/
lemma moments_zero_of_orth {α : ℝ} (hα : 0 < α) {D : ℝ → ℂ} (hD : TowerAdmissible α D)
    (horth : ∀ m, ∫ x, levelVecFun α m x * D x ∂νpos = 0) (j : ℕ) :
    ∫ x, (wfun α j x : ℂ) * D x ∂νpos = 0 := by
  refine Nat.strong_induction_on j ?_
  intro m ih
  have h := (integral_levelVecFun_mul hD m).2
  have hs : ∑ j ∈ range m, ((levelNorm α m * lagC (2 * α - 1) m j * 2 ^ j : ℝ) : ℂ) *
      ∫ x, (wfun α j x : ℂ) * D x ∂νpos = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), mul_zero]
  rw [horth m, Finset.sum_range_succ, hs, zero_add] at h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hG : 0 < Real.Gamma (2 * α - 1 + m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG' : 0 < Real.Gamma (m + 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 < levelNorm α m := Real.sqrt_pos.mpr (by positivity)
  have hL : lagC (2 * α - 1) m m ≠ 0 := by
    unfold lagC
    rw [Nat.choose_self, Nat.cast_one, mul_one]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) hG.ne'
  have hc : ((levelNorm α m * lagC (2 * α - 1) m m * 2 ^ m : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact mul_ne_zero (mul_ne_zero hK.ne' hL) (pow_ne_zero _ two_ne_zero)
  exact (mul_eq_zero.mp h.symm).resolve_left hc

/-- **An admissible function orthogonal to the whole tower is zero.** -/
theorem ae_eq_zero_of_admissible {α : ℝ} (hα : 0 < α) {D : ℝ → ℂ} (hD : TowerAdmissible α D)
    (horth : ∀ m, ∫ x, levelVecFun α m x * D x ∂νpos = 0) : D =ᵐ[νpos] 0 := by
  have hmom := moments_zero_of_orth hα hD horth
  have hu0 : (fun x => (wfun α 1 x : ℂ) * D x) =ᵐ[νpos] 0 := by
    refine ae_eq_zero_of_moments (δ := 1 / 4) (by norm_num) hD.memL2 ?_ ?_
    · refine hD.intExp.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have hw0 := wfun_nonneg α 1 hx0
      show ‖((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ) * D x‖
        = ‖(wfun α 1 x : ℂ) * D x‖ * Real.exp (1 / 4 * x)
      rw [show (1 : ℝ) / 4 * x = x / 4 by ring, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hw0 (Real.exp_pos _).le),
        Real.norm_of_nonneg hw0]
      ring
    · intro k
      refine (integral_congr_ae ?_).trans (hmom (k + 1))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      show ((x ^ k : ℝ) : ℂ) * ((wfun α 1 x : ℂ) * D x) = (wfun α (k + 1) x : ℂ) * D x
      simp only [wfun]
      push_cast
      ring
  filter_upwards [hu0, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
  have hx0 : (0 : ℝ) < x := hxpos
  have hw : (wfun α 1 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wfun_pos α 1 hx0).ne'
  have h' : (wfun α 1 x : ℂ) * D x = 0 := hx
  exact (mul_eq_zero.mp h').resolve_left hw

/-! ### Completeness: the tower is a Hilbert basis -/

lemma inner_levelVec {α : ℝ} (hα : 0 < α) (m : ℕ) (G : Lp ℂ 2 νpos) :
    ⟪levelVec hα m, G⟫_ℂ = ∫ x, levelVecFun α m x * G x ∂νpos := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_levelVecFun hα m).coeFn_toLp] with x h1
  rw [levelVec, h1, RCLike.inner_apply', levelVecFun, Complex.conj_ofReal]

/-- **Completeness of the generalised Laguerre system.** For every `α > 0`, the only vector of
`L²((0, ∞))` orthogonal to all levels of Majorana's tower is zero. -/
theorem levelVec_orthogonal_eq_bot {α : ℝ} (hα : 0 < α) :
    (Submodule.span ℂ (Set.range (levelVec hα)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  have horth : ∀ m, ∫ x, levelVecFun α m x * G x ∂νpos = 0 := by
    intro m
    rw [← inner_levelVec hα m G]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self m)) hG
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    (ae_eq_zero_of_admissible hα (admissible_of_memLp hα (Lp.memLp G)) horth)

/-- Majorana's tower as a Hilbert basis of `L²((0, ∞))` (equivalently of
`L²((0, ∞), x^{1-2α} dx)`), for every `α > 0`. -/
def levelBasis {α : ℝ} (hα : 0 < α) : HilbertBasis ℕ ℂ (Lp ℂ 2 νpos) :=
  HilbertBasis.mkOfOrthogonalEqBot (levelVec_orthonormal hα) (levelVec_orthogonal_eq_bot hα)

lemma levelBasis_coe {α : ℝ} (hα : 0 < α) : ⇑(levelBasis hα) = levelVec hα :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Bounded tower sums imply `f_χ ∈ L²` -/

variable {N : ℕ} [NeZero N]

lemma norm_fM_le_lin (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    ‖fM χ x‖ ≤ Z 1 * x + ‖Cχ χ‖ := by
  have h1 := norm_Mt_le χ hx one_pos le_rfl
  rw [Real.rpow_one] at h1
  have h2 : ‖g x‖ ≤ 1 := by
    rw [norm_g hx.le]
    linarith [Real.exp_pos (-x)]
  calc ‖fM χ x‖ = ‖Mt χ x - Cχ χ * g x‖ := rfl
    _ ≤ ‖Mt χ x‖ + ‖Cχ χ * g x‖ := norm_sub_le _ _
    _ ≤ Z 1 * x + ‖Cχ χ‖ * 1 := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = Z 1 * x + ‖Cχ χ‖ := by ring

lemma norm_fM_le_exp (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    ‖fM χ x‖ ≤ (2 * Z 1 + ‖Cχ χ‖) * Real.exp (x / 2) := by
  have hZ := Z_nonneg 1
  have hC := norm_nonneg (Cχ χ)
  have e1 : x ≤ 2 * Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have e2 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  calc ‖fM χ x‖ ≤ Z 1 * x + ‖Cχ χ‖ := norm_fM_le_lin χ hx
    _ ≤ Z 1 * (2 * Real.exp (x / 2)) + ‖Cχ χ‖ * Real.exp (x / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hZ) (le_mul_of_one_le_right hC e2)
    _ = (2 * Z 1 + ‖Cχ χ‖) * Real.exp (x / 2) := by ring

lemma wfun_mul_rpow (α : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    wfun α j x * x ^ ((1 - 2 * α) / 2) = x ^ j * Real.exp (-x) := by
  have h : x ^ ((2 * α - 1) / 2) * x ^ ((1 - 2 * α) / 2) = 1 := by
    rw [← Real.rpow_add hx, show (2 * α - 1) / 2 + (1 - 2 * α) / 2 = (0 : ℝ) by ring,
      Real.rpow_zero]
  unfold wfun
  linear_combination (x ^ j * Real.exp (-x)) * h

lemma bound_wfun_fVec (χ : DirichletCharacter ℂ N) (α : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖(wfun α j x : ℂ) * fVecFun χ α x‖
      ≤ (2 * Z 1 + ‖Cχ χ‖) * (x ^ j * Real.exp (-(1 / 2 * x))) := by
  have hn : ‖(wfun α j x : ℂ) * fVecFun χ α x‖ = x ^ j * Real.exp (-x) * ‖fM χ x‖ := by
    rw [fVecFun, ← mul_assoc, ← Complex.ofReal_mul, wfun_mul_rpow α j hx, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ j * Real.exp (-x))]
  have he : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(1 / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hn]
  calc x ^ j * Real.exp (-x) * ‖fM χ x‖
      ≤ x ^ j * Real.exp (-x) * ((2 * Z 1 + ‖Cχ χ‖) * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left (norm_fM_le_exp χ hx) (by positivity)
    _ = (2 * Z 1 + ‖Cχ χ‖) * (x ^ j * Real.exp (-(1 / 2 * x))) := by
        rw [← he]
        ring

lemma integrable_of_le_pow_exp {h : ℝ → ℂ} (hm : AEStronglyMeasurable h νpos) {n : ℕ}
    {c A : ℝ} (hc : 0 < c) (hb : ∀ x, 0 < x → ‖h x‖ ≤ A * (x ^ n * Real.exp (-(c * x)))) :
    Integrable h νpos := by
  refine Integrable.mono' ((integrableOn_pow_exp n hc).const_mul A) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hb x hx

lemma memLp_of_le_pow_exp {h : ℝ → ℂ} (hm : AEStronglyMeasurable h νpos) {n : ℕ}
    {c A : ℝ} (hc : 0 < c) (hb : ∀ x, 0 < x → ‖h x‖ ≤ A * (x ^ n * Real.exp (-(c * x)))) :
    MemLp h 2 νpos := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ((memLp_rpow_exp (s := n) (c := c) (by linarith) hc).const_mul (A : ℂ)).of_le hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hpos : (0 : ℝ) ≤ x ^ n * Real.exp (-(c * x)) := by positivity
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.rpow_natCast, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hpos]
  exact (hb x hx0).trans (mul_le_mul_of_nonneg_right (le_abs_self A) hpos)

lemma continuousOn_fVecFun (χ : DirichletCharacter ℂ N) (α : ℝ) :
    ContinuousOn (fVecFun χ α) (Ioi 0) := by
  have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 - 2 * α) / 2)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  exact (Complex.continuous_ofReal.comp_continuousOn h2).mul (continuousOn_fM χ)

/-- `x^{(1-2α)/2} f_χ` is admissible for every `χ` and `α`, with no hypothesis. -/
lemma admissible_fVecFun (χ : DirichletCharacter ℂ N) (α : ℝ) :
    TowerAdmissible α (fVecFun χ α) where
  int j := integrable_of_le_pow_exp
    (((continuousOn_wfun α j).mul (continuousOn_fVecFun χ α)).aestronglyMeasurable
      measurableSet_Ioi) (by norm_num : (0 : ℝ) < 1 / 2) fun x hx => bound_wfun_fVec χ α j hx
  memL2 := memLp_of_le_pow_exp
    (((continuousOn_wfun α 1).mul (continuousOn_fVecFun χ α)).aestronglyMeasurable
      measurableSet_Ioi) (by norm_num : (0 : ℝ) < 1 / 2) fun x hx => bound_wfun_fVec χ α 1 hx
  intExp := by
    refine integrable_of_le_pow_exp (n := 1) (c := 1 / 4) (A := 2 * Z 1 + ‖Cχ χ‖)
      (((continuousOn_wfun_exp α).mul (continuousOn_fVecFun χ α)).aestronglyMeasurable
        measurableSet_Ioi) (by norm_num) fun x hx => ?_
    have h := bound_wfun_fVec χ α 1 hx
    have he : Real.exp (x / 4) * Real.exp (-(1 / 2 * x)) = Real.exp (-(1 / 4 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖((wfun α 1 x * Real.exp (x / 4) : ℝ) : ℂ) * fVecFun χ α x‖
        = Real.exp (x / 4) * ‖(wfun α 1 x : ℂ) * fVecFun χ α x‖ := by
          rw [Complex.ofReal_mul, mul_comm (wfun α 1 x : ℂ), mul_assoc,
            norm_mul (Real.exp (x / 4) : ℂ),
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (x / 4) * ((2 * Z 1 + ‖Cχ χ‖) * (x ^ 1 * Real.exp (-(1 / 2 * x)))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (2 * Z 1 + ‖Cχ χ‖) * (x ^ 1 * Real.exp (-(1 / 4 * x))) := by
          rw [← he]
          ring

/-- The tower coefficient as an `L²((0,∞), dx)` pairing. -/
lemma towerCoeff_eq_integral (χ : DirichletCharacter ℂ N) (α : ℝ) (m : ℕ) :
    towerCoeff χ α m = ∫ x, levelVecFun α m x * fVecFun χ α x ∂νpos := by
  unfold towerCoeff
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  simp only [levelVecFun, fVecFun]
  rw [← rpow_half_sq hx0 (1 - 2 * α)]
  push_cast
  ring

/-- **Bounded tower sums imply square integrability.** If the partial sums `Σ_{m<n} |c_m|²` of
the tower coefficients of `f_χ` are bounded, then `x^{(1-2α)/2} f_χ ∈ L²((0, ∞))`, i.e.
`f_χ ∈ L²((0, ∞), x^{1-2α} dx)`. No hypothesis on the zeros of `L(s, χ)`. -/
theorem memLp_fVecFun_of_bounded (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 0 < α) {C : ℝ}
    (hb : ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ C) :
    MemLp (fVecFun χ α) 2 νpos := by
  have hsum : Summable fun m => ‖towerCoeff χ α m‖ ^ 2 :=
    summable_of_sum_range_le (fun m => by positivity) hb
  have hsum' : Summable fun m => ‖towerCoeff χ α m‖ ^ (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hsum
  have hmem : Memℓp (towerCoeff χ α) 2 := memℓp_gen hsum'
  obtain ⟨G, hGdef⟩ : ∃ G : Lp ℂ 2 νpos,
      G = (levelBasis hα).repr.symm (⟨towerCoeff χ α, hmem⟩ : lp (fun _ : ℕ => ℂ) 2) :=
    ⟨_, rfl⟩
  have hG : ∀ m, ∫ x, levelVecFun α m x * G x ∂νpos = towerCoeff χ α m := by
    intro m
    rw [← inner_levelVec hα m G, ← levelBasis_coe hα, ← HilbertBasis.repr_apply_apply, hGdef,
      LinearIsometryEquiv.apply_symm_apply]
  have hGadm := admissible_of_memLp hα (Lp.memLp G)
  have hFadm := admissible_fVecFun χ α
  have horth : ∀ m, ∫ x, levelVecFun α m x * (fVecFun χ α - ⇑G) x ∂νpos = 0 := by
    intro m
    have e1 := (integral_levelVecFun_mul hFadm m).1
    have e2 := (integral_levelVecFun_mul hGadm m).1
    calc ∫ x, levelVecFun α m x * (fVecFun χ α - ⇑G) x ∂νpos
        = ∫ x, (levelVecFun α m x * fVecFun χ α x - levelVecFun α m x * G x) ∂νpos := by
          simp only [Pi.sub_apply, mul_sub]
      _ = 0 := by
          rw [integral_sub e1 e2, hG m, ← towerCoeff_eq_integral, sub_self]
  have hae := ae_eq_zero_of_admissible hα (hFadm.sub hGadm) horth
  have hFG : (G : ℝ → ℂ) =ᵐ[νpos] fVecFun χ α := by
    filter_upwards [hae] with x hx
    have h : fVecFun χ α x - G x = 0 := hx
    exact (sub_eq_zero.mp h).symm
  exact MemLp.ae_eq hFG (Lp.memLp G)

/-- **Bounded tower sums for all `α ∈ (3/4, 1)` imply GRH.** -/
theorem grh_of_tower_bounded (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hb : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, ∃ C : ℝ,
      ∀ n, ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ C) : GRH χ := by
  refine grh_of_finiteNorms' χ hprim hχ fun α hα => ?_
  obtain ⟨C, hC⟩ := hb α hα
  have hF := memLp_fVecFun_of_bounded χ (by linarith [hα.1] : 0 < α) hC
  have hw : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 0) := by
    have h := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    exact IntegrableOn.congr_fun h (fun x hx => norm_fVecFun_sq χ α hx) measurableSet_Ioi
  exact integrableOn_M_of_fM χ hα.2 hw

/-- **Majorana's tower criterion, two-sided.** For a primitive nontrivial Dirichlet character,
GRH holds iff for every `α ∈ (3/4, 1)` and every level `n`, `Σ_{m<n} |c_m(α)|² ≤ C(α)`. -/
theorem grh_iff_tower (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1, ∀ n,
      ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2 ≤ counterterm χ α :=
  ⟨fun h α hα n => tower_sum_le_counterterm χ hχ h hα n,
    fun h => grh_of_tower_bounded χ hprim hχ fun α hα => ⟨counterterm χ α, h α hα⟩⟩

/-- **Parseval for the tower.** Under GRH the tower sums converge to the counterterm:
`Σ_m |c_m(α)|² = C(α)`. -/
theorem tower_hasSum_counterterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    HasSum (fun m => ‖towerCoeff χ α m‖ ^ 2) (counterterm χ α) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hF := memLp_fVecFun χ hχ hGRH hα
  obtain ⟨v, hv⟩ : ∃ v : Lp ℂ 2 νpos, v = hF.toLp (fVecFun χ α) := ⟨_, rfl⟩
  have hcoe : (v : ℝ → ℂ) =ᵐ[νpos] fVecFun χ α := by
    rw [hv]
    exact hF.coeFn_toLp
  have hc : ∀ m, (levelBasis hα0).repr v m = towerCoeff χ α m := by
    intro m
    rw [HilbertBasis.repr_apply_apply, levelBasis_coe, inner_levelVec, towerCoeff_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  have hn : ‖v‖ ^ 2 = counterterm χ α := by
    rw [L2_norm_sq_eq', ← normF_eq_counterterm χ hχ hGRH hα]
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioi] with x h1 hx
    rw [h1, norm_fVecFun_sq χ α hx]
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((levelBasis hα0).repr v)
  rw [LinearIsometryEquiv.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hc] at h
  rwa [hn] at h

end RiemannLab
