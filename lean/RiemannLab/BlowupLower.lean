import RiemannLab.TowerBlowupMult

/-!
# A lower bound for the blow-up under GRH alone

`blowup_limit_mult` and `counterterm_blowup_mult` need, besides GRH, the summability
`Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`. That hypothesis asks for lower bounds on `|L^{(k)}(ρ, χ)|` at the
zeros, which are not known (for `ζ` this is the Gonek–Hejhal question on negative moments of
`ζ'(ρ)`). This file proves the half of the blow-up that needs GRH only:

* `counterterm_lower_mult`: for every finite set `S` of zeros of multiplicity `K`,
  `liminf_{α ↓ 3/4} (α − 3/4)^{2K−1} 𝓒(α) ≥ topConst K · Σ_{ρ ∈ S} |zeroCoef χ ρ (K−1)|²`;
* `summable_zeroCoef_of_bounded`: if `(α − 3/4)^{2K−1} 𝓒(α) ≤ B` near `3/4`, then
  `Σ_{mult ρ = K} |zeroCoef χ ρ (K−1)|²` converges and `blowupConst χ K ≤ B`;
* the same for the Majorana tower sums `Σ_m |c_m(α)|²` (`tower_lower_mult`).

The proof works on the Mellin side, `𝓒(α) = (1/2π) ∫ |H(1 − α + iy)|² dy` (`normF_eq_counterterm`).
Near `p = (1 − ρ)/2`, `(s − p)^K H(s) → ψ(p)` (`tendsto_pow_mul_H`), so on a window around
`y = −γ/2` the integrand is at least `(|ψ(p)|² − η) / (h² + (y + γ/2)²)^K`, `h = α − 3/4`, and
`h^{2K−1} ∫ (h² + u²)^{−K} du → I_K = ∫ (1 + v²)^{−K} dv = π (2K−2)! / (4^{K−1} ((K−1)!)²)`.
-/

open Complex Filter Topology MeasureTheory Set DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

/-! ### The integral `I_K = ∫ (1 + v²)^{-K}` -/

/-- `I_K = ∫_ℝ (1 + v²)^{-K} dv`. -/
def Ipow (K : ℕ) : ℝ := ∫ v : ℝ, ((1 + v ^ 2) ^ K)⁻¹

lemma one_add_sq_pos' (v : ℝ) : 0 < 1 + v ^ 2 := by positivity

lemma continuous_inv_one_add_sq_pow (K : ℕ) : Continuous fun v : ℝ => ((1 + v ^ 2) ^ K)⁻¹ :=
  (by fun_prop : Continuous fun v : ℝ => (1 + v ^ 2) ^ K).inv₀
    fun v => (pow_pos (one_add_sq_pos' v) K).ne'

lemma integrable_inv_one_add_sq_pow {K : ℕ} (hK : 1 ≤ K) :
    Integrable fun v : ℝ => ((1 + v ^ 2) ^ K)⁻¹ := by
  refine integrable_inv_one_add_sq.mono' (continuous_inv_one_add_sq_pow K).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have h1 : 1 ≤ 1 + v ^ 2 := le_add_of_nonneg_right (sq_nonneg v)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (one_add_sq_pos' v) K))]
  exact inv_anti₀ (one_add_sq_pos' v) (le_self_pow₀ h1 (by omega))

/-- The reduction formula `I_{k+2} = (2k+1)/(2k+2) I_{k+1}`, from `d/dv [v (1+v²)^{-(k+1)}]`. -/
lemma Ipow_succ_succ (k : ℕ) :
    Ipow (k + 2) = (2 * k + 1) / (2 * k + 2) * Ipow (k + 1) := by
  set F : ℝ → ℝ := fun v => v * ((1 + v ^ 2) ^ (k + 1))⁻¹ with hF
  set F' : ℝ → ℝ := fun v => (-(2 * k + 1 : ℝ)) * ((1 + v ^ 2) ^ (k + 1))⁻¹ +
      (2 * k + 2 : ℝ) * ((1 + v ^ 2) ^ (k + 2))⁻¹ with hF'
  have hderiv : ∀ v, HasDerivAt F (F' v) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add 1
    have hd : HasDerivAt (fun v : ℝ => (1 + v ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 + v ^ 2) ^ k * (2 * v)) v := by
      convert h1.pow (k + 1) using 1
      simp
    have hp : (1 + v ^ 2) ^ (k + 1) ≠ 0 := (pow_pos (one_add_sq_pos' v) _).ne'
    have h2 := (hasDerivAt_id' v).mul (hd.inv hp)
    convert h2 using 1
    have h0 : (1 + v ^ 2) ≠ 0 := (one_add_sq_pos' v).ne'
    simp only [hF', Pi.inv_apply]
    push_cast
    field_simp
    ring
  have hF'i : Integrable F' :=
    ((integrable_inv_one_add_sq_pow (K := k + 1) (by omega)).const_mul _).add
      ((integrable_inv_one_add_sq_pow (K := k + 2) (by omega)).const_mul _)
  have hbound : ∀ v : ℝ, v ≠ 0 → ‖F v‖ ≤ |v|⁻¹ := by
    intro v hv
    have hv2 : 0 < v ^ 2 := by positivity
    have hle : v ^ 2 ≤ (1 + v ^ 2) ^ (k + 1) :=
      (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg v)) (by omega))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (one_add_sq_pos' v) _))]
    calc |v| * ((1 + v ^ 2) ^ (k + 1))⁻¹ ≤ |v| * (v ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hv2 hle) (abs_nonneg v)
      _ = |v|⁻¹ := by
          rw [← sq_abs, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hv), one_mul]
  have htend : ∀ l : Filter ℝ, Tendsto (fun v : ℝ => |v|) l atTop → Tendsto F l (𝓝 0) := by
    intro l hl
    have h1 : Tendsto (fun v : ℝ => |v|⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hl
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hl.eventually_gt_atTop 0] with v hv
    exact hbound v (abs_pos.mp hv)
  have hI := integral_of_hasDerivAt_of_tendsto hderiv hF'i (htend _ tendsto_abs_atBot_atTop)
    (htend _ tendsto_abs_atTop_atTop)
  rw [sub_self] at hI
  have hsplit : ∫ v, F' v = (-(2 * k + 1 : ℝ)) * Ipow (k + 1) + (2 * k + 2) * Ipow (k + 2) := by
    simp only [hF', Ipow]
    rw [integral_add ((integrable_inv_one_add_sq_pow (K := k + 1) (by omega)).const_mul _)
      ((integrable_inv_one_add_sq_pow (K := k + 2) (by omega)).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hI
  have hpos : (0 : ℝ) < 2 * k + 2 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linear_combination hI

/-- `I_{k+1} = π (2k)! / (4^k (k!)²)`. -/
lemma Ipow_succ (k : ℕ) : Ipow (k + 1) = Real.pi * (2 * k)! / (4 ^ k * (k ! : ℝ) ^ 2) := by
  induction k with
  | zero => simp [Ipow, integral_univ_inv_one_add_sq]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, Ipow_succ_succ, ih,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma Ipow_pos {K : ℕ} (hK : 1 ≤ K) : 0 < Ipow K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Ipow_succ]
  have := Real.pi_pos
  positivity

/-- **Scaling.** `h^{2K-1} ∫_{-r}^{r} (h² + u²)^{-K} du = ∫_{-r/h}^{r/h} (1 + v²)^{-K} dv`. -/
lemma pow_mul_integral_kernel {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 1 ≤ K) (r : ℝ) :
    h ^ (2 * K - 1) * ∫ u in -r..r, ((h ^ 2 + u ^ 2) ^ K)⁻¹ =
      ∫ v in -(r / h)..(r / h), ((1 + v ^ 2) ^ K)⁻¹ := by
  have hh0 : h ≠ 0 := hh.ne'
  have key : ∀ v : ℝ, ((1 + v ^ 2) ^ K)⁻¹ = h ^ (2 * K) * ((h ^ 2 + (h * v) ^ 2) ^ K)⁻¹ := by
    intro v
    rw [show h ^ 2 + (h * v) ^ 2 = h ^ 2 * (1 + v ^ 2) by ring, mul_pow, ← pow_mul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh0), one_mul]
  have hsub : (∫ x in -(r / h)..(r / h), ((h ^ 2 + (h * x) ^ 2) ^ K)⁻¹) =
      h⁻¹ • ∫ x in h * -(r / h)..h * (r / h), ((h ^ 2 + x ^ 2) ^ K)⁻¹ :=
    intervalIntegral.integral_comp_mul_left (fun u : ℝ => ((h ^ 2 + u ^ 2) ^ K)⁻¹) hh0
  rw [show h * -(r / h) = -r by rw [mul_neg, mul_div_cancel₀ r hh0],
    show h * (r / h) = r from mul_div_cancel₀ r hh0, smul_eq_mul] at hsub
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, hsub, ← mul_assoc]
  congr 1
  have hpow : h ^ (2 * K) = h ^ (2 * K - 1) * h := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow, mul_assoc, mul_inv_cancel₀ hh0, mul_one]

lemma tendsto_kernel {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => h ^ (2 * K - 1) * ∫ u in -r..r, ((h ^ 2 + u ^ 2) ^ K)⁻¹)
      (𝓝[>] 0) (𝓝 (Ipow K)) := by
  have hA : Tendsto (fun h : ℝ => r / h) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hr
  have hB : Tendsto (fun h : ℝ => -(r / h)) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp hA
  have := intervalIntegral_tendsto_integral (integrable_inv_one_add_sq_pow hK) hB hA
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (pow_mul_integral_kernel hh hK r).symm

/-! ### The peak of `H` at a zero -/

variable {N : ℕ} [NeZero N]

/-- Near `p = (1-ρ)/2`, `(s - p)^{mult ρ} H(s) → ψ(p)`. -/
theorem tendsto_pow_mul_H (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zeros χ) :
    Tendsto (fun s => (s - (1 - ρ) / 2) ^ mult χ ρ * H χ s) (𝓝[≠] ((1 - ρ) / 2))
      (𝓝 (psiZ χ ρ ((1 - ρ) / 2))) := by
  set p := (1 - ρ) / 2 with hp
  have hk : 1 ≤ mult χ ρ := one_le_mult χ hχ hρ.2.2
  have hpre : 0 < p.re := re_half_pos hρ.2.1
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_re] at hpre; exact lt_irrefl _ hpre
  have hLf : ∀ᶠ s in 𝓝 p, Lfac χ ρ (1 - 2 * s) ≠ 0 :=
    (analyticAt_Lfac_comp χ hχ ρ).continuousAt.eventually_ne (Lfac_comp_ne_zero χ hχ ρ)
  have hev : ∀ᶠ s in 𝓝[≠] p, psiZ χ ρ s - (s - p) ^ mult χ ρ * Gamma s * phi χ 0 =
      (s - p) ^ mult χ ρ * H χ s := by
    filter_upwards [nhdsWithin_le_nhds (eventually_L_eq χ hχ ρ),
      nhdsWithin_le_nhds (eventually_ne_nhds hp0), nhdsWithin_le_nhds hLf,
      self_mem_nhdsWithin] with s hL hs0 hLs hsp
    rw [← hp] at hL
    have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
    rw [H, dslope_of_ne _ hs0, slope_def_field, Complex.Gamma_add_one s hs0,
      show phi χ s = (LFunction χ (1 - 2 * s))⁻¹ from rfl, hL, psiZ]
    have h2 : ((-2 : ℂ) ^ mult χ ρ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : (s - p) ^ mult χ ρ ≠ 0 := pow_ne_zero _ hsp'
    field_simp
    ring
  have hc : ContinuousAt (fun s => psiZ χ ρ s - (s - p) ^ mult χ ρ * Gamma s * phi χ 0) p :=
    (analyticAt_psiZ χ hχ hρ.2.1).continuousAt.sub
      ((((continuousAt_id.sub continuousAt_const).pow _).mul
        (analyticAt_Gamma_of_re_pos hpre).continuousAt).mul continuousAt_const)
  have hv : psiZ χ ρ p - (p - p) ^ mult χ ρ * Gamma p * phi χ 0 = psiZ χ ρ p := by
    rw [sub_self, zero_pow (by omega), zero_mul, zero_mul, sub_zero]
  exact ((hc.tendsto.mono_left nhdsWithin_le_nhds).mono_right (le_of_eq (congrArg nhds hv))).congr'
    hev

/-- At a zero of multiplicity `K`, `|zeroCoef χ ρ (K-1)| = |ψ(p)| / (K-1)!`. -/
lemma norm_zeroCoef_top (χ : DirichletCharacter ℂ N) {ρ : ℂ} {K : ℕ} (hm : mult χ ρ = K) :
    ‖zeroCoef χ ρ (K - 1)‖ = ‖psiZ χ ρ ((1 - ρ) / 2)‖ / ((K - 1) ! : ℝ) := by
  rw [zeroCoef, hm, Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    norm_mul, norm_neg, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  ring

/-- `topConst K |zeroCoef χ ρ (K-1)|² = (1/2π) I_K |ψ(p)|²`. -/
lemma topConst_mul_sq_eq (χ : DirichletCharacter ℂ N) {ρ : ℂ} {K : ℕ} (hK : 1 ≤ K)
    (hm : mult χ ρ = K) :
    topConst K * ‖zeroCoef χ ρ (K - 1)‖ ^ 2 =
      (1 / (2 * Real.pi)) * Ipow K * ‖psiZ χ ρ ((1 - ρ) / 2)‖ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [norm_zeroCoef_top χ hm, Ipow_succ, topConst, show 2 * (k + 1) - 2 = 2 * k by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  field_simp
  ring

/-! ### The lower bound -/

set_option maxHeartbeats 1000000 in
/-- **The blow-up from below, GRH only.** For every finite set `S` of zeros of multiplicity `K`
and every `ε > 0`, eventually as `α ↓ 3/4`,
`topConst K Σ_{ρ ∈ S} |zeroCoef χ ρ (K-1)|² - ε ≤ (α - 3/4)^{2K-1} 𝓒(α)`. -/
theorem counterterm_lower_mult (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (S : Finset (zeros χ)) (hS : ∀ ρ ∈ S, mult χ ρ = K) :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      topConst K * ∑ ρ ∈ S, ‖zeroCoef χ ρ (K - 1)‖ ^ 2 - ε ≤
        (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α := by
  intro ε hε
  set p : zeros χ → ℂ := fun ρ => (1 - (ρ : ℂ)) / 2 with hp
  set ψ : zeros χ → ℂ := fun ρ => psiZ χ ρ (p ρ) with hψ
  set c : zeros χ → ℝ := fun ρ => -((ρ : ℂ).im / 2) with hc
  have hre : ∀ ρ : zeros χ, (ρ : ℂ).re = 1 / 2 := fun ρ => hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have hIpos : 0 < Ipow K := Ipow_pos hK1
  set η : ℝ := ε * Real.pi / ((S.card + 1) * Ipow K) with hη
  have hη0 : 0 < η := by have := Real.pi_pos; positivity
  -- the line `Re s = 1 - α` near `p`
  have hnorm : ∀ (ρ : zeros χ) (α y : ℝ),
      ‖((1 - α : ℝ) : ℂ) + y * I - p ρ‖ ^ 2 = (α - 3 / 4) ^ 2 + (y - c ρ) ^ 2 := by
    intro ρ α y
    have hl : ((1 - α : ℝ) : ℂ) + y * I - p ρ = ((3 / 4 - α : ℝ) : ℂ) + ((y - c ρ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hp, hc, hre ρ] <;> ring
    rw [hl, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  -- the radius of each peak
  have hpeak : ∀ ρ ∈ S, ∃ δ > 0, ∀ s : ℂ, s ≠ p ρ → ‖s - p ρ‖ < δ →
      ‖ψ ρ‖ ^ 2 - η < ‖(s - p ρ) ^ K * H χ s‖ ^ 2 := by
    intro ρ hρS
    have ht := tendsto_pow_mul_H χ hχ ρ.2
    rw [hS ρ hρS] at ht
    have hev := (ht.norm.pow 2).eventually
      (eventually_gt_nhds (by linarith : ‖ψ ρ‖ ^ 2 - η < ‖ψ ρ‖ ^ 2))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ'⟩ := hev
    exact ⟨δ, hδ, fun s hs hsd => hδ' (by rwa [dist_eq_norm]) hs⟩
  choose! δ hδ0 hδ using hpeak
  have hsep : ∀ ρ ∈ S, ∀ ρ' ∈ S, ρ ≠ ρ' → 0 < |c ρ - c ρ'| := by
    intro ρ _ ρ' _ hne
    refine abs_pos.mpr (sub_ne_zero.mpr fun h => hne (Subtype.ext (Complex.ext ?_ ?_)))
    · rw [hre, hre]
    · simp only [hc] at h
      linarith
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ρ ∈ S, r < δ ρ :=
    (Filter.eventually_all_finset S).2 fun ρ hρ => by
      filter_upwards [Ioo_mem_nhdsGT (hδ0 ρ hρ)] with r hr using hr.2
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ρ ∈ S, ∀ ρ' ∈ S, ρ ≠ ρ' → r < |c ρ - c ρ'| :=
    (Filter.eventually_all_finset S).2 fun ρ hρ => (Filter.eventually_all_finset S).2
      fun ρ' hρ' => by
        by_cases hne : ρ = ρ'
        · exact Eventually.of_forall fun r h => absurd hne h
        · filter_upwards [Ioo_mem_nhdsGT (hsep ρ hρ ρ' hρ' hne)] with r hr _ using hr.2
  obtain ⟨r, hr0, hrδ, hrc⟩ := (h1.and (h2.and h3)).exists
  set w := r / 2 with hw
  have hw0 : 0 < w := by positivity
  set W : zeros χ → Set ℝ := fun ρ => Ioo (c ρ - w) (c ρ + w) with hW
  have hdisj : Set.Pairwise (↑S : Set (zeros χ)) (Function.onFun Disjoint W) := by
    intro ρ hρ ρ' hρ' hne
    show Disjoint (W ρ) (W ρ')
    rw [Set.disjoint_left]
    intro y hy hy'
    simp only [hW, mem_Ioo] at hy hy'
    have hlt : |c ρ - c ρ'| < r := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    linarith [hrc ρ hρ ρ' hρ' hne]
  -- the kernel integral and its limit
  set J : ℝ → ℝ := fun h => h ^ (2 * K - 1) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹ with hJ
  have hJt : Tendsto J (𝓝[>] 0) (𝓝 (Ipow K)) := tendsto_kernel hK1 hw0
  have hsh : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr (Set.mem_Ioi.mp hα)
  set G : ℝ → ℝ := fun α => (1 / (2 * Real.pi)) * ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * J (α - 3 / 4)
    with hG
  have hGt : Tendsto G (𝓝[>] (3 / 4))
      (𝓝 ((1 / (2 * Real.pi)) * ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * Ipow K)) :=
    (tendsto_finsetSum S fun ρ _ => (hJt.comp hsh).const_mul _).const_mul _
  -- the limit of `G` is within `ε/2` of the target
  have hL : topConst K * ∑ ρ ∈ S, ‖zeroCoef χ ρ (K - 1)‖ ^ 2 - ε / 2 ≤
      (1 / (2 * Real.pi)) * ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * Ipow K := by
    have hid : topConst K * ∑ ρ ∈ S, ‖zeroCoef χ ρ (K - 1)‖ ^ 2 =
        (1 / (2 * Real.pi)) * ∑ ρ ∈ S, ‖ψ ρ‖ ^ 2 * Ipow K := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [topConst_mul_sq_eq χ hK1 (hS ρ hρ)]
      simp only [hψ, hp]
      ring
    have hcard : (1 / (2 * Real.pi)) * (S.card * η * Ipow K) =
        ε / 2 * (S.card / (S.card + 1)) := by
      rw [hη]
      have := Real.pi_pos
      have hI0 := hIpos.ne'
      field_simp
    have hfrac : (S.card : ℝ) / (S.card + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hsplit : (1 / (2 * Real.pi)) * ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * Ipow K =
        (1 / (2 * Real.pi)) * ∑ ρ ∈ S, ‖ψ ρ‖ ^ 2 * Ipow K -
          (1 / (2 * Real.pi)) * (S.card * η * Ipow K) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hid, hsplit, hcard]
    linarith [mul_le_mul_of_nonneg_left hfrac (by linarith : (0 : ℝ) ≤ ε / 2)]
  -- `G` is a lower bound
  have hGle : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), G α ≤ (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by linarith : (3 / 4 : ℝ) < 3 / 4 + w),
      Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα hαw hα1
    have hh : 0 < α - 3 / 4 := sub_pos.mpr (Set.mem_Ioi.mp hα)
    have hhw : α - 3 / 4 < w := by linarith [hαw.2]
    obtain ⟨-, hH2⟩ := H_line_mem χ hχ hGRH (c' := 1 - α) (by linarith [hα1.2])
      (by linarith [hα1.1])
    have hFi : Integrable fun y : ℝ => ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm hH2.aestronglyMeasurable).mp hH2
    -- pointwise bound on each window
    have hpt : ∀ ρ ∈ S, ∀ y ∈ W ρ, (‖ψ ρ‖ ^ 2 - η) * (((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K)⁻¹ ≤
        ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 := by
      intro ρ hρ y hy
      simp only [hW, mem_Ioo] at hy
      set s : ℂ := ((1 - α : ℝ) : ℂ) + y * I with hs
      have hD : 0 < (α - 3 / 4) ^ 2 + (y - c ρ) ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg _)
      have hn := hnorm ρ α y
      rw [← hs] at hn
      have hsp : s ≠ p ρ := by
        intro h0
        rw [h0, sub_self, norm_zero] at hn
        nlinarith
      have hlt : ‖s - p ρ‖ < δ ρ := by
        have hyc : (y - c ρ) ^ 2 < w ^ 2 := by
          nlinarith [mul_pos (by linarith : 0 < c ρ + w - y) (by linarith : 0 < y - (c ρ - w))]
        have hh2 : (α - 3 / 4) ^ 2 < w ^ 2 := by nlinarith
        have hr2 : r ^ 2 = 4 * w ^ 2 := by rw [hw]; ring
        have hsq : ‖s - p ρ‖ ^ 2 < r ^ 2 := by rw [hn]; nlinarith
        exact (lt_of_pow_lt_pow_left₀ 2 hr0.le hsq).trans (hrδ ρ hρ)
      have hb := hδ ρ hρ s hsp hlt
      have he : ‖(s - p ρ) ^ K * H χ s‖ ^ 2 =
          ((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K * ‖H χ s‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm K 2, pow_mul, hn]
      rw [he] at hb
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hD K)]
      linarith
    -- the window integrals
    have hwin : ∀ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * ∫ u in -w..w, (((α - 3 / 4) ^ 2 + u ^ 2) ^ K)⁻¹ ≤
        ∫ y in W ρ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 := by
      intro ρ hρ
      have hkc : Continuous fun y : ℝ => (((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K)⁻¹ :=
        (by fun_prop : Continuous fun y : ℝ => ((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K).inv₀
          fun y => (pow_pos (add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg _)) K).ne'
      have hint : ∫ u in -w..w, (((α - 3 / 4) ^ 2 + u ^ 2) ^ K)⁻¹ =
          ∫ y in W ρ, (((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K)⁻¹ := by
        have hsub : (∫ y in (c ρ - w)..(c ρ + w), (((α - 3 / 4) ^ 2 + (y - c ρ) ^ 2) ^ K)⁻¹) =
            ∫ u in (c ρ - w - c ρ)..(c ρ + w - c ρ), (((α - 3 / 4) ^ 2 + u ^ 2) ^ K)⁻¹ :=
          intervalIntegral.integral_comp_sub_right
            (fun u : ℝ => (((α - 3 / 4) ^ 2 + u ^ 2) ^ K)⁻¹) (c ρ)
        rw [show c ρ - w - c ρ = -w by ring, show c ρ + w - c ρ = w by ring] at hsub
        rw [← hsub, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      rw [hint, ← integral_const_mul]
      exact setIntegral_mono_on
        (Integrable.const_mul ((hkc.integrableOn_Icc).mono_set Ioo_subset_Icc_self) _)
        hFi.integrableOn measurableSet_Ioo (hpt ρ hρ)
    have hsum : ∑ ρ ∈ S, ∫ y in W ρ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 ≤
        ∫ y : ℝ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 := by
      rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioo) hdisj
        (fun _ _ => hFi.integrableOn)]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun y => sq_nonneg _)
    have hJα : ∀ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * J (α - 3 / 4) ≤
        (α - 3 / 4) ^ (2 * K - 1) *
          ∫ y in W ρ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 := by
      intro ρ hρ
      have := mul_le_mul_of_nonneg_left (hwin ρ hρ) (pow_nonneg hh.le (2 * K - 1))
      simp only [hJ]
      linarith
    have hpow : 0 ≤ (α - 3 / 4) ^ (2 * K - 1) := pow_nonneg hh.le _
    calc G α = (1 / (2 * Real.pi)) * ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * J (α - 3 / 4) := rfl
      _ ≤ (1 / (2 * Real.pi)) * ∑ ρ ∈ S, (α - 3 / 4) ^ (2 * K - 1) *
            ∫ y in W ρ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJα) (by positivity)
      _ = (α - 3 / 4) ^ (2 * K - 1) * ((1 / (2 * Real.pi)) *
            ∑ ρ ∈ S, ∫ y in W ρ, ‖H χ (((1 - α : ℝ) : ℂ) + y * I)‖ ^ 2) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α := by
          rw [counterterm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hpow
  filter_upwards [hGt.eventually (eventually_gt_nhds (by linarith : (1 / (2 * Real.pi)) *
      ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * Ipow K - ε / 2 < (1 / (2 * Real.pi)) *
      ∑ ρ ∈ S, (‖ψ ρ‖ ^ 2 - η) * Ipow K)), hGle] with α hα hα'
  linarith

/-- **Bounded blow-up forces summability, GRH only.** If `(α - 3/4)^{2K-1} 𝓒(α) ≤ B` near `3/4`,
then `Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` converges and `blowupConst χ K ≤ B`. -/
theorem summable_zeroCoef_of_bounded (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) {B : ℝ}
    (hB : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α ≤ B) :
    Summable (fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) ∧
      blowupConst χ K ≤ B := by
  classical
  have htop : 0 < topConst K := by rw [topConst]; positivity
  have hnn : 0 ≤ fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0 :=
    fun ρ => by simp only [Pi.zero_apply]; split_ifs <;> positivity
  have hfin : ∀ u : Finset (zeros χ),
      ∑ ρ ∈ u, (if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) ≤ B / topConst K := by
    intro u
    rw [← Finset.sum_filter, le_div_iff₀ htop, mul_comm]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hev := counterterm_lower_mult χ hχ hGRH hK1 (u.filter fun ρ => mult χ ρ = K)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (ε / 2) (half_pos hε)
    obtain ⟨α, hα1, hα2⟩ := (hev.and hB).exists
    linarith
  have hsum := summable_of_sum_le hnn hfin
  refine ⟨hsum, ?_⟩
  rw [blowupConst]
  have := Real.tsum_le_of_sum_le hnn hfin
  have htop0 := htop.ne'
  calc topConst K * _ ≤ topConst K * (B / topConst K) := mul_le_mul_of_nonneg_left this htop.le
    _ = B := by field_simp

/-- **The tower from below, GRH only.** The same lower bound for the Majorana tower sums
`Σ_m |c_m(α)|²`. -/
theorem tower_lower_mult (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (S : Finset (zeros χ)) (hS : ∀ ρ ∈ S, mult χ ρ = K) :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      topConst K * ∑ ρ ∈ S, ‖zeroCoef χ ρ (K - 1)‖ ^ 2 - ε ≤
        (α - 3 / 4) ^ (2 * K - 1) * ∑' m, ‖towerCoeff χ α m‖ ^ 2 := by
  intro ε hε
  filter_upwards [counterterm_lower_mult χ hχ hGRH hK1 S hS ε hε,
    Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα hα1
  rwa [(tower_hasSum_counterterm χ hχ hGRH hα1).tsum_eq]

/-- **Infinite constant, GRH only.** If `Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` diverges, then
`(α - 3/4)^{2K-1} 𝓒(α) → ∞` as `α ↓ 3/4`. -/
theorem counterterm_atTop_of_not_summable (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K)
    (hns : ¬ Summable fun ρ : zeros χ =>
      if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α) (𝓝[>] (3 / 4)) atTop := by
  classical
  rw [tendsto_atTop]
  intro b
  have htop : 0 < topConst K := by rw [topConst]; positivity
  have hnn : 0 ≤ fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0 :=
    fun ρ => by simp only [Pi.zero_apply]; split_ifs <;> positivity
  obtain ⟨u, hu⟩ : ∃ u : Finset (zeros χ), (b + 1) / topConst K <
      ∑ ρ ∈ u, (if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) := by
    by_contra h
    push_neg at h
    exact hns (summable_of_sum_le hnn h)
  rw [← Finset.sum_filter, div_lt_iff₀ htop] at hu
  filter_upwards [counterterm_lower_mult χ hχ hGRH hK1 (u.filter fun ρ => mult χ ρ = K)
    (fun ρ hρ => (Finset.mem_filter.mp hρ).2) 1 one_pos] with α hα
  linarith

/-- The same for the Majorana tower sums `Σ_m |c_m(α)|²`. -/
theorem tower_atTop_of_not_summable (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K)
    (hns : ¬ Summable fun ρ : zeros χ =>
      if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * ∑' m, ‖towerCoeff χ α m‖ ^ 2)
      (𝓝[>] (3 / 4)) atTop := by
  refine (counterterm_atTop_of_not_summable χ hχ hGRH hK1 hns).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα
  rw [(tower_hasSum_counterterm χ hχ hGRH hα).tsum_eq]

end RiemannLab
