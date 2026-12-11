import RiemannLab.GRHOnlyTail
import RiemannLab.BlowupLower

/-!
# The converse at `X = 1`: the finite blow-up law forces `ZeroTailSmall`

`ZeroTailSmallOn χ K {1}` says that the zeros above height `T` carry at most `ε` of the rescaled
norm `(α - 3/4)^{2K-1} ∫₁^∞ |f_χ|² x^{1-2α} dx` as `α ↓ 3/4`. By `xcutoff_law_of_tailSmallOn` it
gives the blow-up law at `X = 1`. Here we prove the converse: if the rescaled norm tends to
`blowupConst χ K`, then `ZeroTailSmallOn χ K {1}` holds. The summability of
`Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` is not assumed: the bounded limit gives it
(`summable_zeroCoef_of_bounded`).

The key step is the cross term. For a zero `ρ`, `p = (1-ρ)/2`, the pairing of `f_χ` with
`x^{-conj p} (log x)^j` on `x > 1` is, by Fubini and the Mellin inversion formula for `f_χ`,
`(1/2π) ∫ H(s) j! / conj(p - s)^{j+1} dy` on the line `s = 1 - α + iy`. Near `p`,
`H(s) ≈ ψ(p) / (s - p)^{mult ρ}`, and the rescaled pairing tends to
`topConst K · zeroCoef χ ρ (K-1)` for the top coefficient and to `0` otherwise.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### The Mellin form of the pairing -/

/-- The point `1 - α + iy` of the line `Re s = 1 - α`. -/
def sL (α y : ℝ) : ℂ := ((1 - α : ℝ) : ℂ) + y * I

/-- The Mellin transform of `x^{-conj p} (log x)^j 1_{x > 1}` against the weight, on the line. -/
def kerL (p : ℂ) (j : ℕ) (α y : ℝ) : ℂ := (j ! : ℂ) / (starRingEnd ℂ (p - sL α y)) ^ (j + 1)

/-- The pairing `∫₁^∞ f_χ(x) (log x)^j x^{-conj p} x^{1-2α} dx`. -/
def pairX (χ : DirichletCharacter ℂ N) (p : ℂ) (j : ℕ) (α : ℝ) : ℂ :=
  ∫ x in Ioi (1:ℝ), fM χ x *
    ((Real.log x : ℂ) ^ j * (x : ℂ) ^ (-(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ)))

lemma conj_sub_sL (p : ℂ) (α y : ℝ) :
    starRingEnd ℂ (p - sL α y) =
      -((-(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ)) - sL α y + 1) := by
  apply Complex.ext <;> simp [sL] <;> ring

/-- **The pairing on the Mellin side.** Under GRH, for `α ∈ (3/4, 1)` and `Re p = 1/4`,
`pairX χ p j α = (1/2π) ∫ H(1 - α + iy) j! / conj(p - (1 - α + iy))^{j+1} dy`. -/
theorem pair_data (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {p : ℂ}
    (hp : p.re = 1 / 4) (j : ℕ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    IntegrableOn (fun x : ℝ => fM χ x * ((Real.log x : ℂ) ^ j *
      (x : ℂ) ^ (-(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ)))) (Ioi 1) ∧
    pairX χ p j α = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y := by
  have hc0 : 0 < 1 - α := by linarith [hα.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hHi, -⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have hHi' : Integrable fun y : ℝ => H χ (sL α y) := hHi
  set w0 : ℂ := -(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ) with hw0
  set F : ℝ → ℝ → ℂ := fun x y =>
    H χ (sL α y) * ((Real.log x : ℂ) ^ j * (x : ℂ) ^ (w0 - sL α y)) with hF
  -- the exponent
  have hre : ∀ y : ℝ, (w0 - sL α y).re = -1 / 4 - α := by
    intro y; simp [hw0, sL, hp]; ring
  have hre' : ∀ y : ℝ, (w0 - sL α y).re < -1 := fun y => by rw [hre]; linarith [hα.1]
  -- the integrand on `x > 1`
  have hpt : ∀ x : ℝ, 1 < x → fM χ x * ((Real.log x : ℂ) ^ j * (x : ℂ) ^ w0) =
      (1 / (2 * Real.pi)) • ∫ y : ℝ, F x y := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    rw [fM_eq_mellinInv χ hχ hGRH hc0 hc1 (by linarith : (0:ℝ) < x), smul_mul_assoc,
      ← integral_mul_const]
    refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have e : (x : ℂ) ^ (w0 - sL α y) = (x : ℂ) ^ (-(sL α y)) * (x : ℂ) ^ w0 := by
      rw [sub_eq_neg_add, cpow_add _ _ hx0]
    show _ = H χ (sL α y) * ((Real.log x : ℂ) ^ j * (x : ℂ) ^ (w0 - sL α y))
    beta_reduce
    rw [e, smul_eq_mul]
    unfold sL
    ring
  -- integrability on the product
  set a : ℝ → ℝ := fun x => ‖(Real.log x : ℂ) ^ j * (x : ℂ) ^ (w0 - ((1 - α : ℝ) : ℂ))‖ with ha
  have hai : IntegrableOn a (Ioi 1) := by
    have hw : (w0 - ((1 - α : ℝ) : ℂ)).re < -1 := by
      have := hre' 0; simpa [sL] using this
    exact (integrableOn_log_pow_cpow j hw).norm
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (1:ℝ))).prod volume) := by
    have hprod := hai.integrable.mul_prod hHi'.norm
    refine hprod.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => H χ (sL α z.2))
          ((volume.restrict (Ioi (1:ℝ))).prod volume) :=
        hHi'.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h2 : Measurable fun z : ℝ × ℝ =>
          (Real.log z.1 : ℂ) ^ j * (z.1 : ℂ) ^ (w0 - sL α z.2) := by
        unfold sL; fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ))))] with z hz
      have hz0 : (0:ℝ) < z.1 := lt_trans one_pos hz
      simp only [Function.uncurry, hF, ha, norm_mul]
      rw [norm_cpow_eq_rpow_re_of_pos hz0, norm_cpow_eq_rpow_re_of_pos hz0]
      have : (w0 - sL α z.2).re = (w0 - ((1 - α : ℝ) : ℂ)).re := by simp [sL]
      rw [this]
      exact le_of_eq (by ring)
  refine ⟨?_, ?_⟩
  · refine (hFi.integral_prod_left.smul (1 / (2 * Real.pi) : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with x hx
    exact (hpt x hx).symm
  -- Fubini
  calc pairX χ p j α = ∫ x in Ioi (1:ℝ), (1 / (2 * Real.pi)) • ∫ y : ℝ, F x y :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => hpt x hx
    _ = (1 / (2 * Real.pi)) • ∫ x in Ioi (1:ℝ), ∫ y : ℝ, F x y := integral_smul _ _
    _ = (1 / (2 * Real.pi)) • ∫ y : ℝ, ∫ x in Ioi (1:ℝ), F x y := by
        rw [integral_integral_swap hFi]
    _ = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [integral_const_mul, integral_log_pow_cpow j (hre' y), kerL, conj_sub_sL]

theorem pairX_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {p : ℂ}
    (hp : p.re = 1 / 4) (j : ℕ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    pairX χ p j α = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y :=
  (pair_data χ hχ hGRH hp j hα).2

/-! ### The peak of the kernel pairing -/

lemma pow_mul_integral_kernel_le {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 ≤ r) :
    h ^ (2 * K - 1) * ∫ u in -r..r, ((h ^ 2 + u ^ 2) ^ K)⁻¹ ≤ Ipow K := by
  rw [pow_mul_integral_kernel hh hK r, intervalIntegral.integral_of_le
    (by have := div_nonneg hr hh.le; linarith)]
  exact setIntegral_le_integral (integrable_inv_one_add_sq_pow hK)
    (Eventually.of_forall fun v => (by positivity : (0:ℝ) ≤ ((1 + v ^ 2) ^ K)⁻¹))

lemma integral_window (f : ℝ → ℝ) (c w : ℝ) (hw : 0 ≤ w) :
    ∫ y in Ioc (c - w) (c + w), f (y - c) = ∫ u in -w..w, f u := by
  have hsub := intervalIntegral.integral_comp_sub_right f c (a := c - w) (b := c + w)
  rw [show c - w - c = -w by ring, show c + w - c = w by ring] at hsub
  rw [← hsub, intervalIntegral.integral_of_le (by linarith)]

lemma continuous_sL (α : ℝ) : Continuous fun y : ℝ => sL α y := by
  unfold sL; fun_prop

lemma tendsto_sub_threeQuarters :
    Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact sub_pos.mpr (Set.mem_Ioi.mp hα)

set_option maxHeartbeats 4000000 in
/-- **The rescaled pairing at a zero.** Under GRH, for a zero `ρ` of multiplicity `≤ K`, `j < K`,
and a bound `(α - 3/4)^{2K-1} ∫ |H(1 - α + iy)|² dy ≤ M` near `3/4`:
`(α - 3/4)^{2K-1} ∫ H(s) j! / conj(p - s)^{j+1} dy → I_K (K-1)! (-1)^K ψ(p)` when
`mult ρ = K` and `j = K - 1`, and `→ 0` otherwise. -/
theorem tendsto_pair_kernel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK1 : 1 ≤ K) (ρ : zeros χ) (hmK : mult χ ρ ≤ K) {j : ℕ} (hj : j < K) {M : ℝ}
    (hM : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (α - 3 / 4) ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 ≤ M) :
    Tendsto (fun α : ℝ => ((α - 3 / 4) ^ (2 * K - 1)) •
        ∫ y : ℝ, H χ (sL α y) * kerL ((1 - (ρ : ℂ)) / 2) j α y) (𝓝[>] (3 / 4))
      (𝓝 (if mult χ ρ = K ∧ j = K - 1 then
        (Ipow K * ((K - 1) ! : ℝ)) • ((-1) ^ K * psiZ χ ρ ((1 - (ρ : ℂ)) / 2)) else 0)) := by
  classical
  set p : ℂ := (1 - (ρ : ℂ)) / 2 with hp
  set c : ℝ := -((ρ : ℂ).im / 2) with hc
  set ψ : ℂ := psiZ χ ρ p with hψ
  set m := mult χ ρ with hmdef
  have hm1 : 1 ≤ m := one_le_mult χ hχ ρ.2.2.2
  have hre : (ρ : ℂ).re = 1 / 2 := hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have hnorm : ∀ α y : ℝ, ‖sL α y - p‖ ^ 2 = (α - 3 / 4) ^ 2 + (y - c) ^ 2 := by
    intro α y
    have hl : sL α y - p = ((3 / 4 - α : ℝ) : ℂ) + ((y - c : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sL, hp, hc, hre] <;> ring
    rw [hl, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  have hnorm_conj : ∀ α y : ℝ, ‖starRingEnd ℂ (p - sL α y)‖ = ‖sL α y - p‖ := by
    intro α y; rw [Complex.norm_conj, norm_sub_rev]
  set r := m + j + 1 with hr
  have hr2 : 2 ≤ r := by omega
  have hrK : r ≤ 2 * K := by omega
  have htop_iff : (m = K ∧ j = K - 1) ↔ r = 2 * K := by omega
  have hjf : (0:ℝ) < (j ! : ℝ) := by positivity
  have hIK := Ipow_pos hK1
  have hI1 := Ipow_pos (le_refl 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (4 * ((j ! : ℝ) * Ipow K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηb : η * (j ! : ℝ) * Ipow K ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the peak radius
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ s : ℂ, s ≠ p → ‖s - p‖ < δ →
      ‖(s - p) ^ m * H χ s - ψ‖ < η := by
    have ht := tendsto_pow_mul_H χ hχ ρ.2
    have hev := ht.eventually (Metric.ball_mem_nhds ψ hη0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ'⟩ := hev
    refine ⟨δ, hδ, fun s hs hsd => ?_⟩
    have := hδ' (by rwa [dist_eq_norm]) hs
    rwa [dist_eq_norm] at this
  set w : ℝ := min (δ / 2) (1 / 2) with hw
  have hw0 : 0 < w := by positivity
  have hwδ : w ≤ δ / 2 := min_le_left _ _
  have hw1 : w ≤ 1 / 2 := min_le_right _ _
  set W : Set ℝ := Ioc (c - w) (c + w) with hW
  set Cw : ℝ := 2 * (j ! : ℝ) ^ 2 / w ^ (2 * j + 2) with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set lam : ℝ := ε / (8 * (|M| + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  -- the limits used
  have hsh := tendsto_sub_threeQuarters
  have hh0 : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) :=
    hsh.mono_right nhdsWithin_le_nhds
  have hpow : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := hh0.pow (2 * K - 1)
    rwa [zero_pow (by omega)] at this
  set J : ℝ → ℝ := fun h => h ^ (2 * K - 1) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹ with hJ
  have hJt : Tendsto (fun α : ℝ => J (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 (Ipow K)) :=
    (tendsto_kernel hK1 hw0).comp hsh
  -- eventually: the main window term is close to the limit
  have hev_main : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (r = 2 * K → |((K - 1) ! : ℝ) * (J (α - 3 / 4) - Ipow K)| * ‖(-1) ^ K * ψ‖ < ε / 4) ∧
      (‖ψ‖ * (j ! : ℝ) * Ipow 1 * (α - 3 / 4) < ε / 4) := by
    refine Eventually.and ?_ ?_
    · have ht : Tendsto (fun α : ℝ => |((K - 1) ! : ℝ) * (J (α - 3 / 4) - Ipow K)| *
          ‖(-1) ^ K * ψ‖) (𝓝[>] (3 / 4)) (𝓝 0) := by
        have := ((((hJt.sub_const (Ipow K)).const_mul ((K - 1) ! : ℝ)).abs).mul_const
          ‖(-1) ^ K * ψ‖)
        simpa using this
      filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))] with α hα _
      exact hα
    · have ht : Tendsto (fun α : ℝ => ‖ψ‖ * (j ! : ℝ) * Ipow 1 * (α - 3 / 4)) (𝓝[>] (3 / 4))
          (𝓝 0) := by simpa using hh0.const_mul (‖ψ‖ * (j ! : ℝ) * Ipow 1)
      exact ht.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))
  have hev_off : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (α - 3 / 4) ^ (2 * K - 1) * Cw * Ipow 1 / lam < ε / 4 := by
    have ht : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * Cw * Ipow 1 / lam)
        (𝓝[>] (3 / 4)) (𝓝 0) := by
      simpa using ((hpow.mul_const Cw).mul_const (Ipow 1)).div_const lam
    exact ht.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by linarith : (3 / 4 : ℝ) < 3 / 4 + w),
    Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1), hM, hev_main, hev_off]
    with α hα hαw hα1 hMα hmain hoff
  set h : ℝ := α - 3 / 4 with hhdef
  have hh : 0 < h := sub_pos.mpr (Set.mem_Ioi.mp hα)
  have hhw : h < w := by linarith [hαw.2]
  have hh1 : h < 1 := by linarith
  have hc0 : 0 < 1 - α := by linarith [hα1.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα1.1]
  obtain ⟨hHi, hH2⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have hHi' : Integrable fun y : ℝ => H χ (sL α y) := hHi
  have hH2i : Integrable fun y : ℝ => ‖H χ (sL α y)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hH2.aestronglyMeasurable).mp hH2
  -- basic facts on the line
  have hD : ∀ y : ℝ, h ^ 2 ≤ ‖sL α y - p‖ ^ 2 := fun y => by
    rw [hnorm]; nlinarith [sq_nonneg (y - c)]
  have hge : ∀ y : ℝ, h ≤ ‖sL α y - p‖ := fun y => by
    nlinarith [hD y, norm_nonneg (sL α y - p)]
  have hspos : ∀ y : ℝ, 0 < ‖sL α y - p‖ := fun y => lt_of_lt_of_le hh (hge y)
  have hcj0 : ∀ y : ℝ, starRingEnd ℂ (p - sL α y) ≠ 0 := fun y h0 => by
    have := hnorm_conj α y
    rw [h0, norm_zero] at this
    linarith [hspos y]
  have hsp0 : ∀ y : ℝ, sL α y - p ≠ 0 := fun y h0 => by
    have := hspos y
    rw [h0, norm_zero] at this
    exact lt_irrefl _ this
  set Dn : ℝ → ℂ := fun y => (sL α y - p) ^ m * (starRingEnd ℂ (p - sL α y)) ^ (j + 1) with hDn
  have hDn0 : ∀ y, Dn y ≠ 0 := fun y => mul_ne_zero (pow_ne_zero _ (hsp0 y)) (pow_ne_zero _ (hcj0 y))
  have hnDn : ∀ y, ‖Dn y‖ = ‖sL α y - p‖ ^ r := fun y => by
    simp only [hDn, norm_mul, norm_pow, hnorm_conj]
    rw [← pow_add, hr, add_assoc]
  set main : ℝ → ℂ := fun y => ψ * ((j ! : ℂ) / Dn y) with hmain_def
  set Ik : ℝ → ℂ := fun y => H χ (sL α y) * kerL p j α y with hIk
  have hnker : ∀ y, ‖kerL p j α y‖ = (j ! : ℝ) / ‖sL α y - p‖ ^ (j + 1) := fun y => by
    rw [kerL, norm_div, norm_pow, hnorm_conj, Complex.norm_natCast]
  have hsplit : ∀ y, Ik y - main y = ((sL α y - p) ^ m * H χ (sL α y) - ψ) * ((j ! : ℂ) / Dn y) := by
    intro y
    have h1 := pow_ne_zero m (hsp0 y)
    have h2 := pow_ne_zero (j + 1) (hcj0 y)
    simp only [hIk, hmain_def, hDn, kerL]
    field_simp
  -- integrability
  have hker_cont : Continuous (kerL p j α) := by
    have h1 : Continuous fun y : ℝ => (starRingEnd ℂ (p - sL α y)) ^ (j + 1) :=
      (Complex.continuous_conj.comp (continuous_const.sub (continuous_sL α))).pow _
    exact continuous_const.div h1 fun y => pow_ne_zero _ (hcj0 y)
  have hDn_cont : Continuous Dn :=
    (((continuous_sL α).sub continuous_const).pow _).mul
      ((Complex.continuous_conj.comp (continuous_const.sub (continuous_sL α))).pow _)
  have hmain_cont : Continuous main := continuous_const.mul (continuous_const.div hDn_cont hDn0)
  have hIi : Integrable Ik := by
    refine (hHi'.norm.mul_const ((j ! : ℝ) / h ^ (j + 1))).mono'
      (hHi'.aestronglyMeasurable.mul hker_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [hIk, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hnker]
    exact div_le_div_of_nonneg_left hjf.le (pow_pos hh _) (pow_le_pow_left₀ hh.le (hge y) _)
  have hmainW : IntegrableOn main W :=
    (hmain_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  -- the decomposition
  have hdec : ∫ y : ℝ, Ik y = (∫ y in W, main y) + (∫ y in W, (Ik y - main y)) + ∫ y in Wᶜ, Ik y := by
    rw [integral_sub hIi.integrableOn hmainW, ← integral_add_compl measurableSet_Ioc hIi]
    ring
  have hpe : 0 ≤ h ^ (2 * K - 1) := pow_nonneg hh.le _
  -- (B2) the window error
  have hB2 : h ^ (2 * K - 1) * ‖∫ y in W, (Ik y - main y)‖ ≤ ε / 4 := by
    have hkc : Continuous fun y : ℝ => ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹ :=
      (by fun_prop : Continuous fun y : ℝ => (h ^ 2 + (y - c) ^ 2) ^ K).inv₀
        fun y => (pow_pos (add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg _)) K).ne'
    have hgi : IntegrableOn (fun y : ℝ => η * (j ! : ℝ) * ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹) W :=
      ((hkc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _
    have hb := norm_integral_le_of_norm_le (f := fun y => Ik y - main y) hgi
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_))
    · rw [integral_const_mul, integral_window (fun u => ((h ^ 2 + u ^ 2) ^ K)⁻¹) c w hw0.le] at hb
      have hk := pow_mul_integral_kernel_le hh hK1 hw0.le
      calc h ^ (2 * K - 1) * ‖∫ y in W, (Ik y - main y)‖
          ≤ h ^ (2 * K - 1) * (η * (j ! : ℝ) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹) :=
            mul_le_mul_of_nonneg_left hb hpe
        _ = η * (j ! : ℝ) * (h ^ (2 * K - 1) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹) := by ring
        _ ≤ η * (j ! : ℝ) * Ipow K := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ ε / 4 := hηb
    · simp only [mem_Ioc] at hy
      have hyc : (y - c) ^ 2 ≤ w ^ 2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ c + w - y) (by linarith : 0 ≤ y - (c - w))]
      have hX : ‖sL α y - p‖ ^ 2 ≤ 2 * w ^ 2 := by rw [hnorm]; nlinarith
      have hlt : ‖sL α y - p‖ < δ := by
        have : ‖sL α y - p‖ ^ 2 < δ ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 hδ0.le this
      have hle1 : ‖sL α y - p‖ ≤ 1 := by
        have : ‖sL α y - p‖ ^ 2 ≤ 1 ^ 2 := by nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp this
      have hb := hδ (sL α y) (fun h0 => hsp0 y (by rw [h0, sub_self])) hlt
      rw [hsplit, norm_mul, norm_div, hnDn, Complex.norm_natCast]
      have hpow : ‖sL α y - p‖ ^ (2 * K) ≤ ‖sL α y - p‖ ^ r :=
        pow_le_pow_of_le_one (norm_nonneg _) hle1 hrK
      have hXK : ‖sL α y - p‖ ^ (2 * K) = (h ^ 2 + (y - c) ^ 2) ^ K := by
        rw [pow_mul, hnorm]
      have hq : (j ! : ℝ) / ‖sL α y - p‖ ^ r ≤ (j ! : ℝ) * ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹ := by
        rw [← hXK, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hjf.le (pow_pos (hspos y) _) hpow
      calc ‖(sL α y - p) ^ m * H χ (sL α y) - ψ‖ * ((j ! : ℝ) / ‖sL α y - p‖ ^ r)
          ≤ η * ((j ! : ℝ) * ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹) :=
            mul_le_mul hb.le hq (by positivity) hη0.le
        _ = η * (j ! : ℝ) * ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹ := by ring
  -- (B3) off the window
  have hB3 : h ^ (2 * K - 1) * ‖∫ y in Wᶜ, Ik y‖ < ε / 4 := by
    set G : ℝ → ℝ := fun y => (lam * ‖H χ (sL α y)‖ ^ 2 +
      Cw / lam * ((1 + (y - c) ^ 2) ^ 1)⁻¹) / 2 with hG
    have hci : Integrable fun y : ℝ => ((1 + (y - c) ^ 2) ^ 1)⁻¹ :=
      (integrable_inv_one_add_sq_pow (le_refl 1)).comp_sub_right c
    have hGi : Integrable G := ((hH2i.const_mul lam).add (hci.const_mul (Cw / lam))).div_const 2
    have hWm : MeasurableSet W := measurableSet_Ioc
    have hb := norm_integral_le_of_norm_le (f := Ik) (hGi.integrableOn (s := Wᶜ))
      ((ae_restrict_iff' hWm.compl).mpr
      (Eventually.of_forall fun y hy => ?_))
    · have hG0 : ∀ y, 0 ≤ G y := fun y => by simp only [hG]; positivity
      have hGle : ∫ y in Wᶜ, G y ≤ ∫ y : ℝ, G y :=
        setIntegral_le_integral hGi (Eventually.of_forall hG0)
      have hGval : ∫ y : ℝ, G y = (lam * (∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2) + Cw / lam * Ipow 1) / 2 := by
        have hIc : ∫ y : ℝ, ((1 + (y - c) ^ 2) ^ 1)⁻¹ = Ipow 1 :=
          integral_sub_right_eq_self (μ := volume) (fun u : ℝ => ((1 + u ^ 2) ^ 1)⁻¹) c
        simp only [hG]
        rw [integral_div, integral_add (hH2i.const_mul lam) (hci.const_mul (Cw / lam)),
          integral_const_mul, integral_const_mul, hIc]
      have hM' : h ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 ≤ |M| + 1 := by
        have := le_abs_self M; linarith
      have hlamM : lam * (|M| + 1) = ε / 8 := by
        rw [hlam]; field_simp
      calc h ^ (2 * K - 1) * ‖∫ y in Wᶜ, Ik y‖ ≤ h ^ (2 * K - 1) * ∫ y : ℝ, G y :=
            mul_le_mul_of_nonneg_left (hb.trans hGle) hpe
        _ = (lam * (h ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2) +
              h ^ (2 * K - 1) * Cw * Ipow 1 / lam) / 2 := by
            rw [hGval]; ring
        _ ≤ (lam * (|M| + 1) + h ^ (2 * K - 1) * Cw * Ipow 1 / lam) / 2 := by
            gcongr
        _ < ε / 4 := by rw [hlamM]; linarith [hoff]
    · have hy' : y ∉ W := hy
      simp only [hW, mem_Ioc, not_and_or, not_lt, not_le] at hy'
      have hyc : w ^ 2 ≤ (y - c) ^ 2 := by
        rcases hy' with hy' | hy'
        · nlinarith
        · nlinarith
      have hX := hnorm α y
      set X := ‖sL α y - p‖ ^ 2 with hXdef
      have hXw : w ^ 2 ≤ X := by rw [hX]; nlinarith [sq_nonneg h]
      have hXu : (y - c) ^ 2 ≤ X := by rw [hX]; nlinarith [sq_nonneg h]
      have hw2 : w ^ 2 ≤ 1 := by nlinarith
      have hXlow : w ^ 2 * (1 + (y - c) ^ 2) / 2 ≤ X := by
        nlinarith [mul_le_mul_of_nonneg_right hw2 (sq_nonneg (y - c))]
      have hk2 : ‖kerL p j α y‖ ^ 2 ≤ Cw * ((1 + (y - c) ^ 2) ^ 1)⁻¹ := by
        rw [hnker, div_pow, ← pow_mul, show (j + 1) * 2 = 2 * (j + 1) by ring, pow_mul]
        rw [← hXdef]
        have hXj : (w ^ 2) ^ j ≤ X ^ j := pow_le_pow_left₀ (by positivity) hXw j
        have hXj1 : (w ^ 2) ^ j * (w ^ 2 * (1 + (y - c) ^ 2) / 2) ≤ X ^ (j + 1) := by
          rw [pow_succ]
          exact mul_le_mul hXj hXlow (by positivity) (pow_nonneg (le_trans (sq_nonneg w) hXw) j)
        have hpos : 0 < (w ^ 2) ^ j * (w ^ 2 * (1 + (y - c) ^ 2) / 2) := by positivity
        calc ((j ! : ℝ)) ^ 2 / X ^ (j + 1)
            ≤ (j ! : ℝ) ^ 2 / ((w ^ 2) ^ j * (w ^ 2 * (1 + (y - c) ^ 2) / 2)) :=
              div_le_div_of_nonneg_left (by positivity) hpos hXj1
          _ = Cw * ((1 + (y - c) ^ 2) ^ 1)⁻¹ := by
              rw [hCw]; field_simp; ring
      have hab : ∀ a b : ℝ, a * b ≤ (lam * a ^ 2 + b ^ 2 / lam) / 2 := by
        intro a b
        have h0 := div_nonneg (sq_nonneg (lam * a - b)) hlam0.le
        have he : (lam * a - b) ^ 2 / lam = lam * a ^ 2 + b ^ 2 / lam - 2 * (a * b) := by
          field_simp; ring
        linarith
      simp only [hIk, norm_mul, hG]
      calc ‖H χ (sL α y)‖ * ‖kerL p j α y‖
          ≤ (lam * ‖H χ (sL α y)‖ ^ 2 + ‖kerL p j α y‖ ^ 2 / lam) / 2 := hab _ _
        _ ≤ (lam * ‖H χ (sL α y)‖ ^ 2 + Cw / lam * ((1 + (y - c) ^ 2) ^ 1)⁻¹) / 2 := by
            have := div_le_div_of_nonneg_right hk2 hlam0.le
            rw [show Cw * ((1 + (y - c) ^ 2) ^ 1)⁻¹ / lam = Cw / lam * ((1 + (y - c) ^ 2) ^ 1)⁻¹
              by ring] at this
            linarith
  -- (B1) the main window term
  have hB1 : ‖h ^ (2 * K - 1) • (∫ y in W, main y) -
      (if m = K ∧ j = K - 1 then (Ipow K * ((K - 1) ! : ℝ)) • ((-1) ^ K * ψ) else 0)‖ < ε / 4 := by
    by_cases htop : m = K ∧ j = K - 1
    · simp only [eq_true htop, ite_true]
      obtain ⟨hmK', hjK⟩ := htop
      have hinv : ((-1 : ℂ) ^ K)⁻¹ = (-1) ^ K := by rw [← inv_pow, inv_neg, inv_one]
      have hpt : ∀ y, main y = ((((K - 1) ! : ℝ) * ((h ^ 2 + (y - c) ^ 2) ^ K)⁻¹ : ℝ) : ℂ) *
          ((-1) ^ K * ψ) := by
        intro y
        have hconj : starRingEnd ℂ (p - sL α y) = -starRingEnd ℂ (sL α y - p) := by
          rw [map_sub, map_sub, neg_sub]
        have hDy : Dn y = (-1) ^ K * (((h ^ 2 + (y - c) ^ 2 : ℝ) : ℂ)) ^ K := by
          simp only [hDn]
          rw [hconj, hmK', show j + 1 = K by omega, ← mul_pow, mul_neg, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, hnorm, neg_eq_neg_one_mul, mul_pow]
        simp only [hmain_def]
        rw [hDy, div_eq_mul_inv, mul_inv, hinv, hjK]
        push_cast
        ring
      have hint : ∫ y in W, main y = ((((K - 1) ! : ℝ) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹ : ℝ) : ℂ) *
          ((-1) ^ K * ψ) := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun y _ => hpt y, integral_mul_const,
          integral_complex_ofReal, integral_const_mul,
          integral_window (fun u => ((h ^ 2 + u ^ 2) ^ K)⁻¹) c w hw0.le]
      rw [hint, real_smul, real_smul, ← mul_assoc, ← ofReal_mul, ← sub_mul, ← ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have := hmain.1 ((htop_iff).mp ⟨hmK', hjK⟩)
      have he : h ^ (2 * K - 1) * (((K - 1) ! : ℝ) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ K)⁻¹) -
          Ipow K * ((K - 1) ! : ℝ) = ((K - 1) ! : ℝ) * (J h - Ipow K) := by
        simp only [hJ]; ring
      rw [he]
      exact this
    · simp only [eq_false htop, ite_false]
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hpe]
      have hr' : r ≤ 2 * K - 1 := by
        have := mt htop_iff.mpr htop; omega
      have hkc : Continuous fun y : ℝ => ((h ^ 2 + (y - c) ^ 2) ^ 1)⁻¹ :=
        (by fun_prop : Continuous fun y : ℝ => (h ^ 2 + (y - c) ^ 2) ^ 1).inv₀
          fun y => (pow_pos (add_pos_of_pos_of_nonneg (pow_pos hh 2) (sq_nonneg _)) 1).ne'
      set A : ℝ := ‖ψ‖ * (j ! : ℝ) / h ^ (r - 2) with hA
      have hgi : IntegrableOn (fun y : ℝ => A * ((h ^ 2 + (y - c) ^ 2) ^ 1)⁻¹) W :=
        ((hkc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _
      have hb := norm_integral_le_of_norm_le (f := main) hgi (Eventually.of_forall fun y => ?_)
      · rw [integral_const_mul A, integral_window (fun u => ((h ^ 2 + u ^ 2) ^ 1)⁻¹) c w hw0.le] at hb
        have hk := pow_mul_integral_kernel_le hh (le_refl 1) hw0.le
        have hsplitpow : h ^ (2 * K - 1) = h ^ (r - 2) * h ^ (2 * K - 1 - r + 1) * h ^ (2 * 1 - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hle : h ^ (2 * K - 1 - r + 1) ≤ h := pow_le_of_le_one hh.le hh1.le (by omega)
        have hr0 : 0 < h ^ (r - 2) := pow_pos hh _
        calc h ^ (2 * K - 1) * ‖∫ y in W, main y‖
            ≤ h ^ (2 * K - 1) * (A * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hb hpe
          _ = ‖ψ‖ * (j ! : ℝ) * h ^ (2 * K - 1 - r + 1) *
                (h ^ (2 * 1 - 1) * ∫ u in -w..w, ((h ^ 2 + u ^ 2) ^ 1)⁻¹) := by
              rw [hsplitpow, hA]; field_simp
          _ ≤ ‖ψ‖ * (j ! : ℝ) * h * Ipow 1 := by
              gcongr
              exact mul_nonneg (pow_nonneg hh.le _)
                (intervalIntegral.integral_nonneg (by linarith) fun u _ => by positivity)
          _ = ‖ψ‖ * (j ! : ℝ) * Ipow 1 * h := by ring
          _ < ε / 4 := hmain.2
      · show ‖main y‖ ≤ A * ((h ^ 2 + (y - c) ^ 2) ^ 1)⁻¹
        simp only [hmain_def]
        rw [norm_mul, norm_div, hnDn, Complex.norm_natCast, hA, pow_one, ← hnorm]
        have hsq : h ^ (r - 2) * ‖sL α y - p‖ ^ 2 ≤ ‖sL α y - p‖ ^ r := by
          rw [show ‖sL α y - p‖ ^ r = ‖sL α y - p‖ ^ (r - 2) * ‖sL α y - p‖ ^ 2 by
            rw [← pow_add]; congr 1; omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (hge y) _) (by positivity)
        have hpos : 0 < h ^ (r - 2) * ‖sL α y - p‖ ^ 2 := by
          have := hspos y; positivity
        calc ‖ψ‖ * ((j ! : ℝ) / ‖sL α y - p‖ ^ r)
            ≤ ‖ψ‖ * ((j ! : ℝ) / (h ^ (r - 2) * ‖sL α y - p‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hjf.le hpos hsq) (norm_nonneg _)
          _ = ‖ψ‖ * (j ! : ℝ) / h ^ (r - 2) * (‖sL α y - p‖ ^ 2)⁻¹ := by
              field_simp
  -- assemble
  rw [dist_eq_norm]
  have hF : h ^ (2 * K - 1) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y =
      h ^ (2 * K - 1) • (∫ y in W, main y) + h ^ (2 * K - 1) • (∫ y in W, (Ik y - main y)) +
        h ^ (2 * K - 1) • ∫ y in Wᶜ, Ik y := by
    rw [← smul_add, ← smul_add]
    exact congrArg _ hdec
  rw [hF]
  set L0 : ℂ := if m = K ∧ j = K - 1 then (Ipow K * ((K - 1) ! : ℝ)) • ((-1) ^ K * ψ) else 0
  set A := h ^ (2 * K - 1) • (∫ y in W, main y) with hAdef
  set Bt := h ^ (2 * K - 1) • (∫ y in W, (Ik y - main y)) with hBtdef
  set Ct := h ^ (2 * K - 1) • (∫ y in Wᶜ, Ik y) with hCtdef
  have hB' : ‖Bt‖ ≤ ε / 4 := by rw [hBtdef, norm_smul, Real.norm_of_nonneg hpe]; exact hB2
  have hC' : ‖Ct‖ < ε / 4 := by rw [hCtdef, norm_smul, Real.norm_of_nonneg hpe]; exact hB3
  calc ‖A + Bt + Ct - L0‖ = ‖(A - L0) + Bt + Ct‖ := by congr 1; abel
    _ ≤ ‖A - L0‖ + ‖Bt‖ + ‖Ct‖ := norm_add₃_le
    _ < ε := by linarith [hB1]


/-! ### Assembling the converse -/

lemma expTrunc_zero (m : ℕ) : expTrunc m 0 = 1 := by
  rw [expTrunc, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [zero_pow hb]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

lemma normTail_one (K : ℕ) (f : ℝ → ℂ) (α : ℝ) :
    normTail K f α 1 =
      (α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioi (1:ℝ), ‖f x‖ ^ 2 * x ^ (1 - 2 * α) := by
  rw [normTail, Real.log_one, mul_zero, expTrunc_zero, Real.one_rpow, mul_one, div_one]

lemma conj_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    starRingEnd ℂ ((x : ℂ) ^ s) = (x : ℂ) ^ (starRingEnd ℂ s) := by
  rw [cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
    Complex.conj_ofReal]

lemma summable_zsq_of_top (χ : DirichletCharacter ℂ N) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (hsum : Summable fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) :
    Summable (zsq χ K (zcAll χ K)) := by
  refine (summable_prod_of_nonneg (fun a => zsq_nonneg χ K _ a)).mpr
    ⟨fun ρ => Summable.of_finite, ?_⟩
  simp_rw [tsum_zsq_fiber χ hK1 hK]
  exact hsum

/-- The truncated constants `topConst K Σ_{|Im ρ| ≤ T} |zeroCoef|²` approach `blowupConst`. -/
lemma blowupConst_sub_BT_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (hsum : Summable (zsq χ K (zcAll χ K))) :
    ∀ η > 0, ∃ T₁ : ℝ, ∀ T ≥ T₁,
      blowupConst χ K - topConst K * ∑' a, zsq χ K (zcT χ K T) a ≤ η := by
  intro η hη
  have htop : 0 < topConst K := by rw [topConst]; positivity
  have hev := hsum.hasSum.eventually (Metric.ball_mem_nhds _ (div_pos hη htop))
  obtain ⟨u, hu⟩ := hev.exists
  refine ⟨∑ b ∈ u, |((b.1 : ℂ)).im|, fun T hT => ?_⟩
  have h1 : ∑ a ∈ u, zsq χ K (zcAll χ K) a ≤ ∑' a, zsq χ K (zcT χ K T) a := by
    calc ∑ a ∈ u, zsq χ K (zcAll χ K) a = ∑ a ∈ u, zsq χ K (zcT χ K T) a :=
          Finset.sum_congr rfl fun a ha => by
            have hT' : |((a.1 : ℂ)).im| ≤ T :=
              (Finset.single_le_sum (f := fun b : zeros χ × Fin K => |((b.1 : ℂ)).im|)
                (fun b _ => abs_nonneg _) ha).trans hT
            rw [zsq_zcT]
            simp only [eq_true hT', ite_true]
      _ ≤ _ := Summable.sum_le_tsum u (fun a _ => zsq_nonneg χ K _ a) (summable_zsq_zcT χ hχ K T)
  rw [Real.dist_eq, abs_lt] at hu
  rw [blowupConst_eq_zsq χ hK1 hK hsum]
  have : (∑' a, zsq χ K (zcAll χ K) a) - ∑' a, zsq χ K (zcT χ K T) a ≤ η / topConst K := by
    linarith [hu.1]
  have h3 := mul_le_mul_of_nonneg_left this htop.le
  rw [mul_div_cancel₀ η htop.ne'] at h3
  linarith

/-- The limit of the rescaled pairing of `f_χ` with the `(ρ, j)` term. -/
def pairLim (χ : DirichletCharacter ℂ N) (K : ℕ) (a : zeros χ × Fin K) : ℂ :=
  (1 / (2 * Real.pi)) • (if mult χ a.1 = K ∧ (a.2 : ℕ) = K - 1 then
    (Ipow K * ((K - 1) ! : ℝ)) • ((-1) ^ K * psiZ χ a.1 ((1 - (a.1 : ℂ)) / 2)) else 0)

lemma conj_zcAll_mul_pairLim (χ : DirichletCharacter ℂ N) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (a : zeros χ × Fin K) :
    starRingEnd ℂ (zcAll χ K a) * pairLim χ K a =
      ((topConst K * zsq χ K (zcAll χ K) a : ℝ) : ℂ) := by
  by_cases htop : mult χ a.1 = K ∧ (a.2 : ℕ) = K - 1
  · obtain ⟨hm, hj⟩ := htop
    have hlt : (a.2 : ℕ) < mult χ a.1 := by omega
    have hz : zcAll χ K a = zeroCoef χ a.1 (K - 1) := by
      have hlt' : K - 1 < mult χ a.1 := by omega
      simp only [zcAll, hj, eq_true hlt', ite_true]
    have hsq : zsq χ K (zcAll χ K) a = ‖zeroCoef χ a.1 (K - 1)‖ ^ 2 := by
      simp only [zsq, zn, hj, ite_true, hz]
    rw [hsq, topConst_mul_sq_eq χ hK1 hm, hz]
    simp only [pairLim, eq_true (And.intro hm hj), ite_true]
    set ψ := psiZ χ a.1 ((1 - (a.1 : ℂ)) / 2) with hψ
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [zeroCoef, hm]
    simp only [show k + 1 - 1 = k by omega, Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [← hψ]
    simp only [map_neg, map_mul, map_div₀, map_pow, map_one, map_natCast, Complex.real_smul]
    have hσ : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hk : (k ! : ℂ) * (k ! : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k)
    have hc : starRingEnd ℂ ψ * ψ = (‖ψ‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
    push_cast
    rw [pow_succ]
    linear_combination ((k ! : ℂ) * (k ! : ℂ)⁻¹ * (starRingEnd ℂ ψ * ψ) *
        (1 / (2 * (Real.pi : ℂ)) * (Ipow (k + 1) : ℂ))) * hσ +
      ((starRingEnd ℂ ψ * ψ) * (1 / (2 * (Real.pi : ℂ)) * (Ipow (k + 1) : ℂ))) * hk +
      (1 / (2 * (Real.pi : ℂ)) * (Ipow (k + 1) : ℂ)) * hc
  · have hz : zsq χ K (zcAll χ K) a = 0 := by
      unfold zsq zn
      split_ifs with hj
      · have hne : mult χ a.1 ≠ K := fun h => htop ⟨h, hj⟩
        have hK' := hK _ a.1.2
        have hnl : ¬ (a.2 : ℕ) < mult χ a.1 := by omega
        simp [zcAll, hnl]
      · rfl
    simp only [pairLim, eq_false htop, ite_false, smul_zero, mul_zero, hz, ofReal_zero]

/-- **The cross term.** Under GRH, multiplicities `≤ K` and a bound on the rescaled Mellin norm,
`(α - 3/4)^{2K-1} ∫₁^∞ f_χ conj(P_T) x^{1-2α} dx → topConst K Σ_{|Im ρ| ≤ T} |zeroCoef χ ρ (K-1)|²`
for every truncation `P_T`. -/
theorem tendsto_cross_term (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) {M : ℝ}
    (hM : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (α - 3 / 4) ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 ≤ M) (T : ℝ) :
    Tendsto (fun α : ℝ => ((α - 3 / 4) ^ (2 * K - 1)) • ∫ x in Ioi (1:ℝ), fM χ x *
        starRingEnd ℂ (PsumL (zcT χ K T) (zs χ K) (zn χ K) x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ))
      (𝓝[>] (3 / 4)) (𝓝 ((topConst K * ∑' a, zsq χ K (zcT χ K T) a : ℝ) : ℂ)) := by
  classical
  set u := (finite_zerosLE χ hχ T).toFinset ×ˢ (Finset.univ : Finset (Fin K)) with hu
  have hzero : ∀ a ∉ u, zcT χ K T a = 0 := fun a ha => zcT_eq_zero_of_not_mem χ hχ K T a ha
  have hmem : ∀ a ∈ u, zcT χ K T a = zcAll χ K a := by
    intro a ha
    rw [hu, Finset.mem_product, Set.Finite.mem_toFinset] at ha
    simp only [zcT, show |((a.1 : ℂ)).im| ≤ T from ha.1, ite_true]
  set pa : zeros χ × Fin K → ℂ := fun a => (1 - (a.1 : ℂ)) / 2 with hpa
  have hpre : ∀ a, (pa a).re = 1 / 4 := by
    intro a
    have := hGRH a.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2
    simp only [hpa, div_re, sub_re, one_re, this]
    norm_num
  set g : ℝ → zeros χ × Fin K → ℝ → ℂ := fun α a x =>
    (Real.log x : ℂ) ^ (a.2 : ℕ) * (x : ℂ) ^ (-(starRingEnd ℂ (pa a)) + ((1 - 2 * α : ℝ) : ℂ))
    with hg
  -- pointwise expansion of `f conj(P) w`
  have hpt : ∀ α : ℝ, ∀ x : ℝ, 1 < x → fM χ x *
      starRingEnd ℂ (PsumL (zcT χ K T) (zs χ K) (zn χ K) x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ) =
      ∑ a ∈ u, starRingEnd ℂ (zcT χ K T a) * (fM χ x * g α a x) := by
    intro α x hx
    have hx0 : (0:ℝ) < x := by linarith
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    rw [PsumL, tsum_eq_sum (s := u) fun a ha => by rw [hzero a ha, zero_mul], map_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hg, hpa, zs, zn, map_mul, map_pow, map_neg, Complex.conj_ofReal,
      conj_ofReal_cpow hx0]
    rw [Complex.ofReal_cpow hx0.le, cpow_add _ _ hxc]
    ring
  -- each pairing is integrable and has the Mellin form
  have hpair : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, ∀ a, IntegrableOn (fun x => fM χ x * g α a x) (Ioi 1) ∧
      pairX χ (pa a) a.2 α = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL (pa a) a.2 α y :=
    fun α hα a => pair_data χ hχ hGRH (hpre a) a.2 hα
  -- the integral as a finite sum
  have hsum_eq : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, ((α - 3 / 4) ^ (2 * K - 1)) • ∫ x in Ioi (1:ℝ), fM χ x *
      starRingEnd ℂ (PsumL (zcT χ K T) (zs χ K) (zn χ K) x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ) =
      ∑ a ∈ u, starRingEnd ℂ (zcT χ K T a) * ((1 / (2 * Real.pi)) • (((α - 3 / 4) ^ (2 * K - 1)) •
        ∫ y : ℝ, H χ (sL α y) * kerL (pa a) a.2 α y)) := by
    intro α hα
    rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : x ∈ Ioi (1:ℝ)) => hpt α x hx,
      integral_finsetSum _ fun a _ => ((hpair α hα a).1.const_mul _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    change ((α - 3 / 4) ^ (2 * K - 1)) • (starRingEnd ℂ (zcT χ K T a) * pairX χ (pa a) a.2 α) = _
    rw [(hpair α hα a).2, ← mul_smul_comm, smul_comm]
  have hlim : Tendsto (fun α : ℝ => ∑ a ∈ u, starRingEnd ℂ (zcT χ K T a) *
      ((1 / (2 * Real.pi)) • (((α - 3 / 4) ^ (2 * K - 1)) •
        ∫ y : ℝ, H χ (sL α y) * kerL (pa a) a.2 α y)))
      (𝓝[>] (3 / 4)) (𝓝 (∑ a ∈ u, starRingEnd ℂ (zcT χ K T a) * pairLim χ K a)) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    exact ((tendsto_pair_kernel χ hχ hGRH hK1 a.1 (hK _ a.1.2) a.2.isLt hM).const_smul
      (1 / (2 * Real.pi))).const_mul _
  have hval : ∑ a ∈ u, starRingEnd ℂ (zcT χ K T a) * pairLim χ K a =
      ((topConst K * ∑' a, zsq χ K (zcT χ K T) a : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := u) fun a ha => by simp [zsq, hzero a ha], Finset.mul_sum, ofReal_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmem a ha, conj_zcAll_mul_pairLim χ hK1 hK a]
    simp only [zsq, hmem a ha]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα
  exact (hsum_eq α hα).symm

/-- **The converse at `X = 1`.** Under GRH and multiplicities `≤ K`: if
`normTail K f_χ α 1 → blowupConst χ K` as `α ↓ 3/4`, then `ZeroTailSmallOn χ K {1}`. The
summability of `Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` follows from the limit
(`summable_zeroCoef_of_bounded`). -/
theorem zeroTailSmallOne_of_tendsto (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (hlim : Tendsto (fun α => normTail K (fM χ) α 1) (𝓝[>] (3 / 4))
      (𝓝 (blowupConst χ K))) :
    ZeroTailSmallOn χ K {1} := by
  classical
  have : Countable (zeros χ) := (countable_zeros χ hχ).to_subtype
  have hs := zs_re χ hGRH K
  have hn := zn_lt χ K
  have hinj := zs_zn_injective χ K
  -- the rescaled Mellin norm is bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (α - 3 / 4) ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 ≤ M := by
    set C0 := Z 1 * 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖ with hC0
    refine ⟨2 * Real.pi * (4 * C0 ^ 2 + blowupConst χ K + 1), ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith :
      blowupConst χ K < blowupConst χ K + 1)), self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 7 / 8)] with α hαB hα0 hα
    have hh : 0 < α - 3 / 4 := sub_pos.mpr (Set.mem_Ioi.mp hα0)
    have hα1 : α ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
    have hpe1 : (α - 3 / 4) ^ (2 * K - 1) ≤ 1 :=
      pow_le_one₀ hh.le (by linarith [hα.2])
    have hfi := integrableOn_fM_of_GRH χ hχ hGRH hα1
    have hct := normF_eq_counterterm χ hχ hGRH hα1
    rw [counterterm] at hct
    have hH : ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 =
        2 * Real.pi * ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
      rw [hct]; field_simp; rfl
    have hsplit : ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) =
        (∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
          ∫ x in Ioi (1:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self)
        (hfi.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hrp : IntegrableOn (fun x : ℝ => C0 ^ 2 * x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).1).const_mul _
    have h01 : ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤ 4 * C0 ^ 2 := by
      have hle := setIntegral_mono_on (hfi.mono_set Ioc_subset_Ioi_self) hrp measurableSet_Ioc
        (fun x hx => by
          have hb := norm_fM_le_on_Ioc χ hx
          have hx0 : 0 < x := hx.1
          have hw : x ^ (1 - 2 * α) ≤ x ^ (-(3 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx0 hx.2 (by linarith [hα.2])
          have hf2 : ‖fM χ x‖ ^ 2 ≤ C0 ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by rw [hC0]; exact hb) 2
          exact mul_le_mul hf2 hw (Real.rpow_nonneg hx0.le _) (sq_nonneg _))
      have hval : ∫ x in Ioc (0:ℝ) 1, C0 ^ 2 * x ^ (-(3 / 4) : ℝ) = 4 * C0 ^ 2 := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
        norm_num
        ring
      linarith
    have h01' : 0 ≤ ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
      setIntegral_nonneg measurableSet_Ioc fun x hx =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le _)
    have hB' : (α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioi (1:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) <
        blowupConst χ K + 1 := by
      rw [← normTail_one]; exact hαB
    have hpe : 0 ≤ (α - 3 / 4) ^ (2 * K - 1) := pow_nonneg hh.le _
    rw [hH, hsplit]
    have hpi := Real.pi_pos
    have e1 : (α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
        4 * C0 ^ 2 := by
      calc _ ≤ 1 * ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
            mul_le_mul_of_nonneg_right hpe1 h01'
        _ ≤ _ := by linarith
    nlinarith
  -- truncations
  set P : ℝ → ℝ → ℂ := fun T => PsumL (zcT χ K T) (zs χ K) (zn χ K) with hP
  have hlimT : ∀ T, Tendsto (fun α => normTail K (P T) α 1) (𝓝[>] (3 / 4))
      (𝓝 (topConst K * ∑' a, zsq χ K (zcT χ K T) a)) := by
    intro T
    have h0 : Tendsto (fun α => normTail K (P T) α 1 - topConst K * ∑' a, zsq χ K (zcT χ K T) a)
        (𝓝[>] (3 / 4)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_meanErrL hK1 (summable_zcT χ hχ K T) hs hn hinj)
      filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 5 / 4)]
        with α hα hα1
      rw [Real.norm_eq_abs]
      exact abs_tailL_sub_le hK1 (summable_zcT χ hχ K T) hs hn hα hα1.2 le_rfl
    simpa using h0.add_const (topConst K * ∑' a, zsq χ K (zcT χ K T) a)
  -- the expansion `|f - P|² = |f|² + |P|² - 2 Re(f conj P)`
  have hexp : ∀ T, ∀ α ∈ Ioo (3 / 4 : ℝ) 1, normTail K (fun x => fM χ x - P T x) α 1 =
      normTail K (fM χ) α 1 + normTail K (P T) α 1 -
        2 * (((α - 3 / 4) ^ (2 * K - 1)) • ∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (P T x) *
          ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re := by
    intro T α hα
    obtain ⟨h1, h2, h3, h4, -⟩ := tail_data χ hχ hGRH K T hα le_rfl
    have hwc : ContinuousOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioi 1) := fun x hx =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
    have hci : IntegrableOn (fun x => fM χ x * starRingEnd ℂ (P T x) *
        ((x ^ (1 - 2 * α) : ℝ) : ℂ)) (Ioi 1) := by
      refine ((h3.add h4).div_const 2).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x hx => ?_))
      · exact ((h1.mul (Complex.continuous_conj.comp_continuousOn h2)).mul
          (Complex.continuous_ofReal.comp_continuousOn hwc)).aestronglyMeasurable measurableSet_Ioi
      · have hw0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw0]
        simp only [Pi.add_apply]
        nlinarith [mul_nonneg (sq_nonneg (‖fM χ x‖ - ‖P T x‖)) hw0]
    have hre' : (∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (P T x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re
        = ∫ x in Ioi (1:ℝ), (fM χ x * starRingEnd ℂ (P T x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re :=
      (integral_re hci).symm
    simp only [normTail_one]
    rw [smul_re, smul_eq_mul, hre']
    have hpt : ∀ x ∈ Ioi (1:ℝ), ‖fM χ x - P T x‖ ^ 2 * x ^ (1 - 2 * α) =
        ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) + ‖P T x‖ ^ 2 * x ^ (1 - 2 * α) -
          2 * (fM χ x * starRingEnd ℂ (P T x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re := by
      intro x _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub, Complex.re_mul_ofReal]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_sub (f := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) + ‖P T x‖ ^ 2 * x ^ (1 - 2 * α))
        (g := fun x => 2 * (fM χ x * starRingEnd ℂ (P T x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re)
        (μ := volume.restrict (Ioi 1)) (by exact h3.add h4) (by exact hci.re.const_mul 2),
      integral_add (f := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
        (g := fun x => ‖P T x‖ ^ 2 * x ^ (1 - 2 * α)) (μ := volume.restrict (Ioi 1))
        (by exact h3) (by exact h4), integral_const_mul]
    ring
  -- conclusion
  intro ε hε
  have hsum : Summable fun ρ : zeros χ =>
      if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0 := by
    refine (summable_zeroCoef_of_bounded χ hχ hGRH hK1 (B := M / (2 * Real.pi)) ?_).1
    filter_upwards [hM] with α hα
    have hpi := Real.pi_pos
    have e : (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α =
        (α - 3 / 4) ^ (2 * K - 1) * (∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2) / (2 * Real.pi) := by
      rw [counterterm]; unfold sL; ring
    rw [e]
    exact div_le_div_of_nonneg_right hα (by positivity)
  obtain ⟨T₁, hT₁⟩ := blowupConst_sub_BT_le χ hχ hK1 hK (summable_zsq_of_top χ hK1 hK hsum)
    (ε / 2) (by linarith)
  refine ⟨T₁, fun T hT => ?_⟩
  have hcross := tendsto_cross_term χ hχ hGRH hK1 hK hM T
  have hre := (Complex.continuous_re.tendsto _).comp hcross
  rw [Complex.ofReal_re] at hre
  have hlimN : Tendsto (fun α => normTail K (fun x => fM χ x - P T x) α 1) (𝓝[>] (3 / 4))
      (𝓝 (blowupConst χ K + topConst K * ∑' a, zsq χ K (zcT χ K T) a -
        2 * (topConst K * ∑' a, zsq χ K (zcT χ K T) a))) := by
    refine ((hlim.add (hlimT T)).sub (hre.const_mul 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα
    exact (hexp T α hα).symm
  have hBT := hT₁ T hT
  filter_upwards [hlimN.eventually (gt_mem_nhds (by linarith : blowupConst χ K +
    topConst K * ∑' a, zsq χ K (zcT χ K T) a - 2 * (topConst K * ∑' a, zsq χ K (zcT χ K T) a) <
      ε))] with α hα X hX
  rw [mem_singleton_iff] at hX
  subst hX
  rw [normTail_congr le_rfl (f := fun x => fM χ x - zeroSumT χ T x)
    (g := fun x => fM χ x - P T x) fun x hx => by rw [zeroSumT_eq_PsumL χ hχ hGRH hK T hx]]
  exact hα.le

/-- **Equivalence at `X = 1`.** Under GRH and multiplicities `≤ K`:
`normTail K f_χ α 1 → blowupConst χ K` if and only if `ZeroTailSmallOn χ K {1}`. -/
theorem tendsto_iff_zeroTailSmallOne (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) :
    Tendsto (fun α => normTail K (fM χ) α 1) (𝓝[>] (3 / 4)) (𝓝 (blowupConst χ K)) ↔
      ZeroTailSmallOn χ K {1} := by
  constructor
  · exact zeroTailSmallOne_of_tendsto χ hχ hGRH hK1 hK
  · intro h
    obtain ⟨-, hu⟩ := xcutoff_law_of_tailSmallOn χ hχ hGRH hK1 hK (mem_singleton 1)
      (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) h
    exact tendstoUniformlyOn_singleton_iff_tendsto.mp hu

end RiemannLab
