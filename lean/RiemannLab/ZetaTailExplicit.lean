import RiemannLab.MixZeta
import RiemannLab.ZetaDecayExplicit
import RiemannLab.TowerExplicit

/-!
# An unconditional, explicit tail rate for the ζ tower at `α = 1`

Feeding the effective de la Vallée Poussin decay `norm_Mzeta_le_explicit` into the generic
transfer `LaplaceMix.coeff_tail_le_integral_tail` at `α = 1` gives an explicit,
unconditional tail rate for Majorana's ζ tower.

The key primitive: for `c > 0` and `x > 1`, with `t = 2c√(log x)`,
`Φ(x) = -(t + 1) e^{-t} / (2c²)` has `Φ'(x) = e^{-2c√(log x)} / x` and `Φ → 0` at `∞`, so
`∫_X^∞ e^{-2c√(log x)} / x dx = (√(log X)/c + 1/(2c²)) e^{-2c√(log X)}`.

**Proved here (no `sorry`).**

* `zetaTail_integrableOn`: for `X ≥ 2`, `x ↦ ‖M_ζ(x)‖² x^{1-2}` is integrable on `(X, ∞)`.
* `zetaTail_integral_le`: for `X ≥ 2`,
  `∫_X^∞ ‖M_ζ(x)‖² x^{1-2} dx ≤ CMzeta² (√(log X)/cMzeta + 1/(2 cMzeta²)) e^{-2 cMzeta √(log X)}`.
* `zetaTail_integrableOn_Ioi_one`: the same integrand is integrable on `(1, ∞)`.
* `mixZeta_S_le`: `S_ζ ≤ π²/6`.
* `towerZeta_tail_explicit_one`: for `n ≥ 1` and all `M`,
  `Σ_{m ∈ [n, M)} |c_m^ζ(1)|² ≤ KZetaTail (CMzeta² (√(log 2n)/cMzeta + 1/(2cMzeta²)) e^{-2cMzeta√(log 2n)} + n^{-3/4})`,
  with the closed constant `KZetaTail = 2 (3 + 4π²)² (6 + (π²/6)² + 108)`.
* `towerZeta_summable_one`: `Σ_m |c_m^ζ(1)|² < ∞`.
* `towerZeta_tsum_tail_explicit_one`: the same tail bound for `Σ'_m |c_{m+n}^ζ(1)|²`.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

/-- The primitive `Φ(x) = -(2c√(log x) + 1) e^{-2c√(log x)} / (2c²)`. -/
private def zetaTailPhi (c x : ℝ) : ℝ :=
  -((2 * c * Real.sqrt (Real.log x) + 1) * Real.exp (-(2 * c * Real.sqrt (Real.log x)))) /
    (2 * c ^ 2)

/-- The density `e^{-2c√(log x)} / x`. -/
private def zetaTailDens (c x : ℝ) : ℝ := Real.exp (-2 * c * Real.sqrt (Real.log x)) / x

private lemma zetaTail_hasDerivAt {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    HasDerivAt (zetaTailPhi c) (zetaTailDens c x) x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hl
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hsq : HasDerivAt (fun y => Real.sqrt (Real.log y))
      (x⁻¹ / (2 * Real.sqrt (Real.log x))) x := hlog.sqrt hl.ne'
  have ht : HasDerivAt (fun y => 2 * c * Real.sqrt (Real.log y))
      (2 * c * (x⁻¹ / (2 * Real.sqrt (Real.log x)))) x := hsq.const_mul (2 * c)
  have he : HasDerivAt (fun y => Real.exp (-(2 * c * Real.sqrt (Real.log y))))
      (Real.exp (-(2 * c * Real.sqrt (Real.log x))) *
        (-(2 * c * (x⁻¹ / (2 * Real.sqrt (Real.log x)))))) x := ht.neg.exp
  have hp := ((ht.add_const 1).mul he).neg.div_const (2 * c ^ 2)
  unfold zetaTailPhi zetaTailDens
  convert hp using 1
  have hE : Real.exp (-2 * c * Real.sqrt (Real.log x)) =
        Real.exp (-(2 * c * Real.sqrt (Real.log x))) := by ring_nf
  rw [hE]
  field_simp
  ring

private lemma zetaTail_tendsto {c : ℝ} (hc : 0 < c) : Tendsto (zetaTailPhi c) atTop (𝓝 0) := by
  have hu : Tendsto (fun x => 2 * c * Real.sqrt (Real.log x)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by positivity)
  have h1 : Tendsto (fun t : ℝ => (t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      Real.tendsto_exp_neg_atTop_nhds_zero
    simp only [pow_one, add_zero] at this
    refine this.congr fun t => ?_
    ring
  have h2 := ((h1.comp hu).neg).div_const (2 * c ^ 2)
  simp only [neg_zero, zero_div] at h2
  exact h2

private lemma zetaTail_dens_nonneg (c x : ℝ) (hx : 0 < x) : 0 ≤ zetaTailDens c x := by
  unfold zetaTailDens; positivity

private lemma zetaTail_contWithin {c X : ℝ} (hc : 0 < c) (hX : 1 < X) :
    ContinuousWithinAt (zetaTailPhi c) (Ici X) X :=
  (zetaTail_hasDerivAt hc hX).continuousAt.continuousWithinAt

private lemma zetaTail_dens_integrable {c X : ℝ} (hc : 0 < c) (hX : 1 < X) :
    IntegrableOn (zetaTailDens c) (Ioi X) :=
  integrableOn_Ioi_deriv_of_nonneg (zetaTail_contWithin hc hX)
    (fun x hx => zetaTail_hasDerivAt hc (lt_trans hX hx))
    (fun x hx => zetaTail_dens_nonneg c x (by have : X < x := hx; linarith))
    (zetaTail_tendsto hc)

private lemma zetaTail_dens_integral {c X : ℝ} (hc : 0 < c) (hX : 1 < X) :
    ∫ x in Ioi X, zetaTailDens c x =
      (Real.sqrt (Real.log X) / c + 1 / (2 * c ^ 2)) *
        Real.exp (-2 * c * Real.sqrt (Real.log X)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (zetaTail_contWithin hc hX)
    (fun x hx => zetaTail_hasDerivAt hc (lt_trans hX hx))
    (fun x hx => zetaTail_dens_nonneg c x (by have : X < x := hx; linarith))
    (zetaTail_tendsto hc)]
  unfold zetaTailPhi
  have hE : Real.exp (-2 * c * Real.sqrt (Real.log X)) =
      Real.exp (-(2 * c * Real.sqrt (Real.log X))) := by ring_nf
  rw [hE]
  field_simp
  ring

private lemma zetaTail_cMzeta_pos : 0 < cMzeta := by
  norm_num [cMzeta, cZetaZFR]

private lemma zetaTail_continuousOn :
    ContinuousOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))) (Ioi 0) := by
  have hM : ContinuousOn Mzeta (Ioi 0) := by
    rw [← mixZeta_f]; exact mixZeta.continuousOn_f.mono Ioi_subset_Ici_self
  refine (hM.norm.pow 2).mul ?_
  exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (ne_of_gt hx)

private lemma zetaTail_pointwise {x : ℝ} (hx : 2 ≤ x) :
    ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ)) ≤ CMzeta ^ 2 * zetaTailDens cMzeta x := by
  have hx0 : 0 < x := by linarith
  have h := norm_Mzeta_le_explicit x hx
  have h2 : ‖Mzeta x‖ ^ 2 ≤ (CMzeta * Real.exp (-cMzeta * Real.sqrt (Real.log x))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hr : x ^ (1 - 2 * (1 : ℝ)) = x⁻¹ := by norm_num [Real.rpow_neg_one]
  rw [hr]
  calc ‖Mzeta x‖ ^ 2 * x⁻¹
      ≤ (CMzeta * Real.exp (-cMzeta * Real.sqrt (Real.log x))) ^ 2 * x⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = CMzeta ^ 2 * zetaTailDens cMzeta x := by
        unfold zetaTailDens
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf

/-- Integrability of `‖M_ζ‖² x^{1-2}` on `(X, ∞)` for `X ≥ 2`. -/
theorem zetaTail_integrableOn {X : ℝ} (hX : 2 ≤ X) :
    IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))) (Ioi X) := by
  have hX1 : 1 < X := by linarith
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ)))
      (volume.restrict (Ioi X)) :=
    (zetaTail_continuousOn.mono fun x (hx : x ∈ Ioi X) =>
      (show x ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by linarith [mem_Ioi.mp hx]))
      ).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' ((zetaTail_dens_integrable zetaTail_cMzeta_pos hX1).const_mul
    (CMzeta ^ 2)) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : X < x) => ?_)
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact zetaTail_pointwise (by linarith)

/-- **Explicit integral tail** of `M_ζ` at `α = 1`, for `X ≥ 2`. -/
theorem zetaTail_integral_le {X : ℝ} (hX : 2 ≤ X) :
    ∫ x in Ioi X, ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ)) ≤
      CMzeta ^ 2 * (Real.sqrt (Real.log X) / cMzeta + 1 / (2 * cMzeta ^ 2)) *
        Real.exp (-2 * cMzeta * Real.sqrt (Real.log X)) := by
  have hX1 : 1 < X := by linarith
  calc ∫ x in Ioi X, ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))
      ≤ ∫ x in Ioi X, CMzeta ^ 2 * zetaTailDens cMzeta x :=
        setIntegral_mono_on (zetaTail_integrableOn hX)
          ((zetaTail_dens_integrable zetaTail_cMzeta_pos hX1).const_mul (CMzeta ^ 2))
          measurableSet_Ioi fun x (hx : X < x) => zetaTail_pointwise (by linarith)
    _ = _ := by
        rw [integral_const_mul, zetaTail_dens_integral zetaTail_cMzeta_pos hX1]
        ring

/-- Integrability of `‖M_ζ‖² x^{1-2}` on `(1, ∞)` (the hypothesis of the transfer at `α = 1`). -/
theorem zetaTail_integrableOn_Ioi_one :
    IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))) (Ioi 1) := by
  have h12 : IntegrableOn (fun x : ℝ => ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))) (Ioc 1 2) :=
    ((zetaTail_continuousOn.mono fun x (hx : x ∈ Icc (1 : ℝ) 2) =>
      (show (0 : ℝ) < x by linarith [hx.1])).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact h12.union (zetaTail_integrableOn le_rfl)

/-- `S_ζ ≤ π²/6`. -/
theorem mixZeta_S_le : mixZeta.S ≤ Real.pi ^ 2 / 6 := by
  rw [← tsum_b_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) mixZeta.half_moment summable_b
  change ‖coef (1 : DirichletCharacter ℂ 1) n‖ * Real.sqrt (b n) ≤ b n
  rw [sqrt_b, b_eq_inv_sq, sq]
  exact mul_le_mul_of_nonneg_right (norm_coef_le_inv _ n) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The explicit constant of the ζ tail rate at `α = 1`. -/
def KZetaTail : ℝ :=
  2 * (3 + 24 * (Real.pi ^ 2 / 6)) ^ 2 * (6 + (Real.pi ^ 2 / 6) ^ 2 + 108)

private lemma zetaTail_K_bounds :
    2 * (3 + 24 * mixZeta.S) ^ 2 * |6 + mixZeta.S ^ 2 / (2 * 1 - 1)| ≤ KZetaTail ∧
      2 * (3 + 24 * mixZeta.S) ^ 2 *
          (|6 + mixZeta.S ^ 2 / (2 * 1 - 1)| + 81 * (2 * 1 - 5 / 4 : ℝ)⁻¹) ≤ KZetaTail := by
  have hS0 := mixZeta.S_nonneg
  have hS := mixZeta_S_le
  have hS2 : mixZeta.S ^ 2 ≤ (Real.pi ^ 2 / 6) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have hA : 2 * (3 + 24 * mixZeta.S) ^ 2 ≤ 2 * (3 + 24 * (Real.pi ^ 2 / 6)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 + 24 * mixZeta.S)
      (by linarith : 3 + 24 * mixZeta.S ≤ 3 + 24 * (Real.pi ^ 2 / 6)) 2
    linarith
  have hab : |6 + mixZeta.S ^ 2 / (2 * 1 - 1 : ℝ)| = 6 + mixZeta.S ^ 2 := by
    rw [show (2 * 1 - 1 : ℝ) = 1 by norm_num, div_one]
    exact abs_of_nonneg (by positivity)
  have h81 : (81 : ℝ) * (2 * 1 - 5 / 4 : ℝ)⁻¹ = 108 := by norm_num
  rw [hab, h81]
  unfold KZetaTail
  have hA0 : 0 ≤ 2 * (3 + 24 * mixZeta.S) ^ 2 := by positivity
  constructor
  · calc 2 * (3 + 24 * mixZeta.S) ^ 2 * (6 + mixZeta.S ^ 2)
        ≤ 2 * (3 + 24 * mixZeta.S) ^ 2 * (6 + (Real.pi ^ 2 / 6) ^ 2 + 108) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
  · calc 2 * (3 + 24 * mixZeta.S) ^ 2 * (6 + mixZeta.S ^ 2 + 108)
        ≤ 2 * (3 + 24 * mixZeta.S) ^ 2 * (6 + (Real.pi ^ 2 / 6) ^ 2 + 108) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

/-- **Unconditional explicit tail rate of the ζ tower at `α = 1`**, partial sums. -/
theorem towerZeta_tail_explicit_one : ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
    ∑ m ∈ Ico n M, ‖towerCoeffZeta 1 m‖ ^ 2 ≤
      KZetaTail * (CMzeta ^ 2 * (Real.sqrt (Real.log (2 * n)) / cMzeta + 1 / (2 * cMzeta ^ 2)) *
        Real.exp (-2 * cMzeta * Real.sqrt (Real.log (2 * n))) + (n : ℝ) ^ (-3 / 4 : ℝ)) := by
  intro n hn M
  have h := mixZeta.coeff_tail_le_integral_tail (α := 1) ⟨by norm_num, le_rfl⟩
    (by rw [mixZeta_f]; exact zetaTail_integrableOn_Ioi_one) n hn M
  rw [mixZeta_coeff, mixZeta_f] at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (2 : ℝ) ≤ 2 * n := by linarith
  have hI := zetaTail_integral_le h2n
  have hI0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have hp : (n : ℝ) ^ (5 / 4 - 2 * (1 : ℝ)) = (n : ℝ) ^ (-3 / 4 : ℝ) := by norm_num
  rw [hp] at h
  obtain ⟨hK1, hK2⟩ := zetaTail_K_bounds
  have hnp : 0 ≤ (n : ℝ) ^ (-3 / 4 : ℝ) := by positivity
  set I := ∫ x in Ioi (2 * (n : ℝ)), ‖Mzeta x‖ ^ 2 * x ^ (1 - 2 * (1 : ℝ))
  set B := CMzeta ^ 2 * (Real.sqrt (Real.log (2 * n)) / cMzeta + 1 / (2 * cMzeta ^ 2)) *
    Real.exp (-2 * cMzeta * Real.sqrt (Real.log (2 * n)))
  have hK0 : 0 ≤ KZetaTail := by unfold KZetaTail; positivity
  calc _ ≤ _ := h
    _ ≤ KZetaTail * I + KZetaTail * (n : ℝ) ^ (-3 / 4 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hK1 hI0) (mul_le_mul_of_nonneg_right hK2 hnp)
    _ ≤ KZetaTail * B + KZetaTail * (n : ℝ) ^ (-3 / 4 : ℝ) := by
        gcongr
    _ = _ := by ring

/-- The ζ tower at `α = 1` is square-summable (unconditionally). -/
theorem towerZeta_summable_one : Summable (fun m => ‖towerCoeffZeta 1 m‖ ^ 2) := by
  set C := KZetaTail * (CMzeta ^ 2 * (Real.sqrt (Real.log (2 * ((1 : ℕ) : ℝ))) / cMzeta +
      1 / (2 * cMzeta ^ 2)) * Real.exp (-2 * cMzeta * Real.sqrt (Real.log (2 * ((1 : ℕ) : ℝ)))) +
      ((1 : ℕ) : ℝ) ^ (-3 / 4 : ℝ))
  refine summable_of_sum_range_le (c := ‖towerCoeffZeta 1 0‖ ^ 2 + C)
    (fun _ => sq_nonneg _) fun K => ?_
  have hsub : range K ⊆ insert 0 (Ico 1 K) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  calc _ ≤ ∑ m ∈ insert 0 (Ico 1 K), ‖towerCoeffZeta 1 m‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = _ := by rw [sum_insert (by simp)]
    _ ≤ _ := by
        exact add_le_add_right (towerZeta_tail_explicit_one 1 le_rfl K) _

/-- **Unconditional explicit tail rate of the ζ tower at `α = 1`**, `tsum` form. -/
theorem towerZeta_tsum_tail_explicit_one : ∀ n : ℕ, 1 ≤ n →
    ∑' m, ‖towerCoeffZeta 1 (m + n)‖ ^ 2 ≤
      KZetaTail * (CMzeta ^ 2 * (Real.sqrt (Real.log (2 * n)) / cMzeta + 1 / (2 * cMzeta ^ 2)) *
        Real.exp (-2 * cMzeta * Real.sqrt (Real.log (2 * n))) + (n : ℝ) ^ (-3 / 4 : ℝ)) := by
  intro n hn
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun K => ?_
  have h := towerZeta_tail_explicit_one n hn (n + K)
  rw [sum_Ico_eq_sum_range, show n + K - n = K by omega] at h
  simpa only [add_comm n] using h

end RiemannLab
