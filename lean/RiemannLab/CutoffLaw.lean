import RiemannLab.TowerBlowup

/-!
# The cutoff law for the regularised norm

Under GRH, simple zeros and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ, χ)| < ∞`, the gap between the counterterm and the
norm cut off at `x ≤ X` obeys a sharp law, uniformly in the cutoff:

    h · X^{2h} · (C(α) − ∫₀^X |f_χ|² x^{1-2α} dx) → B_χ   as h = α − 3/4 ↓ 0, uniformly in X ≥ 1,

with `B_χ = (1/8) Σ_ρ |Γ((1-ρ)/2) / L'(ρ, χ)|²`, the constant of `blowup_limit` and `tower_blowup`.

The `o(1)` is uniform in the cutoff and taken as `h ↓ 0`. At a fixed `α` and `X → ∞` there is no limit:
the off-diagonal zero pairs contribute `X^{-2h + iδ}/(2h − iδ)`, of the same order as the diagonal, with a
phase that does not settle.

* `abs_meanValue_sub_le`: a phase-uniform form of the mean-value lemma `tendsto_meanValue`. The error is
  bounded by `meanErr c s α → 0` for every family with the same moduli `|c_i|`.
* `xcutoff_law`: the law above, for the tail `∫_{x > X} |f_χ|² x^{1-2α} dx`.
* `xcutoff_law_counterterm`: the same, written as the counterterm gap of the fixed cutoff.
* `tower_cutoff_law_of_comparison`: the Majorana tower version,
  `h (2n)^{2h} (C(α) − Σ_{m<n} |c_m(α)|²) ≤ B_χ + ε` for all `n ≥ 1` once `α` is close to `3/4`. It is
  proved from the named hypothesis `TowerTailComparison`, which compares the Laguerre tail with the
  x-tail at the turning point `x ≈ 2n`; it is proved for primitive `χ ≠ 1`,
  under GRH, simple zeros and `Σ|c_ρ| < ∞`, in `TailComparison.lean` (`towerTailComparison_of_GRH`).
-/

open Complex Filter Topology MeasureTheory Set

noncomputable section

namespace RiemannLab

section UniformMeanValue

open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Countable ι] {c s : ι → ℂ}

/-- The phase-uniform error of the mean-value lemma. -/
def meanErr (c s : ι → ℂ) (α : ℝ) : ℝ :=
  ∑' p : ι × ι, ‖c p.1‖ * ‖c p.2‖ * ‖Dterm s α p - (if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖

lemma summable_norm_mul_norm (hc : Summable fun i => ‖c i‖) :
    Summable fun p : ι × ι => ‖c p.1‖ * ‖c p.2‖ :=
  summable_mul_of_summable_norm (f := fun i => ‖c i‖) (g := fun i => ‖c i‖)
    (by simpa only [norm_norm] using hc) (by simpa only [norm_norm] using hc)

lemma norm_Dterm_sub_diag_le (hs : ∀ i, (s i).re = -1 / 4) {α : ℝ} (hα : 3 / 4 < α) (p : ι × ι) :
    ‖Dterm s α p - (if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖ ≤ 1 := by
  have h1 := norm_Dterm_le hs hα p
  have h2 : ‖(if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖ ≤ 1 / 2 := by split_ifs <;> norm_num
  calc _ ≤ ‖Dterm s α p‖ + ‖(if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ 1 := by linarith

lemma meanErr_nonneg (α : ℝ) : 0 ≤ meanErr c s α :=
  tsum_nonneg fun _ => by positivity

lemma tendsto_meanErr (hc : Summable fun i => ‖c i‖) (hs : ∀ i, (s i).re = -1 / 4)
    (hinj : Function.Injective s) :
    Tendsto (meanErr c s) (𝓝[>] (3 / 4)) (𝓝 0) := by
  have hcc := summable_norm_mul_norm hc
  set F : ℝ → ι × ι → ℝ := fun α p => ‖c p.1‖ * ‖c p.2‖ *
      ‖Dterm s α p - (if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖ with hF
  have hlim : ∀ p : ι × ι, Tendsto (fun α => F α p) (𝓝[>] (3 / 4)) (𝓝 0) := by
    intro p
    have h1 := ((tendsto_Dterm hs hinj p).sub_const
      (if p.1 = p.2 then (1 / 2 : ℂ) else 0)).norm
    rw [sub_self, norm_zero] at h1
    have h2 := h1.const_mul (‖c p.1‖ * ‖c p.2‖)
    rw [mul_zero] at h2
    exact h2
  have hbd : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ p : ι × ι, ‖F α p‖ ≤ ‖c p.1‖ * ‖c p.2‖ := by
    filter_upwards [self_mem_nhdsWithin] with α hα p
    rw [Real.norm_of_nonneg (by positivity)]
    calc F α p ≤ ‖c p.1‖ * ‖c p.2‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_Dterm_sub_diag_le hs hα p) (by positivity)
      _ = _ := mul_one _
  have h := tendsto_tsum_of_dominated_convergence hcc hlim hbd
  rw [tsum_zero] at h
  exact h

/-- **Phase-uniform mean-value bound.** For any family `u` with `|u_i| = |c_i|`,
`|(α − 3/4) ∫₁^∞ |Σ u_i x^{s_i}|² x^{1-2α} dx − ½ Σ |c_i|²| ≤ meanErr c s α`. -/
theorem abs_meanValue_sub_le (hc : Summable fun i => ‖c i‖) (hs : ∀ i, (s i).re = -1 / 4)
    {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = ‖c i‖) {α : ℝ} (hα : 3 / 4 < α) :
    |(α - 3 / 4) * (∫ x in Ioi (1:ℝ), ‖Psum u s x‖ ^ 2 * x ^ (1 - 2 * α))
      - (1 / 2) * ∑' i, ‖c i‖ ^ 2| ≤ meanErr c s α := by
  have hun : Summable fun i => ‖u i‖ := by simpa [hu] using hc
  have hcc := summable_norm_mul_norm hc
  have huu : ∀ p : ι × ι, ‖u p.1‖ * ‖u p.2‖ = ‖c p.1‖ * ‖c p.2‖ := fun p => by rw [hu, hu]
  -- the integral as a double series
  have hstep : (((α - 3 / 4) * ∫ x in Ioi (1:ℝ), ‖Psum u s x‖ ^ 2 * x ^ (1 - 2 * α) : ℝ) : ℂ)
      = ∑' p : ι × ι, u p.1 * (starRingEnd ℂ) (u p.2) * Dterm s α p := by
    rw [ofReal_mul, ← integral_complex_ofReal,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => sq_norm_Psum_eq hun hs α (lt_trans one_pos hx)),
      ← integral_tsum_of_summable_integral_norm (integrableOn_Fterm hs hα) ?_]
    · rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [integral_Fterm hs hα, Dterm]
      ring
    · simp_rw [integral_norm_Fterm hs hα]
      exact (summable_norm_mul_norm hun).mul_right _
  -- the diagonal
  have hsumd : Summable fun p : ι × ι =>
      u p.1 * (starRingEnd ℂ) (u p.2) * (if p.1 = p.2 then (1 / 2 : ℂ) else 0) := by
    refine Summable.of_norm_bounded (hcc.mul_right (1 / 2)) fun p => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, huu]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs <;> norm_num
  have hdiag : ∑' p : ι × ι, u p.1 * (starRingEnd ℂ) (u p.2) * (if p.1 = p.2 then (1 / 2 : ℂ) else 0)
      = (((1 / 2) * ∑' i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsumd.tsum_prod]
    have hin : ∀ i, ∑' j, u (i, j).1 * (starRingEnd ℂ) (u (i, j).2) *
        (if (i, j).1 = (i, j).2 then (1 / 2 : ℂ) else 0) = (1 / 2 : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [tsum_eq_single i (fun j hj => by simp [Ne.symm hj])]
      simp only [ite_true]
      rw [Complex.mul_conj', hu]
      push_cast
      ring
    rw [tsum_congr hin, tsum_mul_left, ofReal_mul, Complex.ofReal_tsum]
    push_cast
    ring
  have hsumD : Summable fun p : ι × ι => u p.1 * (starRingEnd ℂ) (u p.2) * Dterm s α p := by
    refine Summable.of_norm_bounded (hcc.mul_right (1 / 2)) fun p => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, huu]
    exact mul_le_mul_of_nonneg_left (norm_Dterm_le hs hα p) (by positivity)
  have hsumE : Summable fun p : ι × ι => ‖c p.1‖ * ‖c p.2‖ *
      ‖Dterm s α p - (if p.1 = p.2 then (1 / 2 : ℂ) else 0)‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun p => mul_le_mul_of_nonneg_left (norm_Dterm_sub_diag_le hs hα p) (by positivity))
      (hcc.mul_right 1 |>.congr fun p => by ring)
  have hC : ((((α - 3 / 4) * (∫ x in Ioi (1:ℝ), ‖Psum u s x‖ ^ 2 * x ^ (1 - 2 * α))
      - (1 / 2) * ∑' i, ‖c i‖ ^ 2 : ℝ)) : ℂ)
      = ∑' p : ι × ι, u p.1 * (starRingEnd ℂ) (u p.2) *
          (Dterm s α p - (if p.1 = p.2 then (1 / 2 : ℂ) else 0)) := by
    rw [ofReal_sub, hstep, ← hdiag, ← hsumD.tsum_sub hsumd]
    exact tsum_congr fun p => by ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hC]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine Summable.of_norm_bounded hsumE fun p => ?_
    rw [norm_norm, norm_mul, norm_mul, Complex.norm_conj, huu]
  · refine (Summable.tsum_le_tsum (fun p => ?_) ?_ hsumE)
    · rw [norm_mul, norm_mul, Complex.norm_conj, huu]
    · refine Summable.of_norm_bounded hsumE fun p => ?_
      rw [norm_norm, norm_mul, norm_mul, Complex.norm_conj, huu]

end UniformMeanValue

section Scaling

variable {ι : Type*} {c s : ι → ℂ}

/-- The coefficients after rescaling `x = X y`, normalised to keep their moduli. -/
def scaleCoef (c s : ι → ℂ) (X : ℝ) (i : ι) : ℂ := c i * (X : ℂ) ^ (s i + 1 / 4)

lemma norm_scaleCoef (hs : ∀ i, (s i).re = -1 / 4) {X : ℝ} (hX : 0 < X) (i : ι) :
    ‖scaleCoef c s X i‖ = ‖c i‖ := by
  rw [scaleCoef, norm_mul, norm_cpow_eq_rpow_re_of_pos hX, add_re, hs]
  norm_num

lemma Psum_scale {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    Psum c s (X * y) = (X : ℂ) ^ (-(1 / 4) : ℂ) * Psum (scaleCoef c s X) s y := by
  rw [Psum, Psum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hX.le hy.le, scaleCoef]
  have : (X : ℂ) ^ s i = (X : ℂ) ^ (-(1 / 4) : ℂ) * (X : ℂ) ^ (s i + 1 / 4) := by
    rw [← cpow_add _ _ hX0]; ring_nf
  rw [this]; ring

lemma norm_Psum_scale {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    ‖Psum c s (X * y)‖ = X ^ (-(1 / 4) : ℝ) * ‖Psum (scaleCoef c s X) s y‖ := by
  rw [Psum_scale hX hy, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
  norm_num

/-- **Rescaling the tail.** `X^{2h} ∫_{x > X} |P|² x^{1-2α} = ∫_{y > 1} |P_X|² y^{1-2α}`, where `P_X` has the
coefficients `scaleCoef c s X`, of the same moduli. -/
lemma tail_Psum_scale {X : ℝ} (hX : 0 < X) (α : ℝ) :
    X ^ (2 * (α - 3 / 4)) * ∫ x in Ioi X, ‖Psum c s x‖ ^ 2 * x ^ (1 - 2 * α)
      = ∫ y in Ioi (1:ℝ), ‖Psum (scaleCoef c s X) s y‖ ^ 2 * y ^ (1 - 2 * α) := by
  have h := integral_comp_mul_left_Ioi' (fun x : ℝ => ‖Psum c s x‖ ^ 2 * x ^ (1 - 2 * α)) 1 hX
  rw [mul_one] at h
  rw [← h, smul_eq_mul]
  have hc : ∀ y ∈ Ioi (1:ℝ), ‖Psum c s (X * y)‖ ^ 2 * (X * y) ^ (1 - 2 * α)
      = (X ^ (-(1 / 2) : ℝ) * X ^ (1 - 2 * α)) *
        (‖Psum (scaleCoef c s X) s y‖ ^ 2 * y ^ (1 - 2 * α)) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_trans one_pos hy
    have e1 : (X ^ (-(1 / 4) : ℝ)) ^ 2 = X ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
    rw [norm_Psum_scale hX hy0, Real.mul_rpow hX.le hy0.le, mul_pow, e1]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul, ← mul_assoc, ← mul_assoc]
  have e2 : X ^ (2 * (α - 3 / 4)) * X * (X ^ (-(1 / 2) : ℝ) * X ^ (1 - 2 * α)) = 1 := by
    conv_lhs => rw [show X ^ (2 * (α - 3 / 4)) * X = X ^ (2 * (α - 3 / 4)) * X ^ (1:ℝ) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_add hX, ← Real.rpow_add hX, ← Real.rpow_add hX,
      show 2 * (α - 3 / 4) + 1 + (-(1 / 2) + (1 - 2 * α)) = 0 by ring, Real.rpow_zero]
  rw [e2, one_mul]

end Scaling

section XTail

open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Countable ι] {c s : ι → ℂ}

/-- **Phase-uniform cutoff law for an almost periodic sum.** For `X > 0` and `α > 3/4`,
`|(α − 3/4) X^{2h} ∫_{x > X} |P|² x^{1-2α} − ½ Σ |c_i|²| ≤ meanErr c s α`. -/
theorem abs_tail_Psum_sub_le (hc : Summable fun i => ‖c i‖) (hs : ∀ i, (s i).re = -1 / 4)
    {X : ℝ} (hX : 0 < X) {α : ℝ} (hα : 3 / 4 < α) :
    |(α - 3 / 4) * (X ^ (2 * (α - 3 / 4)) * ∫ x in Ioi X, ‖Psum c s x‖ ^ 2 * x ^ (1 - 2 * α))
      - (1 / 2) * ∑' i, ‖c i‖ ^ 2| ≤ meanErr c s α := by
  rw [tail_Psum_scale hX]
  exact abs_meanValue_sub_le hc hs (norm_scaleCoef hs hX) hα

end XTail

section Perturb

/-- `X^{2h} x^{1-2α} ≤ x^{-1/2}` for `1 ≤ X ≤ x`, `h = α − 3/4 ≥ 0`. -/
lemma rpow_mul_weight_le {X x α : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hα : 3 / 4 ≤ α) :
    X ^ (2 * (α - 3 / 4)) * x ^ (1 - 2 * α) ≤ x ^ (-(1 / 2) : ℝ) := by
  have hx : 0 < x := lt_of_lt_of_le hX hXx
  calc X ^ (2 * (α - 3 / 4)) * x ^ (1 - 2 * α)
      ≤ x ^ (2 * (α - 3 / 4)) * x ^ (1 - 2 * α) := by
        gcongr
    _ = x ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hx]; ring_nf

/-- **A square-integrable remainder does not change the tail law.** For `1 ≤ X`, `α > 3/4`, `t > 0`:
`|X^{2h} ∫_{x>X} |P + r|² w − X^{2h} ∫_{x>X} |P|² w| ≤ t X^{2h} ∫_{x>X} |P|² w + (1 + 1/t) ∫₁^∞ |r|² x^{-1/2}`. -/
theorem abs_tail_add_sub_le {P r : ℝ → ℂ} {X α t : ℝ} (hX : 1 ≤ X) (hα : 3 / 4 < α) (ht : 0 < t)
    (hPc : ContinuousOn P (Ioi 1)) (hrc : ContinuousOn r (Ioi 1))
    (hP : IntegrableOn (fun x => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1))
    (hr : IntegrableOn (fun x => ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1)) :
    |X ^ (2 * (α - 3 / 4)) * (∫ x in Ioi X, ‖P x + r x‖ ^ 2 * x ^ (1 - 2 * α))
      - X ^ (2 * (α - 3 / 4)) * ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α)|
      ≤ t * (X ^ (2 * (α - 3 / 4)) * ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
        + (1 + 1 / t) * ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := by
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le one_pos hX
  have hsub : Ioi X ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi hX
  set K := X ^ (2 * (α - 3 / 4)) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg hX0.le _
  have hwc : ContinuousOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioi 1) := fun x hx =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hwle : ∀ x ∈ Ioi (1:ℝ), x ^ (1 - 2 * α) ≤ x ^ (-(1 / 2) : ℝ) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) (by linarith)
  have hPX : IntegrableOn (fun x => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) := hP.mono_set hsub
  have hr1 : IntegrableOn (fun x => ‖r x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) := by
    refine hr.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · exact ((hrc.norm.pow 2).mul hwc).aestronglyMeasurable measurableSet_Ioi
    · have hx0 : (0:ℝ) < x := lt_trans one_pos hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hwle x hx) (by positivity)
  have hrX := hr1.mono_set hsub
  have hPr : IntegrableOn (fun x => ‖P x + r x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) := by
    refine (((hPX.const_mul 2).add (hrX.const_mul 2))).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · exact ((((hPc.add hrc).norm.pow 2).mul hwc).mono hsub).aestronglyMeasurable measurableSet_Ioi
    · have hx0 : (0:ℝ) < x := lt_trans hX0 hx
      have hw0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := norm_add_le (P x) (r x)
      have h2 : ‖P x + r x‖ ^ 2 ≤ 2 * ‖P x‖ ^ 2 + 2 * ‖r x‖ ^ 2 := by
        nlinarith [norm_nonneg (P x + r x), norm_nonneg (P x), norm_nonneg (r x),
          sq_nonneg (‖P x‖ - ‖r x‖)]
      calc ‖P x + r x‖ ^ 2 * x ^ (1 - 2 * α) ≤ (2 * ‖P x‖ ^ 2 + 2 * ‖r x‖ ^ 2) * x ^ (1 - 2 * α) :=
            mul_le_mul_of_nonneg_right h2 hw0
        _ = _ := by simp only [Pi.add_apply]; ring
  -- pointwise and integrated estimate
  have hbound : |(∫ x in Ioi X, ‖P x + r x‖ ^ 2 * x ^ (1 - 2 * α))
      - ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α)|
      ≤ t * (∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
        + (1 + 1 / t) * ∫ x in Ioi X, ‖r x‖ ^ 2 * x ^ (1 - 2 * α) := by
    rw [← integral_sub hPr hPX, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hPX.const_mul _) (hrX.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on (by exact (hPr.sub hPX).abs)
      ((hPX.const_mul _).add (hrX.const_mul _)) measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0:ℝ) < x := lt_trans hX0 hx
    have hw0 : 0 ≤ x ^ (1 - 2 * α) := Real.rpow_nonneg hx0.le _
    have h1 := sq_norm_add_sub_le (P x) (r x) ht
    rw [← sub_mul, abs_mul, abs_of_nonneg hw0]
    calc |‖P x + r x‖ ^ 2 - ‖P x‖ ^ 2| * x ^ (1 - 2 * α)
        ≤ (t * ‖P x‖ ^ 2 + (1 + 1 / t) * ‖r x‖ ^ 2) * x ^ (1 - 2 * α) :=
          mul_le_mul_of_nonneg_right h1 hw0
      _ = _ := by ring
  -- the remainder tail, weighted by `K`
  have hrem : K * ∫ x in Ioi X, ‖r x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := by
    rw [← integral_const_mul]
    calc ∫ x in Ioi X, K * (‖r x‖ ^ 2 * x ^ (1 - 2 * α))
        ≤ ∫ x in Ioi X, ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := by
          refine setIntegral_mono_on (hrX.const_mul K) (hr.mono_set hsub) measurableSet_Ioi
            fun x hx => ?_
          have hx0 : (0:ℝ) < x := lt_trans hX0 hx
          have := rpow_mul_weight_le hX0 (le_of_lt hx) hα.le
          rw [hK]
          calc X ^ (2 * (α - 3 / 4)) * (‖r x‖ ^ 2 * x ^ (1 - 2 * α))
              = ‖r x‖ ^ 2 * (X ^ (2 * (α - 3 / 4)) * x ^ (1 - 2 * α)) := by ring
            _ ≤ ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ ∫ x in Ioi (1:ℝ), ‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) := by
          refine setIntegral_mono_set hr ?_ (Eventually.of_forall hsub)
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  have h1t : 0 ≤ 1 + 1 / t := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hK0]
  calc K * |(∫ x in Ioi X, ‖P x + r x‖ ^ 2 * x ^ (1 - 2 * α))
      - ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α)|
      ≤ K * (t * (∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
        + (1 + 1 / t) * ∫ x in Ioi X, ‖r x‖ ^ 2 * x ^ (1 - 2 * α)) :=
        mul_le_mul_of_nonneg_left hbound hK0
    _ = t * (K * ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
        + (1 + 1 / t) * (K * ∫ x in Ioi X, ‖r x‖ ^ 2 * x ^ (1 - 2 * α)) := by ring
    _ ≤ _ := by gcongr

end Perturb

section Law

variable {N : ℕ} [NeZero N]

/-- **The x-side cutoff law.** Under GRH, simple zeros and `Σ_ρ |Γ((1-ρ)/2)/L'(ρ, χ)| < ∞`,
`(α − 3/4) X^{2(α−3/4)} ∫_{x > X} |f_χ(x)|² x^{1-2α} dx → B_χ` as `α ↓ 3/4`, uniformly in the cutoff
`X ≥ 1`. -/
theorem xcutoff_law (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    TendstoUniformlyOn
      (fun α X : ℝ => (α - 3 / 4) * (X ^ (2 * (α - 3 / 4)) *
        ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)))
      (fun _ => (1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)
      (𝓝[>] (3 / 4)) (Ici 1) := by
  obtain ⟨r, hr, hM⟩ := zeroExpansion_of_GRH χ hprim hχ hGRH hsimple habs
  set c : zeros χ → ℂ := fun ρ => resCoef χ ρ with hcdef
  set s : zeros χ → ℂ := fun ρ => -((1 - (ρ : ℂ)) / 2) with hsdef
  have hnc : ∀ ρ : zeros χ, ‖c ρ‖
      = ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ / 2 :=
    fun ρ => norm_resCoef χ ρ
  have hc : Summable fun ρ => ‖c ρ‖ := summable_resCoef χ habs
  have hhalf : ∀ ρ : zeros χ, (ρ : ℂ).re = 1 / 2 := fun ρ => hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have hs : ∀ ρ, (s ρ).re = -1 / 4 := by
    intro ρ
    simp only [hsdef, neg_div, neg_re, div_ofNat_re, sub_re, one_re, hhalf ρ]
    norm_num
  have hinj : Function.Injective s := by
    intro a b h
    simp only [hsdef] at h
    exact Subtype.ext (by linear_combination 2 * h)
  -- the zeros are countable: every coefficient is nonzero and the coefficients are summable
  have hcount : Countable (zeros χ) := by
    have hne : ∀ ρ : zeros χ, ‖c ρ‖ ≠ 0 := by
      intro ρ
      rw [norm_ne_zero_iff, hcdef]
      refine div_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_)
        (mul_ne_zero two_ne_zero (hsimple ρ ρ.2))
      simp only [div_ofNat_re, sub_re, one_re, hhalf ρ]
      norm_num
    have h := hc.countable_support
    have hu : Function.support (fun ρ => ‖c ρ‖) = univ :=
      Set.eq_univ_of_forall fun ρ => hne ρ
    rw [hu] at h
    exact Set.countable_univ_iff.mp h
  set Bc := (1 / 2) * ∑' ρ, ‖c ρ‖ ^ 2 with hBc
  have hB : Bc = (1 / 8) * ∑' ρ : zeros χ,
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 := by
    rw [hBc]
    simp_rw [hnc, div_pow]
    rw [tsum_div_const]
    ring
  rw [← hB]
  have hBc0 : 0 ≤ Bc := by rw [hBc]; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  set P := Psum c s with hPdef
  set r' : ℝ → ℂ := fun x => fM χ x - P x with hr'
  have hfPr : ∀ x, fM χ x = P x + r' x := fun x => by rw [hr']; ring
  have hPc : ContinuousOn P (Ioi 1) := continuousOn_Psum hc hs
  have hrc : ContinuousOn r' (Ioi 1) :=
    ((continuousOn_fM χ).mono (Ioi_subset_Ioi zero_le_one)).sub hPc
  -- the remainder is square integrable against `x^{-1/2}`
  have hrr : ∀ x : ℝ, 1 < x → r' x = r x - Cχ χ * (Real.exp (-x) : ℂ) := by
    intro x hx
    show fM χ x - P x = _
    rw [fM_eq_M_sub, hM x hx, hPdef, Psum]; ring
  have hr'i : IntegrableOn (fun x : ℝ => ‖r' x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
    have he : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi 1) := exp_neg_integrableOn_Ioi 1 one_pos
    refine ((hr.const_mul 2).add (he.const_mul (2 * ‖Cχ χ‖ ^ 2))).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (hrc.norm.pow 2).mul fun x hx =>
        (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
    · have hx1 : (1:ℝ) < x := hx
      have hx0 : (0:ℝ) < x := lt_trans one_pos hx1
      have hw0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
      have hw1 : x ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
      rw [Real.norm_of_nonneg (by positivity), hrr x hx1]
      have hE0 : 0 < Real.exp (-x) := Real.exp_pos _
      have hE1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hn : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖r x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
      have hsq : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2
          ≤ 2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
        have h0 := norm_nonneg (r x - Cχ χ * (Real.exp (-x) : ℂ))
        nlinarith [sq_nonneg (‖r x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (r x),
          norm_nonneg (Cχ χ)]
      have hee : Real.exp (-x) ^ 2 ≤ Real.exp (-1 * x) := by
        rw [neg_one_mul]; nlinarith
      have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
      calc ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2 * x ^ (-(1 / 2) : ℝ)
          ≤ (2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hw0
        _ ≤ 2 * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
            have : 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
              calc 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                  ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * 1 := by gcongr
                _ ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by rw [mul_one]; gcongr
            nlinarith
  set R := ∫ x in Ioi (1:ℝ), ‖r' x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) with hR
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans one_pos hx).le _)
  -- the error bound
  set δ : ℝ → ℝ := fun α => meanErr c s α + Real.sqrt (α - 3 / 4) * (Bc + meanErr c s α)
      + ((α - 3 / 4) + Real.sqrt (α - 3 / 4)) * R with hδ
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
      tendsto_id.sub_const _
    rw [sub_self] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hsq : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    rw [Real.sqrt_zero] at this
    exact this
  have hE := tendsto_meanErr hc hs hinj
  have hδt : Tendsto δ (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hE.add (hsq.mul (hE.const_add Bc))).add ((hε.add hsq).mul_const R)
    simpa [hδ] using this
  have hbound : ∀ α : ℝ, 3 / 4 < α → ∀ X : ℝ, 1 ≤ X →
      |(α - 3 / 4) * (X ^ (2 * (α - 3 / 4)) * ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) - Bc|
        ≤ δ α := by
    intro α hα X hX
    have hX0 : (0:ℝ) < X := lt_of_lt_of_le one_pos hX
    have hh : 0 < α - 3 / 4 := by linarith
    have ht : 0 < Real.sqrt (α - 3 / 4) := Real.sqrt_pos.mpr hh
    have hss : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) = α - 3 / 4 :=
      Real.mul_self_sqrt hh.le
    have hP := integrableOn_Psum_sq hc hs hα
    have hpert := abs_tail_add_sub_le hX hα ht hPc hrc hP hr'i
    have hmean := abs_tail_Psum_sub_le hc hs hX0 hα
    have hEn := meanErr_nonneg (c := c) (s := s) α
    simp_rw [← hfPr] at hpert
    rw [← hPdef] at hmean
    set K := X ^ (2 * (α - 3 / 4))
    set TF := ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
    set TP := ∫ x in Ioi X, ‖P x‖ ^ 2 * x ^ (1 - 2 * α)
    set t := Real.sqrt (α - 3 / 4)
    have hAP : (α - 3 / 4) * (K * TP) ≤ Bc + meanErr c s α := by
      have := (abs_le.mp hmean).2; linarith
    have hinv : (α - 3 / 4) * (1 / t) = t := by
      have h : t * t * (1 / t) = t := by field_simp
      rwa [hss] at h
    have h1 : |(α - 3 / 4) * (K * TF) - (α - 3 / 4) * (K * TP)|
        ≤ t * ((α - 3 / 4) * (K * TP)) + ((α - 3 / 4) + t) * R := by
      rw [← mul_sub, abs_mul, abs_of_pos hh]
      calc (α - 3 / 4) * |K * TF - K * TP| ≤ (α - 3 / 4) * (t * (K * TP) + (1 + 1 / t) * R) :=
            mul_le_mul_of_nonneg_left hpert hh.le
        _ = t * ((α - 3 / 4) * (K * TP)) + ((α - 3 / 4) + (α - 3 / 4) * (1 / t)) * R := by ring
        _ = _ := by rw [hinv]
    calc |(α - 3 / 4) * (K * TF) - Bc|
        ≤ |(α - 3 / 4) * (K * TF) - (α - 3 / 4) * (K * TP)| + |(α - 3 / 4) * (K * TP) - Bc| :=
          abs_sub_le _ _ _
      _ ≤ (t * ((α - 3 / 4) * (K * TP)) + ((α - 3 / 4) + t) * R) + meanErr c s α :=
          add_le_add h1 hmean
      _ ≤ (t * (Bc + meanErr c s α) + ((α - 3 / 4) + t) * R) + meanErr c s α := by
          gcongr
      _ = δ α := by rw [hδ]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε0
  filter_upwards [self_mem_nhdsWithin, (hδt.eventually (gt_mem_nhds hε0))] with α hα hδα X hX
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbound α hα X hX) hδα

/-- Under GRH the tail beyond the cutoff `X` is the counterterm gap of the cutoff norm. -/
lemma counterterm_sub_trunc_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) {X : ℝ} (hX : 0 ≤ X) :
    counterterm χ α - ∫ x in (0:ℝ)..X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)
      = ∫ x in Ioi X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
  have hF := integrableOn_fM_of_GRH χ hχ hGRH hα
  rw [← normF_eq_counterterm χ hχ hGRH hα, intervalIntegral.integral_of_le hX,
    ← Ioc_union_Ioi_eq_Ioi hX, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hX))]
  ring

/-- **The cutoff law for the counterterm.** Under the hypotheses of `blowup_limit`,
`(α − 3/4) X^{2(α−3/4)} (C(α) − ∫₀^X |f_χ|² x^{1-2α} dx) → B_χ` as `α ↓ 3/4`, uniformly in `X ≥ 1`. -/
theorem xcutoff_law_counterterm (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖) :
    TendstoUniformlyOn
      (fun α X : ℝ => (α - 3 / 4) * (X ^ (2 * (α - 3 / 4)) *
        (counterterm χ α - ∫ x in (0:ℝ)..X, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))))
      (fun _ => (1 / 8) * ∑' ρ : zeros χ,
        ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2)
      (𝓝[>] (3 / 4)) (Ici 1) := by
  refine (xcutoff_law χ hprim hχ hGRH hsimple habs).congr ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα X hX
  simp only
  rw [counterterm_sub_trunc_eq χ hχ hGRH hα (le_trans zero_le_one hX)]

/-! ### The Majorana tower -/

/-- The tower gap at the cutoff `n`: `C(α) − Σ_{m<n} |c_m(α)|²`. -/
def towerGap (χ : DirichletCharacter ℂ N) (α : ℝ) (n : ℕ) : ℝ :=
  counterterm χ α - ∑ m ∈ Finset.range n, ‖towerCoeff χ α m‖ ^ 2

/-- **Named hypothesis: the Laguerre tail against the x-tail.** The tower gap at level `n` exceeds the
x-tail beyond the turning point `x = 2n` by at most `o(1) · (2n)^{-2h}/h`, uniformly in `n ≥ 1`, as
`h = α − 3/4 ↓ 0`. Level `m` of Majorana's basis `x^{2α-1} e^{-x} L_m^{(2α-1)}(2x)` lives on `x ≲ 2m`.
It is proved for primitive `χ ≠ 1` under GRH, simple zeros and `Σ|c_ρ| < ∞` by `towerTailComparison_of_GRH` (`TailComparison.lean`). -/
def TowerTailComparison (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ n : ℕ, 1 ≤ n →
    (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) *
      (towerGap χ α n - ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))) ≤ ε

/-- **The Majorana tower cutoff law (upper bound), given `TowerTailComparison`.** Under the hypotheses
of `blowup_limit`, for every `ε > 0`, once `α` is close enough to `3/4`, for every cutoff `n ≥ 1`:
`(α − 3/4) (2n)^{2(α−3/4)} (C(α) − Σ_{m<n} |c_m(α)|²) ≤ B_χ + ε`. That is,
`C(α) − S_n(α) ≤ (B_χ/h + o(1/h)) (2n)^{-2h}` uniformly in `n`. -/
theorem tower_cutoff_law_of_comparison (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ)
    (hsimple : ∀ ρ ∈ zeros χ, deriv (DirichletCharacter.LFunction χ) ρ ≠ 0)
    (habs : Summable fun ρ : zeros χ =>
      ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖)
    (hcmp : TowerTailComparison χ) :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * towerGap χ α n)
        ≤ (1 / 8) * ∑' ρ : zeros χ,
          ‖Gamma ((1 - (ρ : ℂ)) / 2) / deriv (DirichletCharacter.LFunction χ) ρ‖ ^ 2 + ε := by
  intro ε hε
  have hx := Metric.tendstoUniformlyOn_iff.mp (xcutoff_law χ hprim hχ hGRH hsimple habs)
    (ε / 2) (by positivity)
  filter_upwards [hx, hcmp (ε / 2) (by positivity)] with α h1 h2 n hn
  have hX : (1:ℝ) ≤ 2 * n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1' := h1 (2 * n) hX
  have h2' := h2 n hn
  rw [Real.dist_eq] at h1'
  have h1'' := (abs_lt.mp h1').1
  have : (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) * towerGap χ α n)
      = (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) *
          (towerGap χ α n - ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)))
        + (α - 3 / 4) * ((2 * n : ℝ) ^ (2 * (α - 3 / 4)) *
          ∫ x in Ioi (2 * n : ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) := by ring
  rw [this]
  linarith

end Law

end RiemannLab
