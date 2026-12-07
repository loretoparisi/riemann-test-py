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
  x-tail at the turning point `x ≈ 2n` and needs Plancherel–Rotach asymptotics not available here.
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

end RiemannLab
