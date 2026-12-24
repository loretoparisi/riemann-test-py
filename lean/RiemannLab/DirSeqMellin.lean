import RiemannLab.DirSeq

/-!
# Mellin transform and bounds of `M̃_A` for a `DirSeq`

Generalises `CombinedNorm.lean` (`mellin_Mt_eq_LSeries`, `mellin_Mt`), `MtBounds.lean`
(`norm_Mt_le`, `continuousOn_Mt`, `mellinConvergent_Mt`) and `TowerG.summable_Mt_terms` from
`coef χ` (with `‖coef χ n‖ ≤ 1/n`) to `A.coef` (with `Σ |a(n)| n^{-σ} < ∞` for `σ > 1`).

**Proved here (no `sorry`).** `summable_Z`, `Z_nonneg`, `norm_Mt_le`, `summable_Mt_terms`,
`continuousOn_Mt`, `continuousOn_M`, `continuousOn_f`, `mellinConvergent_Mt`,
`mellin_Mt_eq_LSeries`, `mellin_Mt`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped LSeries.notation

noncomputable section

namespace RiemannLab

namespace DirSeq

variable (A : DirSeq)

private lemma dsm_summable_norm {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => ‖A.a n‖ * (n : ℝ) ^ (-σ) := by
  have h := (A.summable σ hσ).norm
  refine h.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · have hx : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hn), ofReal_re, Real.rpow_neg hx.le, div_eq_mul_inv]

lemma summable_Z {θ : ℝ} (hθ : 0 < θ) :
    Summable fun n : ℕ => ‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * θ) := by
  have := A.dsm_summable_norm (σ := 1 + 2 * θ) (by linarith)
  simpa [show -(1 + 2 * θ) = -1 - 2 * θ by ring] using this

lemma Z_nonneg (θ : ℝ) : 0 ≤ A.Z θ :=
  tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma dsm_norm_coef (n : ℕ) : ‖A.coef n‖ = ‖A.a n‖ * (n : ℝ)⁻¹ := by
  rw [coef, norm_div, Complex.norm_natCast, div_eq_mul_inv]

/-- One term: `|a(n)/n · g(x/n²)| ≤ x^θ |a(n)| n^{-1-2θ}` for `x ≥ 0`. -/
private lemma dsm_norm_term_le (n : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖A.coef n * g (b n * x)‖ ≤ x ^ θ * (‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * θ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coef]
    exact mul_nonneg (Real.rpow_nonneg hx _)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg le_rfl _))
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hb := b_pos hn
  have hbn : b n ^ θ = (n : ℝ) ^ (-2 * θ) := by
    rw [b, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      ← Real.rpow_neg hn0.le]
    congr 1
    norm_num
  rw [norm_mul, A.dsm_norm_coef]
  calc ‖A.a n‖ * (n : ℝ)⁻¹ * ‖g (b n * x)‖ ≤ ‖A.a n‖ * (n : ℝ)⁻¹ * (b n * x) ^ θ :=
        mul_le_mul_of_nonneg_left (norm_g_le_rpow (by positivity) hθ0.le hθ1) (by positivity)
    _ = x ^ θ * (‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * θ)) := by
        rw [Real.mul_rpow hb.le hx, hbn, ← Real.rpow_neg_one,
          show (-1 - 2 * θ) = -1 + -2 * θ by ring, Real.rpow_add hn0]
        ring

private lemma dsm_summable_term {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable fun n => ‖A.coef n * g (b n * x)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => A.dsm_norm_term_le n hx hθ0 hθ1)
    ((A.summable_Z hθ0).mul_left _)

/-- `|a(n)/n · g(x/n²)|` is summable in `n` for `x ≥ 0`. -/
lemma summable_Mt_terms {x : ℝ} (hx : 0 ≤ x) :
    Summable fun n : ℕ => A.coef n * g (b n * x) :=
  (A.dsm_summable_term hx one_pos le_rfl).of_norm

/-- **Pointwise bound.** `|M̃_A(x)| ≤ Z_A(θ) x^θ` for `x > 0`, `0 < θ ≤ 1`. -/
lemma norm_Mt_le {x θ : ℝ} (hx : 0 < x) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖A.Mt x‖ ≤ A.Z θ * x ^ θ := by
  calc ‖A.Mt x‖ ≤ ∑' n, ‖A.coef n * g (b n * x)‖ :=
        norm_tsum_le_tsum_norm (A.dsm_summable_term hx.le hθ0 hθ1)
    _ ≤ ∑' n : ℕ, x ^ θ * (‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * θ)) :=
        Summable.tsum_le_tsum (fun n => A.dsm_norm_term_le n hx.le hθ0 hθ1)
          (A.dsm_summable_term hx.le hθ0 hθ1) ((A.summable_Z hθ0).mul_left _)
    _ = A.Z θ * x ^ θ := by rw [tsum_mul_left, DirSeq.Z, mul_comm]

lemma continuousOn_Mt : ContinuousOn A.Mt (Ioi 0) := by
  have hloc : ∀ R : ℝ, ContinuousOn A.Mt (Ioo 0 R) := by
    intro R
    unfold Mt
    refine continuousOn_tsum
      (u := fun n : ℕ => |R| * (‖A.a n‖ * (n : ℝ) ^ (-1 - 2 * (1:ℝ)))) ?_
      ((A.summable_Z one_pos).mul_left _) ?_
    · intro n
      exact (continuous_const.mul
        (continuous_g.comp (continuous_const.mul continuous_id))).continuousOn
    · intro n x hx
      have h := A.dsm_norm_term_le n hx.1.le one_pos le_rfl
      rw [Real.rpow_one] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
      exact hx.2.le.trans (le_abs_self R)
  intro x hx
  exact ((hloc (x + 1)).continuousAt (Ioo_mem_nhds hx (by linarith))).continuousWithinAt

lemma continuousOn_M : ContinuousOn A.M (Ioi 0) :=
  A.continuousOn_Mt.add continuousOn_const

lemma continuousOn_f : ContinuousOn A.f (Ioi 0) :=
  A.continuousOn_Mt.sub (continuousOn_const.mul continuous_g.continuousOn)

/-- `x^{c-1} M̃_A` is integrable on `(0, ∞)` for `-1 < c < 0`. -/
lemma mellinConvergent_Mt {c : ℝ} (h1 : -1 < c) (h0 : c < 0) :
    MellinConvergent A.Mt (c : ℂ) := by
  unfold MellinConvergent
  rw [mellin_convergent_iff_norm le_rfl measurableSet_Ioi
    (A.continuousOn_Mt.aestronglyMeasurable measurableSet_Ioi)]
  simp only [ofReal_re]
  have hc : ContinuousOn (fun t : ℝ => t ^ (c - 1) * ‖A.Mt t‖) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).mul A.continuousOn_Mt.norm
  refine integrableOn_Ioi_of_bounds hc (a := c - 1 + 1) (b := c - 1 + (-c / 2))
    (C := A.Z 1) (D := A.Z (-c / 2)) (by linarith) (by linarith) ?_ ?_
  · intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
    exact rpow_mul_bound ht.1 (A.Z_nonneg _) (A.norm_Mt_le ht.1 one_pos le_rfl)
  · intro t ht
    have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
    exact rpow_mul_bound ht0 (A.Z_nonneg _) (A.norm_Mt_le ht0 (by linarith) (by linarith))

/-- The `n`-th term of the Mellin integrand. -/
private def dsmF (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) • (A.coef n * g (b n * t))

private lemma dsmF_zero (s : ℂ) : A.dsmF s 0 = 0 := by
  funext t; simp [dsmF, coef]

private lemma dsmF_eq (s : ℂ) (n : ℕ) (t : ℝ) :
    A.dsmF s n t = A.coef n * ((t : ℂ) ^ (s - 1) • g (b n * t)) := by
  simp only [dsmF, smul_eq_mul]; ring

private lemma dsm_integrable_F {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0)
    (n : ℕ) : Integrable (A.dsmF s n) (volume.restrict (Ioi 0)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [dsmF_zero]; exact integrable_zero _ _ _
  · have := (mellinConvergent_g_scaled hn h1 h0).const_mul (A.coef n)
    refine this.congr ?_
    exact Eventually.of_forall fun t => (A.dsmF_eq s n t).symm

private lemma dsm_integral_F {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), A.dsmF s n t = Gamma s * LSeries.term A.a (1 - 2 * s) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dsmF_zero]
  · simp_rw [dsmF_eq]
    rw [integral_const_mul]
    have := mellin_g_scaled hn h1 h0
    rw [mellin] at this
    rw [this, LSeries.term_of_ne_zero hn, coef]
    have hx : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsc := scale_identity hx s
    simp only [b] at hsc ⊢
    push_cast at hsc ⊢
    calc A.a n / (n : ℂ) * ((((n : ℂ) ^ 2)⁻¹) ^ (-s) * Gamma s)
        = Gamma s * (A.a n * ((((n : ℂ) ^ 2)⁻¹) ^ (-s) / (n : ℂ))) := by ring
      _ = Gamma s * (A.a n / (n : ℂ) ^ (1 - 2 * s)) := by
        rw [hsc]; ring

private lemma dsm_integral_norm_F (s : ℂ) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), ‖A.dsmF s n t‖ ≤ K s.re * (‖A.a n‖ * (n : ℝ) ^ (2 * s.re - 1)) := by
  have hK : 0 ≤ K s.re :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [dsmF_zero, Pi.zero_apply, norm_zero, integral_zero]
    exact mul_nonneg hK (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg le_rfl _))
  have hx : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h : ∀ t ∈ Ioi (0:ℝ), ‖A.dsmF s n t‖
      = ‖A.coef n‖ * (t ^ (s.re - 1) * ‖g (b n * t)‖) := by
    intro t ht
    rw [dsmF, norm_smul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    simp only [sub_re, one_re]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul, integral_norm_scaled hn]
  have hb : b n ^ (-s.re) = (n : ℝ) ^ (2 * s.re) := by
    rw [b, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [hb, A.dsm_norm_coef, Real.rpow_sub_one hx.ne']
  apply le_of_eq
  field_simp

theorem mellin_Mt_eq_LSeries {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    mellin A.Mt s = Gamma s * LSeries A.a (1 - 2 * s) := by
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖A.dsmF s n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (A.dsm_integral_norm_F s) ?_
    have := A.dsm_summable_norm (σ := 1 - 2 * s.re) (by linarith)
    refine (this.mul_left (K s.re)).congr fun n => ?_
    congr 3; ring
  have key := integral_tsum_of_summable_integral_norm (A.dsm_integrable_F h1 h0) hsum
  rw [mellin, LSeries, ← tsum_mul_left]
  simp_rw [← A.dsm_integral_F h1 h0]
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp only [Mt, dsmF, smul_eq_mul]
  rw [tsum_mul_left]

/-- **Mellin transform of `M̃_A`.** For `-1 < Re s < 0`, `𝓜 M̃_A (s) = Γ(s) / D(1 - 2s)`. -/
theorem mellin_Mt {s : ℂ} (h1 : -1 < s.re) (h0 : s.re < 0) :
    mellin A.Mt s = Gamma s / A.D (1 - 2 * s) := by
  have hre : 1 < (1 - 2 * s).re := by simp; linarith
  have hinv := A.mul_eq_one _ hre
  rw [A.mellin_Mt_eq_LSeries h1 h0, div_eq_mul_inv]
  congr 1
  exact eq_inv_of_mul_eq_one_left hinv

end DirSeq

end RiemannLab
