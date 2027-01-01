import RiemannLab.Hardy.Defs

/-!
# Hardy's theorem: holomorphy of the moments `hardyPhi m` on the strip

Assuming the decay `HardyDecay` of `Λ(1/2+it)`, we show:

* the integrand `Λ(1/2+it) t^m e^{zt}` is integrable for `z ∈ hardyStrip`;
* `hardyPhi m` has derivative `hardyPhi (m+1)` on `hardyStrip` (differentiation under the
  integral sign, dominated by `C (1+|t|)^{m+3} e^{-(π/4-a)|t|}`);
* `iteratedDeriv m (hardyPhi 0) = hardyPhi m` on the strip;
* the identity theorem: if `hardyG` is holomorphic on the strip and agrees with `hardyPhi 0` on
  the imaginary axis, then `hardyPhi 0 = hardyG` on the whole strip.
-/

open Complex MeasureTheory Filter Topology

noncomputable section

namespace RiemannLab

/-- The integrand of `hardyPhi m z`. -/
def hardyStripIntegrand (m : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)

lemma hardyStrip_isOpen : IsOpen hardyStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

lemma hardyStrip_convex : Convex ℝ hardyStrip := by
  intro x hx y hy a b ha hb hab
  simp only [hardyStrip, Set.mem_ofPred_eq] at hx hy ⊢
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rw [hre]
  calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
    _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < Real.pi / 4 := by
      rcases eq_or_lt_of_le ha with h | h
      · subst h
        have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · have : a * |x.re| < a * (Real.pi / 4) := mul_lt_mul_of_pos_left hx h
        have : b * |y.re| ≤ b * (Real.pi / 4) := mul_le_mul_of_nonneg_left hy.le hb
        have : a * (Real.pi / 4) + b * (Real.pi / 4) = Real.pi / 4 := by
          rw [← add_mul, hab, one_mul]
        linarith

/-- Polynomial versus exponential: `(1+x)^n e^{-bx}` is bounded on `x ≥ 0` when `b > 0`. -/
lemma hardyStrip_poly_exp_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ n * Real.exp (-b * x) ≤ K := by
  set c : ℝ := b / (n + 1) with hc_def
  have hc : 0 < c := by positivity
  set L : ℝ := 1 / c + 1
  refine ⟨L ^ (n + 1), fun x hx => ?_⟩
  have h1 : 1 + x ≤ L * (1 + c * x) := by
    have : L * (1 + c * x) = 1 / c + 1 + x + c * x := by
      simp only [L]; field_simp; ring
    rw [this]
    have : 0 ≤ c * x := mul_nonneg hc.le hx
    have : 0 ≤ 1 / c := by positivity
    linarith
  have h2 : (1 + c * x) ^ (n + 1) ≤ Real.exp (b * x) := by
    have h3 : 1 + c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
    calc (1 + c * x) ^ (n + 1) ≤ Real.exp (c * x) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ = Real.exp (b * x) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [hc_def]; push_cast; field_simp
  have h4 : (1 + x) ^ n ≤ (1 + x) ^ (n + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
  have h5 : (1 + x) ^ (n + 1) ≤ L ^ (n + 1) * Real.exp (b * x) := by
    calc (1 + x) ^ (n + 1) ≤ (L * (1 + c * x)) ^ (n + 1) :=
          pow_le_pow_left₀ (by linarith) h1 _
      _ = L ^ (n + 1) * (1 + c * x) ^ (n + 1) := mul_pow _ _ _
      _ ≤ L ^ (n + 1) * Real.exp (b * x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have he : Real.exp (b * x) * Real.exp (-b * x) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 + x) ^ n * Real.exp (-b * x) ≤ (L ^ (n + 1) * Real.exp (b * x)) * Real.exp (-b * x) :=
        mul_le_mul_of_nonneg_right (h4.trans h5) (Real.exp_pos _).le
    _ = L ^ (n + 1) := by rw [mul_assoc, he, mul_one]

/-- `(1+|t|)^n e^{-b|t|}` is integrable on `ℝ` when `b > 0`. -/
lemma hardyStrip_integrable_poly_exp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ n * Real.exp (-b * |t|)) := by
  obtain ⟨K, hK⟩ := hardyStrip_poly_exp_le hb (n + 2)
  have hint : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  refine Integrable.mono' (hint.const_mul K) (by fun_prop) (ae_of_all _ fun t => ?_)
  have h1 : 0 < 1 + |t| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    Real.rpow_neg h1.le, Real.rpow_two, le_mul_inv_iff₀ (by positivity)]
  have := hK |t| (abs_nonneg t)
  calc (1 + |t|) ^ n * Real.exp (-b * |t|) * (1 + |t|) ^ 2
      = (1 + |t|) ^ (n + 2) * Real.exp (-b * |t|) := by ring
    _ ≤ K := this

lemma hardyStrip_continuous_completedZeta :
    Continuous fun t : ℝ => completedRiemannZeta (1 / 2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hs0 : (1 / 2 + t * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hs1 : (1 / 2 + t * I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ((differentiableAt_completedZeta hs0 hs1).continuousAt).comp
    (f := fun t : ℝ => (1 / 2 + t * I : ℂ)) (by fun_prop)

lemma hardyStrip_continuous_integrand (m : ℕ) (z : ℂ) :
    Continuous (hardyStripIntegrand m z) := by
  unfold hardyStripIntegrand
  exact (hardyStrip_continuous_completedZeta.mul (by fun_prop)).mul (by fun_prop)

/-- Pointwise bound of the integrand when `|Re z| ≤ a`. -/
lemma hardyStrip_norm_integrand_le {C : ℝ}
    (hC : ∀ t : ℝ, ‖completedRiemannZeta (1 / 2 + t * I)‖ ≤
      C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|))
    (m : ℕ) {z : ℂ} {a : ℝ} (hz : |z.re| ≤ a) (t : ℝ) :
    ‖hardyStripIntegrand m z t‖ ≤
      C * ((1 + |t|) ^ (m + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)) := by
  unfold hardyStripIntegrand
  have hre : (z * t).re = z.re * t := by simp
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
  have hC0 : 0 ≤ C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|) :=
    (norm_nonneg _).trans (hC t)
  have ht1 : |t| ^ m ≤ (1 + |t|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg t) (by linarith) _
  have hexp : Real.exp (z.re * t) ≤ Real.exp (a * |t|) := by
    apply Real.exp_le_exp.mpr
    calc z.re * t ≤ |z.re * t| := le_abs_self _
      _ = |z.re| * |t| := abs_mul _ _
      _ ≤ a * |t| := mul_le_mul_of_nonneg_right hz (abs_nonneg t)
  have he : Real.exp (-(Real.pi / 4) * |t|) * Real.exp (a * |t|) =
      Real.exp (-(Real.pi / 4 - a) * |t|) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖completedRiemannZeta (1 / 2 + t * I)‖ * |t| ^ m * Real.exp (z.re * t)
      ≤ (C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)) * (1 + |t|) ^ m *
          Real.exp (a * |t|) := by
        apply mul_le_mul _ hexp (Real.exp_pos _).le
        · exact mul_nonneg hC0 (by positivity)
        · exact mul_le_mul (hC t) ht1 (by positivity) hC0
    _ = C * ((1 + |t|) ^ (m + 2) *
          (Real.exp (-(Real.pi / 4) * |t|) * Real.exp (a * |t|))) := by ring
    _ = C * ((1 + |t|) ^ (m + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)) := by rw [he]

lemma hardyStrip_integrable_integrand (hdec : HardyDecay) (m : ℕ) {z : ℂ} {a : ℝ}
    (hz : |z.re| ≤ a) (ha : a < Real.pi / 4) : Integrable (hardyStripIntegrand m z) := by
  obtain ⟨C, hC⟩ := hdec
  have hb : 0 < Real.pi / 4 - a := by linarith
  exact Integrable.mono' ((hardyStrip_integrable_poly_exp hb (m + 2)).const_mul C)
    (hardyStrip_continuous_integrand m z).aestronglyMeasurable
    (ae_of_all _ fun t => hardyStrip_norm_integrand_le hC m hz t)

theorem integrable_hardyPhi_integrand (hdec : HardyDecay) (m : ℕ) {z : ℂ} (hz : z ∈ hardyStrip) :
    Integrable (fun t : ℝ => completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)) :=
  hardyStrip_integrable_integrand hdec m le_rfl hz

theorem hasDerivAt_hardyPhi (hdec : HardyDecay) (m : ℕ) {z : ℂ} (hz : z ∈ hardyStrip) :
    HasDerivAt (hardyPhi m) (hardyPhi (m + 1) z) z := by
  have hz' : |z.re| < Real.pi / 4 := hz
  set δ : ℝ := (Real.pi / 4 - |z.re|) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set a : ℝ := |z.re| + δ with ha_def
  have ha : a < Real.pi / 4 := by rw [ha_def, hδ]; linarith
  have hball : ∀ w ∈ Metric.ball z δ, |w.re| ≤ a := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : |w.re| - |z.re| ≤ |w.re - z.re| := abs_sub_abs_le_abs_sub _ _
    have h2 : |w.re - z.re| ≤ ‖w - z‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    rw [ha_def]; linarith
  obtain ⟨C, hC⟩ := id hdec
  have hb : 0 < Real.pi / 4 - a := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun w t => hardyStripIntegrand m w t) (F' := fun w t => hardyStripIntegrand (m + 1) w t)
    (x₀ := z) (s := Metric.ball z δ)
    (bound := fun t => C * ((1 + |t|) ^ (m + 1 + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)))
    (Metric.ball_mem_nhds z hδpos)
    (Eventually.of_forall fun w => (hardyStrip_continuous_integrand m w).aestronglyMeasurable)
    (hardyStrip_integrable_integrand hdec m le_rfl hz')
    (hardyStrip_continuous_integrand (m + 1) z).aestronglyMeasurable
    (ae_of_all _ fun t w hw => hardyStrip_norm_integrand_le hC (m + 1) (hball w hw) t)
    ((hardyStrip_integrable_poly_exp hb (m + 1 + 2)).const_mul C)
    (ae_of_all _ fun t w _ => by
      have h1 := ((hasDerivAt_mul_const (t : ℂ) (x := w)).cexp).const_mul
        (completedRiemannZeta (1 / 2 + t * I) * (t : ℂ) ^ m)
      unfold hardyStripIntegrand
      convert h1 using 1
      ring)
  have h := key.2.const_mul (1 / (2 * Real.pi) : ℂ)
  exact h

theorem differentiableOn_hardyPhi (hdec : HardyDecay) (m : ℕ) :
    DifferentiableOn ℂ (hardyPhi m) hardyStrip := fun _ hz =>
  (hasDerivAt_hardyPhi hdec m hz).differentiableAt.differentiableWithinAt

theorem iteratedDeriv_hardyPhi (hdec : HardyDecay) (m : ℕ) {z : ℂ} (hz : z ∈ hardyStrip) :
    iteratedDeriv m (hardyPhi 0) z = hardyPhi m z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (hardyPhi 0) =ᶠ[𝓝 z] hardyPhi m :=
      Filter.eventually_of_mem (hardyStrip_isOpen.mem_nhds hz) fun w hw => ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_hardyPhi hdec m hz).deriv

theorem hardyPhi_eq_hardyG (hdec : HardyDecay) (hG : DifferentiableOn ℂ hardyG hardyStrip)
    (himag : ∀ u : ℝ, hardyPhi 0 (I * u) = hardyG (I * u)) :
    Set.EqOn (hardyPhi 0) hardyG hardyStrip := by
  have h0 : (0 : ℂ) ∈ hardyStrip := by
    show |(0 : ℂ).re| < Real.pi / 4
    simp [Real.pi_pos]
  have htend : Tendsto (fun u : ℝ => I * (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun u : ℝ => I * (u : ℂ)) (𝓝 0) (𝓝 (I * ((0 : ℝ) : ℂ))) :=
        (continuous_const.mul Complex.continuous_ofReal).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢
      exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), hardyPhi 0 w = hardyG w :=
    htend.frequently (Eventually.frequently (Eventually.of_forall fun u => himag u))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_hardyPhi hdec 0).analyticOnNhd hardyStrip_isOpen)
    (hG.analyticOnNhd hardyStrip_isOpen) hardyStrip_convex.isPreconnected h0 hfreq

end RiemannLab

end
