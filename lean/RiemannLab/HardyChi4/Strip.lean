import RiemannLab.HardyChi4.Defs

/-!
# Hardy's theorem for `L(s, χ₋₄)`: holomorphy of the moments `hardyChi4Phi m` on the strip

Port of `RiemannLab/Hardy/Strip.lean` with `Λ(s)` replaced by `chi4Xi s = 2^s Λ(s, χ₋₄)`.
Assuming the decay `HardyChi4Decay` of `chi4Xi (1/2+it)`, we show:

* the integrand `Ξ(1/2+it) t^m e^{zt}` is integrable for `z ∈ hardyStrip`;
* `hardyChi4Phi m` has derivative `hardyChi4Phi (m+1)` on `hardyStrip` (differentiation under
  the integral sign, dominated by `C (1+|t|)^{m+3} e^{-(π/4-a)|t|}`);
* `iteratedDeriv m (hardyChi4Phi 0) = hardyChi4Phi m` on the strip;
* the identity theorem: if `hardyChi4G` is holomorphic on the strip and agrees with
  `hardyChi4Phi 0` on the imaginary axis, then `hardyChi4Phi 0 = hardyChi4G` on the whole strip.

All helper lemmas are private and prefixed `hchi4S_` (they duplicate helpers of
`RiemannLab.Hardy.Strip`, which is not imported here).
-/

open Complex MeasureTheory Filter Topology

noncomputable section

namespace RiemannLab

/-- The integrand of `hardyChi4Phi m z`. -/
private def hchi4S_integrand (m : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)

private lemma hchi4S_isOpen : IsOpen hardyStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

private lemma hchi4S_convex : Convex ℝ hardyStrip := by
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
private lemma hchi4S_poly_exp_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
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
private lemma hchi4S_integrable_poly_exp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ n * Real.exp (-b * |t|)) := by
  obtain ⟨K, hK⟩ := hchi4S_poly_exp_le hb (n + 2)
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

private lemma hchi4S_continuous_chi4Xi :
    Continuous fun t : ℝ => chi4Xi (1 / 2 + t * I) := by
  have hL : Continuous (DirichletCharacter.completedLFunction RiemannLab.EM.chi4) :=
    (DirichletCharacter.differentiable_completedLFunction RiemannLab.EM.chi4_ne_one).continuous
  have h2 : Continuous fun s : ℂ => (2 : ℂ) ^ s :=
    continuous_id.const_cpow (Or.inl two_ne_zero)
  have hX : Continuous chi4Xi := by
    unfold chi4Xi; exact h2.mul hL
  exact hX.comp (by fun_prop)

private lemma hchi4S_continuous_integrand (m : ℕ) (z : ℂ) :
    Continuous (hchi4S_integrand m z) := by
  unfold hchi4S_integrand
  exact (hchi4S_continuous_chi4Xi.mul (by fun_prop)).mul (by fun_prop)

/-- Pointwise bound of the integrand when `|Re z| ≤ a`. -/
private lemma hchi4S_norm_integrand_le {C : ℝ}
    (hC : ∀ t : ℝ, ‖chi4Xi (1 / 2 + t * I)‖ ≤
      C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|))
    (m : ℕ) {z : ℂ} {a : ℝ} (hz : |z.re| ≤ a) (t : ℝ) :
    ‖hchi4S_integrand m z t‖ ≤
      C * ((1 + |t|) ^ (m + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)) := by
  unfold hchi4S_integrand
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
  calc ‖chi4Xi (1 / 2 + t * I)‖ * |t| ^ m * Real.exp (z.re * t)
      ≤ (C * (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 4) * |t|)) * (1 + |t|) ^ m *
          Real.exp (a * |t|) := by
        apply mul_le_mul _ hexp (Real.exp_pos _).le
        · exact mul_nonneg hC0 (by positivity)
        · exact mul_le_mul (hC t) ht1 (by positivity) hC0
    _ = C * ((1 + |t|) ^ (m + 2) *
          (Real.exp (-(Real.pi / 4) * |t|) * Real.exp (a * |t|))) := by ring
    _ = C * ((1 + |t|) ^ (m + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)) := by rw [he]

private lemma hchi4S_integrable_integrand (hdec : HardyChi4Decay) (m : ℕ) {z : ℂ} {a : ℝ}
    (hz : |z.re| ≤ a) (ha : a < Real.pi / 4) : Integrable (hchi4S_integrand m z) := by
  obtain ⟨C, hC⟩ := hdec
  have hb : 0 < Real.pi / 4 - a := by linarith
  exact Integrable.mono' ((hchi4S_integrable_poly_exp hb (m + 2)).const_mul C)
    (hchi4S_continuous_integrand m z).aestronglyMeasurable
    (ae_of_all _ fun t => hchi4S_norm_integrand_le hC m hz t)

theorem integrable_hardyChi4Phi_integrand (hdec : HardyChi4Decay) (m : ℕ) {z : ℂ}
    (hz : z ∈ hardyStrip) :
    Integrable (fun t : ℝ => chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ m * cexp (z * t)) :=
  hchi4S_integrable_integrand hdec m le_rfl hz

theorem hasDerivAt_hardyChi4Phi (hdec : HardyChi4Decay) (m : ℕ) {z : ℂ}
    (hz : z ∈ hardyStrip) :
    HasDerivAt (hardyChi4Phi m) (hardyChi4Phi (m + 1) z) z := by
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
    (F := fun w t => hchi4S_integrand m w t) (F' := fun w t => hchi4S_integrand (m + 1) w t)
    (x₀ := z) (s := Metric.ball z δ)
    (bound := fun t => C * ((1 + |t|) ^ (m + 1 + 2) * Real.exp (-(Real.pi / 4 - a) * |t|)))
    (Metric.ball_mem_nhds z hδpos)
    (Eventually.of_forall fun w => (hchi4S_continuous_integrand m w).aestronglyMeasurable)
    (hchi4S_integrable_integrand hdec m le_rfl hz')
    (hchi4S_continuous_integrand (m + 1) z).aestronglyMeasurable
    (ae_of_all _ fun t w hw => hchi4S_norm_integrand_le hC (m + 1) (hball w hw) t)
    ((hchi4S_integrable_poly_exp hb (m + 1 + 2)).const_mul C)
    (ae_of_all _ fun t w _ => by
      have h1 := ((hasDerivAt_mul_const (t : ℂ) (x := w)).cexp).const_mul
        (chi4Xi (1 / 2 + t * I) * (t : ℂ) ^ m)
      unfold hchi4S_integrand
      convert h1 using 1
      ring)
  have h := key.2.const_mul (1 / (2 * Real.pi) : ℂ)
  exact h

theorem differentiableOn_hardyChi4Phi (hdec : HardyChi4Decay) (m : ℕ) :
    DifferentiableOn ℂ (hardyChi4Phi m) hardyStrip := fun _ hz =>
  (hasDerivAt_hardyChi4Phi hdec m hz).differentiableAt.differentiableWithinAt

theorem iteratedDeriv_hardyChi4Phi (hdec : HardyChi4Decay) (m : ℕ) {z : ℂ}
    (hz : z ∈ hardyStrip) :
    iteratedDeriv m (hardyChi4Phi 0) z = hardyChi4Phi m z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (hardyChi4Phi 0) =ᶠ[𝓝 z] hardyChi4Phi m :=
      Filter.eventually_of_mem (hchi4S_isOpen.mem_nhds hz) fun w hw => ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_hardyChi4Phi hdec m hz).deriv

theorem hardyChi4Phi_eq_hardyChi4G (hdec : HardyChi4Decay)
    (hG : DifferentiableOn ℂ hardyChi4G hardyStrip)
    (himag : ∀ u : ℝ, hardyChi4Phi 0 (I * u) = hardyChi4G (I * u)) :
    Set.EqOn (hardyChi4Phi 0) hardyChi4G hardyStrip := by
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
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), hardyChi4Phi 0 w = hardyChi4G w :=
    htend.frequently (Eventually.frequently (Eventually.of_forall fun u => himag u))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_hardyChi4Phi hdec 0).analyticOnNhd hchi4S_isOpen)
    (hG.analyticOnNhd hchi4S_isOpen) hchi4S_convex.isPreconnected h0 hfreq

end RiemannLab

end
