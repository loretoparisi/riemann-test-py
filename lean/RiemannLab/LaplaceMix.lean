import RiemannLab.TowerG
import RiemannLab.ZetaTower

/-!
# Discrete Laplace mixtures with a finite half-moment

A **Laplace mixture** is `f(x) = Σ_n w_n (e^{-β_n x} - 1)` with nodes `β_n ∈ [0, 1]` and
`S = Σ_n ‖w_n‖ √β_n < ∞` (the half-moment). The tower machinery of `TowerCoeff.lean`,
`TowerG.lean`, `TowerSum.lean`, `TowerTail.lean` and `TowerLower.lean` only uses this structure
of `f_χ = fM χ`; `MixExact.lean`, `MixG.lean` and `MixPointwise.lean` prove it for every mixture.

Instances: `mixChi χ` (`w = coef χ` at `β = 1/n²` plus the atom `-C_χ` at `β = 1`), with
`(mixChi χ).f = fM χ` on `(0, ∞)`, `(mixChi χ).coeff = towerCoeff χ`, `(mixChi χ).G = Gt χ`; and `mixZeta`
(`w = μ(n)/n` at `β = 1/n²`), with `mixZeta.f = Mzeta`, `mixZeta.coeff = towerCoeffZeta`.

**Proved here (no `sorry`).** The definitions, summability of `f` and `G`, continuity of `f` on
`(0, ∞)`, the half-moment of both instances, and the instance identities.
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

/-- A discrete Laplace mixture: weights `w`, nodes `β ∈ [0, 1]`, finite half-moment. -/
structure LaplaceMix where
  w : ℕ → ℂ
  β : ℕ → ℝ
  β_nonneg : ∀ n, 0 ≤ β n
  β_le_one : ∀ n, β n ≤ 1
  half_moment : Summable (fun n => ‖w n‖ * Real.sqrt (β n))

namespace LaplaceMix

variable (F : LaplaceMix)

/-- The half-moment `S = Σ ‖w_n‖ √β_n`. -/
def S : ℝ := ∑' n, ‖F.w n‖ * Real.sqrt (F.β n)

/-- `f(x) = Σ w_n (e^{-β_n x} - 1)`. -/
def f (x : ℝ) : ℂ := ∑' n, F.w n * g (F.β n * x)

/-- The discrete twin `G(k) = Σ w_n (q(β_n)^k - 1)`. -/
def G (k : ℕ) : ℂ := ∑' n, F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)

/-- The tower coefficients `c_m(α) = ∫_0^∞ ℓ_m^α f x^{1-2α}`. -/
def coeff (α : ℝ) (m : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (levelFun α m x : ℂ) * F.f x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)

lemma S_nonneg : 0 ≤ F.S := tsum_nonneg fun n => by positivity

lemma beta_le_sqrt (n : ℕ) : F.β n ≤ Real.sqrt (F.β n) := by
  have h0 := F.β_nonneg n
  have h1 := F.β_le_one n
  have hs := Real.sqrt_nonneg (F.β n)
  have hsq := Real.sq_sqrt h0
  have hs1 : Real.sqrt (F.β n) ≤ 1 := Real.sqrt_le_one.mpr h1
  nlinarith

lemma summable_w_beta : Summable (fun n => ‖F.w n‖ * F.β n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (F.β_nonneg n))
    (fun n => mul_le_mul_of_nonneg_left (F.beta_le_sqrt n) (norm_nonneg _)) F.half_moment

omit F in
lemma norm_g_le {t : ℝ} (ht : 0 ≤ t) : ‖g t‖ ≤ t := by
  unfold g
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])]
  linarith [Real.add_one_le_exp (-t)]

lemma norm_term_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖F.w n * g (F.β n * x)‖ ≤ ‖F.w n‖ * F.β n * x := by
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_g_le (mul_nonneg (F.β_nonneg n) hx)) (norm_nonneg _)

lemma summable_f {x : ℝ} (hx : 0 ≤ x) : Summable (fun n => F.w n * g (F.β n * x)) :=
  Summable.of_norm_bounded ((F.summable_w_beta).mul_right x) (F.norm_term_le hx)

lemma norm_G_term_le (k n : ℕ) :
    ‖F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)‖ ≤ 2 * k * (‖F.w n‖ * F.β n) := by
  have hb0 := F.β_nonneg n
  have hb1 := F.β_le_one n
  have hq0 := qOf_nonneg hb0 hb1
  have hq1 := qOf_le_one hb0
  have hc : ((qOf (F.β n) : ℂ) ^ k - 1) = ((qOf (F.β n) ^ k - 1 ^ k : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs : |qOf (F.β n) ^ k - 1 ^ k| ≤ 2 * k * F.β n := by
    refine (abs_pow_sub_pow_le _ _ k).trans ?_
    rw [abs_of_nonneg hq0, abs_one, max_eq_right hq1, one_pow, mul_one,
      abs_of_nonpos (by linarith)]
    have := one_sub_qOf_le hb0
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have := mul_le_mul_of_nonneg_left habs (norm_nonneg (F.w n))
  linarith

lemma summable_G (k : ℕ) : Summable (fun n => ‖F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (F.norm_G_term_le k)
    ((F.summable_w_beta).mul_left _)

/-- `f` is continuous on `[0, ∞)` (uniform convergence on `[0, X]`). -/
lemma continuousOn_f : ContinuousOn F.f (Ici 0) := by
  intro x₀ hx₀
  have hX : ∀ X : ℝ, 0 ≤ X → ContinuousOn F.f (Icc 0 X) := by
    intro X hX
    have hcont : ∀ n, Continuous fun x : ℝ => F.w n * g (F.β n * x) := fun n =>
      continuous_const.mul (continuous_g.comp (continuous_const.mul continuous_id))
    refine continuousOn_tsum (fun n => (hcont n).continuousOn)
      ((F.summable_w_beta).mul_right X) fun n x hx => ?_
    exact (F.norm_term_le hx.1 n).trans
      (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (norm_nonneg _) (F.β_nonneg n)))
  have h := hX (x₀ + 1) (by linarith [mem_Ici.mp hx₀])
  have hmem : Icc 0 (x₀ + 1) ∈ nhdsWithin x₀ (Ici 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (x₀ + 1), isOpen_Iio, by simp, fun y hy => ⟨mem_Ici.mp hy.2, (mem_Iio.mp hy.1).le⟩⟩
  exact (h x₀ ⟨mem_Ici.mp hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

end LaplaceMix

/-! ### The instances -/

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma norm_coef_le_inv (χ : DirichletCharacter ℂ N) (n : ℕ) : ‖coef χ n‖ ≤ (n : ℝ)⁻¹ := by
  have h := norm_coef_mul_ofReal_le χ n (x := 1) (B := 1) (by norm_num)
  simpa using h

lemma sqrt_b (n : ℕ) : Real.sqrt (b n) = (n : ℝ)⁻¹ := by
  rw [b_eq_inv_sq, Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg n))]

lemma b_le_one (n : ℕ) : b n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [b]
  · exact b_le_one_of_pos hn

lemma b_nonneg' (n : ℕ) : 0 ≤ b n := by unfold b; positivity

omit [NeZero N] in
lemma summable_coef_sqrt_b (χ : DirichletCharacter ℂ N) :
    Summable (fun n => ‖coef χ n‖ * Real.sqrt (b n)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_b
  rw [sqrt_b, b_eq_inv_sq, sq]
  exact mul_le_mul_of_nonneg_right (norm_coef_le_inv χ n) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- `f_χ` as a Laplace mixture: index `0` is the atom `-C_χ` at `β = 1`, index `n + 1` is
`coef χ (n+1)` at `β = 1/(n+1)²`. -/
def mixChi (χ : DirichletCharacter ℂ N) : LaplaceMix where
  w n := Nat.casesOn n (-Cχ χ) fun n => coef χ (n + 1)
  β n := Nat.casesOn n 1 fun n => b (n + 1)
  β_nonneg n := by cases n <;> simp [b_nonneg']
  β_le_one n := by cases n <;> simp [b_le_one]
  half_moment := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using (summable_nat_add_iff 1).mpr (summable_coef_sqrt_b χ)

/-- `f_ζ = M_ζ` as a Laplace mixture (no atom). -/
def mixZeta : LaplaceMix where
  w n := coef (1 : DirichletCharacter ℂ 1) n
  β n := b n
  β_nonneg n := b_nonneg' n
  β_le_one n := b_le_one n
  half_moment := summable_coef_sqrt_b _

@[simp] lemma mixChi_w_zero (χ : DirichletCharacter ℂ N) : (mixChi χ).w 0 = -Cχ χ := rfl
@[simp] lemma mixChi_w_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (mixChi χ).w (n + 1) = coef χ (n + 1) := rfl
@[simp] lemma mixChi_β_zero (χ : DirichletCharacter ℂ N) : (mixChi χ).β 0 = 1 := rfl
@[simp] lemma mixChi_β_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (mixChi χ).β (n + 1) = b (n + 1) := rfl

theorem mixChi_f (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) : (mixChi χ).f x = fM χ x := by
  unfold LaplaceMix.f fM Mt
  rw [((mixChi χ).summable_f hx.le).tsum_eq_zero_add, (summable_Mt_terms χ hx).tsum_eq_zero_add]
  simp only [mixChi_w_zero, mixChi_w_succ, mixChi_β_zero, mixChi_β_succ, coef_zero, zero_mul,
    zero_add, one_mul]
  ring

theorem mixChi_G (χ : DirichletCharacter ℂ N) : (mixChi χ).G = Gt χ := by
  funext k
  unfold LaplaceMix.G Gt
  have hs : Summable fun n => coef χ n * ((qOf (b n) : ℂ) ^ k - 1) := (Gt_summable χ k).of_norm
  rw [((mixChi χ).summable_G k).of_norm.tsum_eq_zero_add, hs.tsum_eq_zero_add]
  simp only [mixChi_w_zero, mixChi_w_succ, mixChi_β_zero, mixChi_β_succ, coef_zero, zero_mul,
    zero_add]
  ring

theorem mixChi_coeff (χ : DirichletCharacter ℂ N) : (mixChi χ).coeff = towerCoeff χ := by
  funext α m
  unfold LaplaceMix.coeff towerCoeff
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [mixChi_f χ hx]

theorem mixZeta_f : mixZeta.f = Mzeta := by
  funext x; rfl

theorem mixZeta_coeff : mixZeta.coeff = towerCoeffZeta := by
  funext α m
  simp only [LaplaceMix.coeff, towerCoeffZeta, mixZeta_f]

end RiemannLab
