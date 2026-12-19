import RiemannLab.Counterterm

/-!
# Pick positivity of the counterterm

Under GRH, `𝓒(α) = ∫₀^∞ |f_χ(x)|² x^{1-2α} dx` for `α ∈ (3/4, 1)` (`normF_eq_counterterm`), a Laplace
transform (in `u = log x`) of the nonnegative density `|f_χ|²`. Hence for nodes `a_j ∈ (3/4, 1)` and
real weights `ξ_j`,

  `Σ_{j,k} ξ_j ξ_k 𝓒((a_j + a_k)/2) = ∫₀^∞ |f_χ(x)|² (Σ_j ξ_j x^{(1-2a_j)/2})² dx ≥ 0`.

**Proved here (no `sorry`).**

* `counterterm_pick_psd_of_grh`: the Pick matrix `𝓒((a_j + a_k)/2)` is positive semidefinite.
* `counterterm_midpoint_sq_le_of_grh`: the two-node case, `𝓒((a+b)/2)² ≤ 𝓒(a) 𝓒(b)`.
* `not_grh_of_counterterm_pick_neg`, `not_grh_of_counterterm_midpoint`: one negative value of the
  quadratic form, or one pair of nodes with `𝓒(a) 𝓒(b) < 𝓒((a+b)/2)²`, disproves GRH for `χ`.
  These are finite certificates: each involves finitely many values of `𝓒`, each a single integral
  of `|H|²` on a vertical line.

A positive semidefinite Pick matrix at finitely many nodes never proves GRH. Numerically
(`riemann_lab/s33_gram.py`), a planted off-line zero `β₀` makes the two-node form negative for nodes
straddling `α* = (1+β₀)/2`.
-/

open Complex MeasureTheory Set Filter DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The weight at a midpoint factors: `x^{1 - 2·(a+b)/2} = x^{(1-2a)/2} · x^{(1-2b)/2}` for `x > 0`. -/
lemma rpow_midpoint_weight {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x ^ (1 - 2 * ((a + b) / 2)) = x ^ ((1 - 2 * a) / 2) * x ^ ((1 - 2 * b) / 2) := by
  rw [← Real.rpow_add hx]
  congr 1
  ring

/-- **Pick positivity of the counterterm under GRH.** For nodes `a_j ∈ (3/4, 1)` and real weights
`ξ_j`, `Σ_{j,k} ξ_j ξ_k 𝓒((a_j + a_k)/2) ≥ 0`. -/
theorem counterterm_pick_psd_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) := by
  have hmid : ∀ j k, (a j + a k) / 2 ∈ Ioo (3 / 4 : ℝ) 1 := fun j k =>
    ⟨by linarith [(ha j).1, (ha k).1], by linarith [(ha j).2, (ha k).2]⟩
  set g : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 with hg
  have hint : ∀ j k, IntegrableOn (fun x : ℝ => g x * x ^ (1 - 2 * ((a j + a k) / 2))) (Ioi 0) :=
    fun j k => integrableOn_fM_of_GRH χ hχ hGRH (hmid j k)
  have hrw : ∀ j k, counterterm χ ((a j + a k) / 2) =
      ∫ x in Ioi (0:ℝ), g x * x ^ (1 - 2 * ((a j + a k) / 2)) := fun j k =>
    (normF_eq_counterterm χ hχ hGRH (hmid j k)).symm
  have hsum : ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) =
      ∫ x in Ioi (0:ℝ), ∑ j, ∑ k, ξ j * ξ k * (g x * x ^ (1 - 2 * ((a j + a k) / 2))) := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
      (hint j k).const_mul (ξ j * ξ k)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul (ξ j * ξ k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrw j k, integral_const_mul]
  rw [hsum]
  refine setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have hsq : ∑ j, ∑ k, ξ j * ξ k * (g x * x ^ (1 - 2 * ((a j + a k) / 2))) =
      g x * (∑ j, ξ j * x ^ ((1 - 2 * a j) / 2)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rpow_midpoint_weight hx]
    ring
  rw [hsq]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- **Two nodes: log-convexity at the midpoint.** Under GRH, for `a, b ∈ (3/4, 1)`,
`𝓒((a+b)/2)² ≤ 𝓒(a) 𝓒(b)`. -/
theorem counterterm_midpoint_sq_le_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {a b : ℝ} (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1) :
    counterterm χ ((a + b) / 2) ^ 2 ≤ counterterm χ a * counterterm χ b := by
  have hq : ∀ t : ℝ, 0 ≤ counterterm χ a * (t * t) + 2 * counterterm χ ((a + b) / 2) * t +
      counterterm χ b := by
    intro t
    have h := counterterm_pick_psd_of_grh χ hχ hGRH ![a, b] ![t, 1]
      (fun j => by fin_cases j <;> simp [ha, hb])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [add_self_div_two, add_self_div_two, add_comm b a] at h
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

/-- **A negative value of the Pick form disproves GRH.** -/
theorem not_grh_of_counterterm_pick_neg (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {n : ℕ}
    (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1)
    (hneg : ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) < 0) : ¬ GRH χ :=
  fun hG => absurd (counterterm_pick_psd_of_grh χ hχ hG a ξ ha) (not_le.mpr hneg)

/-- **A two-node certificate against GRH.** If `𝓒(a) 𝓒(b) < 𝓒((a+b)/2)²` for some
`a, b ∈ (3/4, 1)`, then GRH fails for `χ`. -/
theorem not_grh_of_counterterm_midpoint (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {a b : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1)
    (hlt : counterterm χ a * counterterm χ b < counterterm χ ((a + b) / 2) ^ 2) : ¬ GRH χ :=
  fun hG => absurd (counterterm_midpoint_sq_le_of_grh χ hχ hG ha hb) (not_le.mpr hlt)

end RiemannLab
