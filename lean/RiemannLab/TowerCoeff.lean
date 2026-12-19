import RiemannLab.TowerExact
import RiemannLab.TowerG

/-!
# Exact tower coefficients of `f_χ` (lemmas L2–L3 of the step-3 tower route)

Let `a = 2α - 1 > 0` and `c_m = ∫₀^∞ ψ_m(x) f_χ(x) x^{1-2α} dx` (`towerCoeff`), where
`ψ_m(x) = K_m x^{a} e^{-x} λ_m(2x)` and `f_χ = Σ_n coef_n (e^{-x/n²} - 1) - C_χ (e^{-x} - 1)`.
On `x > 0` the weights cancel, so `c_m` is `K_m` times the integral of `e^{-x} λ_m(2x) f_χ(x)`.
Each exponential term integrates in closed form (`lag_exp_integral`, L1):

  `∫₀^∞ e^{-x} λ_m(2x) (e^{-βx} - 1) dx = (m!/Γ(m+a+1))/2 · (D_m(q(β)) - D_m(1))`,

with `q(β) = (1-β)/(1+β)` (`qOf`). Summation by parts (`Dm_sub_eq`, L3) then gives the alternating
formula in terms of the discrete twin `G(k)` (`Gt`) of `f_χ(2k)`.

**Proved here (no `sorry`, unconditional, any Dirichlet character `χ`).**

* `integral_lagExpErr`: the closed form above, for `β ≥ 0`.
* `towerCoeff_eq_tsum_integral` (L2): `c_m = K_m (Σ_n coef_n J(1/n²) - C_χ J(1))`, `J` the kernel
  integral above. The series and the integral are swapped with
  `hasSum_integral_of_summable_integral_norm`, dominating term `n` by
  `‖coef_n‖ n^{-2} · x e^{-x} |λ_m(2x)|` (from `|e^{-t} - 1| ≤ t`); the `C_χ` term rides along as
  an extra summand at `n = 0`, so no separate integrability of `f_χ` is needed.
* `tsum_Dm_sub_eq`: L3 summed against `coef_n`, swapping the finite sum over `k` with the series
  over `n` (summability from `Gt_summable`).
* `towerCoeff_eq_alt`: `c_m = (K_m m!/Γ(m+2α)/2) (Σ_{k=1}^m d_k (-1)^k G(k) + (-1)^m G(m+1))`,
  with `d_k = b_{m-k} - b_{m-k+1}` (`dd`).

At `α = 1` (`a = 1`) every `d_k` vanishes and `c_m = (N_m/2)(-1)^m G(m+1)`. Numerically the
identity agrees with direct quadrature to about `1e-14` (step-3 route notes).
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### Laplace integrals of `λ_m(2x)` -/

lemma integrableOn_exp_mul_lag (a : ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * lag a m (2 * x)) (Ioi 0) := by
  simp_rw [exp_mul_lag_eq]
  exact integrable_finsetSum _ fun j _ => (integrableOn_pow_mul_exp_neg_mul j hs).const_mul _

lemma integrableOn_mul_exp_mul_lag (a : ℝ) (m : ℕ) :
    IntegrableOn (fun x : ℝ => x * (Real.exp (-x) * lag a m (2 * x))) (Ioi 0) := by
  have h : ∀ x : ℝ, x * (Real.exp (-x) * lag a m (2 * x))
      = ∑ j ∈ range (m + 1), lagC a m j * 2 ^ j * (x ^ (j + 1) * Real.exp (-(1 * x))) := by
    intro x
    rw [show -x = -(1 * x) by ring, exp_mul_lag_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  exact integrable_finsetSum _ fun j _ =>
    (integrableOn_pow_mul_exp_neg_mul (j + 1) one_pos).const_mul _

/-! ### The kernel against one exponential term -/

/-- `e^{-x} λ_m(2x) (e^{-βx} - 1)`, the Laguerre kernel against one exponential term. -/
def lagExpErr (a : ℝ) (m : ℕ) (β x : ℝ) : ℝ :=
  Real.exp (-x) * lag a m (2 * x) * (Real.exp (-(β * x)) - 1)

lemma lagExpErr_eq (a : ℝ) (m : ℕ) (β x : ℝ) :
    lagExpErr a m β x
      = Real.exp (-((1 + β) * x)) * lag a m (2 * x) - Real.exp (-(1 * x)) * lag a m (2 * x) := by
  have : Real.exp (-((1 + β) * x)) = Real.exp (-x) * Real.exp (-(β * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [lagExpErr, this, one_mul]; ring

lemma integrableOn_lagExpErr (a : ℝ) (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (lagExpErr a m β) (Ioi 0) := by
  have h := (integrableOn_exp_mul_lag a m (by linarith : (0:ℝ) < 1 + β)).sub
    (integrableOn_exp_mul_lag a m one_pos)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, lagExpErr_eq]

lemma integral_lagExpErr {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (m : ℕ) :
    ∫ x in Ioi (0:ℝ), lagExpErr a m β x
      = (m ! / Real.Gamma (m + a + 1)) / 2 * (Dm a m (qOf β) - Dm a m 1) := by
  have hs : (0:ℝ) < 1 + β := by linarith
  simp_rw [lagExpErr_eq]
  rw [integral_sub (integrableOn_exp_mul_lag a m hs) (integrableOn_exp_mul_lag a m one_pos),
    lag_exp_integral ha hs, lag_exp_integral ha one_pos]
  have hq : 2 / (1 + β) - 1 = qOf β := by rw [qOf]; field_simp; ring
  rw [hq, Dm, Dm, qOf]
  norm_num
  field_simp
  ring

lemma abs_lagExpErr_le (a : ℝ) (m : ℕ) {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    |lagExpErr a m β x| ≤ β * ‖x * (Real.exp (-x) * lag a m (2 * x))‖ := by
  have ht : 0 ≤ β * x := mul_nonneg hβ hx.le
  have h1 : |Real.exp (-(β * x)) - 1| ≤ β * x := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)])]
    linarith [Real.add_one_le_exp (-(β * x))]
  rw [lagExpErr, abs_mul _ (Real.exp _ - 1), Real.norm_eq_abs, abs_mul x, abs_of_pos hx]
  have := abs_nonneg (Real.exp (-x) * lag a m (2 * x))
  calc |Real.exp (-x) * lag a m (2 * x)| * |Real.exp (-(β * x)) - 1|
      ≤ |Real.exp (-x) * lag a m (2 * x)| * (β * x) := mul_le_mul_of_nonneg_left h1 this
    _ = β * (x * |Real.exp (-x) * lag a m (2 * x)|) := by ring

/-! ### L2: swapping the series and the integral -/

/-- The integrand of `c_m` against `f_χ`, for `x > 0`, as a series of kernel terms. -/
lemma towerCoeff_integrand_eq (χ : DirichletCharacter ℂ N) (α : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (levelFun α m x : ℂ) * fM χ x * ((x ^ (1 - 2 * α) : ℝ) : ℂ)
      = (levelNorm α m : ℂ) * (∑' n, coef χ n * (lagExpErr (2 * α - 1) m (b n) x : ℂ)
          - Cχ χ * (lagExpErr (2 * α - 1) m 1 x : ℂ)) := by
  set ψ := Real.exp (-x) * lag (2 * α - 1) m (2 * x) with hψ
  have hp : x ^ (2 * α - 1) * x ^ (1 - 2 * α) = 1 := by
    rw [← Real.rpow_add hx]; ring_nf; exact Real.rpow_zero x
  have hlev : levelFun α m x * x ^ (1 - 2 * α) = levelNorm α m * ψ := by
    rw [levelFun, hψ]
    calc _ = levelNorm α m * (Real.exp (-x) * lag (2 * α - 1) m (2 * x))
          * (x ^ (2 * α - 1) * x ^ (1 - 2 * α)) := by ring
      _ = _ := by rw [hp, mul_one]
  have ht : ∑' n, coef χ n * (lagExpErr (2 * α - 1) m (b n) x : ℂ)
      = (ψ : ℂ) * ∑' n, coef χ n * g (b n * x) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [lagExpErr, g, hψ]; push_cast; ring
  have h1 : (lagExpErr (2 * α - 1) m 1 x : ℂ) = (ψ : ℂ) * g x := by
    simp only [lagExpErr, g, hψ, one_mul]; push_cast; ring
  rw [ht, h1, fM, Mt]
  calc _ = ((levelFun α m x * x ^ (1 - 2 * α) : ℝ) : ℂ)
        * ((∑' n, coef χ n * g (b n * x)) - Cχ χ * g x) := by push_cast; ring
    _ = _ := by rw [hlev]; push_cast; ring

/-- **L2.** `c_m = K_m (Σ_n coef_n J(b_n) - C_χ J(1))` with `J(β) = ∫ e^{-x} λ_m(2x)(e^{-βx} - 1)`. -/
lemma towerCoeff_eq_tsum_integral (χ : DirichletCharacter ℂ N) (α : ℝ) (m : ℕ) :
    towerCoeff χ α m
      = (levelNorm α m : ℂ) * (∑' n, coef χ n *
            ((∫ x in Ioi (0:ℝ), lagExpErr (2 * α - 1) m (b n) x : ℝ) : ℂ)
          - Cχ χ * ((∫ x in Ioi (0:ℝ), lagExpErr (2 * α - 1) m 1 x : ℝ) : ℂ)) := by
  set a := 2 * α - 1
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℂ, F = fun n x => coef χ n * (lagExpErr a m (b n) x : ℂ)
      + (if n = 0 then -Cχ χ else 0) * (lagExpErr a m 1 x : ℂ) := ⟨_, rfl⟩
  have hb : ∀ n, 0 ≤ b n := fun n => by unfold b; positivity
  have hInt : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rw [hF]
    exact ((integrableOn_lagExpErr a m (hb n)).ofReal.const_mul _).add
      ((integrableOn_lagExpErr a m zero_le_one).ofReal.const_mul _)
  have hIF : ∀ n, ∫ x in Ioi (0:ℝ), F n x
      = coef χ n * ((∫ x in Ioi (0:ℝ), lagExpErr a m (b n) x : ℝ) : ℂ)
        + (if n = 0 then -Cχ χ else 0) * ((∫ x in Ioi (0:ℝ), lagExpErr a m 1 x : ℝ) : ℂ) := by
    intro n
    have i1 : Integrable (fun x => coef χ n * (lagExpErr a m (b n) x : ℂ))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_lagExpErr a m (hb n)).ofReal.const_mul _
    have i2 : Integrable (fun x => (if n = 0 then -Cχ χ else 0) * (lagExpErr a m 1 x : ℂ))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_lagExpErr a m zero_le_one).ofReal.const_mul _
    subst hF
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]
  set C := ∫ x in Ioi (0:ℝ), ‖x * (Real.exp (-x) * lag a m (2 * x))‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ n, ∫ x in Ioi (0:ℝ), ‖F (n + 1) x‖ ≤ C * b (n + 1) := by
    intro n
    have hcoef : ‖coef χ (n + 1)‖ ≤ 1 :=
      (norm_coef_le χ (n + 1)).trans (inv_le_one_of_one_le₀ (by simp))
    calc ∫ x in Ioi (0:ℝ), ‖F (n + 1) x‖
        ≤ ∫ x in Ioi (0:ℝ), ‖coef χ (n + 1)‖ * b (n + 1) *
            ‖x * (Real.exp (-x) * lag a m (2 * x))‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrableOn_mul_exp_mul_lag a m).norm.const_mul _) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
            fun x hx => ?_)
          simp only [hF, Nat.succ_ne_zero, ite_false, zero_mul, add_zero,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using abs_lagExpErr_le a m (hb (n + 1)) hx)
            (norm_nonneg _)
      _ = ‖coef χ (n + 1)‖ * b (n + 1) * C := integral_const_mul _ _
      _ ≤ C * b (n + 1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) (mul_nonneg (hb (n + 1)) hC)]
  have hSum : Summable fun n => ∫ x in Ioi (0:ℝ), ‖F n x‖ := by
    refine (summable_nat_add_iff 1).mp ?_
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
      (((summable_nat_add_iff 1).mpr summable_b).mul_left C)
  have hHas := hasSum_integral_of_summable_integral_norm hInt hSum
  have hpt : ∀ x ∈ Ioi (0:ℝ), ∑' n, F n x
      = ∑' n, coef χ n * (lagExpErr a m (b n) x : ℂ) - Cχ χ * (lagExpErr a m 1 x : ℂ) := by
    intro x hx
    have hs1 : Summable fun n => coef χ n * (lagExpErr a m (b n) x : ℂ) := by
      refine ((summable_Mt_terms χ hx).mul_left
        ((Real.exp (-x) * lag a m (2 * x) : ℝ) : ℂ)).congr fun n => ?_
      simp only [lagExpErr, g]; push_cast; ring
    have hs2 : Summable fun n : ℕ => (if n = 0 then -Cχ χ else 0) * (lagExpErr a m 1 x : ℂ) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
    rw [hF, Summable.tsum_add hs1 hs2]
    simp [sub_eq_add_neg]
  have h1 : towerCoeff χ α m = (levelNorm α m : ℂ) * ∫ x in Ioi (0:ℝ), ∑' n, F n x := by
    rw [towerCoeff, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [towerCoeff_integrand_eq χ α m hx, hpt x hx]
  have hsB : Summable fun n : ℕ => (if n = 0 then -Cχ χ else 0)
      * ((∫ x in Ioi (0:ℝ), lagExpErr a m 1 x : ℝ) : ℂ) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  have hsA : Summable fun n => coef χ n * ((∫ x in Ioi (0:ℝ), lagExpErr a m (b n) x : ℝ) : ℂ) :=
    (hHas.summable.sub hsB).congr fun n => by rw [hIF]; ring
  rw [h1, ← hHas.tsum_eq]
  simp_rw [hIF]
  rw [Summable.tsum_add hsA hsB, tsum_mul_right, tsum_ite_eq]
  ring

/-! ### L3 against the series, and the exact formula -/

/-- `D_m(q) - D_m(1)` as a complex polynomial in `q` (L3, cast to `ℂ`). -/
lemma Dm_sub_eq_complex {a : ℝ} (ha : 0 < a) (m : ℕ) (q : ℝ) :
    ((Dm a m q - Dm a m 1 : ℝ) : ℂ)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * ((q : ℂ) ^ k - 1)
        + (-1) ^ m * ((q : ℂ) ^ (m + 1) - 1) := by
  rw [Dm_sub_eq ha]; push_cast; ring

/-- **L3 summed against `coef`.** Swapping the finite sum over `k` with the series over `n`. -/
lemma tsum_Dm_sub_eq (χ : DirichletCharacter ℂ N) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∑' n, coef χ n * ((Dm a m (qOf (b n)) - Dm a m 1 : ℝ) : ℂ)
        - Cχ χ * ((Dm a m (qOf 1) - Dm a m 1 : ℝ) : ℂ)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * Gt χ k + (-1) ^ m * Gt χ (m + 1) := by
  have hs : ∀ k, Summable fun n => coef χ n * ((qOf (b n) : ℂ) ^ k - 1) :=
    fun k => (Gt_summable χ k).of_norm
  simp_rw [Dm_sub_eq_complex ha]
  have hterm : ∀ n, coef χ n * (∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k
        * ((qOf (b n) : ℂ) ^ k - 1) + (-1) ^ m * ((qOf (b n) : ℂ) ^ (m + 1) - 1))
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * (coef χ n * ((qOf (b n) : ℂ) ^ k - 1))
        + (-1) ^ m * (coef χ n * ((qOf (b n) : ℂ) ^ (m + 1) - 1)) := by
    intro n
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  simp_rw [hterm]
  rw [Summable.tsum_add (summable_sum fun k _ => (hs k).mul_left _) ((hs (m + 1)).mul_left _),
    Summable.tsum_finsetSum fun k _ => (hs k).mul_left _, tsum_mul_left]
  simp_rw [tsum_mul_left]
  simp only [Gt]
  rw [mul_add (Cχ χ), Finset.mul_sum]
  have hc : ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k
        * (∑' n, coef χ n * ((qOf (b n) : ℂ) ^ k - 1) - Cχ χ * ((qOf 1 : ℂ) ^ k - 1))
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * ∑' n, coef χ n * ((qOf (b n) : ℂ) ^ k - 1)
        - ∑ k ∈ Icc 1 m, Cχ χ * (((dd a m k : ℝ) : ℂ) * (-1) ^ k * ((qOf 1 : ℂ) ^ k - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hc]
  ring

/-- **Exact tower coefficients.** `c_m = (N_m/2)(Σ_{k=1}^m dd_k (-1)^k G(k) + (-1)^m G(m+1))`. -/
theorem towerCoeff_eq_alt (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (m : ℕ) :
    towerCoeff χ α m
      = ((levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α)) / 2 : ℝ) : ℂ) *
          (∑ k ∈ Icc 1 m, ((dd (2 * α - 1) m k : ℝ) : ℂ) * (-1) ^ k * Gt χ k
            + (-1) ^ m * Gt χ (m + 1)) := by
  have ha : 0 < 2 * α - 1 := by linarith
  have hb : ∀ n, 0 ≤ b n := fun n => by unfold b; positivity
  have hG : (m : ℝ) + (2 * α - 1) + 1 = m + 2 * α := by ring
  rw [towerCoeff_eq_tsum_integral, ← tsum_Dm_sub_eq χ ha m]
  simp_rw [integral_lagExpErr ha (hb _), integral_lagExpErr ha zero_le_one, hG]
  have ht : ∑' n, coef χ n * (((m ! : ℝ) / Real.Gamma (m + 2 * α) / 2
        * (Dm (2 * α - 1) m (qOf (b n)) - Dm (2 * α - 1) m 1) : ℝ) : ℂ)
      = (((m ! : ℝ) / Real.Gamma (m + 2 * α) / 2 : ℝ) : ℂ)
        * ∑' n, coef χ n * ((Dm (2 * α - 1) m (qOf (b n)) - Dm (2 * α - 1) m 1 : ℝ) : ℂ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by push_cast; ring
  rw [ht]
  push_cast
  ring

end RiemannLab
