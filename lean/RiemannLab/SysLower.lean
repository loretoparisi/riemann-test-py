import RiemannLab.TowerSys
import RiemannLab.TowerLower
import RiemannLab.TowerTransfer

/-!
# Lower bounds and the weighted integral tail for a tower system

Generalises `fM_le_towerCoeff`, `integral_tail_le_of_tower` (`TowerLower.lean`) and
`integral_tail_le_tower_tail` (`TowerTransfer.lean`) from `fM χ`, `Gt χ`, `towerCoeff χ` to any
`TowerSys` `F` (`F.f`, `F.G`, `F.coeff`). Copied from `MixLower.lean`; the inputs are the
`TowerSys` fields `coeff_eq_alt`, `norm_G_succ_sub_le`, `norm_G_sub_f_le`, `norm_f_sub_le` and
continuity of `F.f` on `(0, ∞)` (`TowerSys.continuousOn_f`).

**Proved here (no `sorry`).**


* `f_le_coeff`: `|f(2m+2)| ≤ C (m+1)^{a/2} |c_m| + C (m+1)^{-1/2}(1 + log(m+1))`, `m ≥ 1`.
* `integral_tail_le_of_coeff`: `∫_{2n}^{2M} |f|² x^{1-2α} ≤ C Σ_{n ≤ m < M} |c_m|² + C n^{-a/2}`.
* `integrableOn_f_weight_Ioc`: `|f|² x^{1-2γ}` is integrable on `(a, b]`, `a > 0`.
* `integral_tail_le_coeff_tail`: if `Σ |c_m|² < ∞`, then `|f|² x^{1-2α}` is integrable on
  `(2n, ∞)` and `I_α(2n) ≤ K₃ Σ_{m ≥ n} |c_m|² + K₃ n^{-a/2}`.
-/

open MeasureTheory Set Finset Filter Topology
open scoped Nat

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- **Lower pointwise bound (unconditional).** `|f_χ(2m+2)|` is controlled by `|c_m(α)|`. -/
theorem f_le_coeff (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∃ C, ∀ m : ℕ, 1 ≤ m →
      ‖F.f (2 * m + 2)‖ ≤ C * ((m : ℝ) + 1) ^ ((2 * α - 1) / 2) * ‖F.coeff α m‖
        + C * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1)) := by
  obtain ⟨C1, hC1⟩ : ∃ C, ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    ⟨_, F.norm_G_succ_sub_le⟩
  obtain ⟨C2, hC2⟩ : ∃ C, ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    ⟨_, F.norm_G_sub_f_le⟩
  set B1 := |C1|
  set B2 := |C2|
  have hB1 : 0 ≤ B1 := abs_nonneg _
  have hB2 : 0 ≤ B2 := abs_nonneg _
  refine ⟨2 + 4 * B1 + B2, fun m hm => ?_⟩
  have ha : 0 < 2 * α - 1 := by linarith
  have ha1 : 2 * α - 1 ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hNlow := levelN_lower hα hα1 m
  set a := 2 * α - 1 with ha_def
  set y := ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := 1 + Real.log ((m : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1); linarith
  set Fv := ‖F.f (2 * m + 2)‖ with hFv
  set P := ((m : ℝ) + 1) ^ (a / 2) with hP
  set Q := ((m : ℝ) + 1) ^ (-a / 2) with hQ
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, ← Real.rpow_add hx, show a / 2 + -a / 2 = 0 by ring, Real.rpow_zero]
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 < Q := by positivity
  set v : ℕ → ℂ := fun k => F.G k - F.G (m + 1) with hv
  set r : ℝ := ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k with hr
  set S : ℂ := ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1)
    with hS
  set A : ℂ := ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k with hA
  have hsplit : S = A + ((r : ℂ) + (-1) ^ m) * F.G (m + 1) := by
    have hrc : (r : ℂ) = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k := by
      rw [hr]; push_cast; rfl
    rw [hS, hA, hrc, add_mul, ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hv]; ring
  -- the Abel part
  have habel : ‖A‖ ≤ 2 * B1 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    refine abel_alt_bound hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk) (fun k _ hk => dd_le_inv ha ha1 hk) (fun k hk _ => ?_)
      (by simp [hv])
    have e : v k - v (k + 1) = -(F.G (k + 1) - F.G k) := by simp only [hv]; ring
    rw [e, norm_neg]
    exact (hC1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have habel' : ‖A‖ ≤ 4 * B1 * L * y := by
    have h1 := rpow_le_two_mul_succ hm (p := -1 / 2) (by norm_num) (by norm_num)
    have h2 : Real.log m ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : 0 ≤ 1 + Real.log m := by have := Real.log_nonneg hm1; linarith
    have h4 : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    calc _ ≤ _ := habel
      _ ≤ 2 * B1 * L * (2 * y) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h1 h4
            (by positivity)
      _ = 4 * B1 * L * y := by ring
  -- the boundary factor has modulus at least `1`
  have hr0 : 0 ≤ (-1 : ℝ) ^ m * r :=
    (alt_partial_sum_bounds (dd a m) hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk)).1
  have hone : 1 ≤ ‖(r : ℂ) + (-1) ^ m‖ := by
    have hsq : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have e : (r : ℂ) + (-1) ^ m = ((((-1 : ℝ) ^ m * r + 1 : ℝ)) : ℂ) * (-1) ^ m := by
      push_cast
      linear_combination (-(r : ℂ)) * hsq
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow,
      mul_one, abs_of_nonneg (by linarith)]
    linarith
  have hGt : ‖F.G (m + 1)‖ ≤ ‖S‖ + ‖A‖ := by
    have h1 : ‖F.G (m + 1)‖ ≤ ‖((r : ℂ) + (-1) ^ m) * F.G (m + 1)‖ := by
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hone
    have h2 : ((r : ℂ) + (-1) ^ m) * F.G (m + 1) = S - A := by rw [hsplit]; ring
    rw [h2] at h1
    exact h1.trans ((norm_sub_le _ _).trans (le_of_eq rfl))
  -- `f_χ(2m+2)` against `G(m+1)`
  have hfG : Fv ≤ ‖F.G (m + 1)‖ + B2 * y := by
    have h := hC2 (m + 1) (by omega)
    push_cast at h
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * m + 2 by ring] at h
    have h' : Fv ≤ ‖F.G (m + 1)‖ + ‖F.G (m + 1) - F.f (2 * m + 2)‖ := by
      have := norm_sub_le (F.G (m + 1)) (F.G (m + 1) - F.f (2 * m + 2))
      simpa using this
    have h'' : C2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ B2 * y :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith
  -- `‖S‖ ≤ 2 (m+1)^{a/2} ‖c_m‖`
  have hSc : ‖S‖ ≤ 2 * P * ‖F.coeff α m‖ := by
    have hc : ‖F.coeff α m‖
        = |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| / 2 * ‖S‖ := by
      rw [TowerSys.coeff, F.coeff_eq_alt hα m, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_two]
    rw [hc]
    have hS0 := norm_nonneg S
    have h1 : Q * ‖S‖ ≤ |levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| * ‖S‖ :=
      mul_le_mul_of_nonneg_right hNlow hS0
    have h2 : P * (Q * ‖S‖) ≤ P * (|levelNorm α m * ((m ! : ℝ) / Real.Gamma (m + 2 * α))| * ‖S‖) :=
      mul_le_mul_of_nonneg_left h1 hP0
    rw [← mul_assoc, hPQ, one_mul] at h2
    linarith
  have hyL : B2 * y ≤ B2 * y * L := le_mul_of_one_le_right (by positivity) hL1
  have hc0 : 0 ≤ P * ‖F.coeff α m‖ := by positivity
  have hyL0 : 0 ≤ y * L := by positivity
  calc Fv ≤ 2 * P * ‖F.coeff α m‖ + 4 * B1 * L * y + B2 * y * L := by linarith
    _ ≤ (2 + 4 * B1 + B2) * P * ‖F.coeff α m‖ + (2 + 4 * B1 + B2) * y * L := by
        have e1 : (2 + 4 * B1 + B2) * P * ‖F.coeff α m‖
            = 2 * P * ‖F.coeff α m‖ + (4 * B1 + B2) * (P * ‖F.coeff α m‖) := by ring
        have e2 : (2 + 4 * B1 + B2) * y * L = 4 * B1 * L * y + B2 * y * L + 2 * (y * L) := by ring
        have h3 : 0 ≤ (4 * B1 + B2) * (P * ‖F.coeff α m‖) := by positivity
        rw [e1, e2]
        linarith

/-- Pointwise bound on `(2m, 2m+2]`:
`|f(x)|² x^{1-2α} ≤ (m+1)^{-a} (2 |f(2m+2)|² + 4K²/m)`. -/
private lemma sysLower_tail_pointwise_le (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) :
    ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖F.f (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have hd := hK x (2 * m + 2) (by linarith) hx2 (by linarith)
  have he0 : 0 ≤ x ^ (-1 / 2 : ℝ) := by positivity
  have he2 : (x ^ (-1 / 2 : ℝ)) ^ 2 = 1 / x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num [Real.rpow_neg_one]
  set e := x ^ (-1 / 2 : ℝ) with he
  set A := ‖F.f (2 * m + 2)‖
  have hKe : |K| * e * (2 * m + 2 - x) ≤ 2 * (|K| * e) := by
    have : 0 ≤ |K| * e := by positivity
    nlinarith
  have hD : ‖F.f x - F.f (2 * m + 2)‖ ≤ 2 * (|K| * e) := by
    refine hd.trans (le_trans ?_ hKe)
    have h0 : 0 ≤ (2 * m + 2 - x) * e := mul_nonneg (by linarith) he0
    calc K * (2 * m + 2 - x) * e = K * ((2 * m + 2 - x) * e) := by ring
      _ ≤ |K| * ((2 * m + 2 - x) * e) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have htri : ‖F.f x‖ ≤ A + 2 * (|K| * e) := by
    have := norm_sub_norm_le (F.f x) (F.f (2 * m + 2))
    linarith
  have hsq : ‖F.f x‖ ^ 2 ≤ 2 * A ^ 2 + 4 * K ^ 2 / m := by
    have h2 : ‖F.f x‖ ^ 2 ≤ (A + 2 * (|K| * e)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h3 : (A + 2 * (|K| * e)) ^ 2 ≤ 2 * A ^ 2 + 8 * K ^ 2 * e ^ 2 := by
      have : |K| ^ 2 = K ^ 2 := sq_abs K
      nlinarith [sq_nonneg (A - 2 * (|K| * e))]
    have h4 : 8 * K ^ 2 * e ^ 2 ≤ 4 * K ^ 2 / m := by
      rw [he2, show 8 * K ^ 2 * (1 / x) = 4 * K ^ 2 * (2 / x) by ring,
        show 4 * K ^ 2 / (m : ℝ) = 4 * K ^ 2 * (1 / m) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hx0 (by linarith)]
      linarith
    linarith
  have hw : x ^ (1 - 2 * α) ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by
    rw [show 1 - 2 * α = -(2 * α - 1) by ring]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hw0 : 0 ≤ x ^ (1 - 2 * α) := by positivity
  calc ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) ≤ (2 * A ^ 2 + 4 * K ^ 2 / m) * x ^ (1 - 2 * α) :=
        mul_le_mul_of_nonneg_right hsq hw0
    _ ≤ (2 * A ^ 2 + 4 * K ^ 2 / m) * ((m : ℝ) + 1) ^ (-(2 * α - 1)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Integrated form of `tail_pointwise_le` over `(2m, 2m+2]` (no integrability needed). -/
private lemma sysLower_tail_setIntegral_le (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α))
      ≤ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖F.f (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hvol : volume.real (Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) = 2 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hfin : volume (Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2)) ≠ ⊤ := measure_Ioc_lt_top.ne
  calc _ ≤ ∫ _ in Ioc (2 * (m : ℝ)) (2 * (m : ℝ) + 2),
        ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * ‖F.f (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m) := by
        refine integral_mono_of_nonneg ?_ (integrableOn_const hfin) ?_
        · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
            fun x hx => by
              have : 0 < x := by linarith [hx.1]
              show (0 : ℝ) ≤ _
              positivity)
        · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
            fun x hx => sysLower_tail_pointwise_le F hα hK hm hx)
    _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul]

/-- **Integral from the tower (unconditional).** -/
theorem integral_tail_le_of_coeff (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) :
    ∃ C, ∀ n M : ℕ, 1 ≤ n →
      (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α))
        ≤ C * (∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2) + C * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
  obtain ⟨C0, hC0⟩ := f_le_coeff F hα hα1
  obtain ⟨K0, hK0⟩ : ∃ C, ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ C * (y - x) * x ^ (-1 / 2 : ℝ) := ⟨_, F.norm_f_sub_le⟩
  set B := |C0| with hBdef
  set K := |K0| with hKdef
  have hB0 : 0 ≤ B := abs_nonneg _
  have hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ) := by
    intro x y hx hxy hy
    refine (hK0 x y hx hxy hy).trans ?_
    have h0 : 0 ≤ (y - x) * x ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    calc K0 * (y - x) * x ^ (-1 / 2 : ℝ) = K0 * ((y - x) * x ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ K * ((y - x) * x ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = _ := by ring
  have ha : 0 < 2 * α - 1 := by linarith
  set a := 2 * α - 1 with ha_def
  have ha2 : 0 < a / 2 := by positivity
  set Ka := (1 + 2 / (a / 2)) ^ 2 with hKa
  have hKa0 : 0 ≤ Ka := sq_nonneg _
  set D := 8 * B ^ 2 * Ka + 16 * K ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨8 * B ^ 2 + D * (a / 2)⁻¹, fun n M hn => ?_⟩
  set g : ℝ → ℝ := fun x => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) with hg
  set bd : ℕ → ℝ := fun m =>
    2 * (((m : ℝ) + 1) ^ (-a) * (2 * ‖F.f (2 * m + 2)‖ ^ 2 + 4 * K ^ 2 / m)) with hbd
  have hbd0 : ∀ m, 0 ≤ bd m := fun m => by simp only [hbd]; positivity
  -- step 1: the integral is at most `Σ bd m`
  have hstep : ∀ M', n ≤ M' → IntegrableOn g (Ioc (2 * (n : ℝ)) (2 * (M' : ℝ))) →
      (∫ x in Ioc (2 * (n : ℝ)) (2 * (M' : ℝ)), g x) ≤ ∑ m ∈ Ico n M', bd m := by
    intro M' hM'
    induction M', hM' using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hI
      have hj1 : 1 ≤ j := le_trans hn hj
      have hnj : 2 * (n : ℝ) ≤ 2 * (j : ℝ) := by
        have : (n : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      have hsplit : Ioc (2 * (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ))
          = Ioc (2 * (n : ℝ)) (2 * (j : ℝ)) ∪ Ioc (2 * (j : ℝ)) (2 * (j : ℝ) + 2) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hnj (by linarith)]; push_cast; ring_nf
      rw [hsplit] at hI ⊢
      rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hI.mono_set subset_union_left) (hI.mono_set subset_union_right), sum_Ico_succ_top hj]
      exact add_le_add (ih (hI.mono_set subset_union_left)) (sysLower_tail_setIntegral_le F hα hK hj1)
  have hint : (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), g x) ≤ ∑ m ∈ Ico n M, bd m := by
    by_cases hI : IntegrableOn g (Ioc (2 * (n : ℝ)) (2 * (M : ℝ)))
    · rcases le_or_gt n M with hnM | hnM
      · exact hstep M hnM hI
      · have hM : (M : ℝ) < n := by exact_mod_cast hnM
        rw [Set.Ioc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
        exact sum_nonneg fun m _ => hbd0 m
    · rw [integral_undef hI]
      exact sum_nonneg fun m _ => hbd0 m
  -- step 2: termwise bound `bd m ≤ 8 B² |c_m|² + D (m+1)^{-1-a/2}`
  have hterm : ∀ m ∈ Finset.Ico n M,
      bd m ≤ 8 * B ^ 2 * ‖F.coeff α m‖ ^ 2 + D * ((m : ℝ) + 1) ^ (-1 - a / 2) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    set t : ℝ := (m : ℝ) + 1 with ht
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    set c := ‖F.coeff α m‖ with hc
    set Fv := ‖F.f (2 * m + 2)‖ with hFv
    set z := t ^ (-a) with hz
    set P := t ^ (a / 2) with hP
    set y := t ^ (-1 / 2 : ℝ) with hy
    set L := 1 + Real.log t with hL
    set E := t ^ (-1 - a / 2) with hE
    set w := t ^ (-a - 1) with hw
    have hc0 : 0 ≤ c := norm_nonneg _
    have hF0 : 0 ≤ Fv := norm_nonneg _
    have hz0 : 0 ≤ z := by positivity
    have hP0 : 0 ≤ P := by positivity
    have hy0 : 0 ≤ y := by positivity
    have hL0 : 0 ≤ L := by have := Real.log_nonneg ht1; linarith
    have hzP : z * P ^ 2 = 1 := by
      rw [hz, hP, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      norm_num
    have hzy : z * y ^ 2 = w := by
      rw [hz, hy, hw, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    have hwE : w ≤ E := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hwL : w * L ^ 2 ≤ Ka * E := by
      have h1 := one_add_log_sq_le_rpow ha2 ht1
      have h2 : w * t ^ (a / 2) = E := by
        rw [hw, hE, ← Real.rpow_add ht0]; ring_nf
      calc w * L ^ 2 ≤ w * (Ka * t ^ (a / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Ka * E := by rw [← h2]; ring
    have hzm : z / m ≤ 2 * w := by
      have hw' : w = z / t := by rw [hw, hz]; exact Real.rpow_sub_one ht0.ne' (-a)
      rw [hw', div_le_iff₀ (by linarith), show 2 * (z / t) * m = z * (2 * m / t) by ring]
      exact le_mul_of_one_le_right hz0 (by rw [le_div_iff₀ ht0]; linarith)
    -- the pointwise lower bound, with `|C₀|`
    have hFb : Fv ≤ B * P * c + B * y * L := by
      have h : Fv ≤ C0 * P * c + C0 * y * L := hC0 m hm1
      have e1 : C0 * P * c ≤ B * P * c := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C0) (mul_nonneg hP0 hc0)
        calc C0 * P * c = C0 * (P * c) := by ring
          _ ≤ B * (P * c) := this
          _ = _ := by ring
      have e2 : C0 * y * L ≤ B * y * L := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C0) (mul_nonneg hy0 hL0)
        calc C0 * y * L = C0 * (y * L) := by ring
          _ ≤ B * (y * L) := this
          _ = _ := by ring
      linarith
    have hF2 : Fv ^ 2 ≤ 2 * B ^ 2 * P ^ 2 * c ^ 2 + 2 * B ^ 2 * y ^ 2 * L ^ 2 := by
      have h1 : Fv ^ 2 ≤ (B * P * c + B * y * L) ^ 2 := pow_le_pow_left₀ hF0 hFb 2
      nlinarith [sq_nonneg (B * P * c - B * y * L)]
    have hzF : z * Fv ^ 2 ≤ 2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E) := by
      have h1 := mul_le_mul_of_nonneg_left hF2 hz0
      have e : z * (2 * B ^ 2 * P ^ 2 * c ^ 2 + 2 * B ^ 2 * y ^ 2 * L ^ 2)
          = 2 * B ^ 2 * c ^ 2 * (z * P ^ 2) + 2 * B ^ 2 * ((z * y ^ 2) * L ^ 2) := by ring
      rw [e, hzP, hzy] at h1
      have h2 := mul_le_mul_of_nonneg_left hwL (by positivity : (0 : ℝ) ≤ 2 * B ^ 2)
      linarith
    have hbdm : bd m = 4 * (z * Fv ^ 2) + 8 * K ^ 2 * (z / m) := by
      simp only [hbd]; ring
    rw [hbdm]
    have h3 := mul_le_mul_of_nonneg_left hzm (by positivity : (0 : ℝ) ≤ 8 * K ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hwE (by positivity : (0 : ℝ) ≤ 16 * K ^ 2)
    calc 4 * (z * Fv ^ 2) + 8 * K ^ 2 * (z / m)
        ≤ 4 * (2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E)) + 8 * K ^ 2 * (2 * w) :=
          add_le_add (by linarith) h3
      _ ≤ 4 * (2 * B ^ 2 * c ^ 2 + 2 * B ^ 2 * (Ka * E)) + 16 * K ^ 2 * E := by
          have e : 8 * K ^ 2 * (2 * w) = 16 * K ^ 2 * w := by ring
          linarith
      _ = _ := by rw [hD]; ring
  -- step 3: sum the error terms
  have hsum : ∑ m ∈ Ico n M, bd m ≤ 8 * B ^ 2 * ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2
      + D * ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - a / 2) := by
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_add_distrib, mul_sum, mul_sum]
  have hE := sum_Ico_rpow_le ha2 hn M
  have hc2 : 0 ≤ ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : 0 ≤ (n : ℝ) ^ (-(a / 2)) := by positivity
  have hDa : 0 ≤ D * (a / 2)⁻¹ := by positivity
  rw [show -(2 * α - 1) / 2 = -(a / 2) by rw [ha_def]; ring]
  calc (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), g x) ≤ _ := hint
    _ ≤ _ := hsum
    _ ≤ 8 * B ^ 2 * ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 + D * ((a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hD0)
    _ ≤ _ := by
        have e : D * ((a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2))) = D * (a / 2)⁻¹ * (n : ℝ) ^ (-(a / 2)) := by
          ring
        rw [e]
        have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDa : 8 * B ^ 2 ≤ _) hc2
        have h2 := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity) : D * (a / 2)⁻¹ ≤ 8 * B ^ 2 + _) hn0
        linarith

/-- `|f|² x^{1-2γ}` is integrable on every `(a, b]` with `a > 0`. -/
lemma integrableOn_f_weight_Ioc (F : TowerSys) (γ : ℝ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * γ)) (Ioi 0) :=
    ((F.continuousOn_f).norm.pow 2).mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma sysLower_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
    (hloc : ∀ c, IntegrableOn g (Ioc a c)) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {S : ℝ}
    (hS : ∀ᶠ j in atTop, ∫ x in Ioc a (b j), g x ≤ S) :
    IntegrableOn g (Ioi a) ∧ ∫ x in Ioi a, g x ≤ S := by
  have hev : ∀ᶠ j in atTop, ∫ x in a..b j, g x ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rwa [intervalIntegral.integral_of_le hja]
  have hnorm : ∀ᶠ j in atTop, ∫ x in a..b j, ‖g x‖ ≤ S := by
    filter_upwards [hS, hb.eventually_ge_atTop a] with j hj hja
    rw [intervalIntegral.integral_of_le hja]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) hj
    exact Real.norm_of_nonneg (hg0 x hx.1)
  have hI : IntegrableOn g (Ioi a) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded S a (fun j => hloc (b j)) hb hnorm
  exact ⟨hI, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hI hb) hev⟩

/-- **Weighted integral tail from the coefficient tail (unconditional).** -/
theorem integral_tail_le_coeff_tail (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2)) :
    ∃ K₃ : ℝ, ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) ∧
        (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) ≤
          K₃ * ∑' m, ‖F.coeff α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) / 2) := by
  obtain ⟨C, hC⟩ := integral_tail_le_of_coeff F hα hα1
  refine ⟨max C 0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ ∑' m, ‖F.coeff α (m + n)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ (n : ℝ) ^ (-(2 * α - 1) / 2) := Real.rpow_nonneg hn0.le _
  refine sysLower_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_f_weight_Ioc F α (by positivity))
    (b := fun j : ℕ => 2 * (j : ℝ))
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos) ?_
  · have : 0 < x := lt_trans (by positivity) hx
    positivity
  · filter_upwards with M
    have h := hC n M hn
    have hs := sum_Ico_le_tsum_add (fun m => sq_nonneg ‖F.coeff α m‖) hsum n M
    have hs0 : 0 ≤ ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) hs0
    have h2 := mul_le_mul_of_nonneg_left hs (le_max_right C 0)
    have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) hp
    linarith

end TowerSys

end RiemannLab
