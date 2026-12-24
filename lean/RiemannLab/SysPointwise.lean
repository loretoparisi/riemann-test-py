import RiemannLab.TowerSys
import RiemannLab.TowerTail

/-!
# Pointwise bound and tail-to-integral transfer for a tower system

Generalises `towerCoeff_pointwise_of` (`TowerTail.lean`), `sum_fM_sq_le_integral_of`
(`TowerSum.lean`) and `tower_tail_le_integral_tail` (`TowerTransfer.lean`) from `fM χ`, `Gt χ`,
`towerCoeff χ` to `F.f`, `F.G`, `F.coeff α` for any `F : TowerSys`, with constants explicit in the
constant `S`. Copied from `MixPointwise.lean` (the `LaplaceMix` version); the proofs use only
the `TowerSys` fields.

**Proved here (no `sorry`).** `coeff_pointwise_of`, `coeff_pointwise`, `sum_f_sq_le_integral_of`,
`coeff_tail_le_integral_tail`.
-/

open MeasureTheory Set Finset
open scoped Nat

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- **Pointwise bound (unconditional)** for a tower system. -/
theorem coeff_pointwise_of (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {C1 C2 : ℝ} (hC1 : ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ C1 * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hC2 : ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ C2 * (k : ℝ) ^ (-1 / 2 : ℝ)) :
    ∀ m : ℕ, 1 ≤ m →
      ‖F.coeff α m‖ ≤ 3 / 2 * (2 + 4 * |C1| + 2 * |C2|) * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
        (‖F.f (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  set B1 := |C1|
  set B2 := |C2|
  have hB1 : 0 ≤ B1 := abs_nonneg _
  have hB2 : 0 ≤ B2 := abs_nonneg _
  set K := 2 + 4 * B1 + 2 * B2 with hK
  intro m hm
  have ha : 0 < 2 * α - 1 := by linarith
  have ha1 : 2 * α - 1 ≤ 1 := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a := 2 * α - 1 with ha_def
  set y := ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  set L := 1 + Real.log ((m : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1); linarith
  set Fv := ‖F.f (2 * m + 2)‖ with hFv
  have hF0 : 0 ≤ Fv := norm_nonneg _
  set v : ℕ → ℂ := fun k => F.G k - F.G (m + 1) with hv
  set r : ℝ := ∑ k ∈ Icc 1 m, dd a m k * (-1) ^ k with hr
  have hsplit : ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1)
      = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k + ((r : ℂ) + (-1) ^ m) * F.G (m + 1) := by
    have hrc : (r : ℂ) = ∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k := by
      rw [hr]; push_cast; rfl
    rw [hrc, add_mul, ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [hv]; ring
  -- the Abel part
  have habel : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤
      2 * B1 * (1 + Real.log m) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    refine abel_alt_bound hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk) (fun k _ hk => dd_le_inv ha ha1 hk) (fun k hk _ => ?_)
      (by simp [hv])
    have e : v k - v (k + 1) = -(F.G (k + 1) - F.G k) := by simp only [hv]; ring
    rw [e, norm_neg]
    exact (hC1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have habel' : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * v k‖ ≤ 4 * B1 * L * y := by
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
  -- the boundary part
  have hrabs : |r| ≤ 1 := by
    have h := abs_alt_partial_sum_le (dd a m) hm (fun k _ _ => dd_nonneg ha ha1 m k)
      (fun k _ hk => dd_mono ha ha1 hk)
    have h' := dd_le_inv ha ha1 (le_refl m)
    simp only [sub_self, zero_add, div_one] at h'
    exact h.trans h'
  have hGt : ‖F.G (m + 1)‖ ≤ Fv + B2 * y := by
    have h := hC2 (m + 1) (by omega)
    push_cast at h
    rw [show (2 : ℝ) * ((m : ℝ) + 1) = 2 * m + 2 by ring] at h
    have h' : ‖F.G (m + 1)‖ ≤ ‖F.f (2 * m + 2)‖ + ‖F.G (m + 1) - F.f (2 * m + 2)‖ := by
      have := norm_add_le (F.f (2 * m + 2)) (F.G (m + 1) - F.f (2 * m + 2))
      simpa using this
    have h'' : C2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) ≤ B2 * y :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    linarith
  have hbd : ‖((r : ℂ) + (-1) ^ m) * F.G (m + 1)‖ ≤ 2 * (Fv + B2 * y) := by
    rw [norm_mul]
    have : ‖(r : ℂ) + (-1) ^ m‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg, norm_one, one_pow]
      linarith
    exact mul_le_mul this hGt (norm_nonneg _) (by norm_num)
  have hS : ‖∑ k ∈ Icc 1 m, ((dd a m k : ℝ) : ℂ) * (-1) ^ k * F.G k + (-1) ^ m * F.G (m + 1)‖
      ≤ K * (Fv + y * L) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e1 : B2 * y ≤ B2 * y * L := le_mul_of_one_le_right (by positivity) hL1
    have e2 : 0 ≤ B1 * L * y := by positivity
    rw [hK]
    nlinarith
  rw [TowerSys.coeff, F.coeff_eq_alt hα m, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_two]
  have hN := abs_levelN_le hα hα1 hm
  have hz : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) := by positivity
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ (3 * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) / 2 * (K * (Fv + y * L)) :=
        mul_le_mul (div_le_div_of_nonneg_right hN (by norm_num)) hS (norm_nonneg _) (by positivity)
    _ = _ := by ring


/-- **Pointwise bound** with the half-moment constants `C1 = 2S`, `C2 = 4S`. -/
theorem coeff_pointwise (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1) :
    ∀ m : ℕ, 1 ≤ m →
      ‖F.coeff α m‖ ≤ (3 + 24 * F.S) * ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2) *
        (‖F.f (2 * m + 2)‖ + ((m : ℝ) + 1) ^ (-1 / 2 : ℝ) * (1 + Real.log ((m : ℝ) + 1))) := by
  intro m hm
  have h := F.coeff_pointwise_of hα hα1 F.norm_G_succ_sub_le F.norm_G_sub_f_le m hm
  have hS := F.S_nonneg
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * F.S),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * F.S),
    show 3 / 2 * (2 + 4 * (2 * F.S) + 2 * (4 * F.S)) = 3 + 24 * F.S by ring] at h

/-- Pointwise sample bound on `(2m + 2, 2m + 3]` for any `f : ℝ → ℂ` (generalises
`sample_le_pointwise`). -/
private lemma sys_sample_le_pointwise (f : ℝ → ℂ) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖f x - f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    (m : ℕ) {x : ℝ} (hx : x ∈ Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ 6 * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 < x := by linarith
  have hd := hK (2 * m + 2) x (by linarith) hx1.le (by linarith)
  have he0 : 0 < (2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have he2 : ((2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / (2 * m + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_neg_one]
  set e := (2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ) with he
  set A := ‖f x‖
  set D := ‖f (2 * m + 2) - f x‖
  have hD : D ≤ K * e := by nlinarith [mul_nonneg hK0 he0.le]
  have htri : ‖f (2 * m + 2)‖ ≤ A + D := by
    have := norm_sub_norm_le (f (2 * m + 2)) (f x)
    linarith
  have hsq : ‖f (2 * m + 2)‖ ^ 2 ≤ 2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1) := by
    have h1 : ‖f (2 * m + 2)‖ ≤ A + K * e := by linarith
    have h2 : ‖f (2 * m + 2)‖ ^ 2 ≤ (A + K * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (A + K * e) ^ 2 ≤ 2 * A ^ 2 + 2 * K ^ 2 * e ^ 2 := by
      nlinarith [sq_nonneg (A - K * e)]
    have h4 : 2 * K ^ 2 * e ^ 2 = K ^ 2 / ((m : ℝ) + 1) := by
      rw [he2]
      field_simp
    linarith
  have hu : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by positivity
  have hw : ((m : ℝ) + 1) ^ (-(2 * α - 1)) ≤ 3 * x ^ (1 - 2 * α) := by
    rw [show 1 - 2 * α = -(2 * α - 1) by ring]
    have h5 : (3 * ((m : ℝ) + 1)) ^ (-(2 * α - 1)) ≤ x ^ (-(2 * α - 1)) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
    have h6 : (3 : ℝ) ^ (-1 : ℝ) ≤ 3 ^ (-(2 * α - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h6
    nlinarith [mul_le_mul_of_nonneg_right h6 hu]
  have herr : ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) = ((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1) :=
    Real.rpow_sub_one (by positivity) _
  calc ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsq hu
    _ = 2 * A ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1)) := by ring
    _ ≤ 2 * A ^ 2 * (3 * x ^ (1 - 2 * α))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1)) := by gcongr
    _ = 6 * (A ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
        rw [herr]; ring


/-- Integrated sample bound for any `f : ℝ → ℂ` (generalises `sample_le_setIntegral`). -/
private lemma sys_sample_le_setIntegral (f : ℝ → ℂ) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖f x - f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖f x‖ ^ 2 * x ^ (1 - 2 * α))
        + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hI : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2 * x ^ (1 - 2 * α))
      (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) :=
    hint.mono_set (fun x hx => show (1 : ℝ) < x by linarith [hx.1])
  have hvol : volume.real (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hfin : volume (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) ≠ ⊤ := measure_Ioc_lt_top.ne
  calc ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      = ∫ _ in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1),
          ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2 := by
        rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1),
          (6 * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1)) :=
        setIntegral_mono_on (integrableOn_const hfin)
          (by exact (hI.const_mul 6).add (integrableOn_const hfin)) measurableSet_Ioc (fun x hx => sys_sample_le_pointwise f hα hα1 hK0 hK m hx)
    _ = 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖f x‖ ^ 2 * x ^ (1 - 2 * α))
          + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
        rw [integral_add (hI.const_mul 6) (integrableOn_const hfin), integral_const_mul,
          setIntegral_const, hvol, one_smul]


/-- **Sum to integral** for a tower system. -/
theorem sum_f_sq_le_integral_of (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) {C0 : ℝ}
    (hC0 : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ C0 * (y - x) * x ^ (-1 / 2 : ℝ)) :
    ∀ n M : ℕ, 1 ≤ n →
      ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2
        ≤ (6 + |C0| ^ 2 / (2 * α - 1)) * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α))
          + (6 + |C0| ^ 2 / (2 * α - 1)) * (n : ℝ) ^ (-(2 * α - 1)) := by
  set K := |C0| with hKdef
  have hK0 : 0 ≤ K := abs_nonneg C0
  have hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ) := by
    intro x y hx hxy hy
    have h := hC0 x y hx hxy hy
    have h1 := le_abs_self C0
    have h2 : 0 ≤ (y - x) * x ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have ha : 0 < 2 * α - 1 := by linarith
  intro n M hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Fw : ℝ → ℝ := fun x => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) with hFw
  have hFnn : ∀ x ∈ Ioi (2 * (n : ℝ)), 0 ≤ Fw x := fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hFint : IntegrableOn Fw (Ioi (2 * (n : ℝ))) := hint.mono_set (Ioi_subset_Ioi (by linarith))
  -- main term
  have hsumF : ∑ m ∈ Ico n M, ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x
      ≤ ∫ x in Ioi (2 * (n : ℝ)), Fw x := by
    refine sum_setIntegral_le measurableSet_Ioi hFint hFnn (Ico n M)
      (fun _ _ => measurableSet_Ioc)
      (pairwise_disjoint_Ioc_unit (f := fun i : ℕ => 2 * (i : ℝ) + 2) ?_ _) ?_
    · intro i j hij
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      show 2 * (i : ℝ) + 2 + 1 ≤ 2 * (j : ℝ) + 2
      linarith
    · intro i hi x hx
      have : (n : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      exact mem_Ioi.mpr (by linarith [hx.1])
  -- error term
  have hs : -(2 * α - 1) - 1 < -1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hsumE : ∑ m ∈ Ico n M, ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1)
      ≤ ∫ x in Ioi (n : ℝ), x ^ (-(2 * α - 1) - 1) := by
    refine sum_setIntegral_le measurableSet_Ioi (integrableOn_Ioi_rpow_of_lt hs hn0)
      (fun x hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _) (Ico n M)
      (fun _ _ => measurableSet_Ioc)
      (pairwise_disjoint_Ioc_unit (f := fun i : ℕ => (i : ℝ)) ?_ _) ?_
    · intro i j hij
      show (i : ℝ) + 1 ≤ j
      exact_mod_cast hij
    · intro i hi x hx
      have : (n : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      exact mem_Ioi.mpr (by linarith [hx.1])
  have hIoi : ∫ x in Ioi (n : ℝ), x ^ (-(2 * α - 1) - 1) = (n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1) := by
    rw [integral_Ioi_rpow_of_lt hs hn0, show -(2 * α - 1) - 1 + 1 = -(2 * α - 1) by ring,
      neg_div_neg_eq]
  have hterm : ∀ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2
      ≤ 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x)
        + K ^ 2 * ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have h1 := sys_sample_le_setIntegral F.f hα hα1 hint hK0 hK m
    have h2 := rpow_le_setIntegral_Ioc hs hm1
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    exact le_trans h1 (by simp only [hFw]; linarith)
  have hFpos : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), Fw x := setIntegral_nonneg measurableSet_Ioi hFnn
  have hnpos : 0 ≤ (n : ℝ) ^ (-(2 * α - 1)) := by positivity
  have hKa : 0 ≤ K ^ 2 / (2 * α - 1) := by positivity
  calc ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2
      ≤ ∑ m ∈ Ico n M, (6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x)
        + K ^ 2 * ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1)) :=
        Finset.sum_le_sum hterm
    _ = 6 * (∑ m ∈ Ico n M, ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x)
        + K ^ 2 * ∑ m ∈ Ico n M, ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 6 * (∫ x in Ioi (2 * (n : ℝ)), Fw x)
        + K ^ 2 * ((n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1)) := by
        rw [← hIoi]; gcongr
    _ ≤ (6 + K ^ 2 / (2 * α - 1)) * (∫ x in Ioi (2 * (n : ℝ)), Fw x)
        + (6 + K ^ 2 / (2 * α - 1)) * (n : ℝ) ^ (-(2 * α - 1)) := by
        have : K ^ 2 * ((n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1))
            = K ^ 2 / (2 * α - 1) * (n : ℝ) ^ (-(2 * α - 1)) := by ring
        rw [this]
        nlinarith [mul_nonneg hKa hFpos]


/-- **Tower tail from the weighted integral tail**, explicit constants
(generic version of `tower_tail_le_integral_tail`). -/
theorem coeff_tail_le_integral_tail (F : TowerSys) {α : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1)
    (hint : IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤
        2 * (3 + 24 * F.S) ^ 2 * |6 + F.S ^ 2 / (2 * α - 1)| *
            (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          2 * (3 + 24 * F.S) ^ 2 * (|6 + F.S ^ 2 / (2 * α - 1)| + 81 * (2 * α - 5 / 4)⁻¹) *
            (n : ℝ) ^ (5 / 4 - 2 * α) := by
  obtain ⟨hα0, hα1⟩ := hα
  have hC := F.coeff_pointwise (α := α) (by linarith) hα1
  set C := 3 + 24 * F.S with hCdef
  have hC3 := F.sum_f_sq_le_integral_of (α := α) (by linarith) hα1 hint F.norm_f_sub_le
  rw [abs_of_nonneg F.S_nonneg] at hC3
  set C3 := 6 + F.S ^ 2 / (2 * α - 1) with hC3def
  set δ := 2 * α - 5 / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hterm : ∀ m ∈ Finset.Ico n M, ‖F.coeff α m‖ ^ 2 ≤
      2 * C ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 +
        81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    refine sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2)) ?_ (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · rw [sq, ← Real.rpow_add hx]; congr 1; ring
    · have hy2 : (((m : ℝ) + 1) ^ (-1 / 2 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2]
      have hL := one_add_log_sq_le hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-1 : ℝ) *
          (81 * ((m : ℝ) + 1) ^ (1 / 4 : ℝ))) = 81 * ((m : ℝ) + 1) ^ (-1 - δ) := by
        rw [show ∀ A B D : ℝ, A * (B * (81 * D)) = 81 * (A * B * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        congr 2; ring
      rw [← e]
      gcongr
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hB := sum_Ico_rpow_le hδ0 hn M
  have hT0 : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 2 * (n : ℝ) < x) => by
      have : 0 < x := by linarith
      positivity
  have hA : ∑ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖F.f (2 * m + 2)‖ ^ 2 ≤
      |C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
        |C3| * (n : ℝ) ^ (-(2 * α - 1)) := by
    have h := hC3 n M hn
    have hc1 := mul_le_mul_of_nonneg_right (le_abs_self C3) hT0
    have hc2 := mul_le_mul_of_nonneg_right (le_abs_self C3)
      (Real.rpow_nonneg hn0.le (-(2 * α - 1)))
    linarith
  have hp1 : (n : ℝ) ^ (-(2 * α - 1)) ≤ (n : ℝ) ^ (5 / 4 - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp2 : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (5 / 4 - 2 * α) := by rw [hδ]; congr 1; ring
  have hint2 : |C3| * (n : ℝ) ^ (-(2 * α - 1)) ≤ |C3| * (n : ℝ) ^ (5 / 4 - 2 * α) :=
    mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  rw [hp2] at hB
  calc _ ≤ _ := hsum
    _ ≤ 2 * C ^ 2 * ((|C3| * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          |C3| * (n : ℝ) ^ (5 / 4 - 2 * α)) + 81 * (δ⁻¹ * (n : ℝ) ^ (5 / 4 - 2 * α))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hA.trans (add_le_add le_rfl hint2)) ?_) hC2
        exact mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring


end TowerSys

end RiemannLab
