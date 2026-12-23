import RiemannLab.LaplaceMix

/-!
# Increments of `G` and the Lipschitz bound for a Laplace mixture

Generalises `norm_Gt_succ_sub_le_explicit`, `norm_Gt_sub_fM_le_explicit` and
`norm_fM_sub_le_explicit` (`TowerG.lean`) from `fM χ` to any `LaplaceMix`, with constants that are
multiples of the half-moment `S = Σ ‖w_n‖ √β_n`.
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

namespace LaplaceMix

variable (F : LaplaceMix)

/-! ### Real kernel bounds -/

/-- `β e^{-xβ} ≤ √β x^{-1/2}` for `β ≥ 0`, `x > 0`. -/
private lemma mixG_beta_mul_exp_le {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    β * Real.exp (-(x * β)) ≤ Real.sqrt β * (Real.sqrt x)⁻¹ := by
  set t := Real.sqrt β with ht
  set r := Real.sqrt x with hr
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hr0 : 0 < r := Real.sqrt_pos.mpr hx
  have htt : t ^ 2 = β := Real.sq_sqrt hβ
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs0 : 0 ≤ r * t := by positivity
  have h := mul_exp_neg_sq_le hs0
  have e : β * Real.exp (-(x * β)) = t * r⁻¹ * ((r * t) * Real.exp (-((r * t) ^ 2))) := by
    rw [← htt, ← hrr, mul_pow]; field_simp
  rw [e]
  have : 0 ≤ t * r⁻¹ := by positivity
  nlinarith

/-- `x β³ e^{-xβ} ≤ √β x^{-1/2}` for `0 ≤ β ≤ 1`, `x > 0`. -/
private lemma mixG_cube_mul_exp_le {β x : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hx : 0 < x) :
    x * β ^ 3 * Real.exp (-(x * β)) ≤ Real.sqrt β * (Real.sqrt x)⁻¹ := by
  set t := Real.sqrt β with ht
  set r := Real.sqrt x with hr
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hβ1
  have hr0 : 0 < r := Real.sqrt_pos.mpr hx
  have htt : t ^ 2 = β := Real.sq_sqrt hβ
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs0 : 0 ≤ r * t := by positivity
  have h := pow_three_mul_exp_neg_sq_le hs0
  have e : x * β ^ 3 * Real.exp (-(x * β))
      = t ^ 3 * r⁻¹ * ((r * t) ^ 3 * Real.exp (-((r * t) ^ 2))) := by
    rw [← htt, ← hrr, mul_pow]; field_simp
  rw [e]
  have h3 : t ^ 3 ≤ t := by nlinarith [pow_nonneg ht0 2]
  have hri : 0 ≤ r⁻¹ := by positivity
  have : 0 ≤ t ^ 3 * r⁻¹ := by positivity
  calc t ^ 3 * r⁻¹ * ((r * t) ^ 3 * Real.exp (-((r * t) ^ 2))) ≤ t ^ 3 * r⁻¹ * 1 := by
        gcongr
    _ ≤ t * r⁻¹ := by nlinarith

/-- `|q(β)^k - e^{-2kβ}| ≤ 4 √β k^{-1/2}` for `β ∈ [0, 1]`, `k ≥ 1`. -/
private lemma mixG_abs_qOf_pow_sub_exp_le {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    |qOf β ^ k - Real.exp (-(β * (2 * k)))| ≤ 4 * (Real.sqrt β * (Real.sqrt k)⁻¹) := by
  have hq0 := qOf_nonneg hb0 hb1
  have hqe := qOf_le_exp hb0 hb1
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hkpos.le
  have hsb0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
  have hsb2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hb0
  have hqk : qOf β ^ k ≤ Real.exp (-(k * β)) := by
    rw [show -((k : ℝ) * β) = k * (-β) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 hqe k
  rcases le_or_gt β (1 / 4) with hb4 | hb4
  · set E := Real.exp (-(2 * β))
    have hE : Real.exp (-(β * (2 * k))) = E ^ k := by
      rw [show -(β * (2 * k)) = k * (-(2 * β)) by ring, Real.exp_nat_mul]
    have hEe : E ≤ Real.exp (-β) := Real.exp_le_exp.mpr (by linarith)
    have hmax : max |qOf β| |E| ≤ Real.exp (-β) := by
      rw [abs_of_nonneg hq0, abs_of_pos (Real.exp_pos _)]; exact max_le hqe hEe
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpow : max |qOf β| |E| ^ j ≤ 3 * Real.exp (-(((j + 1 : ℕ) : ℝ) * β)) := by
      refine (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax j).trans ?_
      rw [← Real.exp_nat_mul]
      have : Real.exp (j * -β) = Real.exp (-(((j + 1 : ℕ) : ℝ) * β)) * Real.exp β := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [this]
      have : Real.exp β ≤ 3 := by
        have := Real.exp_one_lt_d9
        have := Real.exp_le_exp.mpr hb1
        linarith
      nlinarith [Real.exp_pos (-(((j + 1 : ℕ) : ℝ) * β))]
    rw [hE]
    have hd := abs_qOf_sub_exp_le hb0 hb4
    have hker := mixG_cube_mul_exp_le hb0 hb1 hkpos
    have hk0 : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 ≤ Real.sqrt β * (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ := by positivity
    calc |qOf β ^ (j + 1) - E ^ (j + 1)|
        ≤ |qOf β - E| * ((j + 1 : ℕ) : ℝ) * max |qOf β| |E| ^ (j + 1 - 1) :=
          abs_pow_sub_pow_le _ _ _
      _ ≤ β ^ 3 * ((j + 1 : ℕ) : ℝ) * (3 * Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) := by
          rw [Nat.add_sub_cancel]
          gcongr
      _ = 3 * (((j + 1 : ℕ) : ℝ) * β ^ 3 * Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) := by ring
      _ ≤ _ := by linarith
  · have hE0 : 0 ≤ Real.exp (-(β * (2 * k))) := (Real.exp_pos _).le
    have hEk : Real.exp (-(β * (2 * k))) ≤ Real.exp (-(k * β)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hq0k : 0 ≤ qOf β ^ k := pow_nonneg hq0 k
    have habs : |qOf β ^ k - Real.exp (-(β * (2 * k)))| ≤ Real.exp (-(k * β)) := by
      rw [abs_le]; constructor <;> linarith
    have hk4 : Real.exp (-(k * β)) ≤ Real.exp (-((Real.sqrt k / 2) ^ 2)) :=
      Real.exp_le_exp.mpr (by rw [div_pow, hr2]; nlinarith)
    have hs := mul_exp_neg_sq_le (show 0 ≤ Real.sqrt k / 2 by positivity)
    have hsb : 1 / 2 ≤ Real.sqrt β := by nlinarith
    have e : Real.exp (-((Real.sqrt k / 2) ^ 2))
        = 2 * (Real.sqrt k)⁻¹ * (Real.sqrt k / 2 * Real.exp (-((Real.sqrt k / 2) ^ 2))) := by
      field_simp
    have hri : 0 < (Real.sqrt k)⁻¹ := inv_pos.mpr hr
    have h2 : Real.exp (-((Real.sqrt k / 2) ^ 2)) ≤ 2 * (Real.sqrt k)⁻¹ := by
      rw [e]; nlinarith
    nlinarith

/-! ### Per-term bounds -/

private lemma mixG_incr_term_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖F.w n * ((qOf (F.β n) : ℂ) ^ (k + 1) - 1) - F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)‖
      ≤ (2 * (Real.sqrt k)⁻¹) * (‖F.w n‖ * Real.sqrt (F.β n)) := by
  have hb0 := F.β_nonneg n
  have hb1 := F.β_le_one n
  have hq0 := qOf_nonneg hb0 hb1
  have hqe := qOf_le_exp hb0 hb1
  have hq1 := qOf_le_one hb0
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hc : F.w n * ((qOf (F.β n) : ℂ) ^ (k + 1) - 1) - F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)
      = F.w n * ((qOf (F.β n) ^ k * (qOf (F.β n) - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hqk : qOf (F.β n) ^ k ≤ Real.exp (-(k * F.β n)) := by
    rw [show -((k : ℝ) * F.β n) = k * (-F.β n) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 hqe k
  have hker := mixG_beta_mul_exp_le hb0 hkpos
  have habs : |qOf (F.β n) ^ k * (qOf (F.β n) - 1)|
      ≤ 2 * (Real.sqrt (F.β n) * (Real.sqrt k)⁻¹) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 k), abs_of_nonpos (by linarith)]
    have h1 := one_sub_qOf_le hb0
    have h3 : 0 ≤ 1 - qOf (F.β n) := by linarith
    calc qOf (F.β n) ^ k * -(qOf (F.β n) - 1)
        ≤ Real.exp (-(k * F.β n)) * (2 * F.β n) := by
          rw [neg_sub]; exact mul_le_mul hqk h1 h3 (Real.exp_pos _).le
      _ = 2 * (F.β n * Real.exp (-(k * F.β n))) := by ring
      _ ≤ _ := by linarith
  calc ‖F.w n‖ * |qOf (F.β n) ^ k * (qOf (F.β n) - 1)|
      ≤ ‖F.w n‖ * (2 * (Real.sqrt (F.β n) * (Real.sqrt k)⁻¹)) :=
        mul_le_mul_of_nonneg_left habs (norm_nonneg _)
    _ = _ := by ring

private lemma mixG_Gf_term_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖F.w n * ((qOf (F.β n) : ℂ) ^ k - 1) - F.w n * g (F.β n * (2 * k))‖
      ≤ (4 * (Real.sqrt k)⁻¹) * (‖F.w n‖ * Real.sqrt (F.β n)) := by
  have hc : F.w n * ((qOf (F.β n) : ℂ) ^ k - 1) - F.w n * g (F.β n * (2 * k))
      = F.w n * ((qOf (F.β n) ^ k - Real.exp (-(F.β n * (2 * k))) : ℝ) : ℂ) := by
    simp only [g]; push_cast; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs := mixG_abs_qOf_pow_sub_exp_le (F.β_nonneg n) (F.β_le_one n) hk
  calc ‖F.w n‖ * |qOf (F.β n) ^ k - Real.exp (-(F.β n * (2 * k)))|
      ≤ ‖F.w n‖ * (4 * (Real.sqrt (F.β n) * (Real.sqrt k)⁻¹)) :=
        mul_le_mul_of_nonneg_left habs (norm_nonneg _)
    _ = _ := by ring

private lemma mixG_lip_term_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    ‖F.w n * g (F.β n * x) - F.w n * g (F.β n * y)‖
      ≤ ((y - x) * (Real.sqrt x)⁻¹) * (‖F.w n‖ * Real.sqrt (F.β n)) := by
  have hb0 := F.β_nonneg n
  have hc : F.w n * g (F.β n * x) - F.w n * g (F.β n * y)
      = F.w n * ((Real.exp (-(F.β n * x)) - Real.exp (-(F.β n * y)) : ℝ) : ℂ) := by
    simp only [g]; push_cast; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hker := mixG_beta_mul_exp_le hb0 hx
  rw [mul_comm x] at hker
  have hyx : 0 ≤ y - x := by linarith
  have habs : |Real.exp (-(F.β n * x)) - Real.exp (-(F.β n * y))|
      ≤ (y - x) * (Real.sqrt (F.β n) * (Real.sqrt x)⁻¹) := by
    refine (abs_exp_sub_exp_le hb0 hxy).trans ?_
    calc F.β n * (y - x) * Real.exp (-(F.β n * x))
        = (y - x) * (F.β n * Real.exp (-(F.β n * x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker hyx
  calc ‖F.w n‖ * |Real.exp (-(F.β n * x)) - Real.exp (-(F.β n * y))|
      ≤ ‖F.w n‖ * ((y - x) * (Real.sqrt (F.β n) * (Real.sqrt x)⁻¹)) :=
        mul_le_mul_of_nonneg_left habs (norm_nonneg _)
    _ = _ := by ring

/-- `‖G(k+1) - G(k)‖ ≤ 2S k^{-1/2}` for `k ≥ 1`. -/
theorem norm_G_succ_sub_le :
    ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ (2 * F.S) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have heq : F.G (k + 1) - F.G k = ∑' n, (F.w n * ((qOf (F.β n) : ℂ) ^ (k + 1) - 1)
      - F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)) := by
    unfold G
    rw [(F.summable_G (k + 1)).of_norm.tsum_sub (F.summable_G k).of_norm]
  rw [heq, rpow_neg_half_eq (Nat.cast_nonneg k)]
  calc _ ≤ (2 * (Real.sqrt k)⁻¹) * F.S :=
        norm_tsum_le_mul F.half_moment (F.mixG_incr_term_le hk)
    _ = _ := by ring

/-- `‖G(k) - f(2k)‖ ≤ 4S k^{-1/2}` for `k ≥ 1`. -/
theorem norm_G_sub_f_le :
    ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ (4 * F.S) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have hk2 : (0:ℝ) ≤ 2 * k := by positivity
  have heq : F.G k - F.f (2 * k) = ∑' n, (F.w n * ((qOf (F.β n) : ℂ) ^ k - 1)
      - F.w n * g (F.β n * (2 * k))) := by
    unfold G f
    rw [(F.summable_G k).of_norm.tsum_sub (F.summable_f hk2)]
  rw [heq, rpow_neg_half_eq (Nat.cast_nonneg k)]
  calc _ ≤ (4 * (Real.sqrt k)⁻¹) * F.S :=
        norm_tsum_le_mul F.half_moment (F.mixG_Gf_term_le hk)
    _ = _ := by ring

/-- `‖f(x) - f(y)‖ ≤ S (y - x) x^{-1/2}` for `1 ≤ x ≤ y ≤ x + 2`. -/
theorem norm_f_sub_le :
    ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ F.S * (y - x) * x ^ (-1 / 2 : ℝ) := by
  intro x y hx hxy _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have heq : F.f x - F.f y = ∑' n, (F.w n * g (F.β n * x) - F.w n * g (F.β n * y)) := by
    unfold f
    rw [(F.summable_f hx0.le).tsum_sub (F.summable_f hy0)]
  rw [heq, rpow_neg_half_eq hx0.le]
  calc _ ≤ ((y - x) * (Real.sqrt x)⁻¹) * F.S :=
        norm_tsum_le_mul F.half_moment (F.mixG_lip_term_le hx0 hxy)
    _ = _ := by ring

end LaplaceMix

end RiemannLab
