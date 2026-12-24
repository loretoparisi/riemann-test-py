import RiemannLab.MeasMix

/-!
# Continuity of `f`, increments of `G` and the Lipschitz bound for a continuous mixture

Generalises `MixG.lean` and `LaplaceMix.continuousOn_f` to continuous mixtures with unbounded
nodes (for `u > 1`, `q(u) = (1-u)/(1+u) ∈ (-1, 0)`), with constants that are multiples of the
half-moment `H`.
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

namespace MeasMix

variable (F : MeasMix)

/-! ### Real kernel bounds -/

/-- `t e^{-t} ≤ 1`. -/
private lemma measMixG_mul_exp_neg_le (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  have h1 := Real.add_one_le_exp t
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t)]

/-- From `A² k ≤ C² u` deduce `A ≤ C √u k^{-1/2}`. -/
private lemma measMixG_le_of_sq {A C u k : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hk : 0 < k) (h : A ^ 2 * k ≤ C ^ 2 * u) : A ≤ C * (Real.sqrt u * (Real.sqrt k)⁻¹) := by
  have hsk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have h1 : A * Real.sqrt k ≤ C * Real.sqrt u := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    rw [mul_pow, mul_pow, hsk, hsu]; exact h
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hr]; exact h1

private lemma measMixG_abs_qOf_le_one {u : ℝ} (hu : 0 ≤ u) : |qOf u| ≤ 1 := by
  rw [abs_le, qOf]; constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

private lemma measMixG_abs_one_sub_qOf_le {u : ℝ} (hu : 0 ≤ u) :
    |1 - qOf u| ≤ 2 * Real.sqrt u := by
  have he : 1 - qOf u = 2 * u / (1 + u) := by
    rw [qOf]; field_simp; ring
  rw [he, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  have hs := Real.sq_sqrt hu
  have hs0 := Real.sqrt_nonneg u
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 1))]

private lemma measMixG_abs_qOf_pow_sub_one_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    |qOf u ^ k - 1| ≤ 2 * k * Real.sqrt u := by
  have h := abs_pow_sub_pow_le (qOf u) 1 k
  rw [one_pow] at h
  have hm : max |qOf u| |(1:ℝ)| ≤ 1 := max_le (measMixG_abs_qOf_le_one hu) (by simp)
  have hm0 : 0 ≤ max |qOf u| |(1:ℝ)| := le_max_of_le_right (abs_nonneg _)
  have hp : max |qOf u| |(1:ℝ)| ^ (k - 1) ≤ 1 := pow_le_one₀ hm0 hm
  have h1 : |qOf u - 1| ≤ 2 * Real.sqrt u := by
    rw [abs_sub_comm]; exact measMixG_abs_one_sub_qOf_le hu
  calc |qOf u ^ k - 1| ≤ |qOf u - 1| * k * max |qOf u| |(1:ℝ)| ^ (k - 1) := h
    _ ≤ (2 * Real.sqrt u) * k * 1 := by gcongr
    _ = _ := by ring

/-- For `u ≥ 1`: `|q(u)|^{2k} · 4k ≤ u + 1`. -/
private lemma measMixG_abs_qOf_pow_sq_le {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    (|qOf u| ^ k) ^ 2 * (4 * k) ≤ u + 1 := by
  have hu1 : 0 < u + 1 := by linarith
  have hq0 : qOf u ≤ 0 := by
    rw [qOf]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hp : |qOf u| = -(2 / (u + 1)) + 1 := by
    rw [abs_of_nonpos hq0, qOf]; field_simp; ring
  have hpe : |qOf u| ≤ Real.exp (-(2 / (u + 1))) := hp ▸ Real.add_one_le_exp _
  have hpk : |qOf u| ^ k ≤ Real.exp (-(2 / (u + 1))) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hpe k
  set t := 4 * k / (u + 1) with ht
  have he : (Real.exp (-(2 / (u + 1))) ^ k) ^ 2 = Real.exp (-t) := by
    rw [← Real.exp_nat_mul, sq, ← Real.exp_add, ht]; congr 1; field_simp; ring
  have h2 : (|qOf u| ^ k) ^ 2 ≤ Real.exp (-t) :=
    he ▸ pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) k) hpk 2
  have h3 := measMixG_mul_exp_neg_le t
  have h4 : t * (u + 1) = 4 * k := by rw [ht]; field_simp
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  calc (|qOf u| ^ k) ^ 2 * (4 * k) ≤ Real.exp (-t) * (4 * k) := by gcongr
    _ = (t * Real.exp (-t)) * (u + 1) := by rw [← h4]; ring
    _ ≤ 1 * (u + 1) := by gcongr
    _ = u + 1 := one_mul _

/-- `x β³ e^{-xβ} ≤ √β x^{-1/2}` for `0 ≤ β ≤ 1`, `x > 0`. -/
private lemma measMixG_cube_mul_exp_le {β x : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hx : 0 < x) :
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

/-- `|q(β)^k - e^{-2kβ}| ≤ 4 √β k^{-1/2}` for `β ∈ [0, 1]`, `k ≥ 1` (as in `MixG`). -/
private lemma measMixG_abs_qOf_pow_sub_exp_le_small {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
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
    have hker := measMixG_cube_mul_exp_le hb0 hb1 hkpos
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

/-- `|q(u)^k (q(u) - 1)| ≤ 2 √u k^{-1/2}` for `u > 0`, `k ≥ 1`. -/
private lemma measMixG_abs_incr_le {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    |qOf u ^ k * (qOf u - 1)| ≤ 2 * (Real.sqrt u * (Real.sqrt k)⁻¹) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  refine measMixG_le_of_sq (abs_nonneg _) (by norm_num) hu.le hkpos ?_
  rw [sq_abs, mul_pow]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hq0 := qOf_nonneg hu.le hu1
    have hqe := qOf_le_exp hu.le hu1
    have h1 := one_sub_qOf_le hu.le
    have hq1 := qOf_le_one hu.le
    have hqk : qOf u ^ k ≤ Real.exp (-(k * u)) := by
      rw [show -((k : ℝ) * u) = k * (-u) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hq0 hqe k
    have hqk2 : (qOf u ^ k) ^ 2 ≤ Real.exp (-(2 * k * u)) := by
      have : Real.exp (-(2 * k * u)) = Real.exp (-(k * u)) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [this]; exact pow_le_pow_left₀ (pow_nonneg hq0 k) hqk 2
    have hd : (qOf u - 1) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
    have h3 := measMixG_mul_exp_neg_le (2 * k * u)
    calc (qOf u ^ k) ^ 2 * (qOf u - 1) ^ 2 * k
        ≤ Real.exp (-(2 * k * u)) * (2 * u) ^ 2 * k := by gcongr
      _ = 2 * u * (2 * k * u * Real.exp (-(2 * k * u))) := by ring
      _ ≤ 2 * u * 1 := by gcongr
      _ ≤ 2 ^ 2 * u := by nlinarith
  · have h1 := measMixG_abs_qOf_pow_sq_le hu1.le k
    have hq := measMixG_abs_qOf_le_one hu.le
    have hd : (qOf u - 1) ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le] at hq ⊢; constructor <;> linarith
    have e : (qOf u ^ k) ^ 2 = (|qOf u| ^ k) ^ 2 := by rw [pow_abs, sq_abs]
    rw [e]
    calc (|qOf u| ^ k) ^ 2 * (qOf u - 1) ^ 2 * k ≤ (|qOf u| ^ k) ^ 2 * 2 ^ 2 * k := by gcongr
      _ = (|qOf u| ^ k) ^ 2 * (4 * k) := by ring
      _ ≤ u + 1 := h1
      _ ≤ 2 ^ 2 * u := by linarith

/-- `|q(u)^k - e^{-2ku}| ≤ 4 √u k^{-1/2}` for `u > 0`, `k ≥ 1`. -/
private lemma measMixG_abs_qOf_pow_sub_exp_le {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    |qOf u ^ k - Real.exp (-(u * (2 * k)))| ≤ 4 * (Real.sqrt u * (Real.sqrt k)⁻¹) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact measMixG_abs_qOf_pow_sub_exp_le_small hu.le hu1 hk
  · have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := hkpos.le
    have hA : |qOf u ^ k| ≤ 1 * (Real.sqrt u * (Real.sqrt k)⁻¹) := by
      refine measMixG_le_of_sq (abs_nonneg _) zero_le_one hu.le hkpos ?_
      rw [← pow_abs]
      have := measMixG_abs_qOf_pow_sq_le hu1.le k
      nlinarith
    have hB : Real.exp (-(u * (2 * k))) ≤ 1 * (Real.sqrt u * (Real.sqrt k)⁻¹) := by
      refine measMixG_le_of_sq (Real.exp_pos _).le zero_le_one hu.le hkpos ?_
      have h3 := measMixG_mul_exp_neg_le (4 * k * u)
      have : Real.exp (-(u * (2 * k))) ^ 2 = Real.exp (-(4 * k * u)) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [this]
      have hE := Real.exp_pos (-(4 * k * u))
      nlinarith [mul_nonneg (mul_nonneg hE.le hk0) (show (0:ℝ) ≤ 4 * u - 1 by linarith)]
    have hpos : 0 ≤ Real.sqrt u * (Real.sqrt k)⁻¹ := by positivity
    have hE0 := (Real.exp_pos (-(u * (2 * k)))).le
    have hA' := abs_le.mp hA
    rw [abs_le]; constructor <;> linarith

/-- `‖g t‖ ≤ √t` for `t ≥ 0`. -/
private lemma measMixG_norm_g_le {t : ℝ} (ht : 0 ≤ t) : ‖g t‖ ≤ Real.sqrt t := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.exp_pos (-t)
  have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  rcases le_or_gt t 1 with h | h
  · have : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr h
    nlinarith
  · have : 1 ≤ Real.sqrt t := by nlinarith
    linarith

/-! ### Integrals against `w` -/

private lemma measMixG_integrableOn {c : ℝ → ℂ} (hc : ContinuousOn c (Ioi 0)) {B : ℝ}
    (hb : ∀ u ∈ Ioi (0:ℝ), ‖c u‖ ≤ B * Real.sqrt u) :
    IntegrableOn (fun u => F.w u * c u) (Ioi 0) := by
  refine Integrable.mono' (F.half_moment.const_mul B)
    (F.meas.mul (hc.aestronglyMeasurable measurableSet_Ioi)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  rw [norm_mul]
  calc ‖F.w u‖ * ‖c u‖ ≤ ‖F.w u‖ * (B * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)
    _ = B * (‖F.w u‖ * Real.sqrt u) := by ring

private lemma measMixG_norm_sub_le {a b : ℝ → ℂ} (ha : ContinuousOn a (Ioi 0))
    (hb : ContinuousOn b (Ioi 0)) {Ba Bb B : ℝ}
    (hba : ∀ u ∈ Ioi (0:ℝ), ‖a u‖ ≤ Ba * Real.sqrt u)
    (hbb : ∀ u ∈ Ioi (0:ℝ), ‖b u‖ ≤ Bb * Real.sqrt u)
    (h : ∀ u ∈ Ioi (0:ℝ), ‖a u - b u‖ ≤ B * Real.sqrt u) :
    ‖(∫ u in Ioi (0:ℝ), F.w u * a u) - ∫ u in Ioi (0:ℝ), F.w u * b u‖ ≤ B * F.H := by
  rw [← integral_sub (F.measMixG_integrableOn ha hba) (F.measMixG_integrableOn hb hbb)]
  calc _ ≤ ∫ u in Ioi (0:ℝ), B * (‖F.w u‖ * Real.sqrt u) := by
        refine norm_integral_le_of_norm_le (F.half_moment.const_mul B) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
        rw [← mul_sub, norm_mul]
        calc ‖F.w u‖ * ‖a u - b u‖ ≤ ‖F.w u‖ * (B * Real.sqrt u) :=
              mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg _)
          _ = B * (‖F.w u‖ * Real.sqrt u) := by ring
    _ = B * F.H := by rw [integral_const_mul]; rfl

private lemma measMixG_continuousOn_qpow (k : ℕ) :
    ContinuousOn (fun u : ℝ => (qOf u : ℂ) ^ k - 1) (Ioi 0) := by
  have hq : ContinuousOn qOf (Ioi 0) := by
    unfold qOf
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun u (hu : 0 < u) => by change (1:ℝ) + u ≠ 0; positivity
  exact ((Complex.continuous_ofReal.comp_continuousOn hq).pow k).sub continuousOn_const

private lemma measMixG_continuousOn_g (x : ℝ) :
    ContinuousOn (fun u : ℝ => g (u * x)) (Ioi 0) :=
  (continuous_g.comp (continuous_id.mul continuous_const)).continuousOn

private lemma measMixG_norm_qpow_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    ‖(qOf u : ℂ) ^ k - 1‖ ≤ (2 * k) * Real.sqrt u := by
  have hc : (qOf u : ℂ) ^ k - 1 = ((qOf u ^ k - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  exact measMixG_abs_qOf_pow_sub_one_le hu k

private lemma measMixG_norm_g_mul_le {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    ‖g (u * x)‖ ≤ Real.sqrt x * Real.sqrt u := by
  calc ‖g (u * x)‖ ≤ Real.sqrt (u * x) := measMixG_norm_g_le (mul_nonneg hu hx)
    _ = _ := by rw [Real.sqrt_mul hu, mul_comm]

/-! ### The theorems -/

theorem continuousOn_f : ContinuousOn F.f (Ioi 0) := by
  intro x₀ hx₀
  have hx₀' : (0:ℝ) < x₀ := hx₀
  set X := x₀ + 1 with hX
  have hc : ContinuousOn F.f (Ioo 0 X) := by
    show ContinuousOn (fun x => ∫ u in Ioi (0:ℝ), F.w u * g (u * x)) (Ioo 0 X)
    refine continuousOn_of_dominated (F := fun x u => F.w u * g (u * x))
      (bound := fun u => Real.sqrt X * (‖F.w u‖ * Real.sqrt u)) ?_ ?_
      (F.half_moment.const_mul _) ?_
    · intro x _
      have hgm : AEStronglyMeasurable (fun u : ℝ => g (u * x)) (volume.restrict (Ioi 0)) :=
        (continuous_g.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      exact F.meas.mul hgm
    · intro x hx
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      rw [norm_mul]
      have hu0 : (0:ℝ) ≤ u := le_of_lt hu
      have h1 := measMixG_norm_g_mul_le hu0 hx.1.le
      have h2 : Real.sqrt x ≤ Real.sqrt X := Real.sqrt_le_sqrt hx.2.le
      calc ‖F.w u‖ * ‖g (u * x)‖ ≤ ‖F.w u‖ * (Real.sqrt x * Real.sqrt u) := by gcongr
        _ ≤ ‖F.w u‖ * (Real.sqrt X * Real.sqrt u) := by gcongr
        _ = _ := by ring
    · exact Filter.Eventually.of_forall fun u =>
        (continuous_const.mul
          (continuous_g.comp (continuous_const.mul continuous_id))).continuousOn
  exact (hc.continuousAt (Ioo_mem_nhds hx₀' (by linarith))).continuousWithinAt

theorem norm_G_succ_sub_le :
    ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ (2 * F.H) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [rpow_neg_half_eq hkpos.le]
  unfold G
  have h := F.measMixG_norm_sub_le (measMixG_continuousOn_qpow (k + 1))
    (measMixG_continuousOn_qpow k) (B := 2 * (Real.sqrt k)⁻¹)
    (fun u hu => measMixG_norm_qpow_le (le_of_lt hu) (k + 1))
    (fun u hu => measMixG_norm_qpow_le (le_of_lt hu) k) (fun u hu => by
      have hc : ((qOf u : ℂ) ^ (k + 1) - 1) - ((qOf u : ℂ) ^ k - 1)
          = ((qOf u ^ k * (qOf u - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 2 * (Real.sqrt u * (Real.sqrt k)⁻¹) := measMixG_abs_incr_le hu hk
        _ = _ := by ring)
  calc _ ≤ _ := h
    _ = _ := by ring

theorem norm_G_sub_f_le :
    ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ (4 * F.H) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hk2 : (0:ℝ) ≤ 2 * k := by positivity
  rw [rpow_neg_half_eq hkpos.le]
  unfold G f
  have h := F.measMixG_norm_sub_le (measMixG_continuousOn_qpow k)
    (measMixG_continuousOn_g (2 * k)) (B := 4 * (Real.sqrt k)⁻¹)
    (fun u hu => measMixG_norm_qpow_le (le_of_lt hu) k)
    (fun u hu => measMixG_norm_g_mul_le (le_of_lt hu) hk2) (fun u hu => by
      have hc : ((qOf u : ℂ) ^ k - 1) - g (u * (2 * k))
          = ((qOf u ^ k - Real.exp (-(u * (2 * k))) : ℝ) : ℂ) := by
        simp only [g]; push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 4 * (Real.sqrt u * (Real.sqrt k)⁻¹) := measMixG_abs_qOf_pow_sub_exp_le hu hk
        _ = _ := by ring)
  calc _ ≤ _ := h
    _ = _ := by ring

theorem norm_f_sub_le :
    ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ F.H * (y - x) * x ^ (-1 / 2 : ℝ) := by
  intro x y hx hxy _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  rw [rpow_neg_half_eq hx0.le]
  unfold f
  have h := F.measMixG_norm_sub_le (measMixG_continuousOn_g x)
    (measMixG_continuousOn_g y) (B := (y - x) * (Real.sqrt x)⁻¹)
    (fun u hu => measMixG_norm_g_mul_le (le_of_lt hu) hx0.le)
    (fun u hu => measMixG_norm_g_mul_le (le_of_lt hu) hy0) (fun u hu => by
      have hu0 : (0:ℝ) ≤ u := le_of_lt hu
      have hc : g (u * x) - g (u * y)
          = ((Real.exp (-(u * x)) - Real.exp (-(u * y)) : ℝ) : ℂ) := by
        simp only [g]; push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      have hker : u * Real.exp (-(u * x)) ≤ 1 * (Real.sqrt u * (Real.sqrt x)⁻¹) := by
        refine measMixG_le_of_sq (by positivity) zero_le_one hu0 hx0 ?_
        have h3 := measMixG_mul_exp_neg_le (2 * (u * x))
        have : (u * Real.exp (-(u * x))) ^ 2 = u * (u * Real.exp (-(2 * (u * x)))) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
        rw [this]
        have hE := Real.exp_pos (-(2 * (u * x)))
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) hE.le]
      have hyx : 0 ≤ y - x := by linarith
      calc _ ≤ u * (y - x) * Real.exp (-(u * x)) := abs_exp_sub_exp_le hu0 hxy
        _ = (y - x) * (u * Real.exp (-(u * x))) := by ring
        _ ≤ (y - x) * (1 * (Real.sqrt u * (Real.sqrt x)⁻¹)) :=
            mul_le_mul_of_nonneg_left hker hyx
        _ = _ := by ring)
  calc _ ≤ _ := h
    _ = _ := by ring

end MeasMix

end RiemannLab
