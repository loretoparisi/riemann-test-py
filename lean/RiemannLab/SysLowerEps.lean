import RiemannLab.SysLower

/-!
# Weighted integral tail from the coefficient tail, error `n^{-(2α-1)+ε}`

Sharpens `TowerSys.integral_tail_le_coeff_tail` (`SysLower.lean`), whose error term is
`n^{-(2α-1)/2}` (from `one_add_log_sq_le_rpow` with exponent `(2α-1)/2`), to `n^{-(2α-1)+ε}`
for any `0 < ε < 2α - 1`.

**Proved here (no `sorry`).** `integral_tail_le_of_coeff_eps`, `integral_tail_le_coeff_tail_eps`.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- Pointwise bound on `(2m, 2m+2]`:
`|f(x)|² x^{1-2α} ≤ (m+1)^{-a} (2 |f(2m+2)|² + 4K²/m)`. -/
private lemma sysLowEps_tail_pointwise_le (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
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
private lemma sysLowEps_tail_setIntegral_le (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) {K : ℝ}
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
            fun x hx => sysLowEps_tail_pointwise_le F hα hK hm hx)
    _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul]

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma sysLowEps_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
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

/-- Finite-range version: `∫_{2n}^{2M} |f|² x^{1-2α} ≤ C Σ_{n ≤ m < M} |c_m|² + C n^{-(2α-1)+ε}`. -/
theorem integral_tail_le_of_coeff_eps (F : TowerSys) {α ε : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hε : 0 < ε) (hεα : ε < 2 * α - 1) :
    ∃ C, ∀ n M : ℕ, 1 ≤ n →
      (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α))
        ≤ C * (∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2) + C * (n : ℝ) ^ (-(2 * α - 1) + ε) := by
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
  have hδ : 0 < a - ε := by linarith
  set Ka := (1 + 2 / ε) ^ 2 with hKa
  have hKa0 : 0 ≤ Ka := sq_nonneg _
  set D := 8 * B ^ 2 * Ka + 16 * K ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨8 * B ^ 2 + D * (a - ε)⁻¹, fun n M hn => ?_⟩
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
      exact add_le_add (ih (hI.mono_set subset_union_left)) (sysLowEps_tail_setIntegral_le F hα hK hj1)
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
      bd m ≤ 8 * B ^ 2 * ‖F.coeff α m‖ ^ 2 + D * ((m : ℝ) + 1) ^ (-1 - (a - ε)) := by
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
    set E := t ^ (-1 - (a - ε)) with hE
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
      have h1 := one_add_log_sq_le_rpow hε ht1
      have h2 : w * t ^ ε = E := by
        rw [hw, hE, ← Real.rpow_add ht0]; ring_nf
      calc w * L ^ 2 ≤ w * (Ka * t ^ ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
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
      + D * ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - (a - ε)) := by
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_add_distrib, mul_sum, mul_sum]
  have hE := sum_Ico_rpow_le hδ hn M
  have hc2 : 0 ≤ ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : 0 ≤ (n : ℝ) ^ (-(a - ε)) := by positivity
  have hDa : 0 ≤ D * (a - ε)⁻¹ := by positivity
  rw [show -(2 * α - 1) + ε = -(a - ε) by rw [ha_def]; ring]
  calc (∫ x in Ioc (2 * (n : ℝ)) (2 * (M : ℝ)), g x) ≤ _ := hint
    _ ≤ _ := hsum
    _ ≤ 8 * B ^ 2 * ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 + D * ((a - ε)⁻¹ * (n : ℝ) ^ (-(a - ε))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hD0)
    _ ≤ _ := by
        have e : D * ((a - ε)⁻¹ * (n : ℝ) ^ (-(a - ε))) = D * (a - ε)⁻¹ * (n : ℝ) ^ (-(a - ε)) := by
          ring
        rw [e]
        have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDa : 8 * B ^ 2 ≤ _) hc2
        have h2 := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity) : D * (a - ε)⁻¹ ≤ 8 * B ^ 2 + _) hn0
        linarith

/-- **Weighted integral tail from the coefficient tail, error `n^{-(2α-1)+ε}`.** -/
theorem integral_tail_le_coeff_tail_eps (F : TowerSys) {α ε : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≤ 1) (hε : 0 < ε) (hεα : ε < 2 * α - 1)
    (hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2)) :
    ∃ K₃ : ℝ, ∀ n : ℕ, 1 ≤ n →
      IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi (2 * (n : ℝ))) ∧
        (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) ≤
          K₃ * ∑' m, ‖F.coeff α (m + n)‖ ^ 2 + K₃ * (n : ℝ) ^ (-(2 * α - 1) + ε) := by
  obtain ⟨C, hC⟩ := integral_tail_le_of_coeff_eps F hα hα1 hε hεα
  refine ⟨max C 0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ ∑' m, ‖F.coeff α (m + n)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ (n : ℝ) ^ (-(2 * α - 1) + ε) := Real.rpow_nonneg hn0.le _
  refine sysLowEps_Ioi_of_bound (fun x hx => ?_)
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
