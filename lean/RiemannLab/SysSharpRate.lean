import RiemannLab.SysSharp

/-!
# Sharp transfer and tail rate from `O(1/k)` bounds on the discrete twin

With `TowerSys.coeff_pointwise_sharp` (`SysSharp.lean`) and a Lipschitz bound
`‖f x - f y‖ ≤ C₀ (y - x) x^{-1}` on `[1, ∞)` (sharper than the `TowerSys` field
`norm_f_sub_le`, whose `x^{-1/2}` would leave an `n^{1-2α}` error from sampling `f` at
`2m + 2`), each term's error is
`(m+1)^{-(2α-1)-2}(1 + log(m+1))² ≤ C_ε (m+1)^{-2α-1+ε}`, so the transfer error is `n^{ε-2α}`
(`coeff_tail_le_integral_tail_sharp`, as `SysUpperEps.coeff_tail_le_integral_tail_eps`), and with
`ε = 2 - 2σ` the rate `n^{2-2α-2σ}` follows from a dyadic mean-square bound for `1 - α < σ < 1`
(`coeff_tail_rate_sharp`, as `SysRateHalf.coeff_tail_rate_of_mean_square_half`).

**Proved here (no `sorry`).** `TowerSys.coeff_tail_le_integral_tail_sharp`,
`TowerSys.coeff_tail_rate_sharp`.
-/

open MeasureTheory Set Finset Filter Topology

noncomputable section

namespace RiemannLab

namespace TowerSys

/-- Pointwise sample bound on `(2m + 2, 2m + 3]` with an `x^{-1}` Lipschitz bound. -/
private lemma sysSR_sample_le_pointwise (f : ℝ → ℂ) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖f x - f y‖ ≤ K * (y - x) * x ^ (-1 : ℝ))
    (m : ℕ) {x : ℝ} (hx : x ∈ Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ 6 * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 < x := by linarith
  have hd := hK (2 * m + 2) x (by linarith) hx1.le (by linarith)
  rw [Real.rpow_neg_one] at hd
  have he0 : 0 < (2 * (m : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
  set e := (2 * (m : ℝ) + 2)⁻¹ with he
  set A := ‖f x‖
  set D := ‖f (2 * m + 2) - f x‖
  have hD : D ≤ K * e := by nlinarith [mul_nonneg hK0 he0.le]
  have htri : ‖f (2 * m + 2)‖ ≤ A + D := by
    have := norm_sub_norm_le (f (2 * m + 2)) (f x)
    linarith
  have hsq : ‖f (2 * m + 2)‖ ^ 2 ≤ 2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    have h1 : ‖f (2 * m + 2)‖ ≤ A + K * e := by linarith
    have h2 : ‖f (2 * m + 2)‖ ^ 2 ≤ (A + K * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (A + K * e) ^ 2 ≤ 2 * A ^ 2 + 2 * K ^ 2 * e ^ 2 := by
      nlinarith [sq_nonneg (A - K * e)]
    have h4 : 2 * K ^ 2 * e ^ 2 ≤ K ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      rw [he, show 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) by ring]
      have hp : 0 < (m : ℝ) + 1 := by linarith
      rw [inv_pow, mul_pow, div_eq_mul_inv]
      have : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [this, mul_inv]
      have hk := sq_nonneg K
      have hi : 0 ≤ (((m : ℝ) + 1) ^ 2)⁻¹ := by positivity
      nlinarith [mul_nonneg hk hi]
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
  have herr : ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) =
      ((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1) ^ 2 := by
    rw [Real.rpow_sub (by positivity), Real.rpow_two]
  calc ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hu
    _ = 2 * A ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1) ^ 2) := by ring
    _ ≤ 2 * A ^ 2 * (3 * x ^ (1 - 2 * α))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1) ^ 2) := by gcongr
    _ = 6 * (A ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) := by
        rw [herr]; ring

/-- Integrated sample bound with an `x^{-1}` Lipschitz bound. -/
private lemma sysSR_sample_le_setIntegral (f : ℝ → ℂ) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖f x - f y‖ ≤ K * (y - x) * x ^ (-1 : ℝ))
    (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖f (2 * m + 2)‖ ^ 2
      ≤ 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖f x‖ ^ 2 * x ^ (1 - 2 * α))
        + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) := by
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
          (6 * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2)) :=
        setIntegral_mono_on (integrableOn_const hfin)
          (by exact (hI.const_mul 6).add (integrableOn_const hfin)) measurableSet_Ioc
          (fun x hx => sysSR_sample_le_pointwise f hα hα1 hK0 hK m hx)
    _ = 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖f x‖ ^ 2 * x ^ (1 - 2 * α))
          + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) := by
        rw [integral_add (hI.const_mul 6) (integrableOn_const hfin), integral_const_mul,
          setIntegral_const, hvol, one_smul]

/-- Local copy of `one_add_log_sq_le_rpow`. -/
private lemma sysSR_one_add_log_sq_le_rpow {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 1 ≤ y) :
    (1 + Real.log y) ^ 2 ≤ (1 + 2 / ε) ^ 2 * y ^ ε := by
  have hy0 : 0 < y := by linarith
  have hl := Real.log_le_rpow_div hy0.le (by positivity : (0 : ℝ) < ε / 2)
  have hl0 := Real.log_nonneg hy
  have h1 : (1 : ℝ) ≤ y ^ (ε / 2) := Real.one_le_rpow hy (by positivity)
  have h2 : 1 + Real.log y ≤ (1 + 2 / ε) * y ^ (ε / 2) := by
    have e : y ^ (ε / 2) / (ε / 2) = 2 / ε * y ^ (ε / 2) := by field_simp
    rw [e] at hl
    nlinarith
  have h3 : y ^ ε = y ^ (ε / 2) * y ^ (ε / 2) := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [h3]
  have h4 : 0 ≤ 1 + Real.log y := by linarith
  calc (1 + Real.log y) ^ 2 ≤ ((1 + 2 / ε) * y ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ h4 h2 2
    _ = _ := by ring

/-- `|F.f|²` is integrable on every `(a, b]` with `a > 0`. -/
private lemma sysSR_integrableOn_sq_Ioc (F : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2) (Ioc a b) :=
  (integrableOn_f_weight_Ioc F (1 / 2) (b := b) ha).congr_fun
    (fun x _ => by norm_num) measurableSet_Ioc

/-- A nonnegative function, locally integrable on `(a, ∞)`, whose integrals over `(a, b_j]` are
eventually bounded by `S` along `b_j → ∞`, is integrable on `(a, ∞)` with integral `≤ S`. -/
private lemma sysSR_Ioi_of_bound {g : ℝ → ℝ} {a : ℝ} (hg0 : ∀ x, a < x → 0 ≤ g x)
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

/-- From a dyadic mean-square bound: the weighted tail `∫_{X₀}^∞ |f|² x^{1-2α}` is finite and
`≤ B' X₀^{2-2α-2σ}` for `X₀ ≥ 1`, provided `2 - 2α - 2σ < 0`. -/
private lemma sysSR_weighted_tail (F : TowerSys) {α σ B : ℝ}
    (hq : 2 - 2 * α - 2 * σ < 0) (hB : 0 ≤ B) (hα : 1 / 2 ≤ α)
    (hms : ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ X₀ : ℝ, 1 ≤ X₀ →
      IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X₀) ∧
        (∫ x in Ioi X₀, ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) ≤ B' * X₀ ^ (2 - 2 * α - 2 * σ) := by
  set q := 2 - 2 * α - 2 * σ with hqdef
  set r := (2 : ℝ) ^ q with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  set g : ℝ → ℝ := fun x => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) with hg
  have hblock : ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), g x ≤ B * X ^ q := by
    intro X hX
    have hX0 : 0 < X := by linarith
    have hI := sysSR_integrableOn_sq_Ioc F (b := 2 * X) hX0
    have hle := hms X hX
    calc ∫ x in Ioc X (2 * X), g x ≤ ∫ x in Ioc X (2 * X), X ^ (1 - 2 * α) * ‖F.f x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_f_weight_Ioc F α hX0) (hI.const_mul _)
            measurableSet_Ioc fun x hx => ?_
          have hw : x ^ (1 - 2 * α) ≤ X ^ (1 - 2 * α) :=
            Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
          simp only [hg]
          rw [mul_comm (X ^ (1 - 2 * α))]
          exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = X ^ (1 - 2 * α) * ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 := integral_const_mul _ _
      _ ≤ X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hX0.le _)
      _ = B * X ^ q := by
          rw [show X ^ (1 - 2 * α) * (B * X ^ (1 - 2 * σ)) =
            B * (X ^ (1 - 2 * α) * X ^ (1 - 2 * σ)) by ring, ← Real.rpow_add hX0]
          congr 2; rw [hqdef]; ring
  refine ⟨B * (1 - r)⁻¹, mul_nonneg hB (inv_nonneg.mpr (by linarith)), fun X₀ hX₀ => ?_⟩
  have hX₀0 : 0 < X₀ := by linarith
  have hXq : 0 ≤ X₀ ^ q := Real.rpow_nonneg hX₀0.le _
  have key : ∀ j : ℕ, ∫ x in Ioc X₀ (X₀ * 2 ^ j), g x ≤
      ∑ k ∈ range j, B * X₀ ^ q * r ^ k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hXj : 1 ≤ X₀ * 2 ^ j := by nlinarith
      have hle : X₀ ≤ X₀ * 2 ^ j := by nlinarith
      have hsplit : Ioc X₀ (X₀ * 2 ^ (j + 1)) = Ioc X₀ (X₀ * 2 ^ j) ∪
          Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hle (by linarith)]; congr 1; ring
      rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_f_weight_Ioc F α hX₀0)
        (integrableOn_f_weight_Ioc F α (by linarith)), sum_range_succ]
      have hb := hblock _ hXj
      have e : (X₀ * 2 ^ j) ^ q = X₀ ^ q * r ^ j := by
        rw [Real.mul_rpow hX₀0.le (by positivity), hr, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          mul_comm (j : ℝ) q]
      rw [e] at hb
      have : B * (X₀ ^ q * r ^ j) = B * X₀ ^ q * r ^ j := by ring
      linarith
  have hgeom : ∀ j : ℕ, ∑ k ∈ range j, B * X₀ ^ q * r ^ k ≤ B * (1 - r)⁻¹ * X₀ ^ q := by
    intro j
    rw [← mul_sum, ← tsum_geometric_of_lt_one hr0 hr1,
      show B * (∑' k, r ^ k) * X₀ ^ q = B * X₀ ^ q * ∑' k, r ^ k by ring]
    exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _
      fun i _ => pow_nonneg hr0 i) (mul_nonneg hB hXq)
  refine sysSR_Ioi_of_bound (fun x hx => ?_)
    (fun c => integrableOn_f_weight_Ioc F α hX₀0) (b := fun j : ℕ => X₀ * 2 ^ j)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hX₀0) ?_
  · have : 0 < x := lt_trans hX₀0 hx
    positivity
  · filter_upwards with j
    exact (key j).trans (hgeom j)

/-- **Tail-to-integral transfer with error `n^{ε-2α}`**, `0 < ε < 2α`. -/
theorem coeff_tail_le_integral_tail_sharp (F : TowerSys) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {C1 C2 : ℝ} (hC1 : ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ C1 * (k : ℝ) ^ (-1 : ℝ))
    (hC2 : ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ C2 * (k : ℝ) ^ (-1 : ℝ))
    {C0 : ℝ} (hf : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ C0 * (y - x) * x ^ (-1 : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hεα : ε < 2 * α)
    (hint : IntegrableOn (fun x : ℝ => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤
        K₁ * (∫ x in Ioi (2 * (n : ℝ)), ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          K₂ * (n : ℝ) ^ (ε - 2 * α) := by
  obtain ⟨C, hC0, hC⟩ := F.coeff_pointwise_sharp hα hα1 hC1 hC2
  set K := |C0| with hKdef
  have hK0 : 0 ≤ K := abs_nonneg C0
  have hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ K * (y - x) * x ^ (-1 : ℝ) := by
    intro x y hx hxy hy
    have h := hf x y hx hxy hy
    have h1 := le_abs_self C0
    have h2 : 0 ≤ (y - x) * x ^ (-1 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  set A := (1 + 2 / ε) ^ 2 with hAdef
  have hA0 : 0 ≤ A := sq_nonneg _
  set δ := 2 * α - ε with hδ
  have hδ0 : 0 < δ := by linarith
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  refine ⟨2 * C ^ 2 * 6, 2 * C ^ 2 * ((K ^ 2 + A) * δ⁻¹), by positivity,
    by have := inv_nonneg.mpr hδ0.le; positivity, ?_⟩
  intro n hn M
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Fw : ℝ → ℝ := fun x => ‖F.f x‖ ^ 2 * x ^ (1 - 2 * α) with hFw
  have hterm : ∀ m ∈ Finset.Ico n M, ‖F.coeff α m‖ ^ 2 ≤
      2 * C ^ 2 * (6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x) +
        (K ^ 2 + A) * ((m : ℝ) + 1) ^ (-1 - δ)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have hx : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hsplit := sq_pointwise_split (z := ((m : ℝ) + 1) ^ (-(2 * α - 1) / 2))
      (u := ((m : ℝ) + 1) ^ (-(2 * α - 1))) (δ := A / 81 * ((m : ℝ) + 1) ^ (-1 - δ))
      (C := C) (F := ‖F.f (2 * m + 2)‖) (y := ((m : ℝ) + 1) ^ (-1 : ℝ))
      (L := 1 + Real.log ((m : ℝ) + 1))
      (by rw [sq, ← Real.rpow_add hx]; congr 1; ring) (by positivity) ?_
      (norm_nonneg _) (hC m hm1)
    · have hS := sysSR_sample_le_setIntegral F.f hα hα1 hint hK0 hK m
      have hpw : ((m : ℝ) + 1) ^ (-(2 * α - 1) - 2) ≤ ((m : ℝ) + 1) ^ (-1 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hδ]; linarith)
      have hpw2 := mul_le_mul_of_nonneg_left hpw (sq_nonneg K)
      have hpos : 0 ≤ ((m : ℝ) + 1) ^ (-1 - δ) := by positivity
      calc ‖F.coeff α m‖ ^ 2 ≤ _ := hsplit
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          simp only [hFw]
          nlinarith
    · have hy2 : (((m : ℝ) + 1) ^ (-1 : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [sq, ← Real.rpow_add hx]; norm_num
      rw [hy2]
      have hL := sysSR_one_add_log_sq_le_rpow hε hx1
      have e : ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (((m : ℝ) + 1) ^ (-2 : ℝ) *
          (A * ((m : ℝ) + 1) ^ ε)) = 81 * (A / 81 * ((m : ℝ) + 1) ^ (-1 - δ)) := by
        rw [show ∀ P Q D : ℝ, P * (Q * (A * D)) = A * (P * Q * D) by intros; ring,
          ← Real.rpow_add hx, ← Real.rpow_add hx, hδ]
        rw [show (81 : ℝ) * (A / 81 * ((m : ℝ) + 1) ^ (-1 - (2 * α - ε)))
          = A * ((m : ℝ) + 1) ^ (-1 - (2 * α - ε)) by ring]
        congr 2; ring
      rw [← e]
      gcongr
  have hFnn : ∀ x ∈ Ioi (2 * (n : ℝ)), 0 ≤ Fw x := fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hFint : IntegrableOn Fw (Ioi (2 * (n : ℝ))) := hint.mono_set (Ioi_subset_Ioi (by linarith))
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
  have hB := sum_Ico_rpow_le hδ0 hn M
  have hp2 : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (ε - 2 * α) := by rw [hδ]; congr 1; ring
  rw [hp2] at hB
  have hKA : 0 ≤ K ^ 2 + A := by positivity
  calc _ ≤ _ := sum_le_sum hterm
    _ = 2 * C ^ 2 * (6 * (∑ m ∈ Ico n M,
            ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), Fw x) +
          (K ^ 2 + A) * ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - δ)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * C ^ 2 * (6 * (∫ x in Ioi (2 * (n : ℝ)), Fw x) +
          (K ^ 2 + A) * (δ⁻¹ * (n : ℝ) ^ (ε - 2 * α))) := by gcongr
    _ = _ := by simp only [hFw]; ring

/-- **Sharp upper tail rate, `1 - α < σ < 1`.** -/
theorem coeff_tail_rate_sharp (F : TowerSys) {α σ : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (hσα : 1 - α < σ) (hσ : σ < 1)
    {C1 C2 : ℝ} (hC1 : ∀ k : ℕ, 1 ≤ k → ‖F.G (k + 1) - F.G k‖ ≤ C1 * (k : ℝ) ^ (-1 : ℝ))
    (hC2 : ∀ k : ℕ, 1 ≤ k → ‖F.G k - F.f (2 * k)‖ ≤ C2 * (k : ℝ) ^ (-1 : ℝ))
    {C0 : ℝ} (hf : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖F.f x - F.f y‖ ≤ C0 * (y - x) * x ^ (-1 : ℝ))
    (hup : ∃ B, ∀ X : ℝ, 1 ≤ X → ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ B * X ^ (1 - 2 * σ)) :
    Summable (fun m => ‖F.coeff α m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖F.coeff α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
  obtain ⟨B, hB⟩ := hup
  have hB' : ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖F.f x‖ ^ 2 ≤ max B 0 * X ^ (1 - 2 * σ) := fun X hX =>
    (hB X hX).trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (Real.rpow_nonneg (by linarith) _))
  have hq : 2 - 2 * α - 2 * σ < 0 := by linarith [hα.1]
  obtain ⟨B', hB'0, hT⟩ := sysSR_weighted_tail F hq (le_max_right B 0)
    (by linarith [hα.1]) hB'
  have hε : 0 < 2 - 2 * σ := by linarith
  have hεα : 2 - 2 * σ < 2 * α := by linarith
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ :=
    F.coeff_tail_le_integral_tail_sharp hα.1 hα.2 hC1 hC2 hf hε hεα (hT 1 le_rfl).1
  have hpart : ∀ n : ℕ, 1 ≤ n → ∀ M : ℕ,
      ∑ m ∈ Ico n M, ‖F.coeff α m‖ ^ 2 ≤ (K₁ * B' + K₂) * (n : ℝ) ^ (2 - 2 * α - 2 * σ) := by
    intro n hn M
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h2n := (hT (2 * n) (by linarith)).2
    have hpow : (2 * (n : ℝ)) ^ (2 - 2 * α - 2 * σ) ≤ (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by linarith) hq.le
    have hpow2 : (n : ℝ) ^ ((2 - 2 * σ) - 2 * α) ≤ (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
      le_of_eq (by congr 1; ring)
    have h1 := mul_le_mul_of_nonneg_left (h2n.trans (mul_le_mul_of_nonneg_left hpow hB'0)) hK₁
    have h2 := mul_le_mul_of_nonneg_left hpow2 hK₂
    calc _ ≤ _ := hK n hn M
      _ ≤ K₁ * (B' * (n : ℝ) ^ (2 - 2 * α - 2 * σ)) + K₂ * (n : ℝ) ^ (2 - 2 * α - 2 * σ) :=
          add_le_add h1 h2
      _ = _ := by ring
  have hsum : Summable (fun m => ‖F.coeff α m‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖F.coeff α 0‖ ^ 2 +
      (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (2 - 2 * α - 2 * σ)) (fun _ => sq_nonneg _) fun M => ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      have : (0 : ℝ) ≤ (K₁ * B' + K₂) * ((1 : ℕ) : ℝ) ^ (2 - 2 * α - 2 * σ) := by
        positivity
      linarith [sq_nonneg ‖F.coeff α 0‖]
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hM,
        Finset.sum_Ico_succ_top (le_refl 0), Finset.Ico_self, Finset.sum_empty, zero_add]
      exact add_le_add le_rfl (hpart 1 le_rfl M)
  refine ⟨hsum, K₁ * B' + K₂, fun n hn => ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun M => ?_
  have e : ∑ i ∈ range M, ‖F.coeff α (i + n)‖ ^ 2 = ∑ m ∈ Ico n (M + n), ‖F.coeff α m‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm n]
  rw [e]
  exact hpart n hn (M + n)

end TowerSys

end RiemannLab
