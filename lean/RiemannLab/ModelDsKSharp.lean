import RiemannLab.SysSharpRate
import RiemannLab.ModelDsKG
import RiemannLab.ModelDsKTail

/-!
# T4b part 2: upper tail rate of `x^{-s}(1 - e^{-x})^K` for `K ≥ 2` and `1/2 ≤ Re s < 1`

`ModelDsKTail.modelCoeffK_tail` gives `Σ_{m≥n} |c_m(α)|² ≍ n^{2-2α-2Re s}` for `Re s < 1/2`. For
`K ≥ 2`, the discrete twin `G` of the model is within `O(1/k)` of `f(2k)` and has `O(1/k)`
increments (`ModelDsKG.lean`), so `TowerSys.coeff_tail_rate_sharp` (`SysSharpRate.lean`) gives the
upper bound `Σ_{m≥n} |c_m(α)|² ≤ C n^{2-2α-2Re s}` on the whole range `1 - α < Re s < 1`.

**Proved here (no `sorry`).** `modelCoeffK_eq2`, `modelCoeffK_tail_upper_sharp`.

Not covered: the lower bound for `Re s ≥ 1/2`; `Re s ≥ 1` (the Abel error `(m+1)^{-1}` then
dominates); `K = 1` with `Re s ≥ 1/2` (the density has no finite half-moment, and the bound on
`G - f(2k)` from `(1,∞)` is only `O(k^{Re s - 1})`).
-/

open MeasureTheory Set

noncomputable section

namespace RiemannLab

theorem modelCoeffK_eq2 {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 3 / 2)
    (α : ℝ) (m : ℕ) :
    modelCoeffK α s K m = (dsMixK2 s K hK hs hs1).toTowerSys.coeff α m := by
  unfold modelCoeffK TowerSys.coeff towerCoeffOf
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [MeasMix.toTowerSys_f, dsMixK2_f hK hs hs1 hx, modelDsK]

private lemma modelDsKS_integrableOn_sq (T : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioi 0) := T.continuousOn_f.norm.pow 2
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma modelDsKS_rpow_identity {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    X ^ (1 - 2 * σ) = X * (X ^ (-σ)) ^ 2 := by
  rw [show 1 - 2 * σ = 1 + (-σ) + (-σ) by ring, Real.rpow_add hX, Real.rpow_add hX,
    Real.rpow_one]
  ring

private lemma modelDsKS_mean_square_upper {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) :
    ∃ B, ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖(dsMixK2 s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤
        B * X ^ (1 - 2 * s.re) := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X),
      ‖(dsMixK2 s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤ (X ^ (-s.re)) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [MeasMix.toTowerSys_f, dsMixK2_f hK hs hs1 (by linarith)]
    have h1 := (dsK_norm_bounds s K hx1).2
    have h2 : x ^ (-s.re) ≤ X ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∫ x in Ioc X (2 * X), ‖(dsMixK2 s K hK hs hs1).toTowerSys.f x‖ ^ 2
      ≤ ∫ _ in Ioc X (2 * X), (X ^ (-s.re)) ^ 2 :=
        setIntegral_mono_on (modelDsKS_integrableOn_sq _ hX0) (integrableOn_const (by simp))
          measurableSet_Ioc hpt
    _ = 1 * X ^ (1 - 2 * s.re) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDsKS_rpow_identity hX0, smul_eq_mul]
        ring

private lemma modelDsKS_lip (s : ℂ) (K : ℕ) (hs : 0 < s.re) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    ‖(x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K - (y : ℂ) ^ (-s) * (1 - Real.exp (-y)) ^ K‖ ≤
      (‖s‖ + K) * (y - x) * x ^ (-1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) * (1 - ((Real.exp (-t) : ℝ) : ℂ)) ^ K with hφ
  set φ' : ℝ → ℂ := fun t => (-s) * (t : ℂ) ^ (-s - 1) * (1 - ((Real.exp (-t) : ℝ) : ℂ)) ^ K +
    (t : ℂ) ^ (-s) * ((K : ℂ) * (1 - ((Real.exp (-t) : ℝ) : ℂ)) ^ (K - 1) *
      ((Real.exp (-t) : ℝ) : ℂ)) with hφ'
  have hderiv : ∀ t ∈ Icc x y, HasDerivWithinAt φ (φ' t) (Icc x y) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t :=
      (Complex.hasStrictDerivAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr htpos)).hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := ((h2.ofReal_comp).const_sub (1 : ℂ)).pow K
    have h4 := (h1.mul h3).hasDerivWithinAt (s := Icc x y)
    convert h4 using 1
    simp only [hφ', Pi.pow_apply]
    push_cast
    ring
  have hbound : ∀ t ∈ Ico x y, ‖φ' t‖ ≤ (‖s‖ + K) * x ^ (-1 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have htpos : 0 < t := by linarith
    have he0 : 0 < Real.exp (-t) := Real.exp_pos _
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hA : ‖(1 - ((Real.exp (-t) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [show (1 - ((Real.exp (-t) : ℝ) : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hE : ‖((Real.exp (-t) : ℝ) : ℂ)‖ ≤ t ^ (-1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0, Real.rpow_neg_one,
        Real.exp_neg]
      exact inv_anti₀ htpos (by linarith [Real.add_one_le_exp t])
    have hp1 : ‖(t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-1 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by simp; linarith)
    have hp0 : ‖(t : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by simp; linarith)
    have htx : t ^ (-1 : ℝ) ≤ x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by norm_num)
    have hAK : ‖(1 - ((Real.exp (-t) : ℝ) : ℂ)) ^ K‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA
    have hAK1 : ‖(1 - ((Real.exp (-t) : ℝ) : ℂ)) ^ (K - 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA
    have hTpos : 0 ≤ t ^ (-1 : ℝ) := Real.rpow_nonneg htpos.le _
    calc ‖φ' t‖ ≤ ‖s‖ * t ^ (-1 : ℝ) * 1 + 1 * (K * 1 * t ^ (-1 : ℝ)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, norm_neg]
            gcongr
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
            gcongr
      _ = (‖s‖ + K) * t ^ (-1 : ℝ) := by ring
      _ ≤ (‖s‖ + K) * x ^ (-1 : ℝ) := by gcongr
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound y ⟨hxy, le_rfl⟩
  rw [norm_sub_rev] at this
  simp only [hφ] at this
  calc _ ≤ (‖s‖ + K) * x ^ (-1 : ℝ) * (y - x) := this
    _ = _ := by ring
private lemma modelDsKS_f_lip {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 3 / 2) :
    ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖(dsMixK2 s K hK hs hs1).toTowerSys.f x - (dsMixK2 s K hK hs hs1).toTowerSys.f y‖ ≤
        (‖s‖ + K) * (y - x) * x ^ (-1 : ℝ) := by
  intro x y hx hxy _
  simp only [MeasMix.toTowerSys_f]
  rw [dsMixK2_f hK hs hs1 (by linarith), dsMixK2_f hK hs hs1 (by linarith)]
  exact modelDsKS_lip s K hs hx hxy

/-- **T4b part 2: upper tail rate for `K ≥ 2`, `1 - α < Re s < 1`.** -/
theorem modelCoeffK_tail_upper_sharp {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs1 : s.re < 1) {α : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (hsα : 1 - α < s.re) :
    Summable (fun m => ‖modelCoeffK α s K m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖modelCoeffK α s K (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 - 2 * α - 2 * s.re) := by
  have hs : 0 < s.re := by linarith [hα.2]
  have hs1' : s.re < 3 / 2 := by linarith
  have hcoeff : ∀ m, modelCoeffK α s K m = (dsMixK2 s K hK hs hs1').toTowerSys.coeff α m :=
    modelCoeffK_eq2 hK hs hs1' α
  simp only [hcoeff]
  obtain ⟨C1, hC1⟩ := dsMixK2_G_succ_sub_le hK hs hs1
  obtain ⟨C2, hC2⟩ := dsMixK2_G_sub_f_le hK hs hs1
  exact (dsMixK2 s K hK hs hs1').toTowerSys.coeff_tail_rate_sharp hα hsα hs1 hC1 hC2
    (modelDsKS_f_lip hK hs hs1') (modelDsKS_mean_square_upper hK hs hs1')

end RiemannLab
