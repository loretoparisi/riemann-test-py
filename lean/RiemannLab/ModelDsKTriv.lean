import RiemannLab.SysLog
import RiemannLab.ModelDsKK
import RiemannLab.ModelDsKTail

/-!
# T1c-trivial: upper tail of `x^{-s}(1 - e^{-x})^K` for `1/2 ≤ Re s < K - 1/2`

The trivial-zero and small-`x` parts of the S3.4 model have `Re s ≥ 1/2`: `s = 1/2` (even `χ`),
`s = 1` (odd `χ`) and `s = 3/2` (`ζ`). For `K > Re s + 1/2` the term is a continuous Laplace
mixture with finite half-moment (`dsMixKK`, `ModelDsKK.lean`), and `TowerSys.coeff_tail_upper_log`
(`SysLog.lean`) gives `Σ_{m≥n} |c_m(α)|² ≤ C n^{1-2α}(1 + log n)²`, lower order than the zero part
`n^{3/2-2α}`. Unconditional.

**Proved here (no `sorry`).** `modelCoeffK_eqK`, `modelCoeffK_tail_upper_log`,
`modelCoeffK_tail_upper_log_one`, `modelCoeffK_tail_upper_log_three_halves`.
-/

open MeasureTheory Set

noncomputable section

namespace RiemannLab

theorem modelCoeffK_eqK {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re) (hs1 : s.re < K - 1 / 2)
    (α : ℝ) (m : ℕ) :
    modelCoeffK α s K m = (dsMixKK s K hK hs hs1).toTowerSys.coeff α m := by
  unfold modelCoeffK TowerSys.coeff towerCoeffOf
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [MeasMix.toTowerSys_f, dsMixKK_f hK hs hs1 hx, modelDsK]

private lemma modelDsKT_sys_f {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) {x : ℝ} (hx : 0 < x) :
    (dsMixKK s K hK hs hs1).toTowerSys.f x = (x : ℂ) ^ (-s) * (1 - Real.exp (-x)) ^ K := by
  rw [MeasMix.toTowerSys_f, dsMixKK_f hK hs hs1 hx]

private lemma modelDsKT_integrableOn_sq (T : TowerSys) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun x : ℝ => ‖T.f x‖ ^ 2) (Ioi 0) := T.continuousOn_f.norm.pow 2
  exact ((hc.mono fun x (hx : x ∈ Icc a b) => lt_of_lt_of_le ha hx.1).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma modelDsKT_rpow_identity {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    X ^ (1 - 2 * σ) = X * (X ^ (-σ)) ^ 2 := by
  rw [show 1 - 2 * σ = 1 + (-σ) + (-σ) by ring, Real.rpow_add hX, Real.rpow_add hX,
    Real.rpow_one]
  ring

private lemma modelDsKT_mean_square_upper {s : ℂ} {K : ℕ} (hK : 1 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < K - 1 / 2) :
    ∃ B, ∀ X : ℝ, 1 ≤ X →
      ∫ x in Ioc X (2 * X), ‖(dsMixKK s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤
        B * X ^ (1 - 2 * s.re) := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpt : ∀ x ∈ Ioc X (2 * X),
      ‖(dsMixKK s K hK hs hs1).toTowerSys.f x‖ ^ 2 ≤ (X ^ (-s.re)) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    rw [modelDsKT_sys_f hK hs hs1 (by linarith)]
    have h1 := (dsK_norm_bounds s K hx1).2
    have h2 : x ^ (-s.re) ≤ X ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hX0 hx.1.le (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∫ x in Ioc X (2 * X), ‖(dsMixKK s K hK hs hs1).toTowerSys.f x‖ ^ 2
      ≤ ∫ _ in Ioc X (2 * X), (X ^ (-s.re)) ^ 2 :=
        setIntegral_mono_on (modelDsKT_integrableOn_sq _ hX0) (integrableOn_const (by simp))
          measurableSet_Ioc hpt
    _ = 1 * X ^ (1 - 2 * s.re) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
          modelDsKT_rpow_identity hX0, smul_eq_mul]
        ring

/-- **T1c-trivial.** For `1/2 ≤ Re s < K - 1/2` and `1/2 < α ≤ 1`, the tower of
`x^{-s}(1 - e^{-x})^K` is square-summable and `Σ_{m≥n} |c_m(α)|² ≤ C n^{1-2α}(1 + log n)²`. -/
theorem modelCoeffK_tail_upper_log {s : ℂ} {K : ℕ} (hs : 1 / 2 ≤ s.re) (hsK : s.re < K - 1 / 2)
    {α : ℝ} (hα : α ∈ Ioc (1 / 2 : ℝ) 1) :
    Summable (fun m => ‖modelCoeffK α s K m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖modelCoeffK α s K (m + n)‖ ^ 2 ≤
          C * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
  have hs0 : 0 < s.re := by linarith
  have hK1 : (1 : ℝ) < K := by linarith
  have hK : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := hK1.le
    exact_mod_cast this
  have hcoeff : ∀ m, modelCoeffK α s K m = (dsMixKK s K hK hs0 hsK).toTowerSys.coeff α m :=
    modelCoeffK_eqK hK hs0 hsK α
  simp only [hcoeff]
  exact (dsMixKK s K hK hs0 hsK).toTowerSys.coeff_tail_upper_log hα hs
    (modelDsKT_mean_square_upper hK hs0 hsK)

/-- The trivial zero of an odd character: `s = 1`, `K = 2`. -/
theorem modelCoeffK_tail_upper_log_one {α : ℝ} (hα : α ∈ Ioc (1 / 2 : ℝ) 1) :
    Summable (fun m => ‖modelCoeffK α 1 2 m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖modelCoeffK α 1 2 (m + n)‖ ^ 2 ≤
          C * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
  exact modelCoeffK_tail_upper_log (s := 1) (K := 2) (by norm_num) (by norm_num) hα

/-- The `ζ` small-`x` part: `s = 3/2`, `K = 3`. -/
theorem modelCoeffK_tail_upper_log_three_halves {α : ℝ} (hα : α ∈ Ioc (1 / 2 : ℝ) 1) :
    Summable (fun m => ‖modelCoeffK α (3 / 2) 3 m‖ ^ 2) ∧
      ∃ C, ∀ n : ℕ, 1 ≤ n →
        ∑' m, ‖modelCoeffK α (3 / 2) 3 (m + n)‖ ^ 2 ≤
          C * (n : ℝ) ^ (1 - 2 * α) * (1 + Real.log n) ^ 2 := by
  exact modelCoeffK_tail_upper_log (s := 3 / 2) (K := 3)
    (by norm_num) (by norm_num) hα

end RiemannLab
