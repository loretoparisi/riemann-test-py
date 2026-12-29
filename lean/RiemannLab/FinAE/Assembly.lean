import RiemannLab.FinAE.Interface

/-!
# `FinAE` from `HBound`, `SumLemma`, `LBoundAt` (the measure-theoretic assembly)

Plan: `docs/track3/finae_proof_plan.md`, §3 Steps 3–6. Windows `I_n = [n/4, (n+1)/4]`,
heights `t_n = −(2n+1)/4`, exceptional radii `δ_n = (|n|+2)^{-3}`. The exceptional sets
`U_n = {α | ∃ ρ ∈ Z_n, |2α−1−Re ρ| < δ_n}` have summable volume, so `limsup U_n` is null
(Borel–Cantelli); the abscissae of the zeros form a countable (null) set. Off both, every window
integral is finite and, for all but finitely many `n`, bounded by a summable sequence.
-/

open Complex Metric Set Filter MeasureTheory DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab.FinAEI

namespace Assembly

/-- The windows `I n = [n/4, (n+1)/4]`. -/
def win (n : ℤ) : Set ℝ := Icc ((n : ℝ) / 4) (((n : ℝ) + 1) / 4)

lemma iUnion_win : (⋃ n : ℤ, win n) = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.2 ⟨⌊4 * y⌋, ?_, ?_⟩
  · have := Int.floor_le (4 * y); linarith
  · have := Int.lt_floor_add_one (4 * y); linarith

lemma volume_win_le (n : ℤ) : volume (win n) ≤ 1 := by
  rw [win, Real.volume_Icc]
  exact ENNReal.ofReal_le_one.2 (by linarith)

/-- A uniform bound on a window bounds the lintegral of the square. -/
lemma lintegral_win_le {f : ℝ → ℂ} {n : ℤ} {K : ℝ} (hK : ∀ y ∈ win n, ‖f y‖ ≤ K) :
    ∫⁻ y in win n, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2) := by
  calc ∫⁻ y in win n, ‖f y‖ₑ ^ 2 ≤ ∫⁻ _ in win n, ENNReal.ofReal (K ^ 2) := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        have h0 : 0 ≤ ‖f y‖ := norm_nonneg _
        rw [← ofReal_norm, ← ENNReal.ofReal_pow h0]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 (hK y hy) 2)
    _ = ENNReal.ofReal (K ^ 2) * volume (win n) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (K ^ 2) * 1 := by gcongr; exact volume_win_le n
    _ = _ := mul_one _

/-- Generic summation lemma. -/
lemma lintegral_lt_top_of_win {g : ℝ → ℝ≥0∞} {b : ℤ → ℝ} (hb0 : ∀ n, 0 ≤ b n)
    (hb : Summable b) (hfin : ∀ n, ∫⁻ y in win n, g y < ⊤)
    (hev : ∀ᶠ n in cofinite, ∫⁻ y in win n, g y ≤ ENNReal.ofReal (b n)) :
    ∫⁻ y, g y < ⊤ := by
  set c : ℤ → ℝ≥0∞ := fun n => ∫⁻ y in win n, g y with hc
  set S : Set ℤ := {n | ¬ c n ≤ ENNReal.ofReal (b n)} with hS
  have hSf : S.Finite := hev
  have h1 : ∫⁻ y, g y ≤ ∑' n, c n := by
    calc ∫⁻ y, g y = ∫⁻ y in ⋃ n : ℤ, win n, g y := by rw [iUnion_win, Measure.restrict_univ]
      _ ≤ ∑' n, c n := lintegral_iUnion_le _ _
  have h2 : ∀ n, c n ≤ ENNReal.ofReal (b n) + S.indicator c n := by
    intro n
    by_cases hn : n ∈ S
    · rw [indicator_of_mem hn]; exact le_add_self
    · rw [indicator_of_notMem hn, add_zero]; simpa [hS] using hn
  have h3 : ∑' n, S.indicator c n = ∑ n ∈ hSf.toFinset, c n := by
    rw [tsum_eq_sum (s := hSf.toFinset)]
    · exact Finset.sum_congr rfl fun n hn => indicator_of_mem (hSf.mem_toFinset.1 hn) _
    · intro n hn; exact indicator_of_notMem (fun h => hn (hSf.mem_toFinset.2 h)) _
  refine lt_of_le_of_lt h1 (lt_of_le_of_lt (tsum_le_tsum h2) ?_)
  rw [tsum_add, ← ENNReal.ofReal_tsum_of_nonneg hb0 hb, h3]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    ENNReal.sum_lt_top.2 fun n _ => hfin n⟩


/-- The window heights `t n = −(2n+1)/4`. -/
def tw (n : ℤ) : ℝ := -(2 * (n : ℝ) + 1) / 4

/-- The exceptional radius `δ n = (|n|+2)^{-3}`. -/
def dw (n : ℤ) : ℝ := ((|(n : ℝ)| + 2) ^ 3)⁻¹

lemma dw_pos (n : ℤ) : 0 < dw n := by unfold dw; positivity

lemma dw_le_one (n : ℤ) : dw n ≤ 1 := by
  unfold dw
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)]))

lemma abs_tw_add_two_le (n : ℤ) : |tw n| + 2 ≤ |(n : ℝ)| + 3 := by
  have h : |2 * (n : ℝ) + 1| ≤ 2 * |(n : ℝ)| + 1 := by
    calc |2 * (n : ℝ) + 1| ≤ |2 * (n : ℝ)| + |1| := abs_add_le _ _
      _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul]; norm_num
  have : |tw n| = |2 * (n : ℝ) + 1| / 4 := by
    rw [tw, abs_div, abs_neg]; norm_num
  rw [this]; linarith [abs_nonneg (n : ℝ)]

lemma exp_win_le {n : ℤ} {y : ℝ} (hy : y ∈ win n) :
    Real.exp (-(Real.pi * |y|) / 2) ≤ Real.exp (-(Real.pi * (|(n : ℝ)| - 1)) / 8) := by
  obtain ⟨h1, h2⟩ := hy
  have hy' : (|(n : ℝ)| - 1) / 4 ≤ |y| := by
    rcases le_or_gt 0 (n : ℝ) with hn | hn
    · rw [abs_of_nonneg hn]; linarith [le_abs_self y]
    · rw [abs_of_neg hn]; linarith [neg_abs_le y]
  apply Real.exp_le_exp.2
  have := Real.pi_pos
  nlinarith

/-- The bound on `1/L` from the exceptional radius `δ n`. -/
lemma X_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {n : ℤ} {m : ℕ}
    (hm : (m : ℝ) ≤ B * Real.log (|tw n| + 2)) :
    (|tw n| + 2) ^ A * ((dw n) ^ m)⁻¹ ≤
      (|(n : ℝ)| + 3) ^ A * (|(n : ℝ)| + 2) ^ (3 * B * Real.log (|(n : ℝ)| + 3)) := by
  have ht := abs_tw_add_two_le n
  have h0 : 0 < |tw n| + 2 := by positivity
  have hx : 1 ≤ |(n : ℝ)| + 2 := by linarith [abs_nonneg (n : ℝ)]
  have hlog : Real.log (|tw n| + 2) ≤ Real.log (|(n : ℝ)| + 3) := Real.log_le_log h0 ht
  refine mul_le_mul (Real.rpow_le_rpow h0.le ht hA) ?_ (by have := dw_pos n; positivity)
    (by positivity)
  · rw [dw, inv_pow, inv_inv, ← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    nlinarith

/-- A positive radius away from finitely many abscissae. -/
lemma exists_delta (Z : Finset ℂ) (x : ℝ) (h : ∀ ρ ∈ Z, x ≠ ρ.re) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ρ ∈ Z, δ ≤ |x - ρ.re| := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih (fun ρ hρ => h ρ (Finset.mem_insert_of_mem hρ))
    refine ⟨min δ |x - a.re|, lt_min h0 (abs_pos.2 (sub_ne_zero.2
      (h a (Finset.mem_insert_self _ _)))), (min_le_left _ _).trans h1, fun ρ hρ => ?_⟩
    rcases Finset.mem_insert.1 hρ with rfl | hρ
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 ρ hρ)

/-- The volume of the exceptional set of a window. -/
lemma volume_exc_le (Z : Finset ℂ) (d : ℝ) (hd : 0 ≤ d) {m : ℕ} (hcard : Z.card ≤ m) :
    volume {α : ℝ | ∃ ρ ∈ Z, |2 * α - 1 - ρ.re| < d} ≤ ENNReal.ofReal (m * d) := by
  have hsub : {α : ℝ | ∃ ρ ∈ Z, |2 * α - 1 - ρ.re| < d} ⊆
      ⋃ ρ ∈ Z, Ioo ((1 + ρ.re - d) / 2) ((1 + ρ.re + d) / 2) := by
    rintro α ⟨ρ, hρ, h⟩
    rw [abs_lt] at h
    exact mem_biUnion hρ ⟨by linarith, by linarith⟩
  calc volume {α : ℝ | ∃ ρ ∈ Z, |2 * α - 1 - ρ.re| < d}
      ≤ volume (⋃ ρ ∈ Z, Ioo ((1 + ρ.re - d) / 2) ((1 + ρ.re + d) / 2)) := measure_mono hsub
    _ ≤ ∑ ρ ∈ Z, volume (Ioo ((1 + ρ.re - d) / 2) ((1 + ρ.re + d) / 2)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _ρ ∈ Z, ENNReal.ofReal d := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal (Z.card * d) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (m * d) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hd)

variable {N : ℕ} [NeZero N]

/-- The pointwise bound of `H` on the window `n`. -/
lemma H_win_bound {χ : DirichletCharacter ℂ N} (hH : HBound χ) {α : ℝ} (hα1 : 3 / 4 < α)
    (hα2 : α < 1) {n : ℤ} {A : ℝ} {Z : Finset ℂ} {m : ℕ}
    (hZ : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 1 → |w.im - tw n| ≤ 1 / 4 →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∀ ρ ∈ Z, δ ≤ ‖w - ρ‖) →
          ‖LFunction χ w‖⁻¹ ≤ (|tw n| + 2) ^ A * (δ ^ m)⁻¹)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ : ∀ ρ ∈ Z, δ ≤ |2 * α - 1 - ρ.re|)
    {X : ℝ} (hX : (|tw n| + 2) ^ A * (δ ^ m)⁻¹ ≤ X)
    {E : ℝ} (hE : ∀ y ∈ win n, Real.exp (-(Real.pi * |y|) / 2) ≤ E) :
    ∀ y ∈ win n, ‖H χ ((1 - α : ℝ) + y * I)‖ ≤
      2 * (1 - α)⁻¹ * E * (X + ‖LFunction χ 1‖⁻¹) := by
  intro y hy
  set w : ℂ := ((2 * α - 1 : ℝ) : ℂ) - 2 * y * I with hw
  have hre : w.re = 2 * α - 1 := by simp [hw]
  have him : w.im = -2 * y := by simp [hw]
  have hL : ‖LFunction χ w‖⁻¹ ≤ X := by
    refine le_trans (hZ w (by rw [hre]; linarith) (by rw [hre]; linarith) ?_ δ hδ0 hδ1 ?_) hX
    · obtain ⟨h1, h2⟩ := hy
      rw [him, tw, abs_le]; constructor <;> linarith
    · intro ρ hρ
      refine (hδ ρ hρ).trans ?_
      have := Complex.abs_re_le_norm (w - ρ)
      rwa [Complex.sub_re, hre] at this
  have h1 : 0 ≤ 2 * (1 - α)⁻¹ := by have : 0 < 1 - α := by linarith
                                    positivity
  calc ‖H χ ((1 - α : ℝ) + y * I)‖
      ≤ 2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * |y|) / 2) *
        (‖LFunction χ w‖⁻¹ + ‖LFunction χ 1‖⁻¹) := hH α y hα1 hα2
    _ ≤ 2 * (1 - α)⁻¹ * E * (X + ‖LFunction χ 1‖⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hE y hy) h1) (add_le_add_left hL _)
          (by positivity) (mul_nonneg h1 ((Real.exp_pos _).le.trans (hE y hy)))


end Assembly

open Assembly

variable {N : ℕ} [NeZero N]

/-- **`FinAE` from the interface lemmas** (plan §3, Steps 3–6). -/
theorem finAE_of (χ : DirichletCharacter ℂ N) (hH : HBound χ) (hS : SumLemma)
    (hL : LBoundAt χ) : FinAE χ := by
  obtain ⟨A, B, hA, hB, hL⟩ := hL
  choose Z m hcard hm hZ using fun n : ℤ => hL (tw n)
  set c : ℝ := ‖LFunction χ 1‖⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (norm_nonneg _)
  obtain ⟨hS1, hS2⟩ := hS A B c hA hB hc0
  set X : ℤ → ℝ := fun n =>
    (|(n : ℝ)| + 3) ^ A * (|(n : ℝ)| + 2) ^ (3 * B * Real.log (|(n : ℝ)| + 3)) with hXdef
  have hX0 : ∀ n, 0 ≤ X n := fun n => by simp only [hXdef]; positivity
  -- exceptional sets
  set U : ℤ → Set ℝ := fun n => {α : ℝ | ∃ ρ ∈ Z n, |2 * α - 1 - ρ.re| < dw n} with hUdef
  have hlogt : ∀ n : ℤ, Real.log (|tw n| + 2) ≤ Real.log (|(n : ℝ)| + 3) := fun n =>
    Real.log_le_log (by positivity) (abs_tw_add_two_le n)
  have hvol : ∀ n, volume (U n) ≤
      ENNReal.ofReal (B * Real.log (|(n : ℝ)| + 3) * ((|(n : ℝ)| + 2) ^ 3)⁻¹) := by
    intro n
    refine (volume_exc_le (Z n) (dw n) (dw_pos n).le (hcard n)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← dw]
    exact mul_le_mul_of_nonneg_right ((hm n).trans
      (mul_le_mul_of_nonneg_left (hlogt n) hB)) (dw_pos n).le
  have hU : volume (limsup U cofinite) = 0 := by
    refine measure_limsup_cofinite_eq_zero (ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) hS2]
    · exact ENNReal.ofReal_ne_top
    · have : 0 ≤ Real.log (|(n : ℝ)| + 3) :=
        Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])
      positivity
  -- the countable set of zero abscissae
  set A0 : Set ℝ := {α : ℝ | ∃ n, ∃ ρ ∈ Z n, 2 * α - 1 = ρ.re} with hA0def
  have hA0 : volume A0 = 0 := by
    refine measure_mono_null (t := ⋃ n, ⋃ ρ ∈ Z n, {(1 + ρ.re) / 2}) ?_
      (Set.Countable.measure_zero ?_ _)
    · rintro α ⟨n, ρ, hρ, h⟩
      exact mem_iUnion.2 ⟨n, mem_biUnion hρ (by rw [mem_singleton_iff]; linarith)⟩
    · exact Set.countable_iUnion fun n =>
        (Z n).countable_toSet.biUnion fun ρ _ => countable_singleton _
  -- the key step
  have key : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, α ∉ A0 → α ∉ limsup U cofinite →
      countertermE χ α < ⊤ := by
    intro α hα hαA hαU
    obtain ⟨hα1, hα2⟩ := hα
    have hev : ∀ᶠ n in cofinite, α ∉ U n := by
      rw [mem_limsup_iff_frequently_mem] at hαU
      exact not_frequently.1 hαU
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine lintegral_lt_top_of_win
      (b := fun n : ℤ => (2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * (|(n : ℝ)| - 1)) / 8) *
        (X n + c)) ^ 2) (fun n => sq_nonneg _) ?_ ?_ ?_
    · -- summability
      have heq : ∀ n : ℤ, (2 * (1 - α)⁻¹ * Real.exp (-(Real.pi * (|(n : ℝ)| - 1)) / 8) *
          (X n + c)) ^ 2 = ((2 * (1 - α)⁻¹) ^ 2 * Real.exp (Real.pi / 4)) *
          (Real.exp (-(Real.pi * |(n : ℝ)|) / 4) * (X n + c) ^ 2) := by
        intro n
        have he : Real.exp (-(Real.pi * (|(n : ℝ)| - 1)) / 8) ^ 2 =
            Real.exp (Real.pi / 4) * Real.exp (-(Real.pi * |(n : ℝ)|) / 4) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, mul_pow, he]; ring
      simp_rw [heq]
      exact hS1.mul_left _
    · -- every window is finite
      intro n
      have hne : ∀ ρ ∈ Z n, 2 * α - 1 ≠ ρ.re := fun ρ hρ h => hαA ⟨n, ρ, hρ, h⟩
      obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_delta (Z n) (2 * α - 1) hne
      refine lt_of_le_of_lt (lintegral_win_le (H_win_bound hH hα1 hα2 (hZ n) hδ0 hδ1 hδ le_rfl
        (E := 1) fun y _ => ?_)) ENNReal.ofReal_lt_top
      apply Real.exp_le_one_iff.2
      have := Real.pi_pos
      have := abs_nonneg y
      have : 0 ≤ Real.pi * |y| := by positivity
      linarith
    · -- eventually the summable bound
      refine hev.mono fun n hn => ?_
      have hδ : ∀ ρ ∈ Z n, dw n ≤ |2 * α - 1 - ρ.re| := fun ρ hρ =>
        not_lt.1 fun h => hn ⟨ρ, hρ, h⟩
      exact lintegral_win_le (H_win_bound hH hα1 hα2 (hZ n) (dw_pos n) (dw_le_one n) hδ
        (X_bound hA hB (hm n)) fun y hy => exp_win_le hy)
  -- conclusion
  unfold FinAE
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null ?_ (measure_union_null hA0 hU)
  intro α hα
  simp only [mem_ofPred_eq, not_imp] at hα
  obtain ⟨hmem, hnot⟩ := hα
  by_contra hcon
  rw [mem_union, not_or] at hcon
  exact hnot (key α hmem hcon.1 hcon.2)

end RiemannLab.FinAEI

end
