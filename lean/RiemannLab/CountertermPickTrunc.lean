import RiemannLab.CountertermPickZeroFree
import RiemannLab.GammaBounds

/-!
# Height-truncated Pick positivity of the counterterm on a zero-free box

**Honesty label.** This is an *effective, finite-height* statement. It is unconditional once the
box hypothesis is granted: `L(w, χ) ≠ 0` on the box `lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`, plus a bound
`‖1/L(w, χ)‖ ≤ M` on the two horizontal edges `|Im w| = 2Y`. It is **not** progress toward
`PickHypF` and **not** a proof of GRH. It turns a finite, checkable zero-free box into a Pick
inequality for the truncated counterterm, with an explicit error that decays like `e^{-πY}`
because `Γ` decays on vertical lines.

Truncated counterterm: `𝓒_Y(α) = (1/2π) ∫_{-Y}^{Y} |H(1-α+iy)|² dy`.

Main results:

* `pair_shift_bound`: for `F` holomorphic on a closed rectangle, the contour shift of
  `G(s) = F(s) · conj F(conj(σ+τ-s))` from `Re s = σ` to `Re s = (σ+τ)/2` costs at most
  `B² |τ - σ|`, where `B` bounds `F` on the horizontal edges `|Im s| = Y`.
* `countertermTrunc_pick_ge`: for nodes `a_j ∈ (3/4, 1)` with `2a_j - 1 ∈ [lo, hi]`,
  `-K e^{-πY} Σ |ξ_j ξ_k| |a_j - a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j+a_k)/2)`,
  `K = (1/π) Γ(σ₀)² (M + |C_χ|)²`, where `0 < σ₀ ≤ 1 - a_j` for all `j`.
* `zero_or_edge_of_countertermTrunc_pick_lt`: detector form. A truncated Pick value below
  `-K e^{-πY} Σ |ξ_j ξ_k| |a_j - a_k|` gives either a zero of `L(·, χ)` in the box or an edge point
  where `‖1/L‖ > M`.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The height-truncated counterterm `𝓒_Y(α) = (1/2π) ∫_{-Y}^{Y} |H(1-α+iy)|² dy`. -/
def countertermTrunc (χ : DirichletCharacter ℂ N) (Y α : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ y in (-Y)..Y, ‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2

/-! ### An abstract contour-shift estimate -/

omit [NeZero N] in
lemma mem_uIcc_mid {σ τ : ℝ} : (σ + τ) / 2 ∈ uIcc σ τ := by
  rcases le_total σ τ with h | h
  · rw [uIcc_of_le h]; constructor <;> linarith
  · rw [uIcc_of_ge h]; constructor <;> linarith

omit [NeZero N] in
lemma mem_uIcc_reflect {σ τ x : ℝ} (hx : x ∈ uIcc σ τ) : σ + τ - x ∈ uIcc σ τ := by
  rcases le_total σ τ with h | h
  · rw [uIcc_of_le h] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  · rw [uIcc_of_ge h] at hx ⊢; constructor <;> linarith [hx.1, hx.2]

omit [NeZero N] in
/-- **Contour shift for the "Pick kernel" `G(s) = F(s) conj F(conj(σ+τ-s))`.** If `F` is
holomorphic at every point of the closed rectangle `Re s ∈ [σ, τ]`, `|Im s| ≤ Y`, and
`‖F‖ ≤ B` on the horizontal edges `|Im s| = Y`, then the integral of `|F|²` over the midpoint
segment differs from the integral of `F(σ+iy) conj F(τ+iy)` by at most `B² |τ - σ|`. -/
lemma pair_shift_bound (F : ℂ → ℂ) {σ τ Y B : ℝ} (hY : 0 ≤ Y) (hB0 : 0 ≤ B)
    (hF : ∀ t : ℂ, t.re ∈ uIcc σ τ → |t.im| ≤ Y → DifferentiableAt ℂ F t)
    (hB : ∀ t : ℂ, t.re ∈ uIcc σ τ → |t.im| = Y → ‖F t‖ ≤ B) :
    ‖(∫ y in (-Y)..Y, F ((((σ + τ) / 2 : ℝ)) + y * I) * conj (F ((((σ + τ) / 2 : ℝ)) + y * I)))
      - ∫ y in (-Y)..Y, F (σ + y * I) * conj (F (τ + y * I))‖ ≤ B ^ 2 * |τ - σ| := by
  set m : ℝ := (σ + τ) / 2 with hm
  set c : ℝ := σ + τ with hc
  set G : ℂ → ℂ := fun s => F s * conj (F (conj ((c : ℂ) - s))) with hG
  have hsub : uIcc σ m ⊆ uIcc σ τ := uIcc_subset_uIcc left_mem_uIcc mem_uIcc_mid
  -- the reflected point
  have hre_ref : ∀ s : ℂ, (conj ((c : ℂ) - s)).re = c - s.re := fun s => by simp
  have him_ref : ∀ s : ℂ, (conj ((c : ℂ) - s)).im = s.im := fun s => by simp
  have hdiff : ∀ s : ℂ, s.re ∈ uIcc σ τ → |s.im| ≤ Y → DifferentiableAt ℂ G s := by
    intro s hs1 hs2
    refine (hF s hs1 hs2).mul ?_
    have h1 : DifferentiableAt ℂ (F) (conj ((c : ℂ) - s)) :=
      hF _ (by rw [hre_ref]; exact mem_uIcc_reflect hs1) (by rw [him_ref]; exact hs2)
    have h2 : DifferentiableAt ℂ (conj ∘ F ∘ conj) ((c : ℂ) - s) :=
      differentiableAt_conj_conj_iff.mpr h1
    exact h2.comp s ((differentiableAt_const _).sub differentiableAt_id)
  have hR := integral_boundary_rect_eq_zero_of_differentiableOn G
    ((σ : ℂ) + ((-Y : ℝ) : ℂ) * I) ((m : ℂ) + (Y : ℂ) * I) (by
      intro s hs
      rw [mem_reProdIm] at hs
      have h1 := hs.1
      have h2 := hs.2
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, zero_add, add_im, mul_im] at h1 h2
      rw [uIcc_of_le (by linarith)] at h2
      exact (hdiff s (hsub h1) (abs_le.mpr ⟨h2.1, h2.2⟩)).differentiableWithinAt)
  have hzr : ((σ : ℂ) + ((-Y : ℝ) : ℂ) * I).re = σ := by simp
  have hzi : ((σ : ℂ) + ((-Y : ℝ) : ℂ) * I).im = -Y := by simp
  have hwr : ((m : ℂ) + (Y : ℂ) * I).re = m := by simp
  have hwi : ((m : ℂ) + (Y : ℂ) * I).im = Y := by simp
  rw [hzr, hzi, hwr, hwi] at hR
  -- identify the vertical integrals
  have hA : (∫ y in (-Y)..Y, G (m + y * I)) =
      ∫ y in (-Y)..Y, F (m + y * I) * conj (F (m + y * I)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hcm : (c : ℂ) = 2 * (m : ℂ) := by rw [hm]; push_cast; ring
    have : conj ((c : ℂ) - (m + y * I)) = m + y * I := by
      rw [hcm]; apply Complex.ext <;> simp; ring
    simp only [hG, this]
  have hBv : (∫ y in (-Y)..Y, G (σ + y * I)) =
      ∫ y in (-Y)..Y, F (σ + y * I) * conj (F (τ + y * I)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    have : conj ((c : ℂ) - (σ + y * I)) = τ + y * I := by
      apply Complex.ext <;> simp [hc]
    simp only [hG, this]
  rw [hA, hBv] at hR
  set A := ∫ y in (-Y)..Y, F (m + y * I) * conj (F (m + y * I))
  set Bi := ∫ y in (-Y)..Y, F (σ + y * I) * conj (F (τ + y * I))
  set Bot := ∫ x : ℝ in σ..m, G (x + ((-Y : ℝ) : ℂ) * I)
  set Top := ∫ x : ℝ in σ..m, G (x + (Y : ℂ) * I)
  have hkey : I * (A - Bi) = Top - Bot := by
    rw [smul_eq_mul, smul_eq_mul] at hR
    linear_combination hR
  -- horizontal edges
  have hhor : ∀ u : ℝ, |u| = Y → ‖∫ x : ℝ in σ..m, G (x + (u : ℂ) * I)‖ ≤ B ^ 2 * |m - σ| := by
    intro u hu
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' : x ∈ uIcc σ τ := hsub (uIoc_subset_uIcc hx)
    have hre : ((x : ℂ) + (u : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (u : ℂ) * I).im = u := by simp
    have h1 := hB ((x : ℂ) + (u : ℂ) * I) (by rw [hre]; exact hx') (by rw [him, hu])
    have h2 := hB (conj ((c : ℂ) - ((x : ℂ) + (u : ℂ) * I)))
      (by rw [hre_ref, hre]; exact mem_uIcc_reflect hx') (by rw [him_ref, him, hu])
    simp only [hG, norm_mul, Complex.norm_conj]
    rw [sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) hB0
  have hT := hhor Y (abs_of_nonneg hY)
  have hBo := hhor (-Y) (by rw [abs_neg, abs_of_nonneg hY])
  have hms : |m - σ| = |τ - σ| / 2 := by
    rw [hm, show (σ + τ) / 2 - σ = (τ - σ) / 2 by ring, abs_div, abs_two]
  calc ‖A - Bi‖ = ‖I * (A - Bi)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖Top - Bot‖ := by rw [hkey]
    _ ≤ ‖Top‖ + ‖Bot‖ := norm_sub_le _ _
    _ ≤ B ^ 2 * |m - σ| + B ^ 2 * |m - σ| := add_le_add hT hBo
    _ = B ^ 2 * |τ - σ| := by rw [hms]; ring

/-! ### Holomorphy and edge bounds for `H` -/

/-- `H` is holomorphic at `t` with `Re t > 0` as soon as `L(1 - 2t, χ) ≠ 0`. -/
lemma differentiableAt_H_of_LFunction_ne (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {t : ℂ}
    (ht0 : 0 < t.re) (hL : LFunction χ (1 - 2 * t) ≠ 0) : DifferentiableAt ℂ (H χ) t := by
  have hphi : DifferentiableAt ℂ (phi χ) t := by
    refine DifferentiableAt.inv ?_ hL
    exact (differentiable_LFunction hχ).differentiableAt.comp t
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
  have ht : t ≠ 0 := fun h => by rw [h, zero_re] at ht0; exact lt_irrefl _ ht0
  have hd : DifferentiableAt ℂ (dslope (phi χ) 0) t := (differentiableAt_dslope_of_ne ht).mpr hphi
  refine DifferentiableAt.mul ?_ hd
  refine (differentiableAt_Gamma (t + 1) fun m h => ?_).comp t (differentiableAt_id.add_const 1)
  have := congrArg re h
  simp only [add_re, one_re, neg_re, natCast_re] at this
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- Edge bound: `‖H(t)‖ ≤ Γ(Re t) √2 e^{-π|Im t|/2} (M + |C_χ|)` for `0 < Re t ≤ 1/2`, given
`‖1/L(1-2t, χ)‖ ≤ M`. -/
lemma norm_H_le_of_inv_le (χ : DirichletCharacter ℂ N) {t : ℂ} (ht0 : 0 < t.re)
    (ht1 : t.re ≤ 1 / 2) {M : ℝ} (hM : ‖(LFunction χ (1 - 2 * t))⁻¹‖ ≤ M) :
    ‖H χ t‖ ≤ Real.Gamma t.re * Real.sqrt 2 * Real.exp (-(Real.pi * |t.im|) / 2) *
      (M + ‖Cχ χ‖) := by
  have ht : t ≠ 0 := fun h => by rw [h, zero_re] at ht0; exact lt_irrefl _ ht0
  rw [H_eq χ ht, norm_mul]
  have hphi : ‖phi χ t‖ ≤ M := by unfold phi; exact hM
  have hG : ‖Gamma t‖ ≤ Real.Gamma t.re * Real.sqrt 2 * Real.exp (-(Real.pi * |t.im|) / 2) := by
    have h := norm_Gamma_le_exp t.im ht0 ht1
    rwa [re_add_im] at h
  have hP : ‖phi χ t - Cχ χ‖ ≤ M + ‖Cχ χ‖ := by
    have := norm_sub_le (phi χ t) (Cχ χ)
    linarith
  have hpos : 0 ≤ Real.Gamma t.re * Real.sqrt 2 * Real.exp (-(Real.pi * |t.im|) / 2) :=
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos ht0) (Real.sqrt_pos.mpr two_pos))
      (Real.exp_pos _)).le
  exact mul_le_mul hG hP (norm_nonneg _) hpos

/-! ### Gram positivity and the main theorem -/

omit [NeZero N] in
lemma integral_mul_conj_self (f : ℝ → ℂ) (a b : ℝ) :
    (∫ y in a..b, f y * conj (f y)) = ((∫ y in a..b, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact intervalIntegral.integral_ofReal

omit [NeZero N] in
/-- Gram identity: `Σ ξ_j ξ_k ∫ h_j conj h_k = ∫ |Σ ξ_j h_j|²` for continuous `h_j`. -/
lemma gram_sum_eq {n : ℕ} (ξ : Fin n → ℝ) (h : Fin n → ℝ → ℂ) {a b : ℝ}
    (hc : ∀ j, ContinuousOn (h j) (uIcc a b)) :
    (∑ j, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * ∫ y in a..b, h j y * conj (h k y)) =
      ((∫ y in a..b, ‖∑ j, (ξ j : ℂ) * h j y‖ ^ 2 : ℝ) : ℂ) := by
  have hint : ∀ j k, IntervalIntegrable (fun y => ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y)))
      volume a b := by
    intro j k
    have h2 : ContinuousOn (fun y => conj (h k y)) (uIcc a b) :=
      Complex.continuous_conj.comp_continuousOn (hc k)
    exact (continuousOn_const.mul ((hc j).mul h2)).intervalIntegrable
  have hpt : ∀ y, (∑ j, (ξ j : ℂ) * h j y) * conj (∑ k, (ξ k : ℂ) * h k y) =
      ∑ j, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y)) := fun y => by
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have e1 : (∫ y in a..b, (∑ j, (ξ j : ℂ) * h j y) * conj (∑ k, (ξ k : ℂ) * h k y)) =
      ∫ y in a..b, ∑ j, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y)) :=
    intervalIntegral.integral_congr fun y _ => hpt y
  have e2 : (∫ y in a..b, ∑ j, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y))) =
      ∑ j, ∫ y in a..b, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y)) :=
    intervalIntegral.integral_finsetSum fun j _ => by
      have := IntervalIntegrable.sum Finset.univ fun k _ => hint j k
      convert this using 1
      ext y
      simp only [Finset.sum_apply]
  have e3 : ∀ j, (∫ y in a..b, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (h j y * conj (h k y))) =
      ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * ∫ y in a..b, h j y * conj (h k y) := fun j => by
    rw [intervalIntegral.integral_finsetSum fun k _ => hint j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [← integral_mul_conj_self (fun y => ∑ j, (ξ j : ℂ) * h j y), e1, e2]
  exact (Finset.sum_congr rfl fun j _ => e3 j).symm

/-- **Height-truncated Pick positivity on a zero-free box.** Let `χ ≠ 1`, `Y ≥ 0`, nodes
`a_j ∈ (3/4, 1)` with `lo ≤ 2a_j - 1 ≤ hi`, and `0 < σ₀ ≤ 1 - a_j`. If `L(w, χ) ≠ 0` on the box
`lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`, and `‖1/L(w, χ)‖ ≤ M` on its horizontal edges `|Im w| = 2Y`, then
`-K e^{-πY} Σ_{j,k} |ξ_j ξ_k| |a_j - a_k| ≤ Σ_{j,k} ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)` with
`K = (1/π) Γ(σ₀)² (M + |C_χ|)²`. -/
theorem countertermTrunc_pick_ge (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {Y : ℝ} (hY : 0 ≤ Y)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ 2 * a j - 1) (hhi : ∀ j, 2 * a j - 1 ≤ hi)
    (hbox : ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| ≤ 2 * Y → LFunction χ w ≠ 0)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w : ℂ, lo ≤ w.re → w.re ≤ hi → |w.im| = 2 * Y → ‖(LFunction χ w)⁻¹‖ ≤ M)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀a : ∀ j, σ₀ ≤ 1 - a j) :
    -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 * (M + ‖Cχ χ‖) ^ 2) * Real.exp (-(Real.pi * Y)) *
        ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
      ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) := by
  set C := ‖Cχ χ‖ with hC
  set B : ℝ := Real.Gamma σ₀ * Real.sqrt 2 * Real.exp (-(Real.pi * Y) / 2) * (M + C) with hBdef
  have hΓ0 : 0 < Real.Gamma σ₀ := Real.Gamma_pos_of_pos hσ₀
  have hB0 : 0 ≤ B := by positivity
  -- real parts in the rectangle
  have hrng : ∀ j k (x : ℝ), x ∈ uIcc (1 - a j) (1 - a k) →
      σ₀ ≤ x ∧ x ≤ 1 / 4 ∧ lo ≤ 1 - 2 * x ∧ 1 - 2 * x ≤ hi := by
    intro j k x hx
    have := ha j; have := ha k; have := hlo j; have := hlo k; have := hhi j; have := hhi k
    have := hσ₀a j; have := hσ₀a k
    rcases le_total (1 - a j) (1 - a k) with h | h
    · rw [uIcc_of_le h] at hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, (ha j).1, (ha k).1]
    · rw [uIcc_of_ge h] at hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, (ha j).1, (ha k).1]
  have hwre : ∀ t : ℂ, (1 - 2 * t).re = 1 - 2 * t.re := fun t => by simp
  have hwim : ∀ t : ℂ, |(1 - 2 * t).im| = 2 * |t.im| := fun t => by simp [abs_mul]
  have hF : ∀ j k (t : ℂ), t.re ∈ uIcc (1 - a j) (1 - a k) → |t.im| ≤ Y →
      DifferentiableAt ℂ (H χ) t := by
    intro j k t ht1 ht2
    obtain ⟨h1, -, h3, h4⟩ := hrng j k _ ht1
    exact differentiableAt_H_of_LFunction_ne χ hχ (by linarith) (hbox _ (by rw [hwre]; exact h3)
      (by rw [hwre]; exact h4) (by rw [hwim]; linarith))
  have hBd : ∀ j k (t : ℂ), t.re ∈ uIcc (1 - a j) (1 - a k) → |t.im| = Y → ‖H χ t‖ ≤ B := by
    intro j k t ht1 ht2
    obtain ⟨h1, h2, h3, h4⟩ := hrng j k _ ht1
    have h := norm_H_le_of_inv_le χ (t := t) (by linarith) (by linarith)
      (hM _ (by rw [hwre]; exact h3) (by rw [hwre]; exact h4) (by rw [hwim, ht2]))
    have hg : Real.Gamma t.re ≤ Real.Gamma σ₀ :=
      Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hσ₀, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    rw [ht2] at h
    refine h.trans ?_
    rw [hBdef]
    gcongr
  -- the per-pair estimate
  set Af : Fin n → Fin n → ℂ := fun j k =>
    ∫ y in (-Y)..Y, H χ ((((1 - a j + (1 - a k)) / 2 : ℝ)) + y * I) *
      conj (H χ ((((1 - a j + (1 - a k)) / 2 : ℝ)) + y * I)) with hAf
  set h : Fin n → ℝ → ℂ := fun j y => H χ (((1 - a j : ℝ) : ℂ) + y * I) with hh
  set Bf : Fin n → Fin n → ℂ := fun j k => ∫ y in (-Y)..Y, h j y * conj (h k y) with hBf
  have hpair : ∀ j k, ‖Af j k - Bf j k‖ ≤ B ^ 2 * |a j - a k| := fun j k => by
    have := pair_shift_bound (H χ) hY hB0 (hF j k) (hBd j k)
    rwa [show |1 - a k - (1 - a j)| = |a j - a k| by congr 1; ring] at this
  -- the truncated counterterms as real parts of `Af`
  set T : Fin n → Fin n → ℝ := fun j k =>
    ∫ y in (-Y)..Y, ‖H χ (((1 - (a j + a k) / 2 : ℝ) : ℂ) + y * I)‖ ^ 2 with hT
  have hAT : ∀ j k, Af j k = (T j k : ℂ) := fun j k => by
    rw [hAf, hT]
    simp only
    rw [show (1 - a j + (1 - a k)) / 2 = 1 - (a j + a k) / 2 by ring]
    exact integral_mul_conj_self (fun y => H χ (((1 - (a j + a k) / 2 : ℝ) : ℂ) + y * I)) _ _
  -- continuity on the vertical segments
  have hcont : ∀ j, ContinuousOn (h j) (uIcc (-Y) Y) := fun j y hy => by
    rw [uIcc_of_le (by linarith)] at hy
    have hd := hF j j (((1 - a j : ℝ) : ℂ) + y * I) (by simp)
      (by simpa using abs_le.mpr ⟨hy.1, hy.2⟩)
    exact (hd.continuousAt.comp (f := fun y : ℝ => ((1 - a j : ℝ) : ℂ) + y * I)
      (by fun_prop)).continuousWithinAt
  set R : ℝ := ∫ y in (-Y)..Y, ‖∑ j, (ξ j : ℂ) * h j y‖ ^ 2 with hR
  have hR0 : 0 ≤ R := intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have hgram := gram_sum_eq ξ h hcont
  set P : ℝ := ∑ j, ∑ k, ξ j * ξ k * T j k with hP
  have hdiffsum : ((P - R : ℝ) : ℂ) = ∑ j, ∑ k, ((ξ j * ξ k : ℝ) : ℂ) * (Af j k - Bf j k) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hgram, ofReal_sub]
    congr 1
    rw [hP]
    push_cast
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hAT]
  have hD : |P - R| ≤ ∑ j, ∑ k, |ξ j * ξ k| * (B ^ 2 * |a j - a k|) := by
    have h1 : |P - R| ≤ ‖((P - R : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    refine h1.trans ?_
    rw [hdiffsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpair j k) (abs_nonneg _)
  have hPlow : -(B ^ 2 * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k|) ≤ P := by
    have h2 : ∑ j, ∑ k, |ξ j * ξ k| * (B ^ 2 * |a j - a k|) =
        B ^ 2 * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h2] at hD
    linarith [neg_abs_le (P - R)]
  -- unfold the truncated counterterm
  have hsum : ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) =
      (1 / (2 * Real.pi)) * P := by
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [countertermTrunc, hT]
    ring
  have hB2 : B ^ 2 = 2 * (Real.Gamma σ₀ ^ 2 * (M + C) ^ 2 * Real.exp (-(Real.pi * Y))) := by
    rw [hBdef, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq (Real.exp _),
      ← Real.exp_add]
    ring_nf
  rw [hsum]
  set S := ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k|
  have hpi := Real.pi_pos
  rw [hB2] at hPlow
  have h3 := mul_le_mul_of_nonneg_left hPlow (by positivity : (0:ℝ) ≤ 1 / (2 * Real.pi))
  calc _ = 1 / (2 * Real.pi) *
        -(2 * (Real.Gamma σ₀ ^ 2 * (M + C) ^ 2 * Real.exp (-(Real.pi * Y))) * S) := by
          field_simp
    _ ≤ _ := h3

/-- **Detector form.** If the truncated Pick sum falls below `-K e^{-πY} Σ |ξ_j ξ_k| |a_j - a_k|`,
`K = (1/π) Γ(σ₀)² (M + |C_χ|)²`, then either `L(·, χ)` has a zero in the box
`lo ≤ Re w ≤ hi`, `|Im w| ≤ 2Y`, or `‖1/L(w, χ)‖ > M` at some point of its horizontal edges. -/
theorem zero_or_edge_of_countertermTrunc_pick_lt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Y : ℝ} (hY : 0 ≤ Y) {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1)
    {lo hi : ℝ} (hlo : ∀ j, lo ≤ 2 * a j - 1) (hhi : ∀ j, 2 * a j - 1 ≤ hi)
    {M : ℝ} (hM0 : 0 ≤ M) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀a : ∀ j, σ₀ ≤ 1 - a j)
    (hlt : ∑ j, ∑ k, ξ j * ξ k * countertermTrunc χ Y ((a j + a k) / 2) <
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 * (M + ‖Cχ χ‖) ^ 2) * Real.exp (-(Real.pi * Y)) *
        ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k|) :
    (∃ w : ℂ, lo ≤ w.re ∧ w.re ≤ hi ∧ |w.im| ≤ 2 * Y ∧ LFunction χ w = 0) ∨
      (∃ w : ℂ, lo ≤ w.re ∧ w.re ≤ hi ∧ |w.im| = 2 * Y ∧ M < ‖(LFunction χ w)⁻¹‖) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hbox, hM⟩ := hcon
  exact absurd (countertermTrunc_pick_ge χ hχ hY a ξ ha hlo hhi hbox hM0 hM hσ₀ hσ₀a)
    (not_le.mpr hlt)

end RiemannLab
